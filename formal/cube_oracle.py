"""Independent Cartesian midpoint sums for a nonzero rational tent pair."""
from fractions import Fraction as F
from itertools import product


def cases():
    return [(1,1,1,1,0), (2,2,2,2,0), (3,1,1,3,0), (1,2,1,-2,0),
            (2,2,1,4,1), (1,1,1,1,-1), (1,1,1,7,0), (3,1,2,1,2)]


def source():
    xs = ','.join('('+','.join(map(str,c))+')' for c in cases())
    return """import CubeExample
import CubePhysical
open Egyptian.CubeExample Egyptian.CubeIntegral
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def tables : List (Nat × Nat × Nat × Int × Int) := [""" + xs + """]
#eval do
  for (b,t,r,x,y) in tables do
    for j in [0,1,2,3] do
      let v := integral sample (↑(b:Nat)) (↑(t:Nat)) (↑(r:Nat)) ⟨x,y⟩ j
      IO.println s!"{b} {t} {r} {x} {y} {j} {v.num}/{v.den}"
"""


def reference(b,t,r,x,y,j):
    # Work in the original coordinates. The matrix entries have different
    # units and the inverse is formed before the column is rescaled.
    count = 2**j
    width = F(3,count)
    grid = [width*(k+F(1,2))-F(3,2) for k in range(count)]
    value = F(0)
    for a,h,c in product(grid,repeat=3):
        phi = max(0,1-4*max(abs(a-1),abs(h),abs(c-1)))
        if not phi:
            continue
        A, H, C = b*a/(r*r), b*h, b*r*r*c
        det = A*C-H*H
        if det <= 0:
            raise ValueError('singular support')
        i, k = (C*x-H*y)/det, (A*y-H*x)/det
        psi = max(0,1-4*max(abs(i/(r*t)-1),abs(k*r/t)))
        value += phi*psi/det
    return value*(b*width)**3


def check(output):
    seen = 0
    inputs = [(*c,j) for c in cases() for j in range(4)]
    for args,line in zip(inputs,output.splitlines(),strict=True):
        *coords,value = line.split()
        expected = reference(*args)
        if tuple(map(int,coords))!=args or F(value)!=expected:
            raise ValueError(f'cube integral mismatch at {args}')
        seen += int(expected != 0)
    if not 0 < seen < len(inputs):
        raise ValueError('missing zero or nonzero cases')
    return f'PASS {len(inputs)} physical matrix integrals, {seen} nonzero, against normalized cube averages.'

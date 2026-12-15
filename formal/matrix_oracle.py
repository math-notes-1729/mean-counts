"""Compare Lean's actual residue sums with direct, ordered enumeration."""
from fractions import Fraction
from itertools import product
from math import gcd

def cases():
    for l,n in [(1,1),(2,1),(3,1),(1,2),(1,3),(2,2),(4,1),(3,2),(2,3),(6,1),(1,6)]:
        N=l*n
        # Base two has exact order twelve in F_13.
        a=pow(2,12//N,13)
        if pow(a,N,13)!=1 or any(pow(a,i,13)==1 for i in range(1,N)):
            raise ValueError((N,a))
        for j in range(9):
            k=(j%N,(j*j+1)%N)
            m=((j//2)%l,(j*j)%l,(j+1)%l)
            x=((j+1)%l,(j//2)%l)
            yield l,n,a,k,m,x
        yield l,n,a,(0,0),(0,0,0),(0,0)
        yield l,n,a,(1%N,0),(0,0,0),(0,0)
        yield l,n,a,(1%N,1%N),(1%l,0,1%l),(1%l,0)

def signed():
    for l,n in [(1,1),(2,1),(1,2)]:
        for m in product(range(l),repeat=3):
            for x in product(range(l),repeat=2):
                for u in [(1,0),(-1,2),(0,-1),(0,0),(2,-2)]:
                    yield l,n,m,x,u

def lean_tuple(v):
    return '⟨'+','.join(str(x) for x in v)+'⟩'

def source():
    body=["""import Low
open Egyptian.MatrixCentre Egyptian.Low
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

def probe (l n : Nat) [NeZero l] [NeZero n] (a : Fin 13)
    (k : Col (l*n)) (m : Mat l) (x : Col l) : IO Unit := do
  let ch := fun t : Fin (l*n) => a^t.val
  let u := matrixSum ch k m x
  let v := columnSum ch k m x
  let c := (old m (rv n k)).length
  let d := (new n x).length
  IO.println s!"M {c} {d} {u.val} {v.val}"

def inverseProbe (l n : Nat) [NeZero l] [NeZero n] (m : Mat l) (x : Col l)
    (u : Egyptian.Orbit.Vec Int) : IO Unit := do
  let ch := fun t : Fin (l*n) => (-1 : Rat)^t.val
  let val := orderSum (n:=n) ch m x u
  IO.println s!"U {val.num} {val.den}"
"""]
    for l,n,a,k,m,x in cases():
        body.append(f'#eval probe {l} {n} {a} {lean_tuple(k)} {lean_tuple(m)} {lean_tuple(x)}')
    for l,n,m,x,u in signed():
        body.append(f'#eval inverseProbe {l} {n} {lean_tuple(m)} {lean_tuple(x)} {lean_tuple(u)}')
    return '\n'.join(body)+'\n'

def mul(A,x):
    a,b,c=A
    u,v=x
    return a*u+b*v,b*u+c*v

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def matrices(l,n,k,m):
    for A in product(range(l*n),repeat=3):
        if all((x-y)%l==0 for x,y in zip(A,m)) and all(t%n==0 for t in mul(A,k)):
            yield A

def test(l,n,a,k,m,x):
    N=l*n
    left=[pow(a,dot(k,mul(A,x))%N,13) for A in matrices(l,n,k,m)]
    right=[pow(a,(n*dot(k,mul(m,w)))%N,13) for w in product(range(l),repeat=2)
           if all((n*t-y)%l==0 for t,y in zip(w,x))]
    return f'M {len(left)} {len(right)} {sum(left)%13} {sum(right)%13}'

def inverse(l,n,m,x,u):
    # Enumerate the complete numerator square first, then test the exact order.
    N=l*n
    numerator=0
    for k in product(range(N),repeat=2):
        if gcd(*k,n)!=1:
            continue
        for A in matrices(l,n,k,m):
            phase=dot(k,mul(A,x))-dot(k,u)
            numerator+=(-1)**(phase%N)
    v=Fraction(numerator,l*l*N**3)
    return f'U {v.numerator} {v.denominator}'

def check(output):
    left=[test(*case) for case in cases()]
    right=[inverse(*case) for case in signed()]
    expected=left+right
    actual=output.splitlines()
    if len(actual)!=len(expected):
        raise ValueError(('matrix fixture count',len(expected),len(actual)))
    for i,(a,b) in enumerate(zip(actual,expected)):
        if a!=b:
            raise ValueError(('matrix mismatch',i,a,b))
    if not {'U -1 4','U 3 4','U 1 8','U 0 1'}<=set(right):
        raise ValueError('lost negative or imprimitive control')
    return f'PASS matrix centres: {len(left)} pairs of raw character sums and lift counts, {len(right)} signed inverse sums'

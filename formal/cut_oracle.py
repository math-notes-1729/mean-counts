"""Cross-check rounded endpoints and the main term against exact arithmetic."""
from fractions import Fraction as R
from itertools import product
from decimal import Decimal,localcontext
import window_oracle
from window_oracle import euler

def cases():
    for mode in range(4):
        # All intervals lie in the dyadic box with A=F=P=16, D=256, C=1.
        for d,a,b,u,v,r,s in [
            (1,16,32,256,276,16,32), # both endpoints integral
            (3,49,75,769,821,49,81), # integral right edge
            (3,50,74,774,826,48,49), # short, left point present
            (5,81,84,1281,1313,81,84), # nonempty interval with no integer points
            (4,64,74,1024,1032,124,128), # near upper dyadic boundary
            (7,121,193,1801,2025,126,213),
            (7,121,193,1801,2025,126,126), # empty
            (9,144,145,2304,2305,144,145), # singleton grids
        ]:
            for j in (0,2,5):yield mode,d,a,b,u,v,r,s,j

def source():
    lead="import CutMeaning\nimport SubboxLimit\n"+window_oracle.source().split('#eval')[0]+"""
def spanQ (A d a b : Nat) : Option (DyadicCut.Span A) :=
  if h : 0 < d ∧ A*d ≤ a ∧ a ≤ b ∧ b ≤ 2*A*d then
    some (RationalCut.interval h.1 h.2.1 h.2.2.1 h.2.2.2)
  else none
def testCut (i mode d a b u v r s j : Nat) : IO Unit := do
  let some x := spanQ 16 d a b | throw (IO.userError "bad a")
  let some y := spanQ 256 d u v | throw (IO.userError "bad D")
  let some z := spanQ 16 d r s | throw (IO.userError "bad t")
  let all := classes 2
  let tags := all.filter (chooseBox mode)
  let vals := DyadicCut.rows x y z tags
  let h := DyadicCut.representative x y z tags.length all.length j
  let g := CutMeaning.inner z j
  let l := CutMeaning.outer z j
  IO.println s!"G {i} {vals.length} {fraction (x.len j)} {fraction (y.len j)} {fraction (z.log j)} {fraction g} {fraction l} {fraction h}"
  for (t,w,D,q) in vals do IO.println s!"P {t} {w} {D} {q}"
"""
    calls=["  testCut "+" ".join(map(str,(i,*case))) for i,case in enumerate(cases())]
    return lead+"".join("#eval show IO Unit from do\n"+"\n".join(calls[i:i+16])+"\n" for i in range(0,len(calls),16))

def check(out):
    if not __debug__:raise ValueError('assertions required')
    data=iter(out.strip().splitlines())
    count=miss=zero=single=0
    for idx,(mode,d,a,b,u,v,r,s,j) in enumerate(cases()):
        def choose(t,w,D,h):
            return (True,(w%2+h%2+2*(D%2)+t%2)%3==1,t%2==0 or h%2==0,False)[mode]
        full=[(t,w,D,h) for t,w,D,h in product(range(2),repeat=4) if (t*h-w*w*D-1)%2==0]
        m=sum(choose(*x) for x in full)
        literal=[]
        # Use inequalities directly. The integer endpoints are never obtained
        # by the ceiling operation used in Lean.
        for t in range(16,32):
            if not r<=d*t<s:continue
            for w in range(16,32):
                if not a<=d*w<b:continue
                for D in range(256,512):
                    if not u<=d*D<v:continue
                    h,rem=divmod(w*w*D+1,t)
                    if not rem and choose(t,w,D,h):
                        assert h>t
                        literal.append((t,w,D,h))
        header=next(data).split()
        assert header[:3]==['G',str(idx),str(len(literal))],(idx,header)
        rows=[]
        for _ in literal:
            label,*values=next(data).split()
            assert label=='P'
            rows.append(tuple(map(int,values)))
        assert sorted(rows)==sorted(literal),idx
        width,height,logj,low,high,main=map(R,header[3:])
        mesh=2**j
        assert abs(width-R(b-a,d))<=R(1,mesh)
        assert abs(height-R(v-u,d))<=R(1,mesh)
        grid=[t for t in range(16*mesh,32*mesh) if r*mesh<=d*t<s*mesh]
        assert logj==sum((R(1,t) for t in grid),R(0))
        assert low==sum((R(1,t+1) for t in grid[:-1]),R(0))
        assert high==logj+R(1,16*mesh)
        assert low<=logj<=high and high-low<=R(2,16*mesh)
        # The analytic check is numerical; all other comparisons are exact.
        with localcontext() as ctx:
            ctx.prec=65
            val=(Decimal(s)/Decimal(r)).ln()
            approx=lambda x:Decimal(x.numerator)/Decimal(x.denominator)
            assert approx(low)-Decimal("1e-55")<=val<=approx(high)+Decimal("1e-55")
        assert main==R(m,len(full))*euler(1,32+j)*width*height*logj
        assert 2*abs(len(rows)-main)<=(16+14)*16*256
        count+=len(rows)
        if mode==0:
            miss+=int(not rows and (b-a)*(v-u)*(s-r)>0 and main>0)
            zero+=int(s==r and not rows and main==0)
            single+=int(0<s-r<d and bool(grid) and m>0)
    assert next(data,None) is None and min(count,miss,zero,single)>0
    return (f"PASS {idx+1} rational subboxes, {count} sorted quadruples, {miss} positive terms without rows, "
            f"{zero} empty t intervals. Exact grid checks and separate 65-digit log comparison.")

"""Independent finite checks for the integer-endpoint first range. Python 3.10+."""
from fractions import Fraction as R
from itertools import product
from math import gcd, prod

def windows():
    # k, mode, u, L, v, H, F, r, n, mesh
    for k in (1,2,3,4,6,8,9):
        for mode in range(4):
            for F,r,n in [(1,1,1),(4,8,0),(4,7,1),(6,6,6),(7,9,3),(9,9,1)]:
                yield k,mode,k%3,9,F%3,12,F,r,n,(F+mode)%4
    for k in (1,2):
        for mode in range(4):
            yield k,mode,15,6,255,14,16,17,13,1
    yield 4,0,3,0,4,12,4,4,4,1
    yield 4,0,3,12,4,0,4,4,4,1
    # t is forced to be larger in this window.
    yield 1,0,0,1,0,7,6,6,6,0

def cells():
    for k in (1,2,4,6,9,12):
        for i in (1,2,3,5,7,11,37):
            if gcd(k,i)==1:
                for r,n in ((1,0),(1,1),(6,5),(31,30),(36,1)):
                    for T in (0,2*k+1,3*k+36):
                        yield k,T,i,r,n

def source():
    lead="""import FirstPowerBox
import ZetaSieve
open Egyptian MeanDensity
def classes (k : Nat) [NeZero k] : List (Box k) :=
  let l := List.finRange k
  l.flatMap fun a => l.flatMap fun d => l.flatMap fun t => l.filterMap fun z =>
    if h : t*z=1+a*a*d then some ⟨a,d,t,z,h⟩ else none
def chooseBox {k : Nat} [NeZero k] (mode : Nat) (w : Box k) : Bool :=
  match mode with
  | 0 => true
  | 1 => decide ((w.a.val + w.f.val + 2*w.D.val + w.e.val)%3=1)
  | 2 => decide (w.e.val=0 ∨ w.f.val=0)
  | _ => false
def fraction (x : Rat) : String := s!"{x.num}/{x.den}"
def checkBox (idx k : Nat) [NeZero k] (mode u L v H F r n j q b : Nat) : IO Unit := do
  let a := classes k
  let s := a.filter (chooseBox mode)
  let g := BoxPoints.points s u L v H r n
  let t := FirstPowerBox.smallerPoints s u L v H r n
  let lo := DarbouxWindow.lower r n j
  let hi := DarbouxWindow.upper r n j
  let val := PrimeCut.value k b
  let m := WindowClasses.mainTerm a.length s.length H L hi (PrimeCut.product 1 b)
  let e := WindowCount.bound k L H F q
  IO.println s!"W {idx} {a.length} {s.length} {g.length} {t.length} {fraction lo} {fraction hi} {fraction val} {fraction m} {fraction e}"
  for (x,y,d,z) in g do IO.println s!"R {x} {y} {d} {z}"
def checkCell (k T i r n : Nat) : IO Unit := do
  let y := Harmonic.weighted r n (HarmonicClass.cell k T i)
  IO.println s!"C {fraction y}"
def checkZ (b n : Nat) : IO Unit := do
  let ps := PrimeCut.primes 1 b
  let s := ZetaSieve.sifted ps n
  let z := ZetaSieve.zeta n
  let p := PrimeCut.product 1 b
  IO.println s!"Z {fraction s} {fraction z} {fraction p}"
"""
    calls=[]
    for i,case in enumerate(windows()):
        k,_,_,_,_,_,F,*_=case
        calls.append("  checkBox "+" ".join(map(str,[i,*case,(2*F-1).bit_length(),max(2*F,k)+i%4])))
    calls.extend("  checkCell "+" ".join(map(str,c)) for c in cells())
    calls.extend(f"  checkZ {b} {n}" for b,n in zcases())
    return lead+"".join("#eval show IO Unit from do\n"+"\n".join(calls[i:i+18])+"\n" for i in range(0,len(calls),18))

def zcases():
    for b in (1,2,3,4,5,7,8,11,13,16,23):
        for n in (b,b+1,b*b,b*b+7): yield b,n

def primes(b):
    return [p for p in range(2,b+1) if all(p%i for i in range(2,p))]

def euler(k,b):
    return prod((1-R(1,p*p) for p in primes(b) if k%p),start=R(1))

def check(out):
    if not __debug__:raise ValueError("run with assertions enabled")
    data=iter(out.strip().splitlines())
    matched=small=bad_order=empty=actual=tiny=total=short=0
    for idx,(k,mode,u,L,v,H,F,r,n,j) in enumerate(windows()):
        def accept(a,D,t,z):
            return (True,(a+z+2*D+t)%3==1,t==0 or z==0,False)[mode]
        all_v=[(a,D,t,z) for a,D,t,z in product(range(k),repeat=4) if (t*z-1-a*a*D)%k==0]
        omega={x for x in all_v if accept(*x)}
        raw=[]
        # Enumerate the integer grid, solving for the unique h by ordinary division.
        for t,a,D in product(range(r,r+n),range(u+1,u+L+1),range(v+1,v+H+1)):
            h,rem=divmod(1+a*a*D,t)
            if rem==0 and (a%k,D%k,t%k,h%k) in omega:raw.append((t,a,D,h))
        rows=next(data).split()
        assert rows[:2]==["W",str(idx)],(idx,rows)
        c,m,g,w=map(int,rows[2:6])
        assert (c,m,g,w)==(len(all_v),len(omega),len(raw),sum(t<h for t,_,_,h in raw)),idx
        got=[]
        for _ in range(g):
            marker,*coords=next(data).split()
            assert marker=="R"
            got.append(tuple(map(int,coords)))
        assert sorted(raw)==sorted(got) and len(set(got))==g,idx
        if (2*F)**2 <= (u+1)**2*(v+1):assert w==g
        q=(2*F-1).bit_length()
        b=max(2*F,k)+idx%4
        lo,hi,val,main,err=map(R,rows[6:])
        left=r*2**j
        right=(r+n)*2**j
        assert lo==sum(R(1,x+1) for x in range(left,right))
        assert hi==sum(R(1,x) for x in range(left,right))
        assert val==euler(k,b)/k**3==euler(1,b)/c
        assert main==m*H*L*hi*val
        assert err==L*F+R(2*H*(q+1),k)+R(H*L*(2*q+3),k*k*F)
        for J in (lo,hi):assert abs(g-m*H*L*J*val)<=m*err
        if F==16:
            assert 2*abs(g-main)<=(16+10)*16*256
            actual+=1
        matched+=g
        small+=w
        empty+=not omega
        bad_order+=w<g
        tiny+=0<n<k
    assert min(actual,bad_order,empty,tiny)>0 and matched>small>0
    for k,T,i,r,n in cells():
        label,x=next(data).split()
        exact=sum(R(1,j) for j in range(r,r+n) if j%k==T%k and j%i==0)
        h=sum((R(1,j) for j in range(r,r+n)),start=R(0))
        assert label=="C" and R(x)==exact and abs(exact-h/(k*i))<=R(1,r)
        total+=1
        short+=k*i>n
    for b,n in zcases():
        label,*values=next(data).split()
        s,z,p=map(R,values)
        assert label=="Z" and p==euler(1,b)
        assert z==sum(R(1,i*i) for i in range(1,n+1))
        assert s==sum(R(1,i*i) for i in range(1,n+1) if gcd(i,prod(primes(b)))==1)
        assert abs(p*z-1)<=R(4,b)
        if n>=b*b:assert 0<=s-p*z<=R(1,b) and abs(p*z-1)<=R(1,b)
    assert next(data,None) is None
    return (f"PASS {idx+1} subboxes, {matched} full quadruples, {small} with t<h, {bad_order} order-sensitive cases, "
            f"{actual} power-range tests, {total} congruence sums ({short} with ik>length), {len(list(zcases()))} zeta comparisons.")

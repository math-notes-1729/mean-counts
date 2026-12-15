"""Compare the Lean definitions with direct enumeration. No nonstandard packages."""
from math import gcd,lcm
from fractions import Fraction as R
from itertools import product

def cases():
    for k,Y,M in [(1,2,2),(2,3,6),(3,3,3*2),(4,4,12),(6,4,12)]:
        F=4*(M+1)
        for A,T,d,z in product(range(k),repeat=4):
            if (T*z-A*A*d-1)%k:continue
            # Translate some representatives, including a zero class.
            yield k,A+k,T,d,z+2*k,(3*A+1)%7,7,(T+1)%5,11,F,M,Y,2,4
    yield 1,0,0,0,0,0,0,0,1,4,1,1,1,2
    yield 2,1,0,1,1,1,4,2,0,12,2,2,2,4
    yield 4,3,0,3,1,2,7,1,13,148,36,4,2,4
    yield 1,0,0,0,0,0,4,2,3,488,60,6,4,8
    yield 1,0,0,0,0,0,130,0,120,8,1,1,2,4

def source():
    lead="""import LinearBlock
open Egyptian Egyptian.Harmonic Egyptian.LinearBlock Egyptian.HarmonicTail
def testBlock (i k A T d z u L v H F M Y s n q : Nat) : IO Unit := do
  let c := actual k A T d z u L v H F
  let e := err k L H F q
  let g := density k M
  let S := weighted F F (factorsWeight k T)
  let w := Z k A T M
  let r := Intervals.S (fun t => if t%3=1 then row k A T d z u L v H t else 0) F F
  let b := weighted F F (fun t => if t%3=1 then factorsWeight k T t else 0)
  let lo := (↑(H*L):Rat)*(lower s n*g - 2*recp Y)
  let hi := (↑(H*L):Rat)*(upper s n*g)
  IO.println s!"{i} {c} {e} {g.num} {g.den} {S.num} {S.den} {w.num} {w.den} {r} {b.num} {b.den} {lo.num} {lo.den} {hi.num} {hi.den}"
"""
    calls=[]
    for i,case in enumerate(cases()):
        *front,F,M,Y,s,n=case
        args=[i,*front,F,M,Y,s,n,(2*F-1).bit_length()]
        calls.append('  testBlock '+' '.join(map(str,args)))
    blocks=['#eval show IO Unit from do\n'+'\n'.join(calls[i:i+24]) for i in range(0,len(calls),24)]
    return lead+'\n'.join(blocks)+'\n'

def check(out):
    if not __debug__:raise ValueError("assertions required")
    rows=out.strip().splitlines()
    keys=list(cases())
    assert len(rows)==len(keys),len(rows)
    total=subtotal=0
    for i,case in enumerate(keys):
        k,A,T,d,z,u,L,v,H,F,M,Y,s,n=case
        assert M%k==0 and M%lcm(*range(1,Y+1))==0 and (T*z-A*A*d-1)%k==0
        assert F%2==0 and F>=2*s*(M+1) and n>=2*s
        Z=sum(1 for a in range(1,M+1) for t in range(M)
              if (a-A)%k==(t-T)%k==0 and gcd(a,t,M)==1)
        g=R(Z,M*M)
        S=B=R(0)
        count=r=0
        for t in range(F,2*F):
            if (t-T)%k:continue
            frac=R(sum(1 for a in range(A,A+t*k,k) if gcd(a,t)==1),k*t*t)
            S+=frac
            if t%3==1:B+=frac
            for a in range(u+1,u+L+1):
                for D in range(v+1,v+H+1):
                    h,rem=divmod(1+a*a*D,t)
                    if rem==0 and (a-A)%k==(D-d)%k==(h-z)%k==0:
                        count+=1
                        r+=t%3==1
        ell=sum(R(2,(2*j+1)*3**(2*j+1)) for j in range(n))
        lo,hi=(H*L*(ell+R(sign,s))*g for sign in (-1,1))
        lo-=R(2*H*L,Y)
        E=k*L*F+2*H*((2*F-1).bit_length()+1)
        vals=[i,count,E,g.numerator,g.denominator,S.numerator,S.denominator,Z,1,r,
              B.numerator,B.denominator,lo.numerator,lo.denominator,hi.numerator,hi.denominator]
        assert list(map(int,rows[i].split()))==vals,(case,vals,rows[i])
        assert abs(k*count-H*L*S)<=E and abs(k*r-H*L*B)<=E
        assert lo-E<=k*count<=hi+E
        total+=count
        subtotal+=r
    return f'PASS {len(rows)} linear blocks, {total} direct rows, {subtotal} in the restricted sample. Counts, weights, table, endpoints and error agree.'

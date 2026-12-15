from fractions import Fraction
import os, subprocess

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

PROBE = """import LabelTable
open Egyptian Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
open Egyptian.LabelLift Egyptian.LabelTable Egyptian.PrimeRows Egyptian.PrimeWeighted
open Egyptian.PrimeSaving (ell)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1100

example (u Q N b : Nat) (l : Nat → List (Nat × Nat × Nat))
    (F : Blocks LabelTable.Triple) (c : Rat) (p : 4 ≤ N) (q : Q^2 ≤ N)
    (h : ∀ M ∈ pos Q, (l M).Nodup ∧ ∀ x ∈ l M, u*x.1*x.2.1*x.2.2 = M+1)
    (t : ∀ k ∈ pos Q, ∀ M ∈ dvs k, ∀ x ∈ l M, ∀ h ∈ dvs k, ∀ d ∈ dvs k,
      ((F k M x h d).map fun a => a.2.abs).sum ≤ c * ell N b) :
    ((pos Q).map (fun k =>
      let D := ((table l F k).map fun a => a.2.abs).sum
      D * D / ↑k)).sum ≤ c*c*3 * ell N (b+b+1024+32) :=
  three_moments (u:=u) (l:=l) (F:=F) p q (Or.inr h) t

def labels (M : Nat) := List.range (M%4)
def block : Blocks Nat := fun k M x h d =>
  if (M+x+h+d+k)%3 = 0 then [] else
    [(x,1/2),(x,-1/2),(x,1/2),(k,0),(M,↑h/↑d)]
def display (v : Rat) : String := s!"{v.num}/{v.den}"

#eval show IO Unit from do
  for Q in List.range 19 do
    let T := table labels block
    let m := count labels
    IO.println s!"{Q} {cap m Q} {(T Q).length} {display (cost T Q)} {display (moment Q (cost T))} {display (base Q 5 m)} {display (first Q 2 labels)}"

example : valid 4 8 [(1,1,2),(1,2,1),(2,1,1)] := by
  simp [valid,product]
example : ¬valid 4 8 [(1,1,2),(1,1,2)] := by
  simp [valid]
example : ¬valid 4 7 [(1,1,2)] := by
  simp [valid,product]
"""

def expected():
    moment = base = first = Fraction()
    for k in range(19):
        divs = [d for d in range(1,k+1) if k%d == 0]
        tau = len(divs)
        cost, rows = Fraction(), 0
        cap = tau**2 * sum(m%4 for m in divs)
        for m in divs:
            for x in range(m%4):
                for h in divs:
                    for d in divs:
                        if (m+x+h+d+k)%3:
                            cost += Fraction(3,2) + Fraction(h,d)
                            rows += 5
        if k:
            moment += cost*cost/k
            base += Fraction((k%4)**2 * tau**5, k)
            first += Fraction((k%4) * tau**2, k)
        yield " ".join([str(k),str(cap),str(rows)] +
                       [f"{v.numerator}/{v.denominator}" for v in (cost,moment,base,first)])

def probes(cache, LEAN):
    env = dict(os.environ, LEAN_PATH=str(cache))
    for key in ("LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_ABORT_ON_PANIC"):
        env.pop(key,None)
    def run(name, text):
        (cache/name).write_text(text,encoding="utf8")
        return subprocess.run([LEAN,"-DwarningAsError=true",name],cwd=cache,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              encoding="utf8",timeout=45)
    a = run("Probe.lean", PROBE)
    check(a.returncode == 0, a.stdout[:2200])
    lines = list(expected())
    check(a.stdout.strip().splitlines() == lines, a.stdout[:950])
    print("Expanded shifted case, duplicate and wrong-product guards, exact Q=0..18:")
    print(*lines, sep="\n")
    changed = PROBE.split("def labels")[0].replace("= M+1)", "= M+2)")
    b = run("Changed.lean",changed)
    check(b.returncode != 0 and "type mismatch" in b.stdout.lower(), b.stdout[:600])

    print("Negative type test rejected the changed target shift M+2.")

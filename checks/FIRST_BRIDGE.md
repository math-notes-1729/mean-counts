# From the smaller factor to Type I fibres

Run `python -B -S -X utf8 check_first_bridge.py` with Python 3.10 or later.
The [standalone check](check_first_bridge.py) uses integer arithmetic and the
standard library. [Expected output](first_bridge_expected.txt) includes the
bounded counterexamples. This is an author-side check of the mathematical
interpretation. It reads no Lean results.

## Matching rule

For $th=a^2D+1$ and $t<h$, the two assignments require different tests.
Here $G$ is the lower endpoint of the original dyadic **$f$** interval.
The coordinates in `BoxPoints.Point` are ordered as $(t,a,D,h)$.

| Assignment | Original $(e,a,D,f)$ for a residue test | Condition for $G\le f<2G$ | $n$ | Required gcd |
|---|---|---|---|---|
| $t=e$ | $(t,a,D,h)$ | $Gt\le a^2D+1<2Gt$ | $aDc-h$ | $(c,ah)=1$ |
| $t=f$ | $(h,a,D,t)$ | $G\le t<2G$ | $aDc-t$ | $(c,at)=1$ |

Use the actual $f$ also in `FirstGrid.index`. For $s=0,1$, the two
`FirstWindow.fibre` copies use respectively weak and strict order. Retain
$m\mid D$, the gcd test, and the test on $n$ in both copies. The interval is

$$
 \max\left(\left\lfloor\frac{\lfloor X/2\rfloor+f}{aD}\right\rfloor,
           \left\lfloor\frac{2a-1+s}{e}\right\rfloor\right)
 <c\le\left\lfloor\frac{X+f}{aD}\right\rfloor .
$$

Two equalities have different effects.

* Outside the separated range, $t=h$ gives just one assignment. For example
  $m=4,\ X=n=17,\ (t,a,D,h)=(7,2,12,7),\ c=1$ gives two ordered triples.
  The scales $A=2,D_0=8,F=4,P=2$ meet $PF\le D_0$ but fail the gap.
* $ce=2a$ leaves only copy zero. It forces $a=1$ since
  $(a,e)=1$ implies $a\mid c$, while $(a,c)=1$. Thus a retained row
  with $a\ge2$ has strict order. This argument uses the gcd filter.
  It does not permit dropping the weak-order test on unfiltered points.

## Two exhaustive comparisons

For $1\le m\le8$ and $1\le X\le64$, the reference search first solves
the original equation for $n\mid x$, $(n,yz)=1$, $y\le z$. With
$p=my-n,\ q=ny$, the positive integer $pz-q$ divides $q^2$ and is
coprime to $n$, so it divides $y^2$. The search recovers labels after
solving the equation and adds the reverse order only for $y<z$.
The other search enumerates sorted factor pairs and clipped intervals.
The two multisets agree on 6,676 distinct ordered rows and 115,504 row
occurrences across the 512 bands. Keeping $n$ in each key preserves
every subsequent Boolean filter on $n$ within this test.

For the second comparison the reference loops over the original $f$
and checks the inequalities on $c$ directly. Take $X=65536,\ m=4$,
$A=4,\ D_0=8,\ F=2$, with full half-open intervals in $a,D,t$.
These satisfy the hypotheses of `FirstLogBox.first` with $P=2$,
growth exponent 16, $J=N=0$, $k=1$, and the full tag set.
There are 17 points before lifting. Three have $4\mid D$.

| $(t,a,D,h)$ | Rows with $t=e$ | Rows with $t=f$ | Lower $f$-bin edges in that order |
|---|---:|---:|---|
| $(3,4,8,43)$ | 1,000 | 684 | 32, 2 |
| $(3,5,8,67)$ | 1,292 | 874 | 64, 2 |
| $(3,7,8,131)$ | 996 | 668 | 128, 2 |

In particular one cannot double either orientation or charge both to
the same $f$-bin. Under the gap hypothesis $t<2F$ and
$th=a^2D+1>(2F)^2$, hence $h>2F$. On the first line with $t=e$,
using $(c,at)=1$ loses $c=1029$ and wrongly includes $c=1075$.
Both errors affect both copies.

## Limits of the negative controls

The final twelve lines minimize $(n,m,a,D,f,c,e)$ lexicographically
with $X=n\le64,\ 1\le m\le8$, positive coordinates,
$ef=a^2D+1,\ n=aDc-f,\ f\le3n$, and the branch restrictions in
`controls()`. The two divisibility controls even require $m\le D$ and
$(m,n)=1$. The tag example tests the predicate $e=0\bmod 4$
outside the modulus-one comparison. The minima are relative to those
finite domains. These checks give no uniform estimate for the clipped
fibres, the complementary-factor cut, or the sieve loss. They do not
establish a formal equivalence of the two programs.

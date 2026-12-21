# Searching for slow Collatz starts

The 16 integers from 36,208 to 36,223 first reach 1 on the same step. The first drops below its starting value immediately. The last climbs to 1,237,840 before dropping at step 21.

How complicated can the early behavior be when the finish is fixed? Every Boolean formula of a given size can be represented inside a **single block of consecutive integers that first reach 1 together**. The block and the spacing of the selected points can be chosen before seeing the formula. Changing the formula only shifts the points.

[Read the paper](output/pdf/families.pdf)

## The question

For an $m$-bit number, call a first drop late if the first $2m$ ordinary Collatz steps never take it below its starting value. Each application of $3x+1$ and each halving counts as one step.

The input family has two positive integers $A,D$ in binary and a positive dimension $d$ in unary. Choose any subset of the $d$ increments

$$
D (2^{23})^i (3^{13})^{d-1-i},\qquad 0\le i<d,
$$

and add them to $A$. The increments grow by a factor of about 5.26. In the reduction they depend only on the dimensions of the formula. Only $A$ changes with the clauses.

* **Deciding whether any start drops late is NP-complete.** Checking that every start drops on time is coNP-complete.
* **Counting late starts is #P-complete.** In fact, a single division recovers the number of satisfying assignments from the sum of the heights after one ordinary step per bit.
* **The infinite version is NP-complete too.** Keep the bottom $k$ bits of each point and allow every choice of higher bits. Here $k$ is also in unary. Can the first drop take arbitrarily long, even among starts that eventually reach 1?

The common-finish theorem is an existence result. It preserves the observation times of the original low positions. The polynomial-time reduction computes those positions and never has to locate a large common-finish block.

The results concern the search over these structured families. The gap between two selected starts can contain a number that passes every formula. Section 5 gives an explicit example of why the proof does not extend to an interval.

## Try it

Run `python family.py` with Python 3.11 or newer. The example computes exclusive OR. Change the two rows to `["+.", ".+"]` for AND.

```python
from family import observe, translate

f = translate(["++", "--"])
for u in range(4):
    x = f.start(u)
    print(u & 1, u >> 1, observe(x, 12000, f.bits))
```

The four starts in this example have 5,401 bits. At step 5,401 two have 6,899 bits and two have 3,877. The quotient in Section 8 recovers the count of two from their sum.

Each row is a clause. The characters `+` and `-` mean a variable and its negation. A dot skips that variable. A star makes the clause true. The two outputs of `observe` are the first drop step within the window (or `None`) and the parity at the requested date.

## Proofs

[Solution.lean](Solution.lean) collects the five main statements and their proofs. [Challenge.lean](Challenge.lean) restates them independently with the placeholders used by Comparator. The solution never imports the challenge.

| Result | Lean 4 source |
| --- | --- |
| All 27 transitions in 36 ordinary steps | [Gates](lean/Gates.lean) |
| Reading a formula with fixed spacing | [Logic](lean/Logic.lean), [Linear](lean/Linear.lean), [Compile](lean/Compile.lean) |
| Explicit translation and bit length | [Ruler](lean/Ruler.lean), [Outcome](lean/Outcome.lean) |
| First descent, height gap and parity | [Deadline](lean/Deadline.lean), [Height](lean/Height.lean) |
| All labelings by translation | [Universal](lean/Universal.lean) |
| Counting by integer division | [Sum](lean/Sum.lean) |
| Unbounded finite stopping times, distinct classes and choice of destination | [Tail](lean/Tail.lean), [Readback](lean/Readback.lean), [Target](lean/Target.lean) |
| All starts first reaching a target together | [Pairing](lean/Pairing.lean), [Blocks](lean/Blocks.lean) |
| Formula encoding in one block and exact changes of sums | [Together](lean/Together.lean), [Difference](lean/Difference.lean), [Full](lean/Full.lean) |

Run `python check.py` to test the examples by ordinary iteration. To replay the formal theorems, install [elan](https://github.com/leanprover/elan) and the stated toolchain, then run

```
elan toolchain install leanprover/lean4:v4.35.0
python verify.py
```

The verifier compiles 22 proof modules, the solution and the axiom report in an empty directory and replays them with `leanchecker`. [Replay log](replay.txt). The bit-cost and complexity-class arguments are in the paper.

The proof builds on [Terras’s stopping-time analysis](https://doi.org/10.4064/aa-30-3-241-252) and [Stérin’s construction for Collatz prediction](https://tristan.st/blog/computing_with_collatz). The paper credits the work on [arithmetic progressions](https://arxiv.org/abs/1204.3904) and [consecutive numbers of equal height](https://doi.org/10.5281/zenodo.23003526) in Sections 7 and 10.

To rebuild the PDF, install Tectonic and the Python packages `reportlab` and `pypdf`, then run `python paper/build.py`. The optional page check `python paper/inspect_pdf.py` uses `pymupdf`.

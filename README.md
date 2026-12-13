# A lower bound for the Erdős–Szemerédi $3$-sunflower-free capacity

Mitchel Fultz ([@fitchmultz](https://github.com/fitchmultz))

Let $f(n)$ be the maximum size of a family of subsets of an $n$-element set containing no three distinct sets with equal pairwise intersections. For [constant 49a](https://teorth.github.io/optimizationproblems/constants/49a.html) we obtain

$$
C_{49} = \limsup_{n\to\infty} f(n)^{1/n}
\ge \left(26421+\sqrt{586510340}\right)^{1/24} > 1.570435863839853.
$$

The construction adds ten sets to [G. Du's 26-point block][Du]. Each has one full pendant and one empty pendant. The size of the block increases from 105,476 to 105,486, and the port counts in the order $00,01,10,11$ change from $(16008,26417,26417,36634)$ to $(16010,26421,26421,36634)$.

The [note](lower-bound-lean/README.md) gives the ten sets, the chain count and a direct finite check at $n=844{,}424{,}930{,}131{,}970$. It also shows that varying the two ports from copy to copy cannot increase the size of an open chain of this block.

## Verification

From the repository root, with [Elan](https://github.com/leanprover/elan) and Python 3.10 or later:

~~~sh
python3 verify_uncompressed.py
cd lower-bound-lean
lake exe cache get
lake build
lake env lean --stdin <<'EOF'
import Solution
#print axioms C49aSunflower.Block26.card_block26Family
#print axioms C49aSunflower.c49a_sunflower_lower_bound
#print axioms C49aSunflower.augmented_rate_bounds
EOF
~~~

[Solution.lean](lower-bound-lean/Solution.lean) proves the displayed bound and $f(n)>(1.570435863839853)^n$ for all sufficiently large $n$. The three declarations above use only `propext`, `Classical.choice` and `Quot.sound`. The `sorry` in [Challenge.lean](lower-bound-lean/Challenge.lean) is the statement supplied to the comparator. The proof does not import it.

The [Python verifier](verify_uncompressed.py) uses only the standard library. It expands all 105,486 sets and checks the block and its two-copy join (5,350,973,410 compatible pairs). It also checks the finite inequality by 45 squarings and the inequalities for all 650 ordered pairs of ports. These last two checks are separate from the Lean proof.

## Attribution

This is an adaptation of G. Du's [`math-optimization-problems/c49a-sunflower-capacity`][Du], commit `9ce18c618dca636f3bbdf02f5304ba8b5ff20489`, 12 Dec 2026. Du constructed the original block and formalized the bound $C_{49}>1.570428740017865$. Mitchel Fultz extended `block26Family`, adapted the Lean proof and supplied the note and Python verifier. AI agents assisted with the construction, formalization, verification and exposition.

The original work and this adaptation are licensed under [CC BY-NC-SA 4.0](LICENSE).

[Du]: https://github.com/math-optimization-problems/c49a-sunflower-capacity/tree/9ce18c618dca636f3bbdf02f5304ba8b5ff20489

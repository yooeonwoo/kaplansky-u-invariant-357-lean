# Three excluded values of Kaplansky’s u-invariant

Over a field of characteristic different from two, the largest dimension of a nondegenerate anisotropic quadratic form cannot be **3, 5, or 7**. The three Lean theorems use the definitions and signatures from the [pinned Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Paper/KaplanskyUInvariant.lean).

## The proof

A maximal anisotropic form represents every scalar. Indeed, adjoining a line of coefficient `−d` produces an isotropic vector whose coordinate on that line must be nonzero. Normalizing this coordinate gives a representation of `d`. Splitting off that line changes the diagonal determinant by a nonzero square.

* **Dimension 3.** Choose the first coefficient to be the negative of the determinant. The remaining binary form has determinant equal to a negative square, so it has an explicit nonzero zero.
* **Dimension 5.** Choose the determinant as the first coefficient. The remaining four coefficients have square product, making their form similar to a two-fold Pfister form. Every such form is universal when dimension eight exceeds the maximum. In particular, the complement represents the negative of the first coefficient.
* **Dimension 7.** Choose the negative determinant as the first coefficient. Complete each of the two remaining ternary blocks to a four-dimensional form of square determinant, appending opposite coefficients. The first completed form represents the negative of the distinguished coefficient. Take a nonzero ternary vector orthogonal to its ternary part, then use the second completed form to represent the negative of this vector’s value. Combining these representations cancels the two appended terms and gives an isotropic vector in the original seven-dimensional space.

The universality step uses the quaternion four-square identity. Isotropy of the eight-dimensional form `π ⊥ (−r)π` expresses `r` as a quotient of norm values when `π` is anisotropic. If `π` is isotropic, the affine line through a coordinate vector in an isotropic direction realizes every scalar.

## Lean modules

Import `Solution` for the three declarations in `KaplanskyUInvariant.u_invariant_values.variants`. Import `KaplanskyUInvariant` for the full library, including Witt cancellation, hyperbolic splitting, and quaternion norm similarities.

| File | Contents |
| --- | --- |
| `Challenge.lean` | Standalone comparator challenge with three deliberate proof holes |
| `KaplanskyUInvariant/Defs.lean` | Upstream definitions and the proved declarations |
| `KaplanskyUInvariant/Diagonal.lean` | Diagonal coordinates, maximal forms, and orthogonal splitting with determinant control |
| `KaplanskyUInvariant/Witt.lean` | Reflections on a quadratic space and cancellation of a nonsingular line |
| `KaplanskyUInvariant/Pfister.lean` | Quaternion norm multiplication, roundness, and universality |
| `KaplanskyUInvariant/Hyperbolic.lean` | Hyperbolic planes, splitting of isotropic forms, and hyperbolicity of isotropic quaternion norms |
| `KaplanskyUInvariant/Main.lean` | The three dimension arguments |

## Verification

Run `lake build` and `lake env leanchecker Solution` with the pinned Lean toolchain. On a Linux host with Bubblewrap installed, `bash scripts/verify-comparator.sh` runs the comparator with Lean, NanoDa, and con-ron. The local verification transcript in `.lake/verification.txt` includes the comparator configuration, kernel output, axiom lists, metadata validation, and byte comparisons with the upstream declarations.

## References

* Irving Kaplansky, *Quadratic forms*, Theorem 2 (1953). [DOI](https://doi.org/10.2969/jmsj/00520200)
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Proposition XI.6.8 (2005). [DOI](https://doi.org/10.1090/gsm/067)
* Richard Elman, Nikita Karpenko, and Alexander Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*, Corollary 36.4 (2008). [DOI](https://doi.org/10.1090/coll/056)

The Lean source is licensed under Apache-2.0. The two definitions and three theorem statements are adapted verbatim from the Apache-2.0 Formal Conjectures project.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca (gpt-6.2-astra)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.

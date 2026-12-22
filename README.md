# Inverse generators and Cayley transforms on Hilbert spaces, in Lean 4

Lean 4 formalisation accompanying the note *Separated constants for the Hilbert space inverse
generator problem and Cayley transforms without strong Kreiss bounds* (`paper/`).

Author: Dmitry Serikov

The theorems on inverse generators and Cayley transforms are due to E. Lorist, M. Meyries and
M. Veraar, *A solution to the inverse generator problem and related questions*,
[arXiv:2608.06272v3](https://arxiv.org/abs/2608.06272), who also published a
[Lean proof of their finite-dimensional Theorem 1.1](https://github.com/zoowirt/inverse-generator-lean) (`release_v1`).
This repository improves the constant in the semigroup bound for their blocks `A_n` from 50 to 8 (keeping `2e^π` from
their proof of the lower bound) and formalises three of their infinite-dimensional theorems on Hilbert spaces.
The prefix bound `tan(π|θ|)` follows from the classical exact norm `1/cos(πθ)` of the Riesz projection on `L²` of the
circle with weight `|1-ζ|^(-2θ)` (Verbitskii and Krupnik 1977; see Nakazi and Yamamoto, J. Operator Theory 50 (2003),
no. 2, p. 312, and Helson and Szegő 1960); here it is given an elementary Schur-test proof and formalised.

## Results

| Declaration | Statement |
|---|---|
| `prefix_bound` | `‖T(θ) Π T(-θ) - Π‖ ≤ \|tan(πθ)\|` for the Toeplitz powers `T(θ) = (I - R)^(-θ)`, `\|θ\| < 1/2`, and every coordinate prefix `Π` (classical bound, elementary proof) |
| `norm_blockCalc_le` | a multiplier `ξ` on the block basis has norm at most `max \|ξ\| + 2 α/(1-α) Var ξ` |
| `variation_shiftedExp_le` | the exponential multipliers have variation at most `4`, for all block sizes and all `t ≥ 0` |
| `decoupled_finite_blocks` | `‖exp(tAₙ)‖ ≤ (1 + 8α/(1-α)) exp(-ωₙt)` and `n^α/(2e^π) ≤ ‖exp(πAₙ⁻¹)‖ ≤ n^α` |
| `exp_pi_constant_fails` | the lower bound with `e^π` in place of `2e^π` is false (`n = 2`, `α = 9/10`) |
| `strongly_stable_inverse_failure_eps` | a bounded injective operator with dense range, semigroup bounded by `1 + ε` and strongly stable, whose inverse has no extension generating a C₀-semigroup |
| `doubly_logarithmic_growth_eps` | a C₀-semigroup bounded by `(1 + ε)e^(-t)` whose generator has a bounded inverse `B` with `‖exp(tB)‖ ≥ (e^(-π)/4) (log log(t + e^e))^(ε/(ε+8))` for all `t ≥ 0` |
| `cayley_strong_kreiss_failure_eps` | a C₀-semigroup bounded by `(1 + ε)e^(-t)` whose Cayley transforms, for every step size `h > 0`, are bounded operators that are neither strongly Kreiss bounded nor power bounded |

The constant `8 = 2 · 4` is the product of the multiplier factor and the variation factor; the
published value of the corresponding constant is `50 = 5 · 10`.

## Scope

The Hilbert spaces are concrete `ℓ²`-direct sums of the spaces `ℂ^(2n)`. Generators are
represented by their graphs, that is by right derivatives of orbits at `0`. As in arXiv:2608.06272v3, in the second
and third infinite-dimensional theorems the generator is unbounded. The following is quoted, or proved on paper only:

- the classical norm of the weighted Riesz projection, its relation to `prefix_bound`, and the
  sharpness of the constant `tan(π|θ|)`;
- the lower bound `(π/2)e^π` for every admissible constant in the estimate of `‖exp(πAₙ⁻¹)‖`;
- separability of the two Hilbert spaces;
- `n ≤ log log(1/ωₙ) ≤ 2n` (only the upper estimate needed in the proof is formalised).

Omitted (numbering of arXiv:2608.06272v3): the uniform Kreiss bound and the quantitative lower bound for powers of the
Cayley transforms in Theorem 1.4(ii), Theorem 1.4(i), Corollary 1.5 and Theorem 1.6.

The library imports neither `zoowirt/inverse-generator-lean` nor the author's earlier library
[10.5281/zenodo.25236980](https://doi.org/10.5281/zenodo.25236980) (from which the coefficient identities, Toeplitz
matrices and Schur test are adapted; the proofs of Theorems 2.2, 3.1 and 4.1 are new). Tau Ceti (revision `a6aa384`,
22 December 2026) develops `C₀`-semigroups, power-boundedness, Kreiss bounds and a Schur test; strong Kreiss
boundedness and the inverse generator theorems do not appear there.

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`.

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`AxiomAudit.lean` prints the axioms of all 223 public declarations; only `propext`,
`Classical.choice` and `Quot.sound` occur. The same 223 names are annotated in the paper and found
in the compiled environment:

```bash
lake env lean scripts/EnvironmentInventory.lean > env.txt
python3 scripts/declaration_inventory.py --env env.txt
```

`scripts/verify_inverse_generator.py` (requires `numpy`, `scipy`, `mpmath`) checks the estimates numerically on finite samples
and writes the accompanying JSON report.

## License

Apache-2.0

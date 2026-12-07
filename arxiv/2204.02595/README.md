# Normal Ordering of Degenerate Integral Powers of Number Operator and Its Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Taekyun Kim, Dae San Kim, and Hye Kyung Kim**, *"Normal ordering of degenerate integral powers of number operator and its applications"*, `arXiv:2204.02595` (`arXiv:2204.02595v1`, submitted 2022-04-06).

## Source & Attribution

- **Title**: *Normal ordering of degenerate integral powers of number operator and its applications*
- **Author(s)**: Taekyun Kim, Dae San Kim, Hye Kyung Kim
- **Copyright**: Copyright © 2022 Taekyun Kim, Dae San Kim, Hye Kyung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02595 (`arXiv:2204.02595`, `arXiv:2204.02595v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, identities, operator relations, differential-equation derivations, and infinite-series formulas in `arXiv:2204.02595v1` (Sections 1 and 2, Equations (1)–(37) and all unnumbered displays; Section 3 consists solely of concluding prose) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture assumptions.

All paper-specific declarations reside inside `namespace Papers.arxiv_2204_02595`, building on reusable degenerate falling-factorial, degenerate Stirling, and degenerate Bell infrastructure from `PaperLib.Combinatorics.Enumerative.{DegenerateStirling,DegenerateBell}` and Hilbert-space sequences `lp (fun _ : ℕ ↦ ℂ) 2` from Mathlib:

1. **Single-mode bosonic Hilbert space and unbounded ladder/exponential operators**:
   The harmonic oscillator state space is modeled as $\ell^2(\mathbb{N}, \mathbb{C})$ (`BosonFockSpace := lp (fun _ : ℕ ↦ ℂ) 2`), equipped with its dense proper exponential-moment submodule
   $$\mathcal{D} = \left\{\psi \in \ell^2(\mathbb{N}, \mathbb{C}) \;\middle|\; \forall R > 0,\; \sum_{n=0}^{\infty} R^n \|\psi_n\|^2 < \infty\right\}$$
   (`bosonDomain`). Because $\mathcal{D}$ contains every occupation-number state $|m\rangle$ (`numberState`) and every Glauber coherent state $|z\rangle$ (`coherentState`, $z \in \mathbb{C}$) and is invariant under $a$, $a^\dagger$, polynomial powers $(a^\dagger a)_{k,\lambda}$, and the degenerate exponential operators $e_\lambda^{a^\dagger a + c}(t)$ ($1 + \lambda t > 0$), all operator compositions and commutation identities hold directly inside the noncommutative endomorphism algebra `Module.End ℂ bosonDomain`.
2. **Coherent-state classification, normal ordering, and combinatorial applications**:
   - Classification of eigenstates $a|\psi\rangle = z|\psi\rangle$ in $\mathcal{D}$ up to an arbitrary unit phase factor $e^{i\theta}$ and reproducing inner product $\langle x | y \rangle = \exp\!\bigl(-\frac{1}{2}(\|x\|^2 + \|y\|^2) + \overline{x}y\bigr)$ (Eqs. (12)–(18)).
   - Normal ordering of $(a^\dagger a)^k$ and $(a^\dagger a)_{k,\lambda}$ in general Weyl algebras, on smooth real functions $C^\infty(\mathbb{R}, \mathbb{R})$ via $a = \frac{\mathrm{d}}{\mathrm{d}x}$ and $a^\dagger = x$ (Eq. (19)), and on `bosonDomain` (Eqs. (1), (10), (20)).
   - Action on number states $|m\rangle$ recovering $(x)_{n,\lambda} = \sum_{k=0}^n S_{2,\lambda}(n,k)(x)_k$ via polynomial interpolation over $\mathbb{N}$ (Eqs. (21)–(23), (4)).
   - Both formal `PowerSeries` identities (for arbitrary $\lambda \in \mathbb{R}$ and $z \in \mathbb{C}$) and non-circular real-analytic differential/integral identities on $\{1 + \lambda t > 0\}$ and $\{|\lambda t| < 1\}$ via strong Hilbert-space differentiation `hasDerivAt_bosonNumberDegExp` of $f(t) = \langle z | e_\lambda^{a^\dagger a}(t) | z \rangle$, recovering $\frac{1}{l!}(e_\lambda(t) - 1)^l = \sum_{k=l}^\infty S_{2,\lambda}(k,l)\frac{t^k}{k!}$ (Eqs. (25)–(31), (6)).
   - Binomial recurrences for $\phi_{k+1,\lambda}(|z|^2)$ and $\phi_{k+1,\lambda}$ via term-by-term differentiation (Eqs. (33)–(34)) and evaluation of $\langle z | (a^\dagger a)_{k,\lambda} | z \rangle$ in both normal-ordered and double/single occupation-number representations, yielding the Dobiński-like formulas for $\phi_{k,\lambda}(|z|^2)$ and $\phi_{k,\lambda}$ (Eqs. (24), (32), (35)–(37)).
3. **Notation and analytic-domain conventions**:
   - Where the source uses $\mathbb{N} = \mathbb{Z}_{\ge 1}$ for expressions involving $k - 1$ or sums starting at $1$ (Eqs. (9), (19), and the shifted forms in Eqs. (36)–(37)), theorems take `1 ≤ k` / `1 ≤ n` over Lean's `0`-indexed `ℕ` and provide both `ℕ`-shifted (`m + 1`) and subtype-indexed (`{n : ℕ // 1 ≤ n}`) forms; identities valid at $k = 0$ hold for all `k : ℕ`.
   - In Eq. (2) (`main.tex:88`), the index typo $(x)_{n,\lambda}$ is formalized as $(x)_{k,\lambda}$ matching the summation index $k$ (as in line 94 and Eq. (25)). Generating-function identities in $t$ are proved unconditionally in `ℝ⟦X⟧` (`coherentDegExpSeries`) and analytically on $\{|\lambda t| < 1\}$ (and $\{1 + \lambda t > 0\}$ for Eqs. (26)–(30)), with `not_summable_degenerateDescFactorial_two_one_div_factorial` witnessing divergence at $(\lambda, t) = (2, 1)$.

## Section-to-Module Mapping

| Paper Section / Equations | Lean Module | Key Declarations (`Papers.arxiv_2204_02595`) |
| :--- | :--- | :--- |
| **Section 1** — Introduction: degenerate falling factorials, degenerate Stirling & Bell generating functions, recurrence, Weyl normal ordering (Eqs. (2)–(9)) | `Papers/arxiv_2204_02595/DegenerateCombinatorics.lean` | `degenerateBellNumber`, `tendsto_degenerateStirlingSecond_zero`, `pow_eq_sum_stirlingSecond_descPochhammer`, `hasSum_degenerateStirlingSecond_shift_div_factorial`, `hasSum_stirlingSecond_shift_div_factorial`, `degenerateStirlingSecond_succ_left`, `weyl_number_pow_eq_sum_stirlingSecond`, `weyl_degenerate_number_pow_eq_sum`, `not_summable_degenerateDescFactorial_two_one_div_factorial` |
| **Section 1 & Section 2** — Bosonic Fock space $\ell^2(\mathbb{N}, \mathbb{C})$, number states, coherent-state eigenproblem, reproducing kernel, strong Taylor convergence & intertwining chain (Eqs. (11)–(18), (26)) | `Papers/arxiv_2204_02595/BosonFock.lean` | `BosonFockSpace`, `bosonDomain`, `bosonAnnihilate`, `bosonCreate`, `bosonNumber`, `bosonDegPower`, `bosonAnnihilate_mul_bosonCreate_sub`, `numberState`, `hasSum_numberStateVec`, `coeff_of_bosonAnnihilate_eq_smul`, `exists_phase_of_bosonAnnihilate_eq_smul`, `coherentState`, `inner_coherentStateVec`, `bosonDegExp`, `hasSum_bosonDegPower_div_factorial`, `bosonDegExp_neg_lam_mul_bosonNumber`, `inner_coherentState_bosonNumberDegExp` |
| **Section 2** — Smooth differential operator realization $(x\frac{\mathrm{d}}{\mathrm{d}x})_{n,\lambda}$ (Eq. (19)), degenerate exponential calculus, ring-level recurrences & real Dobiński series | `Papers/arxiv_2204_02595/DegenerateCombinatorics.lean` | `SmoothRealFun`, `smoothDerivOp`, `smoothMulXOp`, `aeval_smoothNumberOp_degenerateDescPochhammer_apply`, `hasDerivAt_degenerateExp`, `intervalIntegral_degenerateExp_one_sub`, `degenerateBellPoly_succ`, `degenerateBellNumber_succ`, `degenerateBellPoly_eq_exp_neg_mul_tsum`, `degenerateBellNumber_eq_inv_exp_one_mul_tsum` |
| **Section 1 & Section 2** — Fock-space normal ordering, number-state proof of Eq. (4), coherent-state moments, strong operator derivative, ODE & logarithmic integral, coherent-state proof of Eq. (6) (Eqs. (1), (10), (20)–(25), (27)–(32)) | `Papers/arxiv_2204_02595/Applications.lean` | `bosonNumber_pow_eq_sum_stirlingSecond`, `bosonDegPower_eq_sum_degenerateStirlingSecond`, `degenerateDescFactorial_eq_sum_via_fock`, `inner_coherentState_bosonDegPower_eq_degenerateBellPoly`, `coherentDegExpSeries`, `coherentDegExpFun`, `hasDerivAt_bosonNumberDegExp`, `hasDerivAt_coherentDegExpFun_inner`, `log_coherentDegExpFun`, `inv_factorial_mul_degenerateExp_sub_one_pow_via_coherent` |
| **Section 2** — Coherent-state Bell recurrences, double-sum occupation expansion, Dobiński-like series for $\phi_{k,\lambda}(|z|^2)$ and $\phi_{k,\lambda}$, and joint witness (Eqs. (33)–(37)) | `Papers/arxiv_2204_02595/CoherentDobinski.lean` | `hasSum_deriv_coherentDegExpFun`, `hasSum_deriv_coherentDegExpFun_cauchy`, `degenerateBellPoly_norm_sq_succ`, `degenerateBellNumber_succ_via_coherent`, `hasSum_prod_inner_coherentState_bosonDegPower`, `degenerateBellPoly_norm_sq_eq_dobinski`, `degenerateBellNumber_eq_dobinski_via_coherent`, `exists_bosonNormalOrdering_intended_witness` |
| **Umbrella** | `Papers/arxiv_2204_02595.lean` | Re-exports all four modules |

## Formalization Notes

None.

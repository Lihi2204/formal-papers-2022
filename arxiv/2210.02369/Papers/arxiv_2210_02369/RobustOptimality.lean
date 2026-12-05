module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Flores-Bazán, Y. García, A. Pérez, "On a
   class of robust nonconvex quadratic optimization problems", arXiv:2210.02369 (v1),
   https://arxiv.org/abs/2210.02369. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02369.QuadraticImageConvexity
public import Papers.arxiv_2210_02369.RobustAlternative

/-!
# Robust S-Lemma, Optimality Characterization, and Proportional Quadratic Convexity

This module formalizes the two-sided robust $\mathcal{S}$-lemma and global robust optimality
characterization from Section 3.2 of F. Flores-Bazán, Y. García, and A. Pérez, *On a class of
robust nonconvex quadratic optimization problems* (`arXiv:2210.02369v1`), together with the
convexity bridge from Section 2 to Section 3 under proportional positive-definite quadratic parts,
a concrete nine-dimensional active-constraint non-vacuity witness, and nine-dimensional
counterexamples for the post-Theorem 3 stationary-point observation, under standard Lean axioms:

1. **Two-sided robust $\mathcal{S}$-lemma**:
   - unconditional sufficiency `nonneg_quadObj_add_of_twoSidedLagrangian_nonneg`;
   - `robust_s_lemma`, establishing equivalence between `0 ≤ quadObj A a x + γ` over all robust
     feasible points `x` and global nonnegativity of `twoSidedLagrangian` with normalized objective
     multiplier `1`, nonnegative multipliers `lam₁, lam₂ ≥ 0`, and worst-case parameters satisfying
     `μ_α + μ_β = μ₁ + μ₂`. The scalar inequality `α < β` is omitted from the hypotheses of
     `robust_s_lemma` and `robust_optimality_iff` because `HasTwoSidedSlater.lt_of_le` already
     derives `α < β` from `μ₁ ≤ μ₂`, `δ₁ ≤ δ₂`, and `HasTwoSidedSlater`.
2. **Global robust optimality characterization**:
   - unconditional KKT sufficiency `isRobustOptimal_of_kkt` (valid without convexity of `omegaW`,
     Slater regularity, or individual matrix symmetry hypotheses);
   - sharpened necessity `exists_kkt_with_sum_eq_of_isRobustOptimal` (preserving the worst-case
     parameter sum relation `μ_α + μ_β = μ₁ + μ₂`);
   - `robust_optimality_iff`, characterizing `IsRobustOptimal` via stationarity, complementarity,
     and positive semidefiniteness of the combined Hessian matrix.
3. **Proportional positive-definite convexity bridge**:
   - exact identification `omegaMuMap_eq_liftedQuadMap` realizing the nine-component homogenized
     corner mapping `omegaMuMap` as an instance of `liftedQuadMap` (`m = 8`);
   - `convex_omegaMu_of_posDef_smul` and `convex_omegaW_of_posDef_smul`, proving convexity of
     `omegaMu` and `omegaW` whenever `9 ≤ n`, `A.PosDef`, `B₁ = τ₁ • A`, and `B₂ = τ₂ • A`, along
     with unconditional corollaries `robust_s_lemma_of_posDef_smul` and
     `robust_optimality_iff_of_posDef_smul`.
4. **Nine-dimensional intended-domain witness and stationary-point counterexamples**:
   - `exists_twoSided_nonvacuity_witness_dim9`, exhibiting genuine nine-dimensional problem data
     with `B₂ ≠ 0`, `b₂ ≠ 0`, `μ₁ < μ₂`, `δ₁ < δ₂`, `α < β`, `A.PosDef`, `Convex ℝ omegaW`, and
     `HasTwoSidedSlater` on which the unconstrained minimizer of `quadObj A a` is infeasible and
     the global robust optimum activates the nonconvex quadratic lower bound with `0 < lam₂`;
   - `errata_teoralt_printed_sign_counterexample` and
     `errata_teoralt_printed_omitted_const_counterexample`, demonstrating on genuine
     nine-dimensional proportional positive-definite data satisfying every hypothesis of Theorem 3
     why both repairs in `repaired_twoSidedLagrangian_nonneg_iff` are necessary.

## Main declarations

- `Papers.arxiv_2210_02369.nonneg_quadObj_add_of_twoSidedLagrangian_nonneg`,
  `Papers.arxiv_2210_02369.robust_s_lemma`: two-sided robust $\mathcal{S}$-lemma and its
  unconditional sufficiency half.
- `Papers.arxiv_2210_02369.isRobustOptimal_of_kkt`,
  `Papers.arxiv_2210_02369.exists_kkt_with_sum_eq_of_isRobustOptimal`,
  `Papers.arxiv_2210_02369.robust_optimality_iff`: KKT sufficiency, sharpened necessity with
  `μ_α + μ_β = μ₁ + μ₂`, and full characterization of global two-sided robust optimality.
- `Papers.arxiv_2210_02369.omegaMuMap_eq_liftedQuadMap`,
  `Papers.arxiv_2210_02369.convex_omegaMu_of_posDef_smul`,
  `Papers.arxiv_2210_02369.convex_omegaW_of_posDef_smul`,
  `Papers.arxiv_2210_02369.robust_s_lemma_of_posDef_smul`,
  `Papers.arxiv_2210_02369.robust_optimality_iff_of_posDef_smul`: bridge from proportional
  positive-definite quadratic image convexity to `omegaMu`, `omegaW`, the robust
  $\mathcal{S}$-lemma, and robust optimality in dimension `n ≥ 9`.
- `Papers.arxiv_2210_02369.exists_twoSided_nonvacuity_witness_dim9`,
  `Papers.arxiv_2210_02369.errata_teoralt_printed_sign_counterexample`,
  `Papers.arxiv_2210_02369.errata_teoralt_printed_omitted_const_counterexample`: concrete `Fin 9`
  active-constraint non-vacuity witness and Theorem 3 post-statement counterexamples.

## Source correspondence

- Section 3.2, Theorem 4 (`\label{slema}`, lines 512--532):
  `nonneg_quadObj_add_of_twoSidedLagrangian_nonneg`, `robust_s_lemma`.
- Section 3.2, Theorem 5 (`\label{minimonohomoalt}`, lines 537--564):
  `isRobustOptimal_of_kkt`, `exists_kkt_with_sum_eq_of_isRobustOptimal`, `robust_optimality_iff`.
- Section 2 (`\label{cor_R_5}`, lines 236--246) combined with Section 3.1 (`\Omega_\mu` and
  `\Omega_W`, lines 292--321): `omegaMuMap_eq_liftedQuadMap`, `convex_omegaMu_of_posDef_smul`,
  `convex_omegaW_of_posDef_smul`, `robust_s_lemma_of_posDef_smul`,
  `robust_optimality_iff_of_posDef_smul`.
- Section 3.1, post-statement observation of Theorem 3 (`\label{teoralt}`, lines 341--346):
  `errata_teoralt_printed_sign_counterexample`,
  `errata_teoralt_printed_omitted_const_counterexample`.

## Formalization Notes

Section 3.2 (`\label{slema}` and `\label{minimonohomoalt}`) requires no mathematical corrections.
For the post-statement observation of Theorem 3 in Section 3.1 (`arXiv:2210.02369v1`, lines
341--346), `errata_teoralt_printed_sign_counterexample` and
`errata_teoralt_printed_omitted_const_counterexample` exhibit nine-dimensional proportional
positive-definite instances satisfying all standing and local hypotheses of Theorem 3 (`A.PosDef`,
`B₁.IsSymm`, `B₂.IsSymm`, `μ₁ < μ₂`, `δ₁ < δ₂`, `α < β`, `Convex ℝ omegaW`, and
`HasTwoSidedSlater`) showing that:
1. the printed `+ λ₂(b₁ + δ_α b₂)` sign on line 345 can make the stationary-point equation
   unsolvable even when `twoSidedLagrangian` is globally positive; and
2. omitting nonnegativity of `twoSidedLagrangian` at `x_bar` allows lines 344--345 to hold even
   when assertion `(a)` of Theorem 3 holds and assertion `(b)` fails for all multipliers.
-/

public section

noncomputable section

open Set
open scoped Matrix Pointwise

namespace Papers.arxiv_2210_02369

/-! ### Two-Sided Robust S-Lemma -/

section RobustSLemma

variable {n : ℕ}

/-- Unconditional sufficiency half of the two-sided robust $\mathcal{S}$-lemma: if
`twoSidedLagrangian` with unit objective weight and nonnegative multipliers `lam₁, lam₂ ≥ 0` at
parameters `(μ_α, δ_α), (μ_β, δ_β) ∈ [μ₁, μ₂] × [δ₁, δ₂]` is globally nonnegative, then
`0 ≤ quadObj A a x + γ` holds for every two-sided robust feasible vector `x`. -/
theorem nonneg_quadObj_add_of_twoSidedLagrangian_nonneg
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ α β lam₁ lam₂ μ₁ μ₂ δ₁ δ₂ μ_α μ_β δ_α δ_β : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hμα : μ_α ∈ Set.Icc μ₁ μ₂) (hμβ : μ_β ∈ Set.Icc μ₁ μ₂)
    (hδα : δ_α ∈ Set.Icc δ₁ δ₂) (hδβ : δ_β ∈ Set.Icc δ₁ δ₂)
    (hL : ∀ x : Fin n → ℝ,
      0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β 1 lam₁ lam₂ μ_α μ_β δ_α δ_β x)
    {x : Fin n → ℝ} (hx : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x) :
    0 ≤ quadObj A a x + γ := by
  have hx_feas := isRobustFeasible_iff.mp hx
  have hβ_le : paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x ≤ β := (hx_feas μ_β hμβ δ_β hδβ).2
  have hα_le : α ≤ paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x := (hx_feas μ_α hμα δ_α hδα).1
  have hterm₁ : lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x - β) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₁ (sub_nonpos.mpr hβ_le)
  have hterm₂ : lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₂ (sub_nonpos.mpr hα_le)
  have hLx := hL x
  rw [twoSidedLagrangian_apply] at hLx
  linarith

/-- **Two-sided robust $\mathcal{S}$-lemma**: for symmetric matrices `A, B₁, B₂` and nonempty
intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, if `omegaW` is convex and `HasTwoSidedSlater` holds, then
`0 ≤ quadObj A a x + γ` holds for every two-sided robust feasible vector `x` if and only if there
exist nonnegative multipliers `lam₁, lam₂ ≥ 0` and parameters `μ_α, μ_β ∈ [μ₁, μ₂]` with
`μ_α + μ_β = μ₁ + μ₂` and `δ_α, δ_β ∈ [δ₁, δ₂]` such that
`twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β 1 lam₁ lam₂ μ_α μ_β δ_α δ_β` is globally nonnegative. -/
theorem robust_s_lemma {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hΩ : Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂))
    (hSlater : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂) :
    (∀ x : Fin n → ℝ, IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x →
        0 ≤ quadObj A a x + γ) ↔
      ∃ lam₁ lam₂ : ℝ, 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          μ_α + μ_β = μ₁ + μ₂ ∧
          ∀ x : Fin n → ℝ,
            0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β 1 lam₁ lam₂ μ_α μ_β δ_α δ_β x := by
  constructor
  · intro ha
    have hna : ¬ ∃ x : Fin n → ℝ,
        quadObj A a x + γ < 0 ∧
          ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
            α < paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x < β := by
      rintro ⟨x, hlt, hstrict⟩
      have hx : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x :=
        isRobustFeasible_iff.mpr fun μ hμm δ hδm ↦
          ⟨(hstrict μ hμm δ hδm).1.le, (hstrict μ hμm δ hδm).2.le⟩
      linarith [ha x hx]
    obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, hlam₂, hne,
        μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, hsum, hL⟩ :=
      (robust_alternative_iff_not hA hB₁ hB₂ hμ hδ hΩ).mp hna
    obtain ⟨x₀, hx₀⟩ := hasTwoSidedSlater_iff.mp hSlater
    have hlam₀_pos : 0 < lam₀ := by
      rcases eq_or_lt_of_le hlam₀ with rfl | hpos
      · exfalso
        have hβ_lt : paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x₀ - β < 0 := by
          linarith [(hx₀ μ_β hμβ δ_β hδβ).2]
        have hα_lt : α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x₀ < 0 := by
          linarith [(hx₀ μ_α hμα δ_α hδα).1]
        have hLx₀ := hL x₀
        rw [twoSidedLagrangian_apply] at hLx₀
        have z1 : lam₁ = 0 := by nlinarith
        have z2 : lam₂ = 0 := by nlinarith
        exact hne (by simp [z1, z2])
      · exact hpos
    refine ⟨lam₁ / lam₀, lam₂ / lam₀, div_nonneg hlam₁ hlam₀_pos.le,
      div_nonneg hlam₂ hlam₀_pos.le, μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, hsum, fun x ↦ ?_⟩
    have hscaled : 0 ≤ lam₀⁻¹ *
        twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x :=
      mul_nonneg (inv_nonneg.mpr hlam₀_pos.le) (hL x)
    rw [mul_twoSidedLagrangian, inv_mul_cancel₀ hlam₀_pos.ne'] at hscaled
    simpa only [div_eq_inv_mul] using hscaled
  · rintro ⟨lam₁, lam₂, hlam₁, hlam₂, μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, _, hL⟩ x hx
    exact nonneg_quadObj_add_of_twoSidedLagrangian_nonneg hlam₁ hlam₂ hμα hμβ hδα hδβ hL hx

end RobustSLemma

/-! ### Characterizing Global Two-Sided Robust Optimality -/

section RobustOptimality

variable {n : ℕ}

/-- **Unconditional KKT sufficiency for global two-sided robust optimality**: if `x_bar` is
two-sided robust feasible and satisfies the stationary-point equation, complementary slackness, and
positive semidefiniteness of the combined Hessian for some `lam₁, lam₂ ≥ 0`,
`μ_α, μ_β ∈ [μ₁, μ₂]`, and `δ_α, δ_β ∈ [δ₁, δ₂]`, then `x_bar` is globally robust optimal. Neither
convexity of `omegaW` nor Slater regularity is required for sufficiency. -/
theorem isRobustOptimal_of_kkt {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ : ℝ} {x_bar : Fin n → ℝ}
    (hx_bar : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar)
    {lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hμα : μ_α ∈ Set.Icc μ₁ μ₂) (hμβ : μ_β ∈ Set.Icc μ₁ μ₂)
    (hδα : δ_α ∈ Set.Icc δ₁ δ₂) (hδβ : δ_β ∈ Set.Icc δ₁ δ₂)
    (hstat : (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar =
      -(a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)))
    (hcomp₁ : lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x_bar - β) = 0)
    (hcomp₂ : lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x_bar) = 0)
    (hpsd : (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).PosSemidef) :
    IsRobustOptimal A B₁ B₂ a b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar := by
  refine isRobustOptimal_iff.mpr ⟨hx_bar, fun x hx ↦ ?_⟩
  let Q : Matrix (Fin n) (Fin n) ℝ := A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)
  let q : Fin n → ℝ := a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)
  let γ : ℝ := -quadObj A a x_bar
  let c : ℝ := 1 * γ - lam₁ * β + lam₂ * α
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  have hstat_zero : Q *ᵥ x_bar + q = 0 := by
    change (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar + q = 0
    rw [hstat, neg_add_cancel]
  have hquad_eq : ∀ z : Fin n → ℝ,
      twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β 1 lam₁ lam₂ μ_α μ_β δ_α δ_β z =
        (1 / 2 : ℝ) * (z ⬝ᵥ Q *ᵥ z) + q ⬝ᵥ z + c := fun z ↦ by
    rw [twoSidedLagrangian_eq_quad]
    simp only [Q, q, c, one_smul]
  have hx_bar_zero : (1 / 2 : ℝ) * (x_bar ⬝ᵥ Q *ᵥ x_bar) + q ⬝ᵥ x_bar + c = 0 := by
    rw [← hquad_eq x_bar, twoSidedLagrangian_apply]
    dsimp [γ]
    linarith
  have hL : ∀ z : Fin n → ℝ,
      0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β 1 lam₁ lam₂ μ_α μ_β δ_α δ_β z := by
    intro z
    rw [hquad_eq z]
    exact ((quad_nonneg_forall_and_nonpos_at_iff hQ_symm q c x_bar).mpr
      ⟨hpsd, hstat_zero, hx_bar_zero⟩).1 z
  have hnn := nonneg_quadObj_add_of_twoSidedLagrangian_nonneg
    hlam₁ hlam₂ hμα hμβ hδα hδβ hL hx
  dsimp [γ] at hnn
  linarith

/-- **Sharpened KKT necessity for global two-sided robust optimality**: under symmetry of
`A, B₁, B₂`, nonempty parameter intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, convexity of `omegaW` at
`γ = -quadObj A a x_bar`, and `HasTwoSidedSlater`, any global robust optimal solution `x_bar`
admits nonnegative multipliers `lam₁, lam₂ ≥ 0` and worst-case parameters `μ_α, μ_β ∈ [μ₁, μ₂]`
and `δ_α, δ_β ∈ [δ₁, δ₂]` satisfying `μ_α + μ_β = μ₁ + μ₂` together with stationarity,
complementary slackness, and Hessian positive semidefiniteness. -/
theorem exists_kkt_with_sum_eq_of_isRobustOptimal {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {a b₁ b₂ : Fin n → ℝ} {α β μ₁ μ₂ δ₁ δ₂ : ℝ}
    (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) {x_bar : Fin n → ℝ}
    (hΩ : Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) α β μ₁ μ₂ δ₁ δ₂))
    (hSlater : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂)
    (hOpt : IsRobustOptimal A B₁ B₂ a b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar) :
    ∃ lam₁ lam₂ : ℝ, 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧
      ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
      ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
        μ_α + μ_β = μ₁ + μ₂ ∧
        (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar =
          -(a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) ∧
        lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x_bar - β) = 0 ∧
        lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x_bar) = 0 ∧
        (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).PosSemidef := by
  obtain ⟨hx_bar, hmin⟩ := isRobustOptimal_iff.mp hOpt
  have ha : ∀ x : Fin n → ℝ, IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x →
      0 ≤ quadObj A a x + (-quadObj A a x_bar) := fun x hx ↦ by
    linarith [hmin x hx]
  obtain ⟨lam₁, lam₂, hlam₁, hlam₂, μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, hsum, hL⟩ :=
    (robust_s_lemma hA hB₁ hB₂ hμ hδ hΩ hSlater).mp ha
  let Q : Matrix (Fin n) (Fin n) ℝ := A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)
  let q : Fin n → ℝ := a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)
  let c : ℝ := 1 * (-quadObj A a x_bar) - lam₁ * β + lam₂ * α
  have hQ_symm : Q.IsSymm :=
    (hA.add ((hB₁.add (hB₂.smul μ_β)).smul lam₁)).sub ((hB₁.add (hB₂.smul μ_α)).smul lam₂)
  have hquad_eq : ∀ z : Fin n → ℝ,
      twoSidedLagrangian A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) α β 1 lam₁ lam₂
          μ_α μ_β δ_α δ_β z =
        (1 / 2 : ℝ) * (z ⬝ᵥ Q *ᵥ z) + q ⬝ᵥ z + c := fun z ↦ by
    rw [twoSidedLagrangian_eq_quad]
    simp only [Q, q, c, one_smul]
  have hx_feas := isRobustFeasible_iff.mp hx_bar
  have hterm₁ : lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x_bar - β) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₁ (sub_nonpos.mpr (hx_feas μ_β hμβ δ_β hδβ).2)
  have hterm₂ : lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x_bar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₂ (sub_nonpos.mpr (hx_feas μ_α hμα δ_α hδα).1)
  have hL_bar_nonpos :
      (1 / 2 : ℝ) * (x_bar ⬝ᵥ Q *ᵥ x_bar) + q ⬝ᵥ x_bar + c ≤ 0 := by
    rw [← hquad_eq x_bar, twoSidedLagrangian_apply]
    linarith
  have hall_quad : ∀ z : Fin n → ℝ, 0 ≤ (1 / 2 : ℝ) * (z ⬝ᵥ Q *ᵥ z) + q ⬝ᵥ z + c := fun z ↦ by
    rw [← hquad_eq z]
    exact hL z
  obtain ⟨hpsd, hstat_zero, hval_zero⟩ :=
    (quad_nonneg_forall_and_nonpos_at_iff hQ_symm q c x_bar).mp ⟨hall_quad, hL_bar_nonpos⟩
  rw [← hquad_eq x_bar, twoSidedLagrangian_apply] at hval_zero
  have hcomp₁ : lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x_bar - β) = 0 := by linarith
  have hcomp₂ : lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x_bar) = 0 := by linarith
  refine ⟨lam₁, lam₂, hlam₁, hlam₂, μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, hsum,
    eq_neg_of_add_eq_zero_left hstat_zero, hcomp₁, hcomp₂, hpsd⟩

/-- **Characterization of global two-sided robust optimality**: for symmetric matrices `A, B₁, B₂`,
nonempty intervals `[μ₁, μ₂]` and `[δ₁, δ₂]`, and a two-sided robust feasible vector `x_bar`, if
`omegaW` at `γ = -quadObj A a x_bar` is convex and `HasTwoSidedSlater` holds, then `x_bar` is
globally robust optimal if and only if there exist `lam₁, lam₂ ≥ 0`, `μ_α, μ_β ∈ [μ₁, μ₂]`, and
`δ_α, δ_β ∈ [δ₁, δ₂]` satisfying stationarity, complementary slackness, and positive
semidefiniteness of `A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)`. -/
theorem robust_optimality_iff {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ : ℝ} (hA : A.IsSymm) (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) {x_bar : Fin n → ℝ}
    (hx_bar : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar)
    (hΩ : Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) α β μ₁ μ₂ δ₁ δ₂))
    (hSlater : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂) :
    IsRobustOptimal A B₁ B₂ a b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar ↔
      ∃ lam₁ lam₂ : ℝ, 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar =
            -(a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) ∧
          lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x_bar - β) = 0 ∧
          lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x_bar) = 0 ∧
          (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).PosSemidef := by
  constructor
  · intro hOpt
    obtain ⟨lam₁, lam₂, hlam₁, hlam₂, μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, _, hrest⟩ :=
      exists_kkt_with_sum_eq_of_isRobustOptimal hA hB₁ hB₂ hμ hδ hΩ hSlater hOpt
    exact ⟨lam₁, lam₂, hlam₁, hlam₂, μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ, hrest⟩
  · rintro ⟨lam₁, lam₂, hlam₁, hlam₂, μ_α, hμα, μ_β, hμβ, δ_α, hδα, δ_β, hδβ,
        hstat, hcomp₁, hcomp₂, hpsd⟩
    exact isRobustOptimal_of_kkt hx_bar hlam₁ hlam₂ hμα hμβ hδα hδβ hstat hcomp₁ hcomp₂ hpsd

end RobustOptimality

/-! ### Proportional Positive-Definite Bridge to Epigraph Convexity -/

section ProportionalConvexityBridge

variable {n : ℕ}

private lemma homogCorner_quad_eq_liftedQuadComp (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (μ δ β : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ δ β *ᵥ y =
      liftedQuadComp (B₁ + μ • B₂) (b₁ + δ • b₂) (-β) y := by
  rw [liftedQuadComp_apply, blockMatrix_def, homogCornerMatrix_eq_homogQuadMatrix]
  have hscalar : -2 * β = 2 * (-β) := by ring
  rw [hscalar]

private lemma neg_homogCorner_quad_eq_liftedQuadComp (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (b₁ b₂ : Fin n → ℝ) (μ δ α : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    -(y ⬝ᵥ homogCornerMatrix B₁ B₂ b₁ b₂ μ δ α *ᵥ y) =
      liftedQuadComp (-(B₁ + μ • B₂)) (-(b₁ + δ • b₂)) α y := by
  rw [liftedQuadComp_apply, blockMatrix_def, homogCornerMatrix_eq_homogQuadMatrix]
  have hmat :
      Matrix.homogQuadMatrix (-(B₁ + μ • B₂)) (-(b₁ + δ • b₂)) (2 * α) =
        (-1 : ℝ) • Matrix.homogQuadMatrix (B₁ + μ • B₂) (b₁ + δ • b₂) (-2 * α) := by
    rw [← Matrix.homogQuadMatrix_smul]
    congr 1
    · exact (neg_one_smul ℝ _).symm
    · exact (neg_one_smul ℝ _).symm
    · ring
  rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- The nine-component corner homogenized quadratic mapping `omegaMuMap` coincides with
`liftedQuadMap` (`m = 8`) on the nine-tuple of objective and signed corner constraint data. -/
theorem omegaMuMap_eq_liftedQuadMap (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (a b₁ b₂ : Fin n → ℝ) (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) :
    omegaMuMap A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ =
      liftedQuadMap
        ![A, B₁ + μ₁ • B₂, B₁ + μ₁ • B₂, B₁ + μ₂ • B₂, B₁ + μ₂ • B₂,
          -(B₁ + μ₁ • B₂), -(B₁ + μ₁ • B₂), -(B₁ + μ₂ • B₂), -(B₁ + μ₂ • B₂)]
        ![a, b₁ + δ₁ • b₂, b₁ + δ₂ • b₂, b₁ + δ₁ • b₂, b₁ + δ₂ • b₂,
          -(b₁ + δ₁ • b₂), -(b₁ + δ₂ • b₂), -(b₁ + δ₁ • b₂), -(b₁ + δ₂ • b₂)]
        ![γ, -β, -β, -β, -β, α, α, α, α] := by
  ext y j
  rw [omegaMuMap_apply, liftedQuadMap_apply]
  fin_cases j
  · simp [liftedQuadComp_apply, homogObjMatrix_def, blockMatrix_def]
  · simpa using homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₁ δ₁ β y
  · simpa using homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₁ δ₂ β y
  · simpa using homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₂ δ₁ β y
  · simpa using homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₂ δ₂ β y
  · simpa using neg_homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₁ δ₁ α y
  · simpa using neg_homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₁ δ₂ α y
  · simpa using neg_homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₂ δ₁ α y
  · simpa using neg_homogCorner_quad_eq_liftedQuadComp B₁ B₂ b₁ b₂ μ₂ δ₂ α y

/-- **Proportional positive-definite convexity of `omegaMu`**: if `9 ≤ n`, `A.PosDef`,
`B₁ = τ₁ • A`, and `B₂ = τ₂ • A`, then the nine-dimensional homogenized corner epigraph `omegaMu`
is convex over `ℝ`. -/
theorem convex_omegaMu_of_posDef_smul (hn : 9 ≤ n)
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) {τ₁ τ₂ : ℝ}
    (hA : A.PosDef) (hB₁ : B₁ = τ₁ • A) (hB₂ : B₂ = τ₂ • A) :
    Convex ℝ (omegaMu A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) := by
  rw [omegaMu_def, posOrthant_def, omegaMuMap_eq_liftedQuadMap]
  let Mvec : Fin 9 → Matrix (Fin n) (Fin n) ℝ :=
    ![A, B₁ + μ₁ • B₂, B₁ + μ₁ • B₂, B₁ + μ₂ • B₂, B₁ + μ₂ • B₂,
      -(B₁ + μ₁ • B₂), -(B₁ + μ₁ • B₂), -(B₁ + μ₂ • B₂), -(B₁ + μ₂ • B₂)]
  let bvec : Fin 9 → Fin n → ℝ :=
    ![a, b₁ + δ₁ • b₂, b₁ + δ₂ • b₂, b₁ + δ₁ • b₂, b₁ + δ₂ • b₂,
      -(b₁ + δ₁ • b₂), -(b₁ + δ₂ • b₂), -(b₁ + δ₁ • b₂), -(b₁ + δ₂ • b₂)]
  let cvec : Fin 9 → ℝ := ![γ, -β, -β, -β, -β, α, α, α, α]
  let ρ : Fin 8 → ℝ :=
    ![τ₁ + μ₁ * τ₂, τ₁ + μ₁ * τ₂, τ₁ + μ₂ * τ₂, τ₁ + μ₂ * τ₂,
      -(τ₁ + μ₁ * τ₂), -(τ₁ + μ₁ * τ₂), -(τ₁ + μ₂ * τ₂), -(τ₁ + μ₂ * τ₂)]
  refine convex_range_liftedQuadMap_add_posOrthant_of_posDef_smul hn Mvec bvec cvec ρ hA
    fun i ↦ ?_
  fin_cases i <;> simp [Mvec, ρ, hB₁, hB₂, smul_smul, add_smul, neg_smul]

/-- **Proportional positive-definite convexity of `omegaW`**: if `9 ≤ n`, `A.PosDef`,
`B₁ = τ₁ • A`, `B₂ = τ₂ • A`, and `μ₁ ≤ μ₂`, then the five-dimensional worst-case epigraph
`omegaW` is convex over `ℝ`. -/
theorem convex_omegaW_of_posDef_smul (hn : 9 ≤ n)
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (a b₁ b₂ : Fin n → ℝ)
    (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ) {τ₁ τ₂ : ℝ}
    (hA : A.PosDef) (hB₁ : B₁ = τ₁ • A) (hB₂ : B₂ = τ₂ • A) (hμ : μ₁ ≤ μ₂) :
    Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) :=
  convex_omegaW_of_convex_omegaMu hμ
    (convex_omegaMu_of_posDef_smul hn a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ hA hB₁ hB₂)

/-- Specialization of `robust_s_lemma` to proportional positive-definite quadratic matrices
`B₁ = τ₁ • A` and `B₂ = τ₂ • A` in dimension `9 ≤ n`, discharging `Convex ℝ omegaW` and matrix
symmetry automatically. -/
theorem robust_s_lemma_of_posDef_smul (hn : 9 ≤ n)
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {γ α β μ₁ μ₂ δ₁ δ₂ τ₁ τ₂ : ℝ}
    (hA : A.PosDef) (hB₁ : B₁ = τ₁ • A) (hB₂ : B₂ = τ₂ • A)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂)
    (hSlater : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂) :
    (∀ x : Fin n → ℝ, IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x →
        0 ≤ quadObj A a x + γ) ↔
      ∃ lam₁ lam₂ : ℝ, 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          μ_α + μ_β = μ₁ + μ₂ ∧
          ∀ x : Fin n → ℝ,
            0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β 1 lam₁ lam₂ μ_α μ_β δ_α δ_β x := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hB₁_symm : B₁.IsSymm := hB₁ ▸ hA_symm.smul τ₁
  have hB₂_symm : B₂.IsSymm := hB₂ ▸ hA_symm.smul τ₂
  exact robust_s_lemma hA_symm hB₁_symm hB₂_symm hμ hδ
    (convex_omegaW_of_posDef_smul hn a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂ hA hB₁ hB₂ hμ) hSlater

/-- Specialization of `robust_optimality_iff` to proportional positive-definite quadratic matrices
`B₁ = τ₁ • A` and `B₂ = τ₂ • A` in dimension `9 ≤ n`, discharging `Convex ℝ omegaW` and matrix
symmetry automatically. -/
theorem robust_optimality_iff_of_posDef_smul (hn : 9 ≤ n)
    {A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} {a b₁ b₂ : Fin n → ℝ}
    {α β μ₁ μ₂ δ₁ δ₂ τ₁ τ₂ : ℝ}
    (hA : A.PosDef) (hB₁ : B₁ = τ₁ • A) (hB₂ : B₂ = τ₂ • A)
    (hμ : μ₁ ≤ μ₂) (hδ : δ₁ ≤ δ₂) {x_bar : Fin n → ℝ}
    (hx_bar : IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar)
    (hSlater : HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂) :
    IsRobustOptimal A B₁ B₂ a b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar ↔
      ∃ lam₁ lam₂ : ℝ, 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar =
            -(a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) ∧
          lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x_bar - β) = 0 ∧
          lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x_bar) = 0 ∧
          (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).PosSemidef := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hB₁_symm : B₁.IsSymm := hB₁ ▸ hA_symm.smul τ₁
  have hB₂_symm : B₂.IsSymm := hB₂ ▸ hA_symm.smul τ₂
  exact robust_optimality_iff hA_symm hB₁_symm hB₂_symm hμ hδ hx_bar
    (convex_omegaW_of_posDef_smul hn a b₁ b₂ (-quadObj A a x_bar) α β μ₁ μ₂ δ₁ δ₂ hA hB₁ hB₂ hμ)
    hSlater

end ProportionalConvexityBridge

/-! ### Nine-Dimensional Non-Vacuity Witness and Stationary-Point Counterexamples -/

section Dim9WitnessesAndCounterexamples

private lemma posDef_smul_one_dim9 {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 9) (Fin 9) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul c), fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i : Fin 9, x i ≠ 0 := Function.ne_iff.mp hx
  have hxi : 0 < x i * x i := mul_self_pos.mpr hi
  have hx_pos : 0 < x ⬝ᵥ x :=
    lt_of_lt_of_le hxi
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
  exact mul_pos hc hx_pos

private lemma slater_at_zero_dim9 (B₁ B₂ : Matrix (Fin 9) (Fin 9) ℝ) (b₁ b₂ : Fin 9 → ℝ)
    {α β : ℝ} (hα : α < 0) (hβ : 0 < β) (μ₁ μ₂ δ₁ δ₂ : ℝ) :
    HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ := by
  refine hasTwoSidedSlater_iff.mpr ⟨0, fun μ _ δ _ ↦ ?_⟩
  rw [paramConstraint_zero]
  exact ⟨hα, hβ⟩

private abbrev dim9A : Matrix (Fin 9) (Fin 9) ℝ := (2 : ℝ) • 1
private abbrev dim9B₁ : Matrix (Fin 9) (Fin 9) ℝ := (2 : ℝ) • 1
private abbrev dim9B₂ : Matrix (Fin 9) (Fin 9) ℝ := 1
private abbrev dim9a : Fin 9 → ℝ := fun _ ↦ 1
private abbrev dim9b₁ : Fin 9 → ℝ := fun _ ↦ 1
private abbrev dim9b₂ : Fin 9 → ℝ := fun _ ↦ (1 / 4 : ℝ)

private lemma dim9_base_props (γ α β : ℝ) (hα : α < 0) (hβ : 0 < β) :
    dim9A.PosDef ∧ dim9A.IsSymm ∧ dim9B₁.IsSymm ∧ dim9B₂.IsSymm ∧ dim9B₂ ≠ 0 ∧ dim9b₂ ≠ 0 ∧
      Convex ℝ (omegaW dim9A dim9B₁ dim9B₂ dim9a dim9b₁ dim9b₂ γ α β (-1) 1 (-1) 1) ∧
      HasTwoSidedSlater dim9B₁ dim9B₂ dim9b₁ dim9b₂ α β (-1) 1 (-1) 1 := by
  have hA : dim9A.PosDef := posDef_smul_one_dim9 (by norm_num)
  have hA_symm : dim9A.IsSymm := Matrix.isSymm_one.smul 2
  have hB₁_symm : dim9B₁.IsSymm := Matrix.isSymm_one.smul 2
  have hB₂_symm : dim9B₂.IsSymm := Matrix.isSymm_one
  have hB₂_ne : dim9B₂ ≠ 0 := fun h ↦ by
    have h00 : (1 : Matrix (Fin 9) (Fin 9) ℝ) 0 0 = 0 := congrFun (congrFun h 0) 0
    norm_num at h00
  have hb₂_ne : dim9b₂ ≠ 0 := fun h ↦ by
    have h0 : (1 / 4 : ℝ) = 0 := congrFun h 0
    norm_num at h0
  have hB₁_smul : dim9B₁ = (1 : ℝ) • dim9A := (one_smul ℝ dim9A).symm
  have hB₂_smul : dim9B₂ = (1 / 2 : ℝ) • dim9A := by
    change (1 : Matrix (Fin 9) (Fin 9) ℝ) = (1 / 2 : ℝ) • ((2 : ℝ) • 1)
    rw [smul_smul]
    norm_num
  have hΩ : Convex ℝ (omegaW dim9A dim9B₁ dim9B₂ dim9a dim9b₁ dim9b₂ γ α β (-1) 1 (-1) 1) :=
    convex_omegaW_of_posDef_smul (by decide) dim9a dim9b₁ dim9b₂ γ α β (-1) 1 (-1) 1
      hA hB₁_smul hB₂_smul (by norm_num)
  have hSlater : HasTwoSidedSlater dim9B₁ dim9B₂ dim9b₁ dim9b₂ α β (-1) 1 (-1) 1 :=
    slater_at_zero_dim9 dim9B₁ dim9B₂ dim9b₁ dim9b₂ hα hβ (-1) 1 (-1) 1
  exact ⟨hA, hA_symm, hB₁_symm, hB₂_symm, hB₂_ne, hb₂_ne, hΩ, hSlater⟩

private lemma paramConstraint_const_dim9 (μ δ r : ℝ) :
    paramConstraint dim9B₁ dim9B₂ dim9b₁ dim9b₂ μ δ (fun _ : Fin 9 ↦ r) =
      (9 / 2 : ℝ) * (2 + μ) * r ^ 2 + 9 * (1 + δ / 4) * r := by
  rw [paramConstraint_expand]
  simp [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec]
  ring

/-- **Intended-domain nine-dimensional joint non-vacuity witness**: there exist `Fin 9` matrices
`A, B₁, B₂`, vectors `a, b₁, b₂, x_bar`, and bounds `α < β`, `μ₁ < μ₂`, `δ₁ < δ₂` with `B₂ ≠ 0`
and `b₂ ≠ 0` such that `A.PosDef`, `Convex ℝ omegaW`, and `HasTwoSidedSlater` all hold
simultaneously, the unconstrained minimizer `fun _ ↦ -(1 / 2)` of `quadObj A a` violates the
nonconvex lower quadratic bound, and `x_bar = fun _ ↦ -(1 / 4)` is globally robust optimal with
strictly positive lower-bound multiplier `lam₂ = 1 / 2 > 0` and `μ_α + μ_β = μ₁ + μ₂`. -/
theorem exists_twoSided_nonvacuity_witness_dim9 :
    ∃ (A B₁ B₂ : Matrix (Fin 9) (Fin 9) ℝ) (a b₁ b₂ x_bar : Fin 9 → ℝ)
      (α β μ₁ μ₂ δ₁ δ₂ : ℝ),
      A.PosDef ∧ B₁.IsSymm ∧ B₂.IsSymm ∧ B₂ ≠ 0 ∧ b₂ ≠ 0 ∧
      μ₁ < μ₂ ∧ δ₁ < δ₂ ∧ α < β ∧
      Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ (-quadObj A a x_bar) α β μ₁ μ₂ δ₁ δ₂) ∧
      HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ ∧
      ¬ IsRobustFeasible B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ (fun _ ↦ -(1 / 2 : ℝ)) ∧
      IsRobustOptimal A B₁ B₂ a b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ x_bar ∧
      ∃ lam₁ lam₂ : ℝ, 0 ≤ lam₁ ∧ 0 < lam₂ ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          μ_α + μ_β = μ₁ + μ₂ ∧
          (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar =
            -(a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) ∧
          lam₁ * (paramConstraint B₁ B₂ b₁ b₂ μ_β δ_β x_bar - β) = 0 ∧
          lam₂ * (α - paramConstraint B₁ B₂ b₁ b₂ μ_α δ_α x_bar) = 0 ∧
          (A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).PosSemidef := by
  let x_bar : Fin 9 → ℝ := fun _ ↦ -(1 / 4 : ℝ)
  let α : ℝ := -(81 / 32 : ℝ)
  let β : ℝ := 10
  obtain ⟨hA, _, hB₁_symm, hB₂_symm, hB₂_ne, hb₂_ne, hΩ, hSlater⟩ :=
    dim9_base_props (-quadObj dim9A dim9a x_bar) α β
      (by dsimp [α]; norm_num) (by dsimp [β]; norm_num)
  have hnot_unc :
      ¬ IsRobustFeasible dim9B₁ dim9B₂ dim9b₁ dim9b₂ α β (-1) 1 (-1) 1 (fun _ ↦ -(1 / 2 : ℝ)) := by
    intro hfeas
    have hval := (isRobustFeasible_iff.mp hfeas (-1) ⟨by norm_num, by norm_num⟩
      1 ⟨by norm_num, by norm_num⟩).1
    dsimp [α] at hval
    rw [paramConstraint_const_dim9 (-1) 1 (-(1 / 2 : ℝ))] at hval
    norm_num at hval
  have hx_bar : IsRobustFeasible dim9B₁ dim9B₂ dim9b₁ dim9b₂ α β (-1) 1 (-1) 1 x_bar := by
    refine isRobustFeasible_iff.mpr fun μ hμ δ hδ ↦ ?_
    dsimp [x_bar, α, β]
    rw [paramConstraint_const_dim9 μ δ (-(1 / 4 : ℝ))]
    rcases hμ with ⟨hμ1, hμ2⟩
    rcases hδ with ⟨hδ1, hδ2⟩
    exact ⟨by linarith, by linarith⟩
  have hstat :
      (dim9A + (0 : ℝ) • (dim9B₁ + (1 : ℝ) • dim9B₂) -
          (1 / 2 : ℝ) • (dim9B₁ + (-1 : ℝ) • dim9B₂)) *ᵥ x_bar =
        -(dim9a + (0 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) -
          (1 / 2 : ℝ) • (dim9b₁ + (1 : ℝ) • dim9b₂)) := by
    ext i
    simp only [x_bar, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  have hcomp₁ : (0 : ℝ) * (paramConstraint dim9B₁ dim9B₂ dim9b₁ dim9b₂ 1 0 x_bar - β) = 0 :=
    zero_mul _
  have hcomp₂ :
      (1 / 2 : ℝ) * (α - paramConstraint dim9B₁ dim9B₂ dim9b₁ dim9b₂ (-1) 1 x_bar) = 0 := by
    dsimp [x_bar, α]
    rw [paramConstraint_const_dim9 (-1) 1 (-(1 / 4 : ℝ))]
    norm_num
  have hQ_eq :
      dim9A + (0 : ℝ) • (dim9B₁ + (1 : ℝ) • dim9B₂) -
          (1 / 2 : ℝ) • (dim9B₁ + (-1 : ℝ) • dim9B₂) =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hpsd :
      (dim9A + (0 : ℝ) • (dim9B₁ + (1 : ℝ) • dim9B₂) -
        (1 / 2 : ℝ) • (dim9B₁ + (-1 : ℝ) • dim9B₂)).PosSemidef := by
    rw [hQ_eq]
    exact (posDef_smul_one_dim9 (by norm_num)).posSemidef
  have hOpt : IsRobustOptimal dim9A dim9B₁ dim9B₂ dim9a dim9b₁ dim9b₂ α β (-1) 1 (-1) 1 x_bar :=
    isRobustOptimal_of_kkt hx_bar (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      hstat hcomp₁ hcomp₂ hpsd
  exact ⟨dim9A, dim9B₁, dim9B₂, dim9a, dim9b₁, dim9b₂, x_bar, α, β, -1, 1, -1, 1,
    hA, hB₁_symm, hB₂_symm, hB₂_ne, hb₂_ne,
    by norm_num, by norm_num, by dsimp [α, β]; norm_num, hΩ, hSlater, hnot_unc, hOpt,
    0, 1 / 2, by norm_num, by norm_num,
    -1, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩,
    1, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩,
    by norm_num, hstat, hcomp₁, hcomp₂, hpsd⟩

/-- **Nine-dimensional counterexample to the `+ lam₂` stationary-point sign**: there exist genuine
`Fin 9` data satisfying `A.PosDef`, `B₁.IsSymm`, `B₂.IsSymm`, `B₂ ≠ 0`, `b₂ ≠ 0`, `μ₁ < μ₂`,
`δ₁ < δ₂`, `α < β`, `Convex ℝ omegaW`, and `HasTwoSidedSlater`, together with multipliers
`(lam₀, lam₁, lam₂) ∈ ℝ₊³ \ {0}`, `μ_α, μ_β ∈ [μ₁, μ₂]` (`μ_α + μ_β = μ₁ + μ₂`), and
`δ_α, δ_β ∈ [δ₁, δ₂]`, such that `twoSidedLagrangian` is globally nonnegative (identically `10`),
yet no `x_bar : Fin 9 → ℝ` solves
`(lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar +
lam₀ • a + lam₁ • (b₁ + δ_β • b₂) + lam₂ • (b₁ + δ_α • b₂) = 0`. -/
theorem errata_teoralt_printed_sign_counterexample :
    ∃ (A B₁ B₂ : Matrix (Fin 9) (Fin 9) ℝ) (a b₁ b₂ : Fin 9 → ℝ)
      (γ α β μ₁ μ₂ δ₁ δ₂ lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β : ℝ),
      A.PosDef ∧ A.IsSymm ∧ B₁.IsSymm ∧ B₂.IsSymm ∧ B₂ ≠ 0 ∧ b₂ ≠ 0 ∧
      μ₁ < μ₂ ∧ δ₁ < δ₂ ∧ α < β ∧
      Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) ∧
      HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ ∧
      0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ (lam₀, lam₁, lam₂) ≠ (0, 0, 0) ∧
      μ_α ∈ Set.Icc μ₁ μ₂ ∧ μ_β ∈ Set.Icc μ₁ μ₂ ∧
      δ_α ∈ Set.Icc δ₁ δ₂ ∧ δ_β ∈ Set.Icc δ₁ δ₂ ∧
      μ_α + μ_β = μ₁ + μ₂ ∧
      (∀ x : Fin 9 → ℝ,
        0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x) ∧
      ¬ ∃ x_bar : Fin 9 → ℝ,
        (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar +
          lam₀ • a + lam₁ • (b₁ + δ_β • b₂) + lam₂ • (b₁ + δ_α • b₂) = 0 := by
  obtain ⟨hA, hA_symm, hB₁_symm, hB₂_symm, hB₂_ne, hb₂_ne, hΩ, hSlater⟩ :=
    dim9_base_props 20 (-10) 10 (by norm_num) (by norm_num)
  have hQ0 : (1 : ℝ) • dim9A + (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂) -
      (1 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂) = 0 := by
    simp
  have hL : ∀ x : Fin 9 → ℝ,
      0 ≤ twoSidedLagrangian dim9A dim9B₁ dim9B₂ dim9a dim9b₁ dim9b₂
        20 (-10) 10 1 0 1 0 0 0 0 x := fun x ↦ by
    rw [twoSidedLagrangian_eq_quad, hQ0]
    have hq0 : (1 : ℝ) • dim9a + (0 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) -
        (1 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) = 0 := by
      simp
    rw [hq0]
    simp only [Matrix.zero_mulVec, dotProduct_zero, zero_dotProduct, mul_zero, add_zero, zero_add]
    norm_num
  have hno_stat : ¬ ∃ x_bar : Fin 9 → ℝ,
      ((1 : ℝ) • dim9A + (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂) -
          (1 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂)) *ᵥ x_bar +
        (1 : ℝ) • dim9a + (0 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) +
        (1 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) = 0 := by
    rintro ⟨x_bar, hstat⟩
    rw [hQ0, Matrix.zero_mulVec] at hstat
    have h0 := congrFun hstat 0
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
    norm_num at h0
  exact ⟨dim9A, dim9B₁, dim9B₂, dim9a, dim9b₁, dim9b₂, 20, -10, 10, -1, 1, -1, 1,
    1, 0, 1, 0, 0, 0, 0,
    hA, hA_symm, hB₁_symm, hB₂_symm, hB₂_ne, hb₂_ne,
    by norm_num, by norm_num, by norm_num, hΩ, hSlater,
    by norm_num, by norm_num, by norm_num, by simp,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, hL, hno_stat⟩

/-- **Nine-dimensional counterexample to omitting stationary-value nonnegativity**: there exist
genuine `Fin 9` data satisfying `A.PosDef`, `B₁.IsSymm`, `B₂.IsSymm`, `B₂ ≠ 0`, `b₂ ≠ 0`,
`μ₁ < μ₂`, `δ₁ < δ₂`, `α < β`, `Convex ℝ omegaW`, and `HasTwoSidedSlater` such that the strict
primal system `quadObj A a x + γ < 0` with `α < paramConstraint B₁ B₂ b₁ b₂ μ δ x < β` holds (at
`x = 0`), hence no `(lam₀, lam₁, lam₂) ∈ ℝ₊³ \ {0}` and `(μ_α, δ_α), (μ_β, δ_β) ∈ [μ₁, μ₂] ×
[δ₁, δ₂]` can make `twoSidedLagrangian` globally nonnegative, yet `(lam₀, lam₁, lam₂) = (1, 0, 0)`
and `μ_α = μ_β = δ_α = δ_β = 0` (`μ_α + μ_β = μ₁ + μ₂`) make the combined Hessian positive
semidefinite and admit a stationary solution `x_bar = fun _ ↦ -(1 / 2)` for both the `+ lam₂` and
`- lam₂` linear equations. -/
theorem errata_teoralt_printed_omitted_const_counterexample :
    ∃ (A B₁ B₂ : Matrix (Fin 9) (Fin 9) ℝ) (a b₁ b₂ : Fin 9 → ℝ)
      (γ α β μ₁ μ₂ δ₁ δ₂ : ℝ),
      A.PosDef ∧ A.IsSymm ∧ B₁.IsSymm ∧ B₂.IsSymm ∧ B₂ ≠ 0 ∧ b₂ ≠ 0 ∧
      μ₁ < μ₂ ∧ δ₁ < δ₂ ∧ α < β ∧
      Convex ℝ (omegaW A B₁ B₂ a b₁ b₂ γ α β μ₁ μ₂ δ₁ δ₂) ∧
      HasTwoSidedSlater B₁ B₂ b₁ b₂ α β μ₁ μ₂ δ₁ δ₂ ∧
      (∃ x : Fin 9 → ℝ, quadObj A a x + γ < 0 ∧
        ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ δ ∈ Set.Icc δ₁ δ₂,
          α < paramConstraint B₁ B₂ b₁ b₂ μ δ x ∧ paramConstraint B₁ B₂ b₁ b₂ μ δ x < β) ∧
      (¬ ∃ lam₀ lam₁ lam₂ : ℝ,
        0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ (lam₀, lam₁, lam₂) ≠ (0, 0, 0) ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          ∀ x : Fin 9 → ℝ,
            0 ≤ twoSidedLagrangian A B₁ B₂ a b₁ b₂ γ α β lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x) ∧
      ∃ lam₀ lam₁ lam₂ : ℝ,
        0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ (lam₀, lam₁, lam₂) ≠ (0, 0, 0) ∧
        ∃ μ_α ∈ Set.Icc μ₁ μ₂, ∃ μ_β ∈ Set.Icc μ₁ μ₂,
        ∃ δ_α ∈ Set.Icc δ₁ δ₂, ∃ δ_β ∈ Set.Icc δ₁ δ₂,
          μ_α + μ_β = μ₁ + μ₂ ∧
          (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)).PosSemidef ∧
          ∃ x_bar : Fin 9 → ℝ,
            (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar +
              lam₀ • a + lam₁ • (b₁ + δ_β • b₂) + lam₂ • (b₁ + δ_α • b₂) = 0 ∧
            (lam₀ • A + lam₁ • (B₁ + μ_β • B₂) - lam₂ • (B₁ + μ_α • B₂)) *ᵥ x_bar +
              (lam₀ • a + lam₁ • (b₁ + δ_β • b₂) - lam₂ • (b₁ + δ_α • b₂)) = 0 := by
  obtain ⟨hA, hA_symm, hB₁_symm, hB₂_symm, hB₂_ne, hb₂_ne, hΩ, hSlater⟩ :=
    dim9_base_props (-20) (-10) 10 (by norm_num) (by norm_num)
  have ha_primal : ∃ x : Fin 9 → ℝ, quadObj dim9A dim9a x + (-20) < 0 ∧
      ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ δ ∈ Set.Icc (-1 : ℝ) 1,
        (-10 : ℝ) < paramConstraint dim9B₁ dim9B₂ dim9b₁ dim9b₂ μ δ x ∧
          paramConstraint dim9B₁ dim9B₂ dim9b₁ dim9b₂ μ δ x < 10 := by
    refine ⟨0, ?_, fun μ _ δ _ ↦ ?_⟩
    · rw [quadObj_zero]; norm_num
    · rw [paramConstraint_zero]; exact ⟨by norm_num, by norm_num⟩
  have hnot_dual : ¬ ∃ lam₀ lam₁ lam₂ : ℝ,
      0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ (lam₀, lam₁, lam₂) ≠ (0, 0, 0) ∧
      ∃ μ_α ∈ Set.Icc (-1 : ℝ) 1, ∃ μ_β ∈ Set.Icc (-1 : ℝ) 1,
      ∃ δ_α ∈ Set.Icc (-1 : ℝ) 1, ∃ δ_β ∈ Set.Icc (-1 : ℝ) 1,
        ∀ x : Fin 9 → ℝ,
          0 ≤ twoSidedLagrangian dim9A dim9B₁ dim9B₂ dim9a dim9b₁ dim9b₂ (-20) (-10) 10
            lam₀ lam₁ lam₂ μ_α μ_β δ_α δ_β x := by
    rintro ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, hlam₂, hne,
      μ_α, _, μ_β, _, δ_α, _, δ_β, _, hL⟩
    have hL0 := hL 0
    rw [twoSidedLagrangian_apply, quadObj_zero, paramConstraint_zero, paramConstraint_zero] at hL0
    have z0 : lam₀ = 0 := by nlinarith
    have z1 : lam₁ = 0 := by nlinarith
    have z2 : lam₂ = 0 := by nlinarith
    exact hne (by simp [z0, z1, z2])
  have hpsd : ((1 : ℝ) • dim9A + (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂) -
      (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂)).PosSemidef := by
    simp only [one_smul, zero_smul, add_zero, sub_zero]
    exact hA.posSemidef
  have hstat_core : dim9A *ᵥ (fun _ : Fin 9 ↦ -(1 / 2 : ℝ)) + dim9a = 0 := by
    ext i
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]
    norm_num
  have hstat_plus :
      ((1 : ℝ) • dim9A + (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂) -
          (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂)) *ᵥ (fun _ : Fin 9 ↦ -(1 / 2 : ℝ)) +
        (1 : ℝ) • dim9a + (0 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) +
        (0 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) = 0 := by
    simpa only [one_smul, zero_smul, add_zero, sub_zero] using hstat_core
  have hstat_minus :
      ((1 : ℝ) • dim9A + (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂) -
          (0 : ℝ) • (dim9B₁ + (0 : ℝ) • dim9B₂)) *ᵥ (fun _ : Fin 9 ↦ -(1 / 2 : ℝ)) +
        ((1 : ℝ) • dim9a + (0 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂) -
          (0 : ℝ) • (dim9b₁ + (0 : ℝ) • dim9b₂)) = 0 := by
    simpa only [one_smul, zero_smul, add_zero, sub_zero] using hstat_core
  exact ⟨dim9A, dim9B₁, dim9B₂, dim9a, dim9b₁, dim9b₂, -20, -10, 10, -1, 1, -1, 1,
    hA, hA_symm, hB₁_symm, hB₂_symm, hB₂_ne, hb₂_ne,
    by norm_num, by norm_num, by norm_num, hΩ, hSlater, ha_primal, hnot_dual,
    1, 0, 0, by norm_num, by norm_num, by norm_num, by simp,
    0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩,
    0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩,
    by norm_num, hpsd, fun _ ↦ -(1 / 2 : ℝ), hstat_plus, hstat_minus⟩

end Dim9WitnessesAndCounterexamples

end Papers.arxiv_2210_02369

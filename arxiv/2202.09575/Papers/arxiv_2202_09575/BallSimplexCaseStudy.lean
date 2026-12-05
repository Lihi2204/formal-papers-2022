module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, "Quadratic decomposition of bivariate
orthogonal polynomials", arXiv:2202.09575 (2022-02-19), https://arxiv.org/abs/2202.09575.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09575.QuadraticDecomposition
public import Papers.arxiv_2202_09575.BlockFactorizations

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Unit-Ball to Unit-Simplex Case Study, Non-Vacuity Witness, and Source Discrepancies

Formalization of Section 6 ("A case study", lines 1012–1093) of Branquinho, Foulquié Moreno, and
Pérez (`arXiv:2202.09575`), together with a concrete non-vacuity instantiation on the unit disk
`\mathbf{B}^2` and unit simplex `\mathbf{T}^2` and formal counterexamples documenting the
verified misprints in `Quad_22_02_04.tex`.

## Main declarations

* **Unit ball and unit simplex geometry**: `unitBall2`, `unitSimplex2`, `measurableSet_unitBall2`,
  `isCompact_unitBall2`, `isXYSymmetricDomain_unitBall2`, `measurableSet_unitSimplex2`,
  `unitSimplex2_subset_nonneg`, `quadImageDomain_unitBall2`, `quadPreimageDomain_unitSimplex2`.
* **Ball and simplex weights & quadratic decomposition**: `isXYSymmetricWeight_comp_quadMap`,
  `ballWeight`, `simplexWeight`, `isXYSymmetricWeight_ballWeight`,
  `quadWeight_ballWeight_zero_zero`, `ball_simplex_quadratic_decomposition`.
* **Concrete non-vacuity instantiation**: `isBivariateWeight_unitBall2_one`,
  `exists_ball_simplex_mops_one`.
* **Source discrepancy counterexamples**: `erratum_J_matrix_upper_index_ne`,
  `erratum_J_L_fourth_superscript_dim_ne`, `erratum_direct_proof_gram_factor_ne`,
  `erratum_small_P0_TTR_right_J_index_ne`, `erratum_small_TTR_hardcoded_one_ne`,
  `erratum_corollary_superscript_dim_ne`, `erratum_block_U1_top_left_index`,
  `erratum_case_study_W00_factor_ne`.

## Source correspondence

`Quad_22_02_04.tex` (`arXiv:2202.09575`), Section 6:
* Line 1015: weights of the form `W(x, y) = \widetilde{W}(x^2, y^2)` are `xy`-symmetric.
* Lines 1021–1034: unit ball `\mathbf{B}^2`, unit simplex `\mathbf{T}^2`, and weights
  `W^{\mathbf{B}}` and `W^{\mathbf{T}}`.
* Lines 1036–1091: complete identification of the four parity subfamilies of an `xy`-symmetric
  MOPS on `\mathbf{B}^2` with the four Christoffel-related MOPS on `\mathbf{T}^2`.

## Formalization Notes

* Section 6 (line 1074): writes `W^{(0,0)}(x, y) = \frac{1}{\sqrt{xy}} W^{\mathbf{B}}(\sqrt{x},
  \sqrt{y})`, omitting the factor `\frac{1}{4}` from Theorem  (line 472); the
  monic orthogonal polynomials are unaffected because rescaling a positive weight by `\frac{1}{4}`
  scales the Gram matrices by `\frac{1}{4}`.
* See also `README.md#formalization-notes` and the errata lemmas below for the verified
  index/factor misprints in Sections 2, 4, 5, and 6.
-/

public section
noncomputable section

namespace Papers.arxiv_2202_09575

open BivariateOrthogonal

open Finset MeasureTheory MvPolynomial Set
open scoped Matrix

/-! ### 1. Unit Ball, Unit Simplex, and Quadratic Image/Preimage Domains -/

section BallSimplexGeometry

/-- Section 6 (line 1015): any weight of the form `W(x, y) = Wtilde(x^2, y^2)` on an
`xy`-symmetric domain `Ω` is `xy`-symmetric. -/
theorem isXYSymmetricWeight_comp_quadMap {Ω : Set (ℝ × ℝ)} {W Wtilde : ℝ × ℝ → ℝ}
    (hΩ : IsXYSymmetricDomain Ω) (hW : ∀ z ∈ Ω, W z = Wtilde (z.1 ^ 2, z.2 ^ 2)) :
    IsXYSymmetricWeight Ω W := by
  refine ⟨⟨hΩ.1, fun x y hxy ↦ ?_⟩, ⟨hΩ.2, fun x y hxy ↦ ?_⟩⟩
  · rw [hW (x, y) hxy, hW (-x, y) (hΩ.1 x y hxy)]
    ring_nf
  · rw [hW (x, y) hxy, hW (x, -y) (hΩ.2 x y hxy)]
    ring_nf

/-- The closed unit ball (disk) `\mathbf{B}^2 = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}`
(Section 6, line 1021). -/
def unitBall2 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1}

theorem unitBall2_def : unitBall2 = {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1} := by
  unfold unitBall2; rfl

@[simp, grind =] theorem mem_unitBall2_iff {z : ℝ × ℝ} :
    z ∈ unitBall2 ↔ z.1 ^ 2 + z.2 ^ 2 ≤ 1 := by
  rw [unitBall2_def]; exact Iff.rfl

/-- The unit simplex `\mathbf{T}^2 = \{(x, y) \in \mathbb{R}^2 : x, y \ge 0,\; x + y \le 1\}`
(Section 6, line 1025). -/
def unitSimplex2 : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

theorem unitSimplex2_def :
    unitSimplex2 = {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
  unfold unitSimplex2; rfl

@[simp, grind =] theorem mem_unitSimplex2_iff {z : ℝ × ℝ} :
    z ∈ unitSimplex2 ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1 := by
  rw [unitSimplex2_def]; exact Iff.rfl

/-- `unitBall2` is closed and hence measurable. -/
theorem measurableSet_unitBall2 : MeasurableSet unitBall2 := by
  rw [unitBall2_def]
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- `unitBall2` is compact. -/
theorem isCompact_unitBall2 : IsCompact unitBall2 := by
  have hsub : unitBall2 ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    intro z hz
    rw [mem_unitBall2_iff] at hz
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le
      (abs_le.2 ⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩)
      (abs_le.2 ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩)
  rw [unitBall2_def] at hsub ⊢
  exact (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) hsub

/-- `unitBall2` is `xy`-symmetric. -/
theorem isXYSymmetricDomain_unitBall2 : IsXYSymmetricDomain unitBall2 := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [mem_unitBall2_iff] at hxy ⊢
    linarith [show (-x) ^ 2 = x ^ 2 by ring]
  · simp only [mem_unitBall2_iff] at hxy ⊢
    linarith [show (-y) ^ 2 = y ^ 2 by ring]

/-- `unitSimplex2` is measurable. -/
theorem measurableSet_unitSimplex2 : MeasurableSet unitSimplex2 := by
  have h1 : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1} :=
    (isClosed_le continuous_const continuous_fst).measurableSet
  have h2 : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.2} :=
    (isClosed_le continuous_const continuous_snd).measurableSet
  have h3 : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ 1} :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  convert h1.inter (h2.inter h3) using 1
  ext z; simp

/-- `unitSimplex2` lies in the closed nonnegative quadrant. -/
theorem unitSimplex2_subset_nonneg : unitSimplex2 ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} :=
  fun _ h ↦ ⟨(mem_unitSimplex2_iff.mp h).1, (mem_unitSimplex2_iff.mp h).2.1⟩

/-- The quadratic image domain of `unitBall2` is `unitSimplex2`. -/
@[simp] theorem quadImageDomain_unitBall2 : quadImageDomain unitBall2 = unitSimplex2 := by
  ext ⟨u, v⟩
  simp only [mem_quadImageDomain, mem_unitBall2_iff, mem_unitSimplex2_iff]
  constructor
  · rintro ⟨hu, hv, hball⟩
    exact ⟨hu, hv, by rwa [Real.sq_sqrt hu, Real.sq_sqrt hv] at hball⟩
  · rintro ⟨hu, hv, hsimp⟩
    exact ⟨hu, hv, by rwa [Real.sq_sqrt hu, Real.sq_sqrt hv]⟩

/-- The quadratic preimage domain of `unitSimplex2` is `unitBall2`. -/
@[simp] theorem quadPreimageDomain_unitSimplex2 : quadPreimageDomain unitSimplex2 = unitBall2 := by
  ext ⟨x, y⟩
  simp only [mem_quadPreimageDomain, mem_unitSimplex2_iff, mem_unitBall2_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨sq_nonneg x, sq_nonneg y, h⟩⟩

end BallSimplexGeometry

/-! ### 2. Unit-Ball to Unit-Simplex Quadratic Decomposition (Section 6) -/

section BallSimplexDecomposition

/-- Weight function `W^{\mathbf{B}}(x, y) = \widetilde{W}(x^2, y^2)` on `\mathbf{B}^2`
(Section 6, line 1029). -/
def ballWeight (Wtilde : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Wtilde (z.1 ^ 2, z.2 ^ 2)

theorem ballWeight_def (Wtilde : ℝ × ℝ → ℝ) :
    ballWeight Wtilde = fun z ↦ Wtilde (z.1 ^ 2, z.2 ^ 2) := by
  unfold ballWeight; rfl

@[simp, grind =] theorem ballWeight_apply (Wtilde : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    ballWeight Wtilde z = Wtilde (z.1 ^ 2, z.2 ^ 2) := by
  rw [ballWeight_def]

/-- Simplex weight `W^{\mathbf{T}}(u, v) = \frac{1}{\sqrt{uv}} \widetilde{W}(u, v)` on
`\mathbf{T}^2` (`\eqref{weigh_T}`, lines 1031–1032). -/
def simplexWeight (Wtilde : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / Real.sqrt (z.1 * z.2)) * Wtilde z

theorem simplexWeight_def (Wtilde : ℝ × ℝ → ℝ) :
    simplexWeight Wtilde = fun z ↦ (1 / Real.sqrt (z.1 * z.2)) * Wtilde z := by
  unfold simplexWeight; rfl

@[simp, grind =] theorem simplexWeight_apply (Wtilde : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    simplexWeight Wtilde z = (1 / Real.sqrt (z.1 * z.2)) * Wtilde z := by
  rw [simplexWeight_def]

/-- `ballWeight Wtilde` is `xy`-symmetric on `unitBall2`. -/
theorem isXYSymmetricWeight_ballWeight (Wtilde : ℝ × ℝ → ℝ) :
    IsXYSymmetricWeight unitBall2 (ballWeight Wtilde) :=
  isXYSymmetricWeight_comp_quadMap isXYSymmetricDomain_unitBall2 fun _ _ ↦ ballWeight_apply _ _

/-- For `0 ≤ z.1` and `0 ≤ z.2`, `quadWeight (ballWeight Wtilde) 0 0 z = (1/4) * simplexWeight
Wtilde z`. -/
theorem quadWeight_ballWeight_zero_zero (Wtilde : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    quadWeight (ballWeight Wtilde) 0 0 z = (1 / 4 : ℝ) * simplexWeight Wtilde z := by
  simp only [quadWeight_zero_zero_apply, ballWeight_apply, simplexWeight_apply,
    Real.sq_sqrt hz1, Real.sq_sqrt hz2]
  ring

/-- **Section 6 Main Result** (lines 1036–1091): for any `xy`-symmetric MOPS `(S, G)` on
`unitBall2` associated with `ballWeight Wtilde`:
1. The four small systems `smallPolySys S i j` are MOPS on `unitSimplex2` with respect to
   `quadWeight (ballWeight Wtilde) i j` (which equals `z.1^i * z.2^j * W^{(0,0)}(z)` on
   `unitSimplex2`, with `W^{(0,0)}(z) = (1/4) * simplexWeight Wtilde z`).
2. The four parity subfamilies of `S` factor entrywise with common factors `1`, `xy`, `x`, and `y`
   times `quadSubst (smallPolySys S i j n k)`. -/
theorem ball_simplex_quadratic_decomposition (Wtilde : ℝ × ℝ → ℝ)
    {S : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : IsBivariateMonicOPS unitBall2 (ballWeight Wtilde) S G) :
    (∀ i j : Fin 2, IsBivariateMonicOPS unitSimplex2 (quadWeight (ballWeight Wtilde) i j)
      (smallPolySys S i j) (smallPolyGram unitBall2 (ballWeight Wtilde) S i j)) ∧
    (∀ z ∈ unitSimplex2, ∀ i j : Fin 2,
      quadWeight (ballWeight Wtilde) i j z =
        z.1 ^ i.1 * z.2 ^ j.1 * ((1 / 4 : ℝ) * simplexWeight Wtilde z)) ∧
    (∀ (n : ℕ) (k : Fin (n + 1)),
      S (2 * n) ⟨2 * k.1, by omega⟩ = quadSubst (smallPolySys S 0 0 n k)) ∧
    (∀ (n : ℕ) (k : Fin (n + 1)),
      S (2 * (n + 1)) ⟨2 * k.1 + 1, by omega⟩ =
        X 0 * X 1 * quadSubst (smallPolySys S 1 1 n k)) ∧
    (∀ (n : ℕ) (k : Fin (n + 1)),
      S (2 * n + 1) ⟨2 * k.1, by omega⟩ = X 0 * quadSubst (smallPolySys S 1 0 n k)) ∧
    (∀ (n : ℕ) (k : Fin (n + 1)),
      S (2 * n + 1) ⟨2 * k.1 + 1, by omega⟩ = X 1 * quadSubst (smallPolySys S 0 1 n k)) := by
  have hW := isXYSymmetricWeight_ballWeight Wtilde
  have hSsym := isXYSymmetricMonicPS_of_isXYSymmetricWeight hS measurableSet_unitBall2 hW
  have hdir := direct_quadratic_decomposition hS measurableSet_unitBall2 hW
  rw [quadImageDomain_unitBall2] at hdir
  refine ⟨hdir, fun z hz i j ↦ ?_, fun n k ↦ ?_, fun n k ↦ ?_, fun n k ↦ ?_, fun n k ↦ ?_⟩
  · rw [mem_unitSimplex2_iff] at hz
    rw [quadWeight_eq_pow_mul_zero_zero_of_nonneg _ i j hz.1 hz.2.1,
      quadWeight_ballWeight_zero_zero Wtilde hz.1 hz.2.1]
  · cases n with
    | zero =>
      rw [Fin.eq_zero k]
      have h := congrFun (symmMOPS_zero_eq_bigPolyVec hSsym) 0
      have hb : bigPolyVec S 0 0 0 0 = smallPolySys S 0 0 0 0 := by
        simpa using bigPolyVec_apply_two_mul_add S 0 0 0 0
      simpa [hb] using h
    | succ m =>
      have hk : k.1 < m + 2 := k.2
      have h := congrFun (symmMOPS_even_succ_eq_bigPolyVec hSsym m) ⟨2 * k.1, by omega⟩
      have hb0 : bigPolyVec S 0 0 (m + 1) ⟨2 * k.1, by omega⟩ = smallPolySys S 0 0 (m + 1) k := by
        simpa using bigPolyVec_apply_two_mul_add S 0 0 (m + 1) k
      have hb1 : bigPolyVec S 1 1 m ⟨2 * k.1, by omega⟩ = 0 :=
        bigPolyVec_apply_of_mod_ne S 1 1 m (by simp only [Fin.val_one]; omega)
      simpa [hb0, hb1, quadSubst_zero] using h
  · have hk : k.1 < n + 1 := k.2
    have h := congrFun (symmMOPS_even_succ_eq_bigPolyVec hSsym n) ⟨2 * k.1 + 1, by omega⟩
    have hb0 : bigPolyVec S 0 0 (n + 1) ⟨2 * k.1 + 1, by omega⟩ = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 0 (n + 1) (by simp only [Fin.val_zero]; omega)
    have hb1 : bigPolyVec S 1 1 n ⟨2 * k.1 + 1, by omega⟩ = smallPolySys S 1 1 n k := by
      simpa using bigPolyVec_apply_two_mul_add S 1 1 n k
    simpa [hb0, hb1, quadSubst_zero] using h
  · have hk : k.1 < n + 1 := k.2
    have h := congrFun (symmMOPS_odd_eq_bigPolyVec hSsym n) ⟨2 * k.1, by omega⟩
    have hb10 : bigPolyVec S 1 0 n ⟨2 * k.1, by omega⟩ = smallPolySys S 1 0 n k := by
      simpa using bigPolyVec_apply_two_mul_add S 1 0 n k
    have hb01 : bigPolyVec S 0 1 n ⟨2 * k.1, by omega⟩ = 0 :=
      bigPolyVec_apply_of_mod_ne S 0 1 n (by simp only [Fin.val_one]; omega)
    simpa [hb10, hb01, quadSubst_zero] using h
  · have hk : k.1 < n + 1 := k.2
    have h := congrFun (symmMOPS_odd_eq_bigPolyVec hSsym n) ⟨2 * k.1 + 1, by omega⟩
    have hb10 : bigPolyVec S 1 0 n ⟨2 * k.1 + 1, by omega⟩ = 0 :=
      bigPolyVec_apply_of_mod_ne S 1 0 n (by simp only [Fin.val_zero]; omega)
    have hb01 : bigPolyVec S 0 1 n ⟨2 * k.1 + 1, by omega⟩ = smallPolySys S 0 1 n k := by
      simpa using bigPolyVec_apply_two_mul_add S 0 1 n k
    simpa [hb10, hb01, quadSubst_zero] using h

end BallSimplexDecomposition

/-! ### 3. Concrete Non-Vacuity Instantiation on the Unit Ball and Unit Simplex -/

section ConcreteBallSimplexWitness

/-- The constant weight `W(x, y) = 1` on `unitBall2` is a valid bivariate weight function. -/
theorem isBivariateWeight_unitBall2_one :
    IsBivariateWeight unitBall2 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := by
  refine isBivariateWeight_of_nonneg_pos_integral measurableSet_unitBall2
    (fun _ _ ↦ zero_le_one) ?_ ?_
  · intro h k
    exact (show Continuous (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k * (1 : ℝ)) by
      fun_prop).continuousOn.integrableOn_compact isCompact_unitBall2
  · let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2 : ℝ) ×ˢ Set.Icc (0 : ℝ) (1 / 2 : ℝ)
    have hQ_sub : Q ⊆ unitBall2 := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rw [mem_unitBall2_iff]
      nlinarith
    have hQ_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) unitBall2 :=
      continuous_const.continuousOn.integrableOn_compact isCompact_unitBall2
    have hQ_pos : 0 < ∫ _ in Q, (1 : ℝ) := by
      simp only [Q, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
      rw [Measure.volume_eq_prod, measureReal_def, Measure.prod_prod]
      simp [Real.volume_Icc]
    exact lt_of_lt_of_le hQ_pos
      (setIntegral_mono_set hQ_int (ae_of_all _ fun _ ↦ zero_le_one)
        (Filter.Eventually.of_forall hQ_sub))

/-- **Concrete Non-Vacuity Witness**: `bivariateMOPS isBivariateWeight_unitBall2_one` exists and
satisfies all hypotheses of `direct_quadratic_decomposition`, `backlund_relations`,
`small_christoffel_short_relations`, `block_lu_ul_factorizations_mat`, and
`ball_simplex_quadratic_decomposition` simultaneously on `unitBall2` and `unitSimplex2`. -/
theorem exists_ball_simplex_mops_one :
    let S := bivariateMOPS isBivariateWeight_unitBall2_one
    let G := bivariateMOPSGram isBivariateWeight_unitBall2_one
    IsBivariateMonicOPS unitBall2 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S G ∧
    IsXYSymmetricMonicPS S ∧
    (∀ i j : Fin 2, IsBivariateMonicOPS unitSimplex2
      (quadWeight (fun _ : ℝ × ℝ ↦ (1 : ℝ)) i j) (smallPolySys S i j)
      (smallPolyGram unitBall2 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S i j)) := by
  intro S G
  have hS : IsBivariateMonicOPS unitBall2 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S G :=
    bivariateMOPS_spec isBivariateWeight_unitBall2_one
  have hW : IsXYSymmetricWeight unitBall2 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) :=
    isXYSymmetricWeight_ballWeight (fun _ : ℝ × ℝ ↦ (1 : ℝ))
  have hdir := direct_quadratic_decomposition hS measurableSet_unitBall2 hW
  rw [quadImageDomain_unitBall2] at hdir
  exact ⟨hS, isXYSymmetricMonicPS_of_isXYSymmetricWeight hS measurableSet_unitBall2 hW, hdir⟩

end ConcreteBallSimplexWitness

/-! ### 4. Compiling Counterexamples for Verified Source Discrepancies -/

section SourceErrataCounterexamples

/-- **Erratum 1** (Section 2, line 206): `Quad_22_02_04.tex` prints the upper column bound of
`\mathrm{J}_n^{(i,j)}` as `2n - 1 + i + j` instead of `2n + i + j`; at `n ≥ 1`, `i = 0`, and
row `h = n`, the unit entry sits at column `2n + j`, outside `0 ≤ k ≤ 2n - 1 + j`. -/
theorem erratum_J_matrix_upper_index_ne {n : ℕ} (hn : 1 ≤ n) (j : Fin 2) :
    2 * n + j.1 ≠ 2 * n - 1 + 0 + j.1 := by
  have hj : j.1 < 2 := j.2
  omega

/-- **Erratum 2** (Section 2, Lemma , line 251): for `k = 1` (0-based `k = 0`), the
printed superscript `(2 - k, k) = (1, 1)` gives `\mathrm{J}_n^{(1,1)}` with `2n + 3` columns,
incompatible with the `2n + 2` rows of `\mathrm{L}_{2n+1, 1}`. -/
theorem erratum_J_L_fourth_superscript_dim_ne (n : ℕ) :
    2 * n + 1 + 1 + 1 ≠ 2 * n + 1 + 1 := by
  omega

/-- **Erratum 3** (Section 4, proof of Theorem , lines 521–526): on the
unit-square MOPS (`\Omega = [-1, 1]^2`, `W \equiv 1`) at `n = 0`,
`\widehat{\mathbf{P}}_0^{(0,0)}` differs from
`\mathrm{J}_0^{(0,0)} \mathbf{P}_0^{(0,0)} (\mathrm{J}_0^{(0,0)})^\top` by the factor `1/4`. -/
theorem erratum_direct_proof_gram_factor_ne :
    let Ω : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
    let hW_weight : IsBivariateWeight Ω (fun _ : ℝ × ℝ ↦ (1 : ℝ)) :=
      isBivariateWeight_of_nonneg_pos_integral (measurableSet_Icc.prod measurableSet_Icc)
        (fun _ _ ↦ zero_le_one)
        (fun h k ↦ (show Continuous (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k * (1 : ℝ)) by
          fun_prop).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
        (by
          simp only [Ω, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
          rw [Measure.volume_eq_prod, measureReal_def, Measure.prod_prod]
          simp [Real.volume_Icc])
    let S := bivariateMOPS hW_weight
    smallPolyGram Ω (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S 0 0 0 0 0 ≠
      (extractParityMat ℝ 0 0 0 *
        bigPolyGram Ω (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S 0 0 0 *
        (extractParityMat ℝ 0 0 0)ᵀ) 0 0 := by
  intro Ω hW_weight S
  have hΩ_meas : MeasurableSet Ω := measurableSet_Icc.prod measurableSet_Icc
  have hS := bivariateMOPS_spec hW_weight
  have hW : IsXYSymmetricWeight Ω (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := by
    refine ⟨⟨fun x y hxy ↦ ?_, fun _ _ _ ↦ rfl⟩, ⟨fun x y hxy ↦ ?_, fun _ _ _ ↦ rfl⟩⟩
    · simp only [Ω, Set.mem_prod, Set.mem_Icc] at hxy ⊢
      exact ⟨⟨by linarith [hxy.1.2], by linarith [hxy.1.1]⟩, hxy.2⟩
    · simp only [Ω, Set.mem_prod, Set.mem_Icc] at hxy ⊢
      exact ⟨hxy.1, ⟨by linarith [hxy.2.2], by linarith [hxy.2.1]⟩⟩
  have hrel := congrFun (congrFun
    (smallPolyGram_eq_extractParityMat_mul_bigPolyGram hΩ_meas hW S 0 0 0) 0) 0
  rw [hrel, Matrix.smul_apply, smul_eq_mul]
  have hpos : 0 < (extractParityMat ℝ 0 0 0 *
      bigPolyGram Ω (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S 0 0 0 *
      (extractParityMat ℝ 0 0 0)ᵀ) 0 0 := by
    have hdir := direct_quadratic_decomposition hS hΩ_meas hW 0 0
    have h00 : 0 < smallPolyGram Ω (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S 0 0 0 0 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        (hdir.posDef 0).dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ (1 : ℝ))
          (by intro h; exact one_ne_zero (congrFun h 0))
    rw [hrel, Matrix.smul_apply, smul_eq_mul] at h00
    linarith
  linarith

/-- **Erratum 4a** (Section 5, `\eqref{Small-P0-TTR}`, line 914): for `n = m + 1 \ge 1`, the
printed right factor `(\mathrm{J}_n^{(0,0)})^\top` has `2n + 1` rows, which cannot multiply
`\Gamma_{2n,k} \Gamma_{2n-1,k}` of column dimension `2n - 1`. -/
theorem erratum_small_P0_TTR_right_J_index_ne (m : ℕ) :
    2 * (m + 1) - 1 ≠ 2 * (m + 1) + 1 := by
  omega

/-- **Erratum 4b** (Section 5, `\eqref{Small-P0-TTR}`, `\eqref{Small-R0-TTR}`,
`\eqref{Small-R1-TTR}`, lines 914, 918, 925): for `k = 2` (0-based `k = 1`), the printed
coefficient uses `\Gamma_{\cdot,1}` instead of `\Gamma_{\cdot,2}`, whereas
`\widehat{C}_{1,2}^{(0,0)} \neq \widehat{C}_{1,1}^{(0,0)}` already for `G_n = I_{n+1}`. -/
theorem erratum_small_TTR_hardcoded_one_ne :
    let G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun _ ↦ 1
    backlundC G 0 0 0 1 ≠ backlundC G 0 0 0 0 := by
  intro G h
  have h00 := congrFun (congrFun h 0) 0
  rw [backlundC_zero_zero] at h00
  simp only [G, bivariateRecC_succ, inv_one, Matrix.one_mul, Matrix.mul_one, Fin.isValue] at h00
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_three,
    extractParityMat_apply, bivariateShiftMat_zero, bivariateShiftMat_one,
    bivariateShiftMat₁_apply, bivariateShiftMat₂_apply] at h00

/-- **Erratum 5** (Section 5, Corollary, lines 940 and 948–951): for `k = 2` (0-based `k = 1`),
the printed superscripts `(1, 0)` and `(0, 1)` (valid only for `k = 1`, i.e. 0-based `k = 0`)
do not equal the true parity indices `(2 - k, k - 1) = (0, 1)` and `(k - 1, 2 - k) = (1, 0)`. -/
theorem erratum_corollary_superscript_dim_ne :
    let k : Fin 2 := 1
    (1 - k, k) ≠ ((1 : Fin 2), (0 : Fin 2)) ∧
    (k, 1 - k) ≠ ((0 : Fin 2), (1 : Fin 2)) := by
  decide

/-- **Erratum 6** (Section 5, `\pmb{\mathsf{U}}_k^1`, line 986): the `(0, 0)` top-left block of
`\pmb{\mathsf{U}}_k^1` is `\widehat{\Gamma}_{0,k}^{(1,0)}` (`m = 0`), not
`\widehat{\Gamma}_{1,k}^{(1,0)}` (`m = 1`), and the two blocks do not even share the same matrix
dimensions (`1 × 1` vs. `2 × 2`). -/
theorem erratum_block_U1_top_left_index :
    let G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun _ ↦ 1
    blockUpperU1 G 0 0 0 = smallChristoffelGamma10 G 0 0 ∧ (0 + 1 ≠ 1 + 1) := by
  intro G
  refine ⟨?_, by omega⟩
  rw [blockUpperU1_diag]

/-- **Erratum 7** (Section 6, line 1074): `Quad_22_02_04.tex` writes
`W^{(0,0)}(x, y) = \frac{1}{\sqrt{xy}} W^{\mathbf{B}}(\sqrt{x}, \sqrt{y})`, omitting the factor
`\frac{1}{4}` from Theorem ; at `(x, y) = (1/4, 1/4) \in \mathbf{T}^2` with
`\widetilde{W} \equiv 1`, `W^{(0,0)}(1/4, 1/4) = 1 \neq 4 = W^{\mathbf{T}}(1/4, 1/4)`. -/
theorem erratum_case_study_W00_factor_ne :
    let z : ℝ × ℝ := (1 / 4, 1 / 4)
    z ∈ unitSimplex2 ∧
    quadWeight (ballWeight (fun _ : ℝ × ℝ ↦ (1 : ℝ))) 0 0 z ≠
      simplexWeight (fun _ : ℝ × ℝ ↦ (1 : ℝ)) z := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  simp only [quadWeight_zero_zero_apply, ballWeight_apply, simplexWeight_apply, mul_one]
  have hsqrt : Real.sqrt ((1 / 4 : ℝ) * (1 / 4 : ℝ)) = 1 / 4 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2202_09575

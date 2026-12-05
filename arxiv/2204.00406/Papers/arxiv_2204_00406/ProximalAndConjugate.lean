module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Algebra.Order.Star.Real

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ProximalGradient
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Variable-Metric Proximity Operators and Moreau Envelopes

This module develops the variable-metric proximal and Moreau-envelope calculus for
`arXiv:2204.00406` (`v1`):

* Weighted Euclidean inner products, variable-metric proximity operators $\mathrm{prox}_g^M$,
  variable-metric Moreau envelopes $\mathrm{env}_g^{M,\lambda}$, and optimality
  characterizations.
* Unit-metric bridges, scaling identities, Moreau's primal-dual envelope identity, and the
  three-point proximal inequality.

## Main declarations

* `Papers.arxiv_2204_00406.weightedInner`, `Papers.arxiv_2204_00406.scaleEReal`,
  `Papers.arxiv_2204_00406.proxMetric`, `Papers.arxiv_2204_00406.moreauEnvMetric`
* `Papers.arxiv_2204_00406.existsUnique_isMinOn_proxMetric`,
  `Papers.arxiv_2204_00406.eq_proxMetric_one_add_iff_mem_subdifferential`,
  `Papers.arxiv_2204_00406.eq_proxMetric_composite_iff_eq_proximalMap`,
  `Papers.arxiv_2204_00406.hasGradientAt_moreauEnvMetric_one_one`,
  `Papers.arxiv_2204_00406.half_norm_sq_sub_moreauEnvMetric_scaleEReal`,
  `Papers.arxiv_2204_00406.three_point_proximalMap_sub_le`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

* , ,  (lines 108--129):
  `weightedInner`, `weightedNorm_sq_eq_weightedInner`, `scaleEReal`, `proxMetric`,
  `existsUnique_isMinOn_proxMetric`, `proxMetric_eq_variableMetricProx`,
  `proxMetric_scaleEReal_one_eq_proximalMap`, `moreauEnvMetric`,
  `moreauEnvMetric_eq_at_proxMetric`, `moreauEnvMetric_one_one_eq_moreauEnvelope`,
  `moreauEnvMetric_scaleEReal_one_one_eq_mul_moreauEnvelope`.
* , ,  (lines 130--135, 246--249,
  1030): `eq_proxMetric_one_add_iff_mem_subdifferential`,
  `eq_proxMetric_composite_iff_eq_proximalMap`.
*  (lines 146--150): `hasGradientAt_moreauEnvMetric_one_one`,
  `gradient_moreauEnvMetric_one_one`, `hasGradientAt_moreauEnvMetric_scaleEReal`.
*  (lines 427--429): `half_norm_sq_sub_moreauEnvMetric_scaleEReal`.
*  (lines 1039--1043): `three_point_proximalMap_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Weighted Inner Product, Variable-Metric Proximity Operator, and Moreau Envelope -/

/-- The `M`-weighted Euclidean inner product `⟪x, M y⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
def weightedInner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, M.toEuclideanLin y⟫_ℝ

/-- Unfolded definition of `weightedInner`. -/
theorem weightedInner_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner M x y = ⟪x, M.toEuclideanLin y⟫_ℝ := by rfl

@[simp, grind =]
theorem weightedInner_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner M x y = ⟪x, M.toEuclideanLin y⟫_ℝ := by rfl

/-- Symmetry of `weightedInner` when `M` is symmetric. -/
theorem weightedInner_comm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner M x y = weightedInner M y x := by
  rw [weightedInner_def, weightedInner_def, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    hM.eq, real_inner_comm]

/-- For positive semidefinite `M`, the squared `M`-weighted norm equals `weightedInner M x x`. -/
theorem weightedNorm_sq_eq_weightedInner {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm M x ^ 2 = weightedInner M x x :=
  Matrix.weightedNorm_sq_of_posSemidef hM x

/-- Pointwise multiplication `(c : EReal) * g x` of an extended-real functional by `c : ℝ`. -/
def scaleEReal {n : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (c : EReal) * g x

/-- Unfolded definition of `scaleEReal`. -/
theorem scaleEReal_def {n : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaleEReal c g x = (c : EReal) * g x := by rfl

@[simp, grind =]
theorem scaleEReal_apply {n : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaleEReal c g x = (c : EReal) * g x := by rfl

/-- Variable-metric proximity operator `prox_g^M(x)`, selecting a global minimizer of
`z ↦ g z + (1 / 2) * ‖x - z‖_M ^ 2` when one exists and returning `x` otherwise. -/
def proxMetric {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ z, IsMinOn
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
      Set.univ z then h.choose else x

/-- Unfolded `dite` formula for `proxMetric`. -/
theorem proxMetric_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    proxMetric g M x = @dite (EuclideanSpace ℝ (Fin n))
      (∃ z, IsMinOn
        (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
        Set.univ z)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x) := by rfl

/-- Whenever the `M`-penalized objective admits a global minimizer, `proxMetric g M x` attains
that minimum. -/
theorem isMinOn_proxMetric_of_exists {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {M : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ∃ z, IsMinOn
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
      Set.univ z) :
    IsMinOn (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
      Set.univ (proxMetric g M x) := by
  rw [proxMetric_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- Variable-metric Moreau envelope `env_g^{M, λ}(x)`, defined as the real part of
`⨅ z, g z + (1 / (2 * λ)) * ‖x - z‖_M ^ 2`. -/
def moreauEnvMetric {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⨅ z : EuclideanSpace ℝ (Fin n),
    g z + (((1 / (2 * lam)) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal)).toReal

/-- Unfolded definition of `moreauEnvMetric`. -/
theorem moreauEnvMetric_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    moreauEnvMetric g M lam x =
      (⨅ z : EuclideanSpace ℝ (Fin n),
        g z + (((1 / (2 * lam)) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal)).toReal := by rfl

private lemma ereal_add_coe_add_coe (a : EReal) (b c : ℝ) :
    a + ((b + c : ℝ) : EReal) = a + (b : EReal) + (c : EReal) := by
  cases a using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, add_assoc]

private lemma ereal_mul_add_coe {c : ℝ} (hc : 0 < c) (a : EReal) (b : ℝ) :
    (c : EReal) * (a + (b : EReal)) = (c : EReal) * a + ((c * b : ℝ) : EReal) := by
  cases a using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe]
  | coe r => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]

private lemma ereal_coe_mul_ne_bot {c : ℝ} (hc : 0 < c) {u : EReal} (hu : u ≠ ⊥) :
    (c : EReal) * u ≠ ⊥ := by
  cases u using EReal.rec with
  | bot => exact absurd rfl hu
  | top => rw [EReal.coe_mul_top_of_pos hc]; exact ne_of_beq_false rfl
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_coe_mul_eq_top_iff {c : ℝ} (hc : 0 < c) {u : EReal} :
    (c : EReal) * u = ⊤ ↔ u = ⊤ := by
  cases u using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r => simp [← EReal.coe_mul]

private lemma ereal_coe_lt_coe_mul_iff {r c : ℝ} (hc : 0 < c) {u : EReal} :
    (r : EReal) < (c : EReal) * u ↔ ((r / c : ℝ) : EReal) < u := by
  cases u using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe s =>
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀ hc]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) (a b : EReal) :
    (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b := by
  have hinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hmul_le {r : ℝ} (hr : 0 < r) {u v : EReal} (h : u ≤ v) :
      (r : EReal) * u ≤ (r : EReal) * v := by
    cases u using EReal.rec <;> cases v using EReal.rec
    · exact le_rfl
    · simp only [EReal.coe_mul_bot_of_pos hr]; exact bot_le
    · simp only [EReal.coe_mul_bot_of_pos hr]; exact bot_le
    · exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
    · simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h) hr.le
    · simp only [EReal.coe_mul_top_of_pos hr]; exact le_top
    · exact absurd h (by simp)
    · exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
    · exact le_rfl
  constructor
  · intro h
    have h' := hmul_le hinv h
    have hcancel (u : EReal) : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * u) = u := by
      cases u using EReal.rec with
      | bot => simp only [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos hinv]
      | top => simp only [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hinv]
      | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
    rwa [hcancel, hcancel] at h'
  · exact hmul_le hc

private lemma lowerSemicontinuous_add_continuous_coe {E : Type*} [TopologicalSpace E]
    {g : E → EReal} (hbot : ∀ z, g z ≠ ⊥) (hg : LowerSemicontinuous g)
    {q : E → ℝ} (hq : Continuous q) :
    LowerSemicontinuous (fun z ↦ g z + (q z : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  cases y using EReal.rec with
  | top =>
    convert isOpen_empty using 1
    ext z; simp
  | bot =>
    convert isOpen_univ using 1
    ext z
    simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, bot_lt_iff_ne_bot]
    exact fun h ↦ (EReal.add_eq_bot_iff.mp h).elim (hbot z) (EReal.coe_ne_bot _)
  | coe r =>
    rw [isOpen_iff_mem_nhds]
    intro z₀ hz₀
    simp only [mem_preimage, mem_Ioi] at hz₀
    have hlt : ((r - q z₀ : ℝ) : EReal) < g z₀ := by
      cases hg₀ : g z₀ using EReal.rec with
      | bot => exact absurd hg₀ (hbot z₀)
      | top => exact EReal.coe_lt_top _
      | coe s =>
        rw [hg₀, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz₀
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨c, hc₁, hc₂⟩ : ∃ c : ℝ, r - q z₀ < c ∧ (c : EReal) < g z₀ := by
      cases hg₀ : g z₀ using EReal.rec with
      | bot => exact absurd hg₀ (hbot z₀)
      | top => exact ⟨r - q z₀ + 1, by linarith, EReal.coe_lt_top _⟩
      | coe s =>
        rw [hg₀, EReal.coe_lt_coe_iff] at hlt
        exact ⟨(r - q z₀ + s) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hU₁ : {z | (c : EReal) < g z} ∈ 𝓝 z₀ :=
      (hg.isOpen_preimage (c : EReal)).mem_nhds hc₂
    have hU₂ : {z | r - c < q z} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const hq).mem_nhds (show r - c < q z₀ by linarith)
    filter_upwards [hU₁, hU₂] with z hz₁ hz₂
    simp only [mem_preimage, mem_Ioi]
    calc (r : EReal) = ((c + (r - c) : ℝ) : EReal) := by congr 1; ring
      _ = (c : EReal) + ((r - c : ℝ) : EReal) := EReal.coe_add c (r - c)
      _ < g z + (q z : EReal) := EReal.add_lt_add hz₁ (EReal.coe_lt_coe_iff.mpr hz₂)

private lemma weightedNorm_sub_sq_expand {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x z : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 =
      (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2 +
        ((1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 - ⟪z, M.toEuclideanLin x⟫_ℝ) := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  rw [Matrix.weightedNorm_sq_of_posSemidef hM (x - z),
    Matrix.weightedNorm_sq_of_posSemidef hM z,
    Matrix.weightedNorm_sq_of_posSemidef hM x,
    map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    Matrix.inner_toEuclideanLin_eq_inner_transpose M x z, hsymm.eq,
    real_inner_comm (M.toEuclideanLin x) z]
  ring

private lemma posDef_smul_of_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) : (c • M).PosDef :=
  hM.smul hc

private lemma toEuclideanLin_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (c • M).toEuclideanLin = c • M.toEuclideanLin :=
  map_smul Matrix.toEuclideanLin c M

private lemma toEuclideanLin_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).toEuclideanLin = A.toEuclideanLin + B.toEuclideanLin :=
  map_add Matrix.toEuclideanLin A B

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Existence and uniqueness of the global minimizer defining `proxMetric g M x` whenever `g` is
proper and lower semicontinuous, `M` is positive definite, and `z ↦ g z + (1 / 2) * ‖z‖_M ^ 2` is
`μ`-strongly convex with `0 < μ`. -/
theorem existsUnique_isMinOn_proxMetric {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (hg : TauCeti.IsProper g)
    (hlsc : LowerSemicontinuous g) (hM : M.PosDef) (hμ : 0 < μ)
    (hstr : TauCeti.IsStrongConvexEReal μ
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2 : ℝ) : EReal)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃! z : EuclideanSpace ℝ (Fin n), IsMinOn
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
      Set.univ z := by
  set q : EuclideanSpace ℝ (Fin n) → EReal :=
    fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2 : ℝ) : EReal)
  have hq_prop : VariationalAnalysis.IsProperPotential q := by
    rw [VariationalAnalysis.isProperPotential_iff]
    refine ⟨fun z ↦ ?_, ?_⟩
    · exact fun h ↦ (EReal.add_eq_bot_iff.mp h).elim (hg.ne_bot z) (EReal.coe_ne_bot _)
    · obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top
      exact ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩
  have hq_lsc : LowerSemicontinuous q := by
    have hcont : Continuous (fun z ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2) := by
      simp_rw [Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef]
      exact continuous_const.mul
        (continuous_id.inner M.toEuclideanLin.toContinuousLinearMap.continuous)
    exact lowerSemicontinuous_add_continuous_coe hg.ne_bot hlsc hcont
  have hq_sc : VariationalAnalysis.IsStronglyConvexWith μ q :=
    (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hq_prop.ne_bot).mpr hstr.2
  have hq_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | q p.1 ≤ p.2} :=
    hq_sc.convex_epigraph hμ.le
  set w := M.toEuclideanLin x
  obtain ⟨zStar, hzStar, -⟩ :=
    VariationalAnalysis.existsUnique_mem_of_isMaximalMonotone_isSetStronglyMonotone
      (MonotoneOperator.isMaximalMonotone_subdifferential hq_prop hq_conv hq_lsc) hμ
      hq_sc.isSetStronglyMonotone_subdifferential w
  have hz_top : q zStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hzStar
  have hobj_eq (z : EuclideanSpace ℝ (Fin n)) :
      g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal) =
        q z + (((1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 - ⟪z, w⟫_ℝ : ℝ) : EReal) := by
    rw [weightedNorm_sub_sq_expand hM.posSemidef x z, ereal_add_coe_add_coe]
  have hbound (y : EuclideanSpace ℝ (Fin n)) (hy : q y ≠ ⊤) :
      (q zStar).toReal + ((1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 - ⟪zStar, w⟫_ℝ) +
        (μ / 2) * ‖y - zStar‖ ^ 2 ≤
        (q y).toReal + ((1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 - ⟪y, w⟫_ℝ) := by
    have hsub :=
      TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hstr hzStar hy
    rw [inner_sub_left] at hsub
    linarith
  have hmin : IsMinOn
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
      Set.univ zStar := by
    rw [isMinOn_univ_iff]
    intro y
    rw [hobj_eq zStar, hobj_eq y]
    rcases eq_or_ne (q y) ⊤ with hy | hy
    · rw [hy, EReal.top_add_coe]; exact le_top
    · rw [← EReal.coe_toReal hz_top (hq_prop.ne_bot zStar),
        ← EReal.coe_toReal hy (hq_prop.ne_bot y), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith [hbound y hy, (by positivity : 0 ≤ (μ / 2) * ‖y - zStar‖ ^ 2)]
  refine ⟨zStar, hmin, fun y hy ↦ ?_⟩
  have hle := isMinOn_univ_iff.mp hy zStar
  rw [hobj_eq y, hobj_eq zStar] at hle
  have hy_top : q y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe, top_le_iff] at hle
    exact EReal.add_ne_top hz_top (EReal.coe_ne_top _) hle
  rw [← EReal.coe_toReal hy_top (hq_prop.ne_bot y),
    ← EReal.coe_toReal hz_top (hq_prop.ne_bot zStar), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  have hsq : ‖y - zStar‖ ^ 2 ≤ 0 := by nlinarith [hbound y hy_top]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (y - zStar)])
    (norm_nonneg _)))

/-- Under strong convexity of `z ↦ g z + (1 / 2) * ‖z‖_M ^ 2`, `p = proxMetric g M x` if and only
if `p` globally minimizes `z ↦ g z + (1 / 2) * ‖x - z‖_M ^ 2`. -/
theorem eq_proxMetric_iff_isMinOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (hg : TauCeti.IsProper g)
    (hlsc : LowerSemicontinuous g) (hM : M.PosDef) (hμ : 0 < μ)
    (hstr : TauCeti.IsStrongConvexEReal μ
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2 : ℝ) : EReal)))
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = proxMetric g M x ↔ IsMinOn
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
      Set.univ p := by
  have hex := existsUnique_isMinOn_proxMetric hg hlsc hM hμ hstr x
  have hprox := isMinOn_proxMetric_of_exists hex.exists
  exact ⟨fun hp ↦ hp ▸ hprox, fun hp ↦ hex.unique hp hprox⟩

/-- Bridge from `proxMetric g M x` to `TauCeti.variableMetricProx M g x` for every `g`, `M`, `x`. -/
theorem proxMetric_eq_variableMetricProx {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    proxMetric g M x = TauCeti.variableMetricProx M g x := by
  classical
  have hmem (z : EuclideanSpace ℝ (Fin n)) :
      IsMinOn
          (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
          Set.univ z ↔ z ∈ TauCeti.variableMetricProxSet M g x := by
    simp only [isMinOn_univ_iff, TauCeti.mem_variableMetricProxSet_iff,
      TauCeti.variableMetricProxObj_def]
    refine forall_congr' fun w ↦ ?_
    rw [← neg_sub z x, ← neg_sub w x, Matrix.weightedNorm_neg, Matrix.weightedNorm_neg]
  have hpred :
      (fun z ↦ IsMinOn
        (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
        Set.univ z) = fun z ↦ z ∈ TauCeti.variableMetricProxSet M g x :=
    funext fun z ↦ propext (hmem z)
  have hdite (p q : EuclideanSpace ℝ (Fin n) → Prop) (hpq : p = q) :
      (@dite (EuclideanSpace ℝ (Fin n)) (∃ z, p z) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x)) =
      (@dite (EuclideanSpace ℝ (Fin n)) (∃ z, q z) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x)) := by
    cases hpq; rfl
  rw [proxMetric_def, TauCeti.variableMetricProx_def]
  exact hdite _ _ hpred

/-- Scaling invariance: for `0 < lam` and positive semidefinite `M`,
`proxMetric (scaleEReal lam g) M x = proxMetric g (lam⁻¹ • M) x`. -/
theorem proxMetric_scaleEReal_eq_proxMetric_inv_smul {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EReal) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    proxMetric (scaleEReal lam g) M x = proxMetric g (lam⁻¹ • M) x := by
  have hM' : (lam⁻¹ • M).PosSemidef := hM.smul (inv_nonneg.mpr hlam.le)
  have hpen (z : EuclideanSpace ℝ (Fin n)) :
      scaleEReal lam g z + (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal) =
        (lam : EReal) * (g z +
          (((1 / 2 : ℝ) * Matrix.weightedNorm (lam⁻¹ • M) (x - z) ^ 2 : ℝ) : EReal)) := by
    rw [scaleEReal_def, ereal_mul_add_coe hlam]
    congr 2
    rw [Matrix.weightedNorm_sq_of_posSemidef hM, Matrix.weightedNorm_sq_of_posSemidef hM',
      toEuclideanLin_smul, LinearMap.smul_apply, real_inner_smul_right]
    field_simp [hlam.ne']
  have hpred :
      (fun z ↦ IsMinOn (fun z ↦ scaleEReal lam g z +
        (((1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal)) Set.univ z) =
      (fun z ↦ IsMinOn (fun z ↦ g z +
        (((1 / 2 : ℝ) * Matrix.weightedNorm (lam⁻¹ • M) (x - z) ^ 2 : ℝ) : EReal))
        Set.univ z) := by
    ext z
    simp only [isMinOn_univ_iff, hpen, ereal_coe_mul_le_iff hlam]
  rw [proxMetric_def, proxMetric_def, hpred]

/-- Unit-metric bridge: for proper convex `g`, `proxMetric g 1 x = TauCeti.proximalMap g 1 x`. -/
theorem proxMetric_one_eq_proximalMap_one {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ p.2})
    (x : EuclideanSpace ℝ (Fin n)) :
    proxMetric g 1 x = TauCeti.proximalMap g 1 x := by
  rw [proxMetric_eq_variableMetricProx, TauCeti.variableMetricProx_one_eq_proximalMap hg hconv]

/-- Step-scaled unit-metric bridge: for proper lower semicontinuous convex `φ` and `0 < α`,
`proxMetric (scaleEReal α φ) 1 x = TauCeti.proximalMap φ α x`. -/
theorem proxMetric_scaleEReal_one_eq_proximalMap {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxMetric (scaleEReal (α : ℝ) φ) 1 x = TauCeti.proximalMap φ α x := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hpen (z : EuclideanSpace ℝ (Fin n)) :
      scaleEReal (α : ℝ) φ z +
        (((1 / 2 : ℝ) * Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (x - z) ^ 2 : ℝ) :
          EReal) =
        ((α : ℝ) : EReal) * (φ z + ((edist x z ^ 2 / (2 * α) : ℝ≥0∞) : EReal)) := by
    rw [Matrix.weightedNorm_one, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm,
      scaleEReal_def, ereal_mul_add_coe hα']
    congr 2; field_simp [hα'.ne']
  have hmin_iff (z : EuclideanSpace ℝ (Fin n)) :
      IsMinOn (fun z ↦ scaleEReal (α : ℝ) φ z +
        (((1 / 2 : ℝ) * Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (x - z) ^ 2 : ℝ) :
          EReal)) Set.univ z ↔ z ∈ TauCeti.moreauYosidaResolvent φ α x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    simp only [hpen, ereal_coe_mul_le_iff hα']
  have hp_mem : TauCeti.proximalMap φ α x ∈ TauCeti.moreauYosidaResolvent φ α x :=
    TauCeti.proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hα x
  have hex : ∃ z, IsMinOn (fun z ↦ scaleEReal (α : ℝ) φ z +
      (((1 / 2 : ℝ) * Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (x - z) ^ 2 : ℝ) :
        EReal)) Set.univ z := ⟨_, (hmin_iff _).mpr hp_mem⟩
  have hprox_mem := (hmin_iff _).mp (isMinOn_proxMetric_of_exists hex)
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hα).mpr hprox_mem

/-- Attainment of `moreauEnvMetric g M lam x` at `proxMetric g (lam⁻¹ • M) x` under strong
convexity of `z ↦ g z + (1 / (2 * lam)) * ‖z‖_M ^ 2`. -/
theorem moreauEnvMetric_eq_at_proxMetric {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {M : Matrix (Fin n) (Fin n) ℝ} {lam μ : ℝ} (hg : TauCeti.IsProper g)
    (hlsc : LowerSemicontinuous g) (hM : M.PosDef) (hlam : 0 < lam) (hμ : 0 < μ)
    (hstr : TauCeti.IsStrongConvexEReal μ
      (fun z ↦ g z + (((1 / (2 * lam)) * Matrix.weightedNorm M z ^ 2 : ℝ) : EReal)))
    (x : EuclideanSpace ℝ (Fin n)) :
    moreauEnvMetric g M lam x =
      (g (proxMetric g (lam⁻¹ • M) x)).toReal +
        (1 / (2 * lam)) * Matrix.weightedNorm M (x - proxMetric g (lam⁻¹ • M) x) ^ 2 := by
  have hM' : (lam⁻¹ • M).PosDef := posDef_smul_of_pos hM (inv_pos.mpr hlam)
  have hpen (w : EuclideanSpace ℝ (Fin n)) :
      (1 / 2 : ℝ) * Matrix.weightedNorm (lam⁻¹ • M) w ^ 2 =
        (1 / (2 * lam)) * Matrix.weightedNorm M w ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM'.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef,
      toEuclideanLin_smul, LinearMap.smul_apply, real_inner_smul_right]
    field_simp [hlam.ne']
  have hstr' : TauCeti.IsStrongConvexEReal μ
      (fun z ↦ g z + (((1 / 2 : ℝ) * Matrix.weightedNorm (lam⁻¹ • M) z ^ 2 : ℝ) : EReal)) := by
    simpa only [hpen] using hstr
  set p := proxMetric g (lam⁻¹ • M) x
  have hp_min : IsMinOn
      (fun z ↦ g z + (((1 / (2 * lam)) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal))
      Set.univ p := by
    simpa only [hpen] using
      (eq_proxMetric_iff_isMinOn hg hlsc hM' hμ hstr' (x := x) (p := p)).mp rfl
  have hiInf : (⨅ z : EuclideanSpace ℝ (Fin n),
      g z + (((1 / (2 * lam)) * Matrix.weightedNorm M (x - z) ^ 2 : ℝ) : EReal)) =
      g p + (((1 / (2 * lam)) * Matrix.weightedNorm M (x - p) ^ 2 : ℝ) : EReal) :=
    le_antisymm (iInf_le _ p) (le_iInf (isMinOn_univ_iff.mp hp_min))
  obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top
  have hp_top : g p ≠ ⊤ := by
    intro htop
    have hle := isMinOn_univ_iff.mp hp_min z₀
    rw [htop, EReal.top_add_coe, top_le_iff] at hle
    exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _) hle
  rw [moreauEnvMetric_def, hiInf, ← EReal.coe_toReal hp_top (hg.ne_bot p), ← EReal.coe_add]
  simp only [EReal.toReal_coe]

/-- Unit-metric bridge for `moreauEnvMetric`: when `M = 1` and `lam = α` (`0 < α`),
`moreauEnvMetric φ 1 α x = TauCeti.moreauEnvelope φ α x`. -/
theorem moreauEnvMetric_one_coe_eq_moreauEnvelope {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EReal) {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin n)) :
    moreauEnvMetric φ 1 (α : ℝ) x = TauCeti.moreauEnvelope φ α x := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  rw [moreauEnvMetric_def, TauCeti.moreauEnvelope_def, TauCeti.moreauYosida_eq_iInf]
  congr 1; refine iInf_congr fun z ↦ ?_
  rw [Matrix.weightedNorm_one, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm]
  congr 2; ring

/-- Unit-step bridge: `moreauEnvMetric g 1 1 x = TauCeti.moreauEnvelope g 1 x`. -/
theorem moreauEnvMetric_one_one_eq_moreauEnvelope {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    moreauEnvMetric g 1 1 x = TauCeti.moreauEnvelope g 1 x := by
  simpa using moreauEnvMetric_one_coe_eq_moreauEnvelope g zero_lt_one x

/-- Scaled Moreau envelope bridge: for proper lower semicontinuous convex `φ` and `0 < α`,
`moreauEnvMetric (scaleEReal α φ) 1 1 z = α * TauCeti.moreauEnvelope φ α z`. -/
theorem moreauEnvMetric_scaleEReal_one_one_eq_mul_moreauEnvelope {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1 z =
      (α : ℝ) * TauCeti.moreauEnvelope φ α z := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  set p := TauCeti.proximalMap φ α z
  have hp_mem := TauCeti.proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc hα z
  have hp_top := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hα z
  have hpen (y : EuclideanSpace ℝ (Fin n)) :
      scaleEReal (α : ℝ) φ y +
        (((1 / (2 * (1 : ℝ))) * Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (z - y) ^ 2 :
          ℝ) : EReal) =
        ((α : ℝ) : EReal) * (φ y + ((edist z y ^ 2 / (2 * α) : ℝ≥0∞) : EReal)) := by
    rw [Matrix.weightedNorm_one, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm,
      scaleEReal_def, ereal_mul_add_coe hα']
    congr 2; field_simp [hα'.ne']
  have hiInf : (⨅ y : EuclideanSpace ℝ (Fin n),
      scaleEReal (α : ℝ) φ y +
        (((1 / (2 * (1 : ℝ))) * Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (z - y) ^ 2 :
          ℝ) : EReal)) =
      ((α : ℝ) : EReal) * (φ p + ((edist z p ^ 2 / (2 * α) : ℝ≥0∞) : EReal)) := by
    refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
    · simpa only [hpen] using iInf_le
        (fun y ↦ ((α : ℝ) : EReal) * (φ y + ((edist z y ^ 2 / (2 * α) : ℝ≥0∞) : EReal))) p
    · rw [hpen, ereal_coe_mul_le_iff hα']
      exact (TauCeti.mem_moreauYosidaResolvent_iff.1 hp_mem).2 y (edist_ne_top z y)
  rw [moreauEnvMetric_def, hiInf, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm,
    ← EReal.coe_toReal hp_top (hφ.ne_bot p), ← EReal.coe_add, ← EReal.coe_mul, EReal.toReal_coe,
    TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hα z]

/-- Subdifferential optimality characterization of `proxMetric g (1 + M) x` for proper closed
convex `g` and positive semidefinite `M`:
`p = proxMetric g (1 + M) x ↔ (x - p) - M (p - x) ∈ ∂g(p)`. -/
theorem eq_proxMetric_one_add_iff_mem_subdifferential {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {M : Matrix (Fin n) (Fin n) ℝ}
    (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) (hM : M.PosSemidef)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = proxMetric g (1 + M) x ↔
      (x - p) - M.toEuclideanLin (p - x) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g p := by
  have hPD : (1 + M).PosDef := Matrix.PosDef.add_posSemidef Matrix.PosDef.one hM
  rw [proxMetric_eq_variableMetricProx,
    TauCeti.eq_variableMetricProx_iff_mem_subdifferential hPD hg hconv hlsc]
  have hlin : (1 + M).toEuclideanLin (x - p) = (x - p) - M.toEuclideanLin (p - x) := by
    rw [toEuclideanLin_add, LinearMap.add_apply, toEuclideanLin_one_apply,
      ← neg_sub p x, map_neg]
    abel
  rw [hlin]

/-- Implicit proximal-gradient characterization for weakly convex composite objectives: if `f` is
differentiable with gradient `gradF`, `M` is positive semidefinite such that
`z ↦ f z + (1 / 2) * ‖z‖_M ^ 2` is convex, `φ` is proper closed convex, and `0 < α`, then
`p = proxMetric (scaleEReal α (f + φ)) (1 + α • M) x` iff
`p = proximalMap φ α (x - α • gradF p - α • M (p - x))`. -/
theorem eq_proxMetric_composite_iff_eq_proximalMap {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {M : Matrix (Fin n) (Fin n) ℝ}
    {α : ℝ≥0} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (gradF z)) z) (hM : M.PosSemidef)
    (hwc : ConvexOn ℝ Set.univ (fun z ↦ f z + (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2))
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hα : 0 < α)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = proxMetric (scaleEReal (α : ℝ) (fun z ↦ (f z : EReal) + φ z)) (1 + (α : ℝ) • M) x ↔
      p = TauCeti.proximalMap φ α
        (x - (α : ℝ) • gradF p - (α : ℝ) • M.toEuclideanLin (p - x)) := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  set fx : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ f z + (1 / 2 : ℝ) * Matrix.weightedNorm M (x - z) ^ 2
  have hfx_eq (z : EuclideanSpace ℝ (Fin n)) :
      fx z = (f z + (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2) +
        ((1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 - ⟪z, M.toEuclideanLin x⟫_ℝ) := by
    simp only [fx, weightedNorm_sub_sq_expand hM x z, add_assoc]
  have hfx_conv : ConvexOn ℝ Set.univ fx := by
    have haff : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 - ⟪z, M.toEuclideanLin x⟫_ℝ) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [smul_eq_mul]
      linarith [show (a + b) * ((1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2) =
        (1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 by rw [hab, one_mul]]
    have heq_fun : fx = (fun z ↦ f z + (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2) +
        (fun z ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M x ^ 2 - ⟪z, M.toEuclideanLin x⟫_ℝ) := by
      ext z; exact hfx_eq z
    rw [heq_fun]
    exact hwc.add haff
  have hfx_deriv (z : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt fx (innerSL ℝ (gradF z + M.toEuclideanLin (z - x))) z := by
    have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * Matrix.weightedNorm M (x - w) ^ 2)
        (innerSL ℝ (M.toEuclideanLin (z - x))) z := by
      let L := M.toEuclideanLin.toContinuousLinearMap
      have h1 : HasFDerivAt (fun w ↦ ⟪w, L w⟫_ℝ)
          ((innerSL ℝ (L z)) + ((innerSL ℝ z).comp L)) z := by
        have hid := ((hasFDerivAt_id z).inner (𝕜 := ℝ) L.hasFDerivAt)
        refine hid.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, add_apply,
          innerSL_apply_apply]
        rw [real_inner_comm (L z) v, add_comm]
      have hlin : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ⟪x, L x⟫_ℝ - ⟪w, L x⟫_ℝ)
          (-(innerSL ℝ (L x))) z := by
        have hinner : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, L x⟫_ℝ)
            (innerSL ℝ (L x)) z :=
          ((innerSL ℝ (L x)).hasFDerivAt).congr_of_eventuallyEq
            (.of_forall fun w ↦ real_inner_comm (L x) w)
        exact ((hasFDerivAt_const ((1 / 2 : ℝ) * ⟪x, L x⟫_ℝ) z).sub hinner).congr_fderiv
          (by ext v; simp)
      have hsum := (h1.const_mul (1 / 2 : ℝ)).add hlin
      have hfun : (fun w ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M (x - w) ^ 2) =
          (fun y ↦ (1 / 2 : ℝ) * ⟪y, L y⟫_ℝ) +
            fun w ↦ (1 / 2 : ℝ) * ⟪x, L x⟫_ℝ - ⟪w, L x⟫_ℝ := by
        ext w
        simpa [L, Matrix.weightedNorm_sq_of_posSemidef hM] using weightedNorm_sub_sq_expand hM x w
      have hderiv_eq : (1 / 2 : ℝ) • ((innerSL ℝ (L z)) + ((innerSL ℝ z).comp L)) +
          (-(innerSL ℝ (L x))) = innerSL ℝ (M.toEuclideanLin (z - x)) := by
        ext v
        simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
        have hsymv : ⟪z, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin z, v⟫_ℝ := by
          rw [Matrix.inner_toEuclideanLin_eq_inner_transpose M z v, hsymm.eq,
            real_inner_comm v (M.toEuclideanLin z)]
        rw [hsymv, map_sub, inner_sub_left]
        ring
      exact (hsum.congr_of_eventuallyEq (.of_forall fun w ↦ congrFun hfun w)).congr_fderiv
        hderiv_eq
    exact ((hf z).add hquad).congr_fderiv (by rw [map_add (innerSL ℝ)])
  have hPD : (1 + (α : ℝ) • M).PosDef :=
    Matrix.PosDef.add_posSemidef Matrix.PosDef.one (hM.smul hα'.le)
  have hscale_prop : TauCeti.IsProper (scaleEReal (α : ℝ) (fun z ↦ (f z : EReal) + φ z)) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun z ↦ ?_, ?_⟩
    · rw [scaleEReal_apply]
      exact ereal_coe_mul_ne_bot hα' fun h ↦
        hφ.ne_bot z ((EReal.add_eq_bot_iff.mp h).resolve_left (EReal.coe_ne_bot _))
    · obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
      exact ⟨z₀, by
        rw [scaleEReal_apply, ← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), ← EReal.coe_add,
          ← EReal.coe_mul]
        exact EReal.coe_ne_top _⟩
  have hpen_eq (z : EuclideanSpace ℝ (Fin n)) :
      scaleEReal (α : ℝ) (fun w ↦ (f w : EReal) + φ w) z +
          (((1 / 2 : ℝ) * Matrix.weightedNorm (1 + (α : ℝ) • M) (x - z) ^ 2 : ℝ) : EReal) =
        ((α : ℝ) : EReal) * ((((fx z : ℝ) : EReal) + φ z) +
          (((1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - z‖ ^ 2 : ℝ) : EReal)) := by
    have hwn : Matrix.weightedNorm (1 + (α : ℝ) • M) (x - z) ^ 2 =
        ‖x - z‖ ^ 2 + (α : ℝ) * Matrix.weightedNorm M (x - z) ^ 2 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hPD.posSemidef, toEuclideanLin_add,
        LinearMap.add_apply, toEuclideanLin_one_apply, toEuclideanLin_smul,
        LinearMap.smul_apply, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_smul_right, Matrix.weightedNorm_sq_of_posSemidef hM]
    rw [scaleEReal_apply, hwn]
    cases hφz : φ z using EReal.rec with
    | bot => exact absurd hφz (hφ.ne_bot z)
    | top =>
      rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hα', EReal.top_add_coe, EReal.coe_add_top,
        EReal.top_add_coe, EReal.coe_mul_top_of_pos hα']
    | coe s =>
      simp only [fx, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      field_simp [hα'.ne']
      ring
  have hobj_equiv (z : EuclideanSpace ℝ (Fin n)) :
      IsMinOn (fun w ↦ scaleEReal (α : ℝ) (fun u ↦ (f u : EReal) + φ u) w +
          (((1 / 2 : ℝ) * Matrix.weightedNorm (1 + (α : ℝ) • M) (x - w) ^ 2 : ℝ) : EReal))
        Set.univ z ↔
      IsMinOn (fun w ↦ ((fx w : EReal) + φ w) +
          (((1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - w‖ ^ 2 : ℝ) : EReal)) Set.univ z := by
    simp only [isMinOn_univ_iff, hpen_eq, ereal_coe_mul_le_iff hα']
  have hleft_strong : TauCeti.IsStrongConvexEReal 1
      (fun w ↦ scaleEReal (α : ℝ) (fun u ↦ (f u : EReal) + φ u) w +
        (((1 / 2 : ℝ) * Matrix.weightedNorm (1 + (α : ℝ) • M) w ^ 2 : ℝ) : EReal)) := by
    refine ⟨fun w ↦ ?_, ?_⟩
    · dsimp only
      rw [scaleEReal_apply]
      intro hbot
      rcases EReal.add_eq_bot_iff.mp hbot with hm | hm
      · exact ereal_coe_mul_ne_bot hα' (fun h ↦
          hφ.ne_bot w ((EReal.add_eq_bot_iff.mp h).resolve_left (EReal.coe_ne_bot _))) hm
      · exact EReal.coe_ne_bot _ hm
    · set domφ := {w : EuclideanSpace ℝ (Fin n) | φ w ≠ ⊤}
      have hdom : {w | scaleEReal (α : ℝ) (fun u ↦ (f u : EReal) + φ u) w +
          (((1 / 2 : ℝ) * Matrix.weightedNorm (1 + (α : ℝ) • M) w ^ 2 : ℝ) : EReal) ≠ ⊤} =
          domφ := by
        ext w
        simp only [Set.mem_ofPred_eq, scaleEReal_apply, ne_eq]
        cases hφw : φ w using EReal.rec with
        | bot => exact absurd hφw (hφ.ne_bot w)
        | top =>
          rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hα', EReal.top_add_coe]
          simp [domφ, hφw]
        | coe s =>
          simp only [← EReal.coe_add, ← EReal.coe_mul]
          constructor
          · intro _; simp [domφ, hφw]
          · intro _; exact EReal.coe_ne_top _
      have hdom_conv : Convex ℝ domφ := TauCeti.convex_setOf_ne_top hconv
      rw [hdom]
      have hφ_conv : ConvexOn ℝ domφ (fun w ↦ (φ w).toReal) :=
        TauCeti.convexOn_toReal hconv hφ.ne_bot
      have hbase_conv : ConvexOn ℝ domφ
          (fun w ↦ (α : ℝ) * (f w + (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2) +
            (α : ℝ) * (φ w).toReal) :=
        ((hwc.subset (subset_univ _) hdom_conv).smul hα'.le).add (hφ_conv.smul hα'.le)
      have hsum_sc : StrongConvexOn domφ 1
          (fun w ↦ (α : ℝ) * (f w + (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2) +
            (α : ℝ) * (φ w).toReal + (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
        rw [strongConvexOn_iff_convex]
        refine ⟨hdom_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
        simpa [sub_eq_add_neg, add_sub_cancel_right] using hbase_conv.2 hu hv ha hb hab
      refine ⟨hsum_sc.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
      have hsc := hsum_sc.2 hu hv ha hb hab
      have hval (w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ domφ) :
          (scaleEReal (α : ℝ) (fun u ↦ (f u : EReal) + φ u) w +
            (((1 / 2 : ℝ) * Matrix.weightedNorm (1 + (α : ℝ) • M) w ^ 2 : ℝ) : EReal)).toReal =
            (α : ℝ) * (f w + (1 / 2 : ℝ) * Matrix.weightedNorm M w ^ 2) +
              (α : ℝ) * (φ w).toReal + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
        have hwn : Matrix.weightedNorm (1 + (α : ℝ) • M) w ^ 2 =
            ‖w‖ ^ 2 + (α : ℝ) * Matrix.weightedNorm M w ^ 2 := by
          rw [Matrix.weightedNorm_sq_of_posSemidef hPD.posSemidef, toEuclideanLin_add,
            LinearMap.add_apply, toEuclideanLin_one_apply, toEuclideanLin_smul,
            LinearMap.smul_apply, inner_add_right, real_inner_self_eq_norm_sq,
            real_inner_smul_right, Matrix.weightedNorm_sq_of_posSemidef hM]
        rw [scaleEReal_apply, ← EReal.coe_toReal hw (hφ.ne_bot w), ← EReal.coe_add, ← EReal.coe_mul,
          ← EReal.coe_add]
        simp only [EReal.toReal_coe, hwn]
        ring
      dsimp only
      rw [hval _ (hsum_sc.1 hu hv ha hb hab), hval u hu, hval v hv]
      exact hsc
  have hleft_lsc :
      LowerSemicontinuous (scaleEReal (α : ℝ) (fun z ↦ (f z : EReal) + φ z)) := by
    have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt
    have h_eq : scaleEReal (α : ℝ) (fun z ↦ (f z : EReal) + φ z) =
        fun z ↦ ((α : ℝ) : EReal) * φ z + (((α : ℝ) * f z : ℝ) : EReal) := by
      ext z
      rw [scaleEReal_apply]
      cases hφz : φ z using EReal.rec with
      | bot => exact absurd hφz (hφ.ne_bot z)
      | top => rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hα', EReal.top_add_coe]
      | coe s => simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring
    rw [h_eq]
    refine lowerSemicontinuous_add_continuous_coe
      (fun z ↦ ereal_coe_mul_ne_bot hα' (hφ.ne_bot z)) ?_ (continuous_const.mul hcont_f)
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    cases y using EReal.rec with
    | top =>
      convert isOpen_empty using 1; ext z; simp
    | bot =>
      convert isOpen_univ using 1; ext z
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, bot_lt_iff_ne_bot]
      exact ereal_coe_mul_ne_bot hα' (hφ.ne_bot z)
    | coe r =>
      have heq_set : (fun z ↦ ((α : ℝ) : EReal) * φ z) ⁻¹' Ioi (r : EReal) =
          φ ⁻¹' Ioi ((r / (α : ℝ) : ℝ) : EReal) := by
        ext z
        simp only [mem_preimage, mem_Ioi]
        exact ereal_coe_lt_coe_mul_iff hα'
      rw [heq_set]
      exact hlsc.isOpen_preimage ((r / (α : ℝ) : ℝ) : EReal)
  have hmin_iff_prox : p = proxMetric (scaleEReal (α : ℝ) (fun z ↦ (f z : EReal) + φ z))
      (1 + (α : ℝ) • M) x ↔
      IsMinOn (fun w ↦ ((fx w : EReal) + φ w) +
        (((1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - w‖ ^ 2 : ℝ) : EReal)) Set.univ p := by
    rw [eq_proxMetric_iff_isMinOn hscale_prop hleft_lsc hPD zero_lt_one hleft_strong, hobj_equiv]
  have hmin_iff_fermat : IsMinOn (fun w ↦ ((fx w : EReal) + φ w) +
        (((1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - w‖ ^ 2 : ℝ) : EReal)) Set.univ p ↔
      p = TauCeti.proximalMap φ α
        (x - (α : ℝ) • gradF p - (α : ℝ) • M.toEuclideanLin (p - x)) := by
    have hnorm_deriv (w : EuclideanSpace ℝ (Fin n)) :
        HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦
          fx u + (1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - u‖ ^ 2)
          (innerSL ℝ (gradF w + M.toEuclideanLin (w - x) + (α : ℝ)⁻¹ • (w - x))) w := by
      have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - u‖ ^ 2)
          (innerSL ℝ ((α : ℝ)⁻¹ • (w - x))) w := by
        have hbase : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u - x‖ ^ 2)
            ((2 : ℝ) • innerSL ℝ (w - x)) w := by
          have hid := ((hasFDerivAt_id w).sub_const x).norm_sq
          refine hid.congr_fderiv ?_
          ext v
          simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
            innerSL_apply_apply, id_eq, smul_eq_mul]
          norm_num
        have hmul := hbase.const_mul ((1 / 2 : ℝ) * (α : ℝ)⁻¹)
        have heq_f : (fun u : EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖u - x‖ ^ 2) =
            fun u ↦ (1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - u‖ ^ 2 := by
          ext u; rw [norm_sub_rev]
        have heq_d : ((1 / 2 : ℝ) * (α : ℝ)⁻¹) • ((2 : ℝ) • innerSL ℝ (w - x)) =
            innerSL ℝ ((α : ℝ)⁻¹ • (w - x)) := by
          ext v
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
          ring
        exact (hmul.congr_of_eventuallyEq (.of_forall fun u ↦ (congrFun heq_f u).symm)).congr_fderiv
          heq_d
      exact ((hfx_deriv w).add hsq).congr_fderiv (by
        ext v; simp only [add_apply, innerSL_apply_apply, inner_add_left])
    have hsum_conv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦
        fx u + (1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - u‖ ^ 2) := by
      have hnorm_conv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - u‖ ^ 2) := by
        have h1 : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * ‖x - u‖ ^ 2) := by
          have hsq := (TauCeti.convexOn_half_mul_norm_sq
            (H := EuclideanSpace ℝ (Fin n)) zero_le_one).comp_affineMap
            (AffineMap.id ℝ _ - AffineMap.const ℝ _ x)
          refine hsq.congr fun u _ ↦ ?_
          simp [norm_sub_rev]
        have hsm := h1.smul (inv_nonneg.mpr hα'.le)
        refine hsm.congr fun u _ ↦ ?_
        dsimp only [Pi.smul_apply, smul_eq_mul]; ring
      exact hfx_conv.add hnorm_conv
    have hobj_rw (w : EuclideanSpace ℝ (Fin n)) :
        ((fx w : EReal) + φ w) + (((1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - w‖ ^ 2 : ℝ) : EReal) =
          TauCeti.erealCompositeObj
            (fun u ↦ fx u + (1 / 2 : ℝ) * (α : ℝ)⁻¹ * ‖x - u‖ ^ 2) φ w := by
      rw [TauCeti.erealCompositeObj_def]
      cases hφw : φ w using EReal.rec with
      | bot => exact absurd hφw (hφ.ne_bot w)
      | top => rw [EReal.coe_add_top, EReal.top_add_coe, EReal.coe_add_top]
      | coe s => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    simp only [isMinOn_univ_iff, hobj_rw]
    rw [← TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hφ hconv hsum_conv
      hnorm_deriv p]
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hα,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hα]
    have hsub_eq :
        -(gradF p + M.toEuclideanLin (p - x) + (α : ℝ)⁻¹ • (p - x)) =
          (α : ℝ)⁻¹ • ((x - (α : ℝ) • gradF p - (α : ℝ) • M.toEuclideanLin (p - x)) - p) := by
      ext i
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hα'.ne']
      ring
    rw [hsub_eq]
  exact hmin_iff_prox.trans hmin_iff_fermat

/-- Firm nonexpansiveness of the unit-metric proximity operator `proxMetric φ 1` for proper
closed convex `φ`:
`‖proxMetric φ 1 x - proxMetric φ 1 y‖ ^ 2 ≤ ⟪proxMetric φ 1 x - proxMetric φ 1 y, x - y⟫`. -/
theorem norm_proxMetric_one_sub_sq_le_inner {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖proxMetric φ 1 x - proxMetric φ 1 y‖ ^ 2 ≤
      ⟪proxMetric φ 1 x - proxMetric φ 1 y, x - y⟫_ℝ := by
  rw [proxMetric_one_eq_proximalMap_one hφ hconv, proxMetric_one_eq_proximalMap_one hφ hconv]
  exact TauCeti.norm_proximalMap_sub_sq_le_inner hφ hconv hlsc zero_lt_one x y

/-- Global `1`-Lipschitz continuity (nonexpansiveness) of `proxMetric φ 1`. -/
theorem lipschitzWith_proxMetric_one {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) :
    LipschitzWith 1 (proxMetric φ 1) := by
  have heq : proxMetric φ 1 = TauCeti.proximalMap φ 1 :=
    funext (proxMetric_one_eq_proximalMap_one hφ hconv)
  rw [heq]
  exact TauCeti.lipschitzWith_proximalMap hφ hconv hlsc zero_lt_one

/-- Fréchet gradient of the unit-metric Moreau envelope `moreauEnvMetric g 1 1` for proper
closed convex `g`: `∇ (moreauEnvMetric g 1 1) x = x - proxMetric g 1 x`. -/
theorem hasGradientAt_moreauEnvMetric_one_one {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (moreauEnvMetric g 1 1) (x - proxMetric g 1 x) x := by
  have heq_env : moreauEnvMetric g 1 1 = TauCeti.moreauEnvelope g 1 :=
    funext (moreauEnvMetric_one_one_eq_moreauEnvelope g)
  rw [heq_env, proxMetric_one_eq_proximalMap_one hg hconv]
  simpa using TauCeti.hasGradientAt_moreauEnvelope hg hconv hlsc zero_lt_one x

/-- Gradient formula `∇ (moreauEnvMetric g 1 1) x = x - proxMetric g 1 x`. -/
theorem gradient_moreauEnvMetric_one_one {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (moreauEnvMetric g 1 1) x = x - proxMetric g 1 x :=
  (hasGradientAt_moreauEnvMetric_one_one hg hconv hlsc x).gradient

/-- Fréchet gradient of `moreauEnvMetric (scaleEReal α φ) 1 1`:
`∇ (moreauEnvMetric (scaleEReal α φ) 1 1) z = z - proximalMap φ α z`. -/
theorem hasGradientAt_moreauEnvMetric_scaleEReal {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1)
      (z - TauCeti.proximalMap φ α z) z := by
  have heq : moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1 =
      fun u ↦ (α : ℝ) * TauCeti.moreauEnvelope φ α u :=
    funext (moreauEnvMetric_scaleEReal_one_one_eq_mul_moreauEnvelope hφ hconv hlsc hα)
  rw [heq]
  have hgrad := ((TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc hα z).hasFDerivAt.const_mul
    (α : ℝ)).hasGradientAt
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad ⊢
  refine hgrad.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply, real_inner_smul_left]
  field_simp [hα'.ne']

/-- Moreau's primal-dual envelope identity at scale `α > 0`:
`(1 / 2) * ‖z‖ ^ 2 - env_{α φ}^{1, 1}(z) = α ^ 2 * env_{α⁻¹ • φ⋆}^{1, 1}(α⁻¹ • z)`. -/
theorem half_norm_sq_sub_moreauEnvMetric_scaleEReal {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {α : ℝ≥0} (hα : 0 < α)
    (z : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖z‖ ^ 2 - moreauEnvMetric (scaleEReal (α : ℝ) φ) 1 1 z =
      (α : ℝ) ^ 2 *
        moreauEnvMetric (scaleEReal (α : ℝ)⁻¹ (TauCeti.fenchelConjugate
          (innerₗ (EuclideanSpace ℝ (Fin n))) φ)) 1 1 ((α : ℝ)⁻¹ • z) := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hφ_conj : TauCeti.IsProper
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ) :=
    TauCeti.isProper_fenchelConjugate_innerₗ hφ hconv hlsc
  have hconj_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ
  have hconj_lsc : LowerSemicontinuous
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ) :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ
  have hmor := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate hφ hconv hlsc hα z
  rw [moreauEnvMetric_scaleEReal_one_one_eq_mul_moreauEnvelope hφ hconv hlsc hα]
  have hmor2 := moreauEnvMetric_scaleEReal_one_one_eq_mul_moreauEnvelope hφ_conj hconj_conv
    hconj_lsc (inv_pos.mpr hα) ((α : ℝ)⁻¹ • z)
  rw [NNReal.coe_inv] at hmor2
  rw [hmor2]
  have h1 : TauCeti.moreauEnvelope
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) φ) α⁻¹ ((α : ℝ)⁻¹ • z) =
      ‖z‖ ^ 2 / (2 * (α : ℝ)) - TauCeti.moreauEnvelope φ α z := by
    linarith
  rw [h1]
  field_simp [hα'.ne']

/-- Three-point proximal inequality: for proper closed convex `φ`, `0 < γ`,
`p = prox_{γ φ}(y - γ w)`, and `z ∈ dom(φ)`,
`(φ p).toReal - (φ z).toReal ≤ -⟪w, p - z⟫ + (1 / (2 γ)) * (‖y - z‖^2 - ‖p - y‖^2 - ‖p - z‖^2)`.
-/
theorem three_point_proximalMap_sub_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {γ : ℝ≥0} (hγ : 0 < γ)
    (y w z : EuclideanSpace ℝ (Fin n)) (hz : φ z ≠ ⊤) :
    let p := TauCeti.proximalMap φ γ (y - (γ : ℝ) • w)
    (φ p).toReal - (φ z).toReal ≤
      -⟪w, p - z⟫_ℝ +
        (1 / (2 * (γ : ℝ))) * (‖y - z‖ ^ 2 - ‖p - y‖ ^ 2 - ‖p - z‖ ^ 2) := by
  intro p
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hγ (y - (γ : ℝ) • w)
  change (γ : ℝ)⁻¹ • ((y - (γ : ℝ) • w) - p) ∈
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ p at hsub
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hsub hz
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  rw [innerₗ_apply_apply, real_inner_smul_right,
    show y - (γ : ℝ) • w - p = (y - p) - (γ : ℝ) • w by abel, inner_sub_right,
    real_inner_smul_right] at hineq
  have hpol : ‖y - z‖ ^ 2 - ‖p - y‖ ^ 2 - ‖p - z‖ ^ 2 = 2 * ⟪p - z, y - p⟫_ℝ := by
    rw [show y - z = (y - p) + (p - z) by abel, norm_add_sq_real, norm_sub_rev p y,
      real_inner_comm (y - p) (p - z)]
    ring
  have hmul : (γ : ℝ)⁻¹ * (⟪z - p, y - p⟫_ℝ - (γ : ℝ) * ⟪z - p, w⟫_ℝ) =
      (γ : ℝ)⁻¹ * ⟪z - p, y - p⟫_ℝ - ⟪z - p, w⟫_ℝ := by
    field_simp [hγ'.ne']
  rw [hmul] at hineq
  rw [show z - p = -(p - z) by abel, inner_neg_left, inner_neg_left] at hineq
  have hcomm1 : ⟪w, p - z⟫_ℝ = ⟪p - z, w⟫_ℝ := real_inner_comm (p - z) w
  have hdiv : (1 / (2 * (γ : ℝ))) * (2 * ⟪p - z, y - p⟫_ℝ) = (γ : ℝ)⁻¹ * ⟪p - z, y - p⟫_ℝ := by
    field_simp [hγ'.ne']
  rw [hpol, hdiv, hcomm1]
  linarith [hineq]

end Papers.arxiv_2204_00406

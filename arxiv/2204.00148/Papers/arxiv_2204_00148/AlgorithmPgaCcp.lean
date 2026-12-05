module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhang, Marcos M. Vasconcelos, "Robust
   remote estimation over the collision channel in the presence of an intelligent jammer",
   arXiv:2204.00148 (v1), https://arxiv.org/abs/2204.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2204_00148.ReactiveGame

/-!
# PGA-CCP Algorithm, DC Decomposition, and Gaussian Example (`arXiv:2204.00148v1`)

Formalization of Section IV-A (`main.tex:1081-1198`, Algorithm 1 `alg: I`) and Example 2
(`main.tex:1245-1290`) of Xu Zhang and Marcos M. Vasconcelos, *"Robust remote estimation over the
collision channel in the presence of an intelligent jammer"* (`arXiv:2204.00148v1`).

## Main declarations

- `Papers.arxiv_2204_00148.boxProj`, `Papers.arxiv_2204_00148.boxProj_minimizes_euclid_dist`,
  `Papers.arxiv_2204_00148.boxProj_step_zero_iff`: Euclidean projection `P_{[0,1]²}` onto the
  jammer strategy box `[0, 1]²` and its variational optimality conditions (`main.tex:1092-1102`).
- `Papers.arxiv_2204_00148.dcF`, `Papers.arxiv_2204_00148.dcG`,
  `Papers.arxiv_2204_00148.reactiveReducedObj_eq_dcF_sub_dcG`,
  `Papers.arxiv_2204_00148.convexOn_dcF_xHat`, `Papers.arxiv_2204_00148.convexOn_dcG_xHat`:
  difference-of-convex (DC) decomposition `J̃(x̂, θ) = F(x̂, θ) - G(x̂, θ)` (`main.tex:1132-1143`)
  and convexity of `F(·, θ)` and `G(·, θ)` on `ℝ²`.
- `Papers.arxiv_2204_00148.dcFGradX`, `Papers.arxiv_2204_00148.dcGGradX`,
  `Papers.arxiv_2204_00148.hasFDerivAt_dcF_xHat`,
  `Papers.arxiv_2204_00148.hasFDerivAt_dcG_xHat`: gradients `∇_{x̂} F` and `g(x̂, θ) = ∇_{x̂} G`
  (`main.tex:1161-1184`).
- `Papers.arxiv_2204_00148.ccpMatrix`, `Papers.arxiv_2204_00148.ccpMatrixPinv`,
  `Papers.arxiv_2204_00148.ccpMatrix_penrose₁`, `Papers.arxiv_2204_00148.ccpMatrix_penrose₂`,
  `Papers.arxiv_2204_00148.ccpStep_minimizes_surrogate`: matrix `A(θ)` (`main.tex:1188-1192`),
  its Moore–Penrose pseudoinverse `A†(θ)`, and global optimality of the CCP update
  `x̂⁺ = A†(θ) g(x̂, θ)` for the convexified surrogate (`eq: x_optimization_problem`).
- `Papers.arxiv_2204_00148.pgaStep`, `Papers.arxiv_2204_00148.ccpStep`,
  `Papers.arxiv_2204_00148.pgaCcpStep`, `Papers.arxiv_2204_00148.pgaCcpSeq`,
  `Papers.arxiv_2204_00148.pgaCcp_fixedPoint_isZeroFNE`: PGA-CCP iteration (`alg: I`) and
  stationarity/FNE soundness at fixed points.
- `Papers.arxiv_2204_00148.example2_origin_not_zeroFNE`,
  `Papers.arxiv_2204_00148.example2_reactive_deception_criterion`,
  `Papers.arxiv_2204_00148.example2_switchPoly_asymmetric`: analytical properties of Example 2
  (`X ~ N(0, σ²)`, `c = d = 1`, `main.tex:1245-1290`).

## Source correspondence

- `main.tex:1088-1102`: PGA step and closed-form Euclidean projection `P_{[0,1]²}`.
- `main.tex:1114-1129` (`alg: I`): PGA-CCP algorithm.
- `main.tex:1132-1196` (`eq: x_optimization_problem`): DC decomposition `J̃ = F - G`, partial
  gradients `∇_{x̂} F` and `g(x̂, θ)`, matrix `A(θ)`, and pseudoinverse update `A†(θ) g`.
- `main.tex:1245-1290` (`Example 2`, `table: FNE pairs`): Gaussian reactive-jamming example,
  reactive deception (`α⋆ > 0`), and threshold asymmetry.
-/

public section

namespace Papers.arxiv_2204_00148

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

/-! ### Box Projection `P_{[0,1]^2}` (`main.tex:1092-1102`) -/

/-- Closed-form Euclidean projection `P_{[0,1]^2}(α, β) = (max 0 (min 1 α), max 0 (min 1 β))`
(`main.tex:1094-1102`). -/
def boxProj (θ : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min 1 θ.1), max 0 (min 1 θ.2))

lemma boxProj_mem_box (θ : ℝ × ℝ) :
    boxProj θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  unfold boxProj
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

lemma boxProj_eq_self_iff {θ : ℝ × ℝ} :
    boxProj θ = θ ↔ θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    rw [← h]
    exact boxProj_mem_box θ
  · rintro ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩
    unfold boxProj
    ext <;> simp [min_eq_right h11, max_eq_right h10, min_eq_right h21, max_eq_right h20]

private lemma clamp01_variational (t u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (t - max 0 (min 1 t)) * (u - max 0 (min 1 t)) ≤ 0 := by
  rcases le_total t 0 with ht0 | ht0
  · have hm : max 0 (min 1 t) = 0 := max_eq_left ((min_le_right 1 t).trans ht0)
    rw [hm, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg ht0 hu0
  · rcases le_total t 1 with ht1 | ht1
    · have hm : max 0 (min 1 t) = t := by rw [min_eq_right ht1, max_eq_right ht0]
      rw [hm, sub_self, zero_mul]
    · have hm : max 0 (min 1 t) = 1 := by rw [min_eq_left ht1]; exact max_eq_right zero_le_one
      rw [hm]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr hu1)

/-- Variational characterization of the orthogonal projection `P_{[0,1]^2}(θ)`:
`⟨θ - P_{[0,1]^2}(θ), ψ - P_{[0,1]^2}(θ)⟩ ≤ 0` for every `ψ ∈ [0, 1]²`. -/
theorem boxProj_variational {θ ψ : ℝ × ℝ}
    (hψ : ψ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    (θ.1 - (boxProj θ).1) * (ψ.1 - (boxProj θ).1) +
      (θ.2 - (boxProj θ).2) * (ψ.2 - (boxProj θ).2) ≤ 0 := by
  unfold boxProj
  exact add_nonpos (clamp01_variational θ.1 ψ.1 hψ.1.1 hψ.1.2)
    (clamp01_variational θ.2 ψ.2 hψ.2.1 hψ.2.2)

/-- `boxProj θ` minimizes the Euclidean `L²` distance `‖ψ - θ‖₂` over `ψ ∈ [0, 1]²`
(`main.tex:1092`). -/
theorem boxProj_minimizes_euclid_dist (θ : ℝ × ℝ) {ψ : ℝ × ℝ}
    (hψ : ψ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ‖(WithLp.toLp 2 ![(boxProj θ).1 - θ.1, (boxProj θ).2 - θ.2] : EuclideanSpace ℝ (Fin 2))‖ ≤
      ‖(WithLp.toLp 2 ![ψ.1 - θ.1, ψ.2 - θ.2] : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hvar := boxProj_variational (θ := θ) hψ
  have hid1 : (ψ.1 - θ.1) ^ 2 =
      ((boxProj θ).1 - θ.1) ^ 2 + (ψ.1 - (boxProj θ).1) ^ 2 -
        2 * ((θ.1 - (boxProj θ).1) * (ψ.1 - (boxProj θ).1)) := by ring
  have hid2 : (ψ.2 - θ.2) ^ 2 =
      ((boxProj θ).2 - θ.2) ^ 2 + (ψ.2 - (boxProj θ).2) ^ 2 -
        2 * ((θ.2 - (boxProj θ).2) * (ψ.2 - (boxProj θ).2)) := by ring
  nlinarith [sq_nonneg (ψ.1 - (boxProj θ).1), sq_nonneg (ψ.2 - (boxProj θ).2)]

/-- Fixed-point optimality for projected gradient ascent on `[0, 1]²`: for `0 < lam` and
`θ ∈ [0, 1]²`, `boxProj (θ + lam • g) = θ` iff `⟨g, ψ - θ⟩ ≤ 0` for all `ψ ∈ [0, 1]²`. -/
theorem boxProj_step_zero_iff {θ g : ℝ × ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    boxProj (θ.1 + lam * g.1, θ.2 + lam * g.2) = θ ↔
      ∀ ψ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        g.1 * (ψ.1 - θ.1) + g.2 * (ψ.2 - θ.2) ≤ 0 := by
  constructor
  · intro hfix ψ hψ
    have hvar := boxProj_variational (θ := (θ.1 + lam * g.1, θ.2 + lam * g.2)) hψ
    rw [hfix] at hvar
    have hmul : lam * (g.1 * (ψ.1 - θ.1) + g.2 * (ψ.2 - θ.2)) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul hlam
  · intro hopt
    set p := boxProj (θ.1 + lam * g.1, θ.2 + lam * g.2)
    have hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := boxProj_mem_box _
    have hvar := boxProj_variational (θ := (θ.1 + lam * g.1, θ.2 + lam * g.2)) hθ
    have hopt_p := hopt p hp
    have hsq : (p.1 - θ.1) ^ 2 + (p.2 - θ.2) ^ 2 ≤ 0 := by
      have hmul : lam * (g.1 * (p.1 - θ.1) + g.2 * (p.2 - θ.2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam.le hopt_p
      dsimp only [p] at hvar hmul ⊢
      linarith
    have hp1 : p.1 = θ.1 := by nlinarith [sq_nonneg (p.1 - θ.1), sq_nonneg (p.2 - θ.2)]
    have hp2 : p.2 = θ.2 := by nlinarith [sq_nonneg (p.1 - θ.1), sq_nonneg (p.2 - θ.2)]
    exact Prod.ext hp1 hp2

/-! ### DC Decomposition `J̃(x̂, θ) = F(x̂, θ) - G(x̂, θ)` (`main.tex:1132-1143`) -/

/-- First convex component `F(x̂, θ)` in the DC decomposition `J̃ = F - G` (`main.tex:1137`),
with `σ_X² = ∫ x², dμ_X` for a zero-mean source. -/
noncomputable def dcF (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) : ℝ :=
  (1 - θ.1) * xHat.1 ^ 2 + (θ.1 + θ.2) * xHat.2 ^ 2 +
    (1 + θ.2) * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f)) + c - d * (θ.1 + θ.2)

/-- Second convex component `G(x̂, θ) = E[max {txCost, idleCost}]` in the DC decomposition
`J̃ = F - G` (`main.tex:1141`). -/
noncomputable def dcG (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) : ℝ :=
  ∫ x : ℝ, max (txCost c d xHat θ x) (idleCost d xHat θ x) ∂(sourceMeasure f)

/-- General identity relating `J̃(x̂, θ)` to `F(x̂, θ) - G(x̂, θ)` before applying `E[X] = 0`. -/
theorem reactiveReducedObj_eq_dcF_sub_dcG_general {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (c d : ℝ) (xHat θ : ℝ × ℝ) :
    reactiveReducedObj f c d xHat θ =
      dcF f c d xHat θ -
        2 * ((1 - θ.1) * xHat.1 + (θ.1 + θ.2) * xHat.2) * (∫ x : ℝ, x ∂(sourceMeasure f)) -
        dcG f c d xHat θ := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  have hX1 := integrable_id_sourceMeasure hf
  have htx : Integrable (fun x : ℝ ↦ txCost c d xHat θ x) (sourceMeasure f) := by
    simp only [txCost_def]
    exact (((integrable_sub_sq_sourceMeasure hf xHat.2).const_mul θ.2).add
      (integrable_const c)).sub (integrable_const (d * θ.2))
  have hid : Integrable (fun x : ℝ ↦ idleCost d xHat θ x) (sourceMeasure f) := by
    simp only [idleCost_def]
    exact (((integrable_sub_sq_sourceMeasure hf xHat.2).const_mul θ.1).add
      ((integrable_sub_sq_sourceMeasure hf xHat.1).const_mul (1 - θ.1))).sub
      (integrable_const (d * θ.1))
  have hsum_int : Integrable
      (fun x : ℝ ↦ txCost c d xHat θ x + idleCost d xHat θ x) (sourceMeasure f) :=
    htx.add hid
  have hmax_int : Integrable
      (fun x : ℝ ↦ max (txCost c d xHat θ x) (idleCost d xHat θ x)) (sourceMeasure f) :=
    htx.sup hid
  have hpt : ∀ x : ℝ,
      min (txCost c d xHat θ x) (idleCost d xHat θ x) =
        (txCost c d xHat θ x + idleCost d xHat θ x) -
          max (txCost c d xHat θ x) (idleCost d xHat θ x) := fun x ↦ by
    rcases le_total (txCost c d xHat θ x) (idleCost d xHat θ x) with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  rw [reactiveReducedObj_def, dcG]
  have hint_split : (∫ x : ℝ, min (txCost c d xHat θ x) (idleCost d xHat θ x) ∂(sourceMeasure f)) =
      (∫ x : ℝ, txCost c d xHat θ x + idleCost d xHat θ x ∂(sourceMeasure f)) -
        ∫ x : ℝ, max (txCost c d xHat θ x) (idleCost d xHat θ x) ∂(sourceMeasure f) := by
    rw [← integral_sub hsum_int hmax_int]
    exact integral_congr_ae (.of_forall hpt)
  rw [hint_split]
  congr 1
  have hpoly : ∀ x : ℝ,
      txCost c d xHat θ x + idleCost d xHat θ x =
        (1 + θ.2) * x ^ 2 + (-2 * ((1 - θ.1) * xHat.1 + (θ.1 + θ.2) * xHat.2)) * x +
          ((1 - θ.1) * xHat.1 ^ 2 + (θ.1 + θ.2) * xHat.2 ^ 2 + c - d * (θ.1 + θ.2)) := fun x ↦ by
    rw [txCost_def, idleCost_def]
    ring
  have h1 := integral_add ((hX2.const_mul (1 + θ.2)).add
    (hX1.const_mul (-2 * ((1 - θ.1) * xHat.1 + (θ.1 + θ.2) * xHat.2))))
    (integrable_const ((1 - θ.1) * xHat.1 ^ 2 + (θ.1 + θ.2) * xHat.2 ^ 2 + c - d * (θ.1 + θ.2)))
  have h2 := integral_add (hX2.const_mul (1 + θ.2))
    (hX1.const_mul (-2 * ((1 - θ.1) * xHat.1 + (θ.1 + θ.2) * xHat.2)))
  have h3 : (∫ a : ℝ, -2 * ((1 - θ.1) * xHat.1 + (θ.1 + θ.2) * xHat.2) * a ∂(sourceMeasure f)) =
      (-2 * ((1 - θ.1) * xHat.1 + (θ.1 + θ.2) * xHat.2)) * ∫ a : ℝ, a ∂(sourceMeasure f) :=
    integral_const_mul _ _
  dsimp only [Pi.add_apply] at h1 h2
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h1 h2
  rw [integral_congr_ae (.of_forall hpoly), h1, h2, h3]
  unfold dcF
  ring

/-- **DC Decomposition (`main.tex:1133`)**: for a zero-mean source `∫ x, x dμ_X = 0`,
`J̃(x̂, θ) = F(x̂, θ) - G(x̂, θ)`. -/
theorem reactiveReducedObj_eq_dcF_sub_dcG {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hmean : ∫ x : ℝ, x ∂(sourceMeasure f) = 0) (c d : ℝ) (xHat θ : ℝ × ℝ) :
    reactiveReducedObj f c d xHat θ = dcF f c d xHat θ - dcG f c d xHat θ := by
  rw [reactiveReducedObj_eq_dcF_sub_dcG_general hf c d xHat θ, hmean]
  ring

/-- Convexity of `x̂ ↦ F(x̂, θ)` on `ℝ²` for any `θ ∈ [0, 1]²` (`main.tex:1137`). -/
theorem convexOn_dcF_xHat (f : ℝ → ℝ) (c d : ℝ) {θ : ℝ × ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun xHat ↦ dcF f c d xHat θ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  unfold dcF
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have h1 : 0 ≤ 1 - θ.1 := sub_nonneg.mpr hθ.1.2
  have h2 : 0 ≤ θ.1 + θ.2 := add_nonneg hθ.1.1 hθ.2.1
  have hsq1 : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
    have hdiff : (a * x.1 ^ 2 + b * y.1 ^ 2) - (a * x.1 + b * y.1) ^ 2 =
        a * b * (x.1 - y.1) ^ 2 + (1 - (a + b)) * (a * x.1 ^ 2 + b * y.1 ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1)]
  have hsq2 : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
    have hdiff : (a * x.2 ^ 2 + b * y.2 ^ 2) - (a * x.2 + b * y.2) ^ 2 =
        a * b * (x.2 - y.2) ^ 2 + (1 - (a + b)) * (a * x.2 ^ 2 + b * y.2 ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    nlinarith [mul_nonneg ha hb, sq_nonneg (x.2 - y.2)]
  have hconst : (a + b) * ((1 + θ.2) * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f)) + c - d * (θ.1 + θ.2)) =
      (1 + θ.2) * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f)) + c - d * (θ.1 + θ.2) := by
    rw [hab, one_mul]
  have hm1 := mul_le_mul_of_nonneg_left hsq1 h1
  have hm2 := mul_le_mul_of_nonneg_left hsq2 h2
  linarith

/-- Convexity of `x̂ ↦ G(x̂, θ)` on `ℝ²` for any `θ ∈ [0, 1]²` (`main.tex:1141`). -/
theorem convexOn_dcG_xHat {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) (c d : ℝ) {θ : ℝ × ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun xHat ↦ dcG f c d xHat θ) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hint : ∀ u : ℝ × ℝ,
      Integrable (fun x : ℝ ↦ max (txCost c d u θ x) (idleCost d u θ x)) (sourceMeasure f) :=
    fun u ↦ by
      have htx : Integrable (fun x : ℝ ↦ txCost c d u θ x) (sourceMeasure f) := by
        simp only [txCost_def]
        exact (((integrable_sub_sq_sourceMeasure hf u.2).const_mul θ.2).add
          (integrable_const c)).sub (integrable_const (d * θ.2))
      have hid : Integrable (fun x : ℝ ↦ idleCost d u θ x) (sourceMeasure f) := by
        simp only [idleCost_def]
        exact (((integrable_sub_sq_sourceMeasure hf u.2).const_mul θ.1).add
          ((integrable_sub_sq_sourceMeasure hf u.1).const_mul (1 - θ.1))).sub
          (integrable_const (d * θ.1))
      exact htx.sup hid
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [dcG, smul_eq_mul]
  have hpt : ∀ x : ℝ,
      max (txCost c d (a • u + b • v) θ x) (idleCost d (a • u + b • v) θ x) ≤
        a * max (txCost c d u θ x) (idleCost d u θ x) +
          b * max (txCost c d v θ x) (idleCost d v θ x) := fun x ↦ by
    have hsq_conv : ∀ z₁ z₂ : ℝ,
        (x - (a * z₁ + b * z₂)) ^ 2 ≤ a * (x - z₁) ^ 2 + b * (x - z₂) ^ 2 := fun z₁ z₂ ↦ by
      have hlin : x - (a * z₁ + b * z₂) = a * (x - z₁) + b * (x - z₂) := by
        calc
          x - (a * z₁ + b * z₂) = (a + b) * x - (a * z₁ + b * z₂) := by rw [hab, one_mul]
          _ = a * (x - z₁) + b * (x - z₂) := by ring
      rw [hlin]
      have hdiff : (a * (x - z₁) ^ 2 + b * (x - z₂) ^ 2) - (a * (x - z₁) + b * (x - z₂)) ^ 2 =
          a * b * ((x - z₁) - (x - z₂)) ^ 2 +
            (1 - (a + b)) * (a * (x - z₁) ^ 2 + b * (x - z₂) ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hdiff
      nlinarith [mul_nonneg ha hb, sq_nonneg ((x - z₁) - (x - z₂))]
    have htx_conv : txCost c d (a • u + b • v) θ x ≤
        a * txCost c d u θ x + b * txCost c d v θ x := by
      simp only [txCost_def, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      have hm := mul_le_mul_of_nonneg_left (hsq_conv u.2 v.2) hθ.2.1
      have hc : c - d * θ.2 = (a + b) * (c - d * θ.2) := by rw [hab, one_mul]
      linarith
    have hid_conv : idleCost d (a • u + b • v) θ x ≤
        a * idleCost d u θ x + b * idleCost d v θ x := by
      simp only [idleCost_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      have hm1 := mul_le_mul_of_nonneg_left (hsq_conv u.2 v.2) hθ.1.1
      have hm2 := mul_le_mul_of_nonneg_left (hsq_conv u.1 v.1) (sub_nonneg.mpr hθ.1.2)
      have hc : -d * θ.1 = (a + b) * (-d * θ.1) := by rw [hab, one_mul]
      linarith
    apply max_le
    · have m1 := mul_le_mul_of_nonneg_left
        (le_max_left (txCost c d u θ x) (idleCost d u θ x)) ha
      have m2 := mul_le_mul_of_nonneg_left
        (le_max_left (txCost c d v θ x) (idleCost d v θ x)) hb
      linarith
    · have m1 := mul_le_mul_of_nonneg_left
        (le_max_right (txCost c d u θ x) (idleCost d u θ x)) ha
      have m2 := mul_le_mul_of_nonneg_left
        (le_max_right (txCost c d v θ x) (idleCost d v θ x)) hb
      linarith
  have hadd := integral_add ((hint u).const_mul a) ((hint v).const_mul b)
  simp only [integral_const_mul] at hadd
  rw [← hadd]
  exact integral_mono (hint (a • u + b • v))
    (((hint u).const_mul a).add ((hint v).const_mul b)) hpt

/-! ### Partial Gradients of `F` and `G` (`main.tex:1161-1184`) -/

/-- Partial gradient `∇_{x̂} F(x̂, θ)` (`main.tex:1161-1166`). -/
def dcFGradX (xHat θ : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (1 - θ.1) * xHat.1, 2 * (θ.1 + θ.2) * xHat.2)

/-- Partial gradient `g(x̂, θ) = ∇_{x̂} G(x̂, θ)` (`main.tex:1170-1184`). -/
noncomputable def dcGGradX (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) : ℝ × ℝ :=
  (-2 * (1 - θ.1) *
      ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x * (x - xHat.1) ∂(sourceMeasure f),
    -2 * θ.2 *
        ∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.2) ∂(sourceMeasure f) -
      2 * θ.1 *
        ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x * (x - xHat.2) ∂(sourceMeasure f))

/-- Exact gradient relation `∇_{x̂} F(x̂, θ) - g(x̂, θ) = ∇_{x̂} J̃(x̂, θ)` when
`∫ x, x dμ_X = 0`. -/
theorem dcFGradX_sub_dcGGradX_eq_reactiveGradX {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hmean : ∫ x : ℝ, x ∂(sourceMeasure f) = 0) (c d : ℝ) (xHat θ : ℝ × ℝ) :
    (dcFGradX xHat θ).1 - (dcGGradX f c d xHat θ).1 = (reactiveGradX f c d xHat θ).1 ∧
      (dcFGradX xHat θ).2 - (dcGGradX f c d xHat θ).2 = (reactiveGradX f c d xHat θ).2 := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX1 := integrable_id_sourceMeasure hf
  have h1 : Integrable (fun x : ℝ ↦
      reactiveThresholdPolicy c d xHat θ x * (x - xHat.1)) (sourceMeasure f) := by
    have hdom := (hX1.sub (integrable_const xHat.1)).norm
    have hm : Measurable (fun x : ℝ ↦
        reactiveThresholdPolicy c d xHat θ x * (x - xHat.1)) :=
      (reactiveThresholdPolicy c d xHat θ).measurable.mul (measurable_id.sub measurable_const)
    refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg ((reactiveThresholdPolicy c d xHat θ).nonneg x)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((reactiveThresholdPolicy c d xHat θ).le_one x)
  have h2 : Integrable (fun x : ℝ ↦
      reactiveThresholdPolicy c d xHat θ x * (x - xHat.2)) (sourceMeasure f) := by
    have hdom := (hX1.sub (integrable_const xHat.2)).norm
    have hm : Measurable (fun x : ℝ ↦
        reactiveThresholdPolicy c d xHat θ x * (x - xHat.2)) :=
      (reactiveThresholdPolicy c d xHat θ).measurable.mul (measurable_id.sub measurable_const)
    refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg ((reactiveThresholdPolicy c d xHat θ).nonneg x)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((reactiveThresholdPolicy c d xHat θ).le_one x)
  have hs1 : (∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.1)
      ∂(sourceMeasure f)) =
      -xHat.1 - ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x * (x - xHat.1)
        ∂(sourceMeasure f) := by
    have hsub := integral_sub (hX1.sub (integrable_const xHat.1)) h1
    have hlin := integral_sub hX1 (integrable_const xHat.1)
    dsimp only [Pi.sub_apply] at hsub hlin
    simp only [integral_const, probReal_univ, one_smul, hmean] at hlin
    have heq : (∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.1)
        ∂(sourceMeasure f)) =
        ∫ a : ℝ, (a - xHat.1) - reactiveThresholdPolicy c d xHat θ a * (a - xHat.1)
          ∂(sourceMeasure f) :=
      integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq, hsub, hlin]
    ring
  have hs2 : (∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.2)
      ∂(sourceMeasure f)) =
      -xHat.2 - ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x * (x - xHat.2)
        ∂(sourceMeasure f) := by
    have hsub := integral_sub (hX1.sub (integrable_const xHat.2)) h2
    have hlin := integral_sub hX1 (integrable_const xHat.2)
    dsimp only [Pi.sub_apply] at hsub hlin
    simp only [integral_const, probReal_univ, one_smul, hmean] at hlin
    have heq : (∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.2)
        ∂(sourceMeasure f)) =
        ∫ a : ℝ, (a - xHat.2) - reactiveThresholdPolicy c d xHat θ a * (a - xHat.2)
          ∂(sourceMeasure f) :=
      integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq, hsub, hlin]
    ring
  rw [reactiveGradX_def]
  unfold dcFGradX dcGGradX
  constructor
  · rw [hs1]
    ring
  · rw [hs2]
    ring

/-- Fréchet differentiability of `x̂ ↦ F(x̂, θ)` (`main.tex:1161-1166`). -/
theorem hasFDerivAt_dcF_xHat (f : ℝ → ℝ) (c d : ℝ) (xHat₀ θ : ℝ × ℝ) :
    HasFDerivAt (fun xHat ↦ dcF f c d xHat θ)
      (linForm2 (dcFGradX xHat₀ θ).1 (dcFGradX xHat₀ θ).2) xHat₀ := by
  have hfst : HasFDerivAt (fun xHat : ℝ × ℝ ↦ xHat.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) xHat₀ := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun xHat : ℝ × ℝ ↦ xHat.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) xHat₀ := hasFDerivAt_snd
  have h1 := (hfst.pow 2).const_mul (1 - θ.1)
  have h2 := (hsnd.pow 2).const_mul (θ.1 + θ.2)
  have htot := (h1.add h2).add_const
    ((1 + θ.2) * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f)) + c - d * (θ.1 + θ.2))
  refine (htot.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · unfold dcF; simp; ring
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    unfold dcFGradX
    simp
    ring

/-- Fréchet differentiability of `x̂ ↦ G(x̂, θ₀)` with gradient `g(x̂₀, θ₀)` (`main.tex:1170-1184`)
under `IsNonDegenerateSwitch` and zero mean. -/
theorem hasFDerivAt_dcG_xHat {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hmean : ∫ x : ℝ, x ∂(sourceMeasure f) = 0) {c d : ℝ} {xHat₀ θ₀ : ℝ × ℝ}
    (hnd : IsNonDegenerateSwitch c d xHat₀ θ₀) :
    HasFDerivAt (fun xHat ↦ dcG f c d xHat θ₀)
      (linForm2 (dcGGradX f c d xHat₀ θ₀).1 (dcGGradX f c d xHat₀ θ₀).2) xHat₀ := by
  have hF := hasFDerivAt_dcF_xHat f c d xHat₀ θ₀
  have hJ := hasFDerivAt_reactiveReducedObj_xHat hf hnd
  have hsub := hF.sub hJ
  have hfun : ((fun xHat ↦ dcF f c d xHat θ₀) - fun xHat ↦ reactiveReducedObj f c d xHat θ₀) =
      fun xHat ↦ dcG f c d xHat θ₀ := by
    ext xHat
    dsimp only [Pi.sub_apply]
    rw [reactiveReducedObj_eq_dcF_sub_dcG hf hmean c d xHat θ₀]
    ring
  obtain ⟨hg1, hg2⟩ := dcFGradX_sub_dcGGradX_eq_reactiveGradX hf hmean c d xHat₀ θ₀
  rw [hfun] at hsub
  refine hsub.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, linForm2_apply]
  rw [← hg1, ← hg2]
  ring

/-! ### Matrix `A(θ)`, Moore–Penrose Pseudoinverse `A†(θ)`, and CCP Update (`main.tex:1187-1196`) -/

/-- Hessian-like diagonal matrix `A(θ) = diag(2(1 - α), 2(α + β))` (`main.tex:1188-1192`). -/
def ccpMatrix (θ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (1 - θ.1), 0; 0, 2 * (θ.1 + θ.2)]

/-- Moore–Penrose pseudoinverse `A†(θ) = diag((2(1 - α))⁻¹, (2(α + β))⁻¹)` (`main.tex:1193`).
Because `0⁻¹ = 0` in `ℝ`, this single formula covers both invertible and rank-deficient
boundary values `α = 1` and `α = β = 0`. -/
noncomputable def ccpMatrixPinv (θ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 * (1 - θ.1))⁻¹, 0; 0, (2 * (θ.1 + θ.2))⁻¹]

/-- First Penrose identity `A(θ) A†(θ) A(θ) = A(θ)`. -/
theorem ccpMatrix_penrose₁ (θ : ℝ × ℝ) :
    ccpMatrix θ * ccpMatrixPinv θ * ccpMatrix θ = ccpMatrix θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ccpMatrix, ccpMatrixPinv, Matrix.mul_apply, Fin.sum_univ_two]
  · by_cases h1 : 1 - θ.1 = 0
    · simp [h1]
    · field_simp [h1]
  · by_cases h2 : θ.1 + θ.2 = 0
    · simp [h2]
    · field_simp [h2]

/-- Second Penrose identity `A†(θ) A(θ) A†(θ) = A†(θ)`. -/
theorem ccpMatrix_penrose₂ (θ : ℝ × ℝ) :
    ccpMatrixPinv θ * ccpMatrix θ * ccpMatrixPinv θ = ccpMatrixPinv θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ccpMatrix, ccpMatrixPinv, Matrix.mul_apply, Fin.sum_univ_two]
  · by_cases h1 : 1 - θ.1 = 0
    · simp [h1]
    · field_simp [h1]
  · by_cases h2 : θ.1 + θ.2 = 0
    · simp [h2]
    · field_simp [h2]

/-- Third Penrose identity `(A(θ) A†(θ))ᵀ = A(θ) A†(θ)`. -/
theorem ccpMatrix_penrose₃ (θ : ℝ × ℝ) :
    (ccpMatrix θ * ccpMatrixPinv θ)ᵀ = ccpMatrix θ * ccpMatrixPinv θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ccpMatrix, ccpMatrixPinv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Fourth Penrose identity `(A†(θ) A(θ))ᵀ = A†(θ) A(θ)`. -/
theorem ccpMatrix_penrose₄ (θ : ℝ × ℝ) :
    (ccpMatrixPinv θ * ccpMatrix θ)ᵀ = ccpMatrixPinv θ * ccpMatrix θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ccpMatrix, ccpMatrixPinv, Matrix.mul_apply, Fin.sum_univ_two]

/-- PGA update `θ⁺ = P_{[0,1]²}(θ + λ ∇_θ J̃(x̂, θ))` (`main.tex:1090`). -/
noncomputable def pgaStep (f : ℝ → ℝ) (c d lam : ℝ) (xHat θ : ℝ × ℝ) : ℝ × ℝ :=
  boxProj (θ.1 + lam * (reactiveGradTheta f c d xHat θ).1,
    θ.2 + lam * (reactiveGradTheta f c d xHat θ).2)

/-- CCP update `x̂⁺ = A†(θ) g(x̂, θ)` (`main.tex:1195`). -/
noncomputable def ccpStep (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) : ℝ × ℝ :=
  let v := ccpMatrixPinv θ *ᵥ ![(dcGGradX f c d xHat θ).1, (dcGGradX f c d xHat θ).2]
  (v 0, v 1)

/-- For every `θ ∈ [0, 1]²`, `g(x̂, θ)` lies in the range of `A(θ)` so the CCP update satisfies
`∇_{x̂} F(x̂⁺, θ) = g(x̂, θ)` (`main.tex:1156`). -/
theorem dcFGradX_ccpStep_eq_dcGGradX (f : ℝ → ℝ) (c d : ℝ) (xHat : ℝ × ℝ) {θ : ℝ × ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    dcFGradX (ccpStep f c d xHat θ) θ = dcGGradX f c d xHat θ := by
  unfold ccpStep dcFGradX ccpMatrixPinv
  simp only [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct, Fin.sum_univ_two]
  ext
  · dsimp only
    by_cases hα : θ.1 = 1
    · unfold dcGGradX
      simp [hα]
    · have hne : 2 * (1 - θ.1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hα))
      simp only [zero_mul, add_zero]
      exact mul_inv_cancel_left₀ hne _
  · dsimp only
    by_cases hαβ : θ.1 + θ.2 = 0
    · have hα0 : θ.1 = 0 := by linarith [hθ.1.1, hθ.2.1]
      have hβ0 : θ.2 = 0 := by linarith [hθ.1.1, hθ.2.1]
      unfold dcGGradX
      simp [hα0, hβ0]
    · have hne : 2 * (θ.1 + θ.2) ≠ 0 := mul_ne_zero two_ne_zero hαβ
      simp only [zero_mul, zero_add]
      exact mul_inv_cancel_left₀ hne _

/-- **CCP Surrogate Optimality (`eq: x_optimization_problem`)**: for any `θ ∈ [0, 1]²`,
`x̂⁺ = ccpStep f c d xHat₀ θ` globally minimizes
`x̂ ↦ F(x̂, θ) - (G(x̂₀, θ) + ⟨g(x̂₀, θ), x̂ - x̂₀⟩)` over `ℝ²`. -/
theorem ccpStep_minimizes_surrogate (f : ℝ → ℝ) (c d : ℝ) (xHat₀ : ℝ × ℝ) {θ : ℝ × ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (xHat : ℝ × ℝ) :
    dcF f c d (ccpStep f c d xHat₀ θ) θ -
        (dcG f c d xHat₀ θ +
          ((dcGGradX f c d xHat₀ θ).1 * ((ccpStep f c d xHat₀ θ).1 - xHat₀.1) +
            (dcGGradX f c d xHat₀ θ).2 * ((ccpStep f c d xHat₀ θ).2 - xHat₀.2))) ≤
      dcF f c d xHat θ -
        (dcG f c d xHat₀ θ +
          ((dcGGradX f c d xHat₀ θ).1 * (xHat.1 - xHat₀.1) +
            (dcGGradX f c d xHat₀ θ).2 * (xHat.2 - xHat₀.2))) := by
  have hgrad := dcFGradX_ccpStep_eq_dcGGradX f c d xHat₀ hθ
  have hg1 : (dcGGradX f c d xHat₀ θ).1 = 2 * (1 - θ.1) * (ccpStep f c d xHat₀ θ).1 := by
    have := congrArg Prod.fst hgrad
    simpa [dcFGradX] using this.symm
  have hg2 : (dcGGradX f c d xHat₀ θ).2 = 2 * (θ.1 + θ.2) * (ccpStep f c d xHat₀ θ).2 := by
    have := congrArg Prod.snd hgrad
    simpa [dcFGradX] using this.symm
  rw [hg1, hg2]
  unfold dcF
  have h1 : 0 ≤ 1 - θ.1 := sub_nonneg.mpr hθ.1.2
  have h2 : 0 ≤ θ.1 + θ.2 := add_nonneg hθ.1.1 hθ.2.1
  have hsq1 : 0 ≤ (1 - θ.1) * (xHat.1 - (ccpStep f c d xHat₀ θ).1) ^ 2 :=
    mul_nonneg h1 (sq_nonneg _)
  have hsq2 : 0 ≤ (θ.1 + θ.2) * (xHat.2 - (ccpStep f c d xHat₀ θ).2) ^ 2 :=
    mul_nonneg h2 (sq_nonneg _)
  linarith

/-! ### PGA-CCP Iteration (`alg: I`) and Fixed-Point FNE Theorem -/

/-- One combined iteration of the PGA-CCP algorithm (`alg: I`, `main.tex:1124-1126`). -/
noncomputable def pgaCcpStep (f : ℝ → ℝ) (c d lam : ℝ) (xHat θ : ℝ × ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  let θNext := pgaStep f c d lam xHat θ
  (ccpStep f c d xHat θNext, θNext)

/-- Iterated PGA-CCP sequence `(x̂^{(k)}, θ^{(k)})_{k ≥ 0}` (`alg: I`). -/
noncomputable def pgaCcpSeq (f : ℝ → ℝ) (c d : ℝ) (lam : ℕ → ℝ)
    (xHat₀ θ₀ : ℝ × ℝ) : ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => (xHat₀, θ₀)
  | k + 1 =>
    let prev := pgaCcpSeq f c d lam xHat₀ θ₀ k
    pgaCcpStep f c d (lam k) prev.1 prev.2

/-- **PGA-CCP Fixed-Point Theorem**: any fixed point `(x̂⋆, θ⋆)` of `pgaCcpStep` with positive
step size `0 < lam`, `θ⋆ ∈ [0, 1]²`, zero-mean source `∫ x, x dμ_X = 0`, and
`IsNonDegenerateSwitch` is an exact First-Order Nash Equilibrium (`IsEpsFNE f c d 0 x̂⋆ θ⋆`). -/
theorem pgaCcp_fixedPoint_isZeroFNE {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hmean : ∫ x : ℝ, x ∂(sourceMeasure f) = 0) {c d lam : ℝ} (hlam : 0 < lam)
    {xHatStar θStar : ℝ × ℝ} (hθ : θStar ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hnd : IsNonDegenerateSwitch c d xHatStar θStar)
    (hfix : pgaCcpStep f c d lam xHatStar θStar = (xHatStar, θStar)) :
    IsEpsFNE f c d 0 xHatStar θStar := by
  have hθ_fix : pgaStep f c d lam xHatStar θStar = θStar := congrArg Prod.snd hfix
  have hx_fix : ccpStep f c d xHatStar θStar = xHatStar := by
    have h1 := congrArg Prod.fst hfix
    dsimp only [pgaCcpStep] at h1
    rwa [hθ_fix] at h1
  rw [isEpsFNE_iff]
  refine ⟨hθ,
    linForm2 (reactiveGradX f c d xHatStar θStar).1 (reactiveGradX f c d xHatStar θStar).2,
    linForm2 (reactiveGradTheta f c d xHatStar θStar).1
      (reactiveGradTheta f c d xHatStar θStar).2,
    hasFDerivAt_reactiveReducedObj_xHat hf hnd,
    hasFDerivAt_reactiveReducedObj_theta hf hnd,
    ?_, ?_⟩
  · have hgrad_zero : reactiveGradX f c d xHatStar θStar = (0, 0) := by
      have hfg := dcFGradX_ccpStep_eq_dcGGradX f c d xHatStar hθ
      rw [hx_fix] at hfg
      obtain ⟨h1, h2⟩ := dcFGradX_sub_dcGGradX_eq_reactiveGradX hf hmean c d xHatStar θStar
      have hf1 : (dcFGradX xHatStar θStar).1 = (dcGGradX f c d xHatStar θStar).1 :=
        congrArg Prod.fst hfg
      have hf2 : (dcFGradX xHatStar θStar).2 = (dcGGradX f c d xHatStar θStar).2 :=
        congrArg Prod.snd hfg
      ext <;> simp [← h1, ← h2, hf1, hf2]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hgrad_zero]
  · intro θ hθ'
    have hopt := (boxProj_step_zero_iff hlam hθ).mp hθ_fix θ hθ'
    simp only [linForm2_apply, Prod.fst_sub, Prod.snd_sub]
    exact hopt

/-! ### Analytical Properties of Example 2 (`X ~ N(0, σ²)`, `c = d = 1`, `main.tex:1245-1290`) -/

/-- **Example 2 (`main.tex:1245-1263`)**: for `X ~ N(0, 1)` and `c = d = 1`, the agnostic/no-jamming
origin `(x̂, θ) = ((0, 0), (0, 0))` is NOT a `0`-FNE: at `θ = (0, 0)` the sensor transmits iff
`|x| ≥ 1`, so `∂_β J̃((0, 0), (0, 0)) = ∫_{|x| ≥ 1} (x² - 1) φ(x) dx > 0` and the jammer strictly
improves by moving toward `β = 1`. -/
theorem example2_origin_not_zeroFNE :
    IsNonDegenerateSwitch 1 1 (0, 0) (0, 0) ∧
      0 < (reactiveGradTheta (gaussianPDFReal 0 1) 1 1 (0, 0) (0, 0)).2 ∧
      ¬ IsEpsFNE (gaussianPDFReal 0 1) 1 1 0 (0, 0) (0, 0) := by
  have hnd : IsNonDegenerateSwitch 1 1 (0, 0) (0, 0) := by
    rw [isNonDegenerateSwitch_iff]
    left; norm_num
  have hf := gaussian_isSupportedContinuousPdf 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have : IsProbabilityMeasure (sourceMeasure (gaussianPDFReal 0 1)) :=
    isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  have hgrad_pos : 0 < (reactiveGradTheta (gaussianPDFReal 0 1) 1 1 (0, 0) (0, 0)).2 := by
    rw [reactiveGradTheta_def]
    simp only [sub_zero]
    rw [integral_sourceMeasure_real hf]
    let ψ : ℝ → ℝ := fun x ↦
      reactiveThresholdPolicy 1 1 (0, 0) (0, 0) x * (x ^ 2 - 1) * gaussianPDFReal 0 1 x
    have hψ_int : Integrable ψ volume := by
      have hdom : Integrable (fun x : ℝ ↦ x ^ 2 - 1) (sourceMeasure (gaussianPDFReal 0 1)) :=
        hX2.sub (integrable_const 1)
      have hm : Measurable (fun x : ℝ ↦
          reactiveThresholdPolicy 1 1 (0, 0) (0, 0) x * (x ^ 2 - 1)) :=
        (reactiveThresholdPolicy 1 1 (0, 0) (0, 0)).measurable.mul
          ((measurable_id.pow_const 2).sub measurable_const)
      have hi : Integrable (fun x : ℝ ↦
          reactiveThresholdPolicy 1 1 (0, 0) (0, 0) x * (x ^ 2 - 1))
          (sourceMeasure (gaussianPDFReal 0 1)) := by
        refine hdom.norm.mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg ((reactiveThresholdPolicy 1 1 (0, 0) (0, 0)).nonneg x)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((reactiveThresholdPolicy 1 1 (0, 0) (0, 0)).le_one x)
      exact ((integrable_sourceMeasure_iff hf).mp hi).congr
        (.of_forall fun x ↦ by dsimp only [ψ]; ring)
    have hψ_nonneg : ∀ x : ℝ, 0 ≤ ψ x := fun x ↦ by
      dsimp only [ψ]
      rw [reactiveThresholdPolicy_apply]
      simp only [txCost_def, idleCost_def]
      split_ifs with h
      · have hx2 : 1 ≤ x ^ 2 := by nlinarith
        exact mul_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr hx2)) (hf.nonneg x)
      · simp
    let m₀ : ℝ := gaussianPDFReal 0 1 3
    have hm₀_pos : 0 < m₀ := hf.pos 3
    have hset_ge : ∫ x in Icc (2 : ℝ) 3, ψ x ≤ ∫ x : ℝ, ψ x :=
      setIntegral_le_integral hψ_int (.of_forall hψ_nonneg)
    have hbox_ge : 3 * m₀ ≤ ∫ x in Icc (2 : ℝ) 3, ψ x := by
      have hab : (2 : ℝ) ≤ 3 := by norm_num
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ 3 * m₀) (Icc (2 : ℝ) 3) volume :=
        integrableOn_const (by simp)
      have hconst_val : ∫ _ in Icc (2 : ℝ) 3, (3 * m₀) = 3 * m₀ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
        ring
      rw [← hconst_val]
      refine setIntegral_mono_on hconst_int hψ_int.integrableOn measurableSet_Icc fun x hx ↦ ?_
      have hpol : reactiveThresholdPolicy 1 1 (0, 0) (0, 0) x = 1 := by
        rw [reactiveThresholdPolicy_apply]
        simp only [txCost_def, idleCost_def]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by nlinarith [hx.1] :
          (0 : ℝ) * (x - 0) ^ 2 + 1 - 1 * 0 ≤
            0 * (x - 0) ^ 2 + (1 - 0) * (x - 0) ^ 2 - 1 * 0) h
      have hpdf_ge : m₀ ≤ gaussianPDFReal 0 1 x := by
        apply (gaussianPDFReal_isSymmetricUnimodal 0 1).antitone_abs_zero
        rw [abs_of_pos (by linarith [hx.1] : 0 < x), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact hx.2
      have hx2 : 3 ≤ x ^ 2 - 1 := by nlinarith [hx.1]
      dsimp only [ψ]
      rw [hpol, one_mul]
      nlinarith [hx2, hm₀_pos, hpdf_ge]
    have hm3_pos : 0 < 3 * m₀ := by positivity
    linarith
  refine ⟨hnd, hgrad_pos, fun hfne ↦ ?_⟩
  rw [isEpsFNE_iff] at hfne
  rcases hfne with ⟨_, gx, gθ, _, hgθ, _, hbox⟩
  have huniq := hgθ.unique (hasFDerivAt_reactiveReducedObj_theta hf hnd)
  have h01 := hbox (0, 1) (by simp)
  rw [huniq] at h01
  simp only [linForm2_apply, Prod.fst_sub, Prod.snd_sub, sub_self, mul_zero, sub_zero,
    mul_one, zero_add] at h01
  linarith

/-- **Reactive Deception Criterion (`main.tex:1263`)**: for any `(x̂, (0, β))` satisfying
`IsNonDegenerateSwitch`, a reactive jammer that currently never blocks silent slots (`α = 0`)
has strictly positive marginal incentive `0 < ∂_α J̃(x̂, (0, β))` (and therefore `(x̂, (0, β))`
cannot be a `0`-FNE) whenever the expected estimator mismatch `(X - x̂₁)² - (X - x̂₀)²` on the
silent event `{γ⋆(X) = 0}` exceeds the jamming cost `d`. -/
theorem example2_reactive_deception_criterion {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c d : ℝ} {xHat : ℝ × ℝ} {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hnd : IsNonDegenerateSwitch c d xHat (0, β))
    (hdecep : 0 < ∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat (0, β) x) *
      ((x - xHat.2) ^ 2 - (x - xHat.1) ^ 2 - d) ∂(sourceMeasure f)) :
    0 < (reactiveGradTheta f c d xHat (0, β)).1 ∧
      ¬ IsEpsFNE f c d 0 xHat (0, β) := by
  refine ⟨by rw [reactiveGradTheta_def]; exact hdecep, fun hfne ↦ ?_⟩
  rw [isEpsFNE_iff] at hfne
  rcases hfne with ⟨_, _, gθ, _, hgθ, _, hbox⟩
  have huniq := hgθ.unique (hasFDerivAt_reactiveReducedObj_theta hf hnd)
  have h1β := hbox (1, β) ⟨by simp, hβ⟩
  rw [huniq] at h1β
  simp only [linForm2_apply, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_one, sub_self,
    mul_zero, add_zero] at h1β
  rw [reactiveGradTheta_def] at h1β
  linarith

/-- **Threshold Asymmetry (`main.tex:1264`, `fig:OptimalThresholding`)**: unlike the agnostic
jammer case (`agnosticThresholdPolicy_symm_iff`), when `(θ.2 - θ.1) x̂₁ ≠ (1 - θ.1) x̂₀`
(for example, whenever `x̂₀ > 0 > x̂₁` and `0 ≤ θ.1 ≤ θ.2 ≤ 1` with `θ.1 < 1`), the reactive
switching quadratic `w(x)` is strictly asymmetric (`w(-x) ≠ w(x)` for all `x ≠ 0`). -/
theorem example2_switchPoly_asymmetric (c d : ℝ) {xHat θ : ℝ × ℝ}
    (hasym : (θ.2 - θ.1) * xHat.2 ≠ (1 - θ.1) * xHat.1) {x : ℝ} (hx : x ≠ 0) :
    reactiveSwitchPoly c d xHat θ (-x) ≠ reactiveSwitchPoly c d xHat θ x := by
  rw [reactiveSwitchPoly_expand, reactiveSwitchPoly_expand]
  intro heq
  have hdiff : 4 * ((θ.2 - θ.1) * xHat.2 - (1 - θ.1) * xHat.1) * x = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with h4 | hlin
    · norm_num at h4
    · exact hasym (sub_eq_zero.mp hlin)
  · exact hx h2

end Papers.arxiv_2204_00148

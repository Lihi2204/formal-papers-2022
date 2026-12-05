module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Behçet Açıkmeşe,
   Ufuk Topcu, "Extrapolated Proportional-Integral Projected Gradient Method for Conic
   Optimization", arXiv:2203.04188, https://arxiv.org/abs/2203.04188. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04188.Defs

/-!
# Minimal-Displacement Convergence and Averagedness of `xPIPG` (`arXiv:2203.04188`)

Proves Lemma 1 (`lem: min dis`, `preliminary.tex:42-45`), Remark 1 (`rem: alpha beta`,
`method.tex:60-65`), and Lemma 2 (`lem: nonexpansive`, `method.tex:45-54` and Appendix A
`appendix/lem.tex:1-77`) of `arXiv:2203.04188`:

1. **Lemma 1 (`exists_minimal_displacement_tendsto`, `lem: min dis`)**: for any symmetric positive
   definite matrix `M` and any `γ`-averaged operator `T : ℝ^p → ℝ^p` (`γ ∈ (0, 1)`) with respect
   to `‖·‖_M`, the fixed-point iterates `ζ^{j+1} = T(ζ^j)` admit a minimal-displacement vector
   `ζBar` such that `lim_{j→∞} ζ^j / j = lim_{j→∞} (ζ^{j+1} - ζ^j) = ζBar`.
2. **Remark 1 (`stepSize_iff_exists_omega`, `rem: alpha beta`)**: equivalence of the step-size
   conditions `α, β > 0` and `α (‖P‖ + β ‖H‖^2) < 1` with
   `0 < α < 2 / (√(‖P‖^2 + 4 ω ‖H‖^2) + ‖P‖)` and `β = ω α` for some `ω > 0`.
3. **Lemma 2 (`posDef_blockMetricMatrix`, `xpipg_isWeightedAveraged`, `lem: nonexpansive`)**:
   under Assumption 1 and the step-size conditions, the block matrix
   `M = [[(1/α)I - P, -Hᵀ], [-H, (1/β)I]]` is symmetric positive definite and one iteration of
   lines 3–6 of Algorithm 1 (`xPIPG`) is equivalent to `ζ^{j+1} = T(ζ^j)` where `T` is a
   `(ρ/2)`-averaged operator with respect to `‖·‖_M`, together with all intermediate projection
   and firm-nonexpansiveness inequalities from Appendix A (`appendix/lem.tex`).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2203_04188

/-! ### Matrix-weighted inner product and norm properties -/

section WeightedNormAPI

variable {p : Type*} [Fintype p]

theorem weightedInner_symm {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ p) :
    weightedInner M x y = weightedInner M y x := by
  rw [← weightedBilinForm_apply, ← weightedBilinForm_apply]
  exact (isInnerProductForm_weightedBilinForm hM).symm x y

theorem weightedInner_add_left (M : Matrix p p ℝ) (x y z : EuclideanSpace ℝ p) :
    weightedInner M (x + y) z = weightedInner M x z + weightedInner M y z := by
  simp [weightedInner_def, inner_add_left]

theorem weightedInner_add_right (M : Matrix p p ℝ) (x y z : EuclideanSpace ℝ p) :
    weightedInner M x (y + z) = weightedInner M x y + weightedInner M x z := by
  simp [weightedInner_def, inner_add_right]

theorem weightedInner_sub_left (M : Matrix p p ℝ) (x y z : EuclideanSpace ℝ p) :
    weightedInner M (x - y) z = weightedInner M x z - weightedInner M y z := by
  simp [weightedInner_def, inner_sub_left]

theorem weightedInner_sub_right (M : Matrix p p ℝ) (x y z : EuclideanSpace ℝ p) :
    weightedInner M x (y - z) = weightedInner M x y - weightedInner M x z := by
  simp [weightedInner_def, inner_sub_right]

theorem weightedInner_neg_left (M : Matrix p p ℝ) (x y : EuclideanSpace ℝ p) :
    weightedInner M (-x) y = -weightedInner M x y := by
  simp [weightedInner_def]

theorem weightedInner_neg_right (M : Matrix p p ℝ) (x y : EuclideanSpace ℝ p) :
    weightedInner M x (-y) = -weightedInner M x y := by
  simp [weightedInner_def]

theorem weightedInner_smul_left (M : Matrix p p ℝ) (c : ℝ) (x y : EuclideanSpace ℝ p) :
    weightedInner M (c • x) y = c * weightedInner M x y := by
  rw [weightedInner_def, inner_smul_left, RCLike.conj_to_real, weightedInner_def]

theorem weightedInner_smul_right (M : Matrix p p ℝ) (c : ℝ) (x y : EuclideanSpace ℝ p) :
    weightedInner M x (c • y) = c * weightedInner M x y := by
  rw [weightedInner_def, matVec_smul, inner_smul_right, weightedInner_def]

@[simp] theorem weightedInner_zero_left (M : Matrix p p ℝ) (x : EuclideanSpace ℝ p) :
    weightedInner M 0 x = 0 := by
  simp [weightedInner_def]

@[simp] theorem weightedInner_zero_right (M : Matrix p p ℝ) (x : EuclideanSpace ℝ p) :
    weightedInner M x 0 = 0 := by
  simp [weightedInner_def]

theorem weightedNorm_smul (M : Matrix p p ℝ) (c : ℝ) (x : EuclideanSpace ℝ p) :
    weightedNorm M (c • x) = |c| * weightedNorm M x := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm]
  exact formNorm_smul (weightedBilinForm M) c x

theorem weightedNorm_neg (M : Matrix p p ℝ) (x : EuclideanSpace ℝ p) :
    weightedNorm M (-x) = weightedNorm M x := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm]
  exact formNorm_neg (weightedBilinForm M) x

theorem weightedNorm_add_sq {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ p) :
    weightedNorm M (x + y) ^ 2 =
      weightedNorm M x ^ 2 + 2 * weightedInner M x y + weightedNorm M y ^ 2 := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm, weightedNorm_eq_formNorm,
    ← weightedBilinForm_apply]
  exact formNorm_add_sq (isInnerProductForm_weightedBilinForm hM) x y

theorem weightedNorm_sub_sq {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ p) :
    weightedNorm M (x - y) ^ 2 =
      weightedNorm M x ^ 2 - 2 * weightedInner M x y + weightedNorm M y ^ 2 := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm, weightedNorm_eq_formNorm,
    ← weightedBilinForm_apply]
  exact formNorm_sub_sq (isInnerProductForm_weightedBilinForm hM) x y

theorem abs_weightedInner_le {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ p) :
    |weightedInner M x y| ≤ weightedNorm M x * weightedNorm M y := by
  rw [← weightedBilinForm_apply, weightedNorm_eq_formNorm, weightedNorm_eq_formNorm]
  exact abs_apply_le_formNorm_mul (isInnerProductForm_weightedBilinForm hM) x y

theorem weightedInner_le_weightedNorm_mul {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ p) :
    weightedInner M x y ≤ weightedNorm M x * weightedNorm M y :=
  (le_abs_self _).trans (abs_weightedInner_le hM x y)

theorem weightedNorm_add_le {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ p) :
    weightedNorm M (x + y) ≤ weightedNorm M x + weightedNorm M y := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm, weightedNorm_eq_formNorm]
  exact formNorm_add_le (isInnerProductForm_weightedBilinForm hM) x y

theorem weightedNorm_sub_le {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y z : EuclideanSpace ℝ p) :
    weightedNorm M (x - z) ≤ weightedNorm M (x - y) + weightedNorm M (y - z) := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm, weightedNorm_eq_formNorm]
  exact formNorm_sub_le (isInnerProductForm_weightedBilinForm hM) x y z

theorem abs_weightedNorm_sub_le {M : Matrix p p ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ p) :
    |weightedNorm M x - weightedNorm M y| ≤ weightedNorm M (x - y) := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm, weightedNorm_eq_formNorm]
  exact abs_formNorm_sub_formNorm_le (isInnerProductForm_weightedBilinForm hM) x y

theorem exists_mul_norm_le_weightedNorm {M : Matrix p p ℝ} (hM : M.PosDef) :
    ∃ c₁ > 0, ∀ x : EuclideanSpace ℝ p, c₁ * ‖x‖ ≤ weightedNorm M x := by
  obtain ⟨c₁, hc₁, h⟩ := exists_mul_formNorm_le_of_finiteDimensional
    (isInnerProductForm_innerₗ (EuclideanSpace ℝ p))
    (isInnerProductForm_weightedBilinForm hM)
  exact ⟨c₁, hc₁, fun x ↦ by simpa [formNorm_innerₗ, weightedNorm_eq_formNorm] using h x⟩

theorem exists_weightedNorm_le_mul_norm {M : Matrix p p ℝ} (hM : M.PosDef) :
    ∃ c₂ > 0, ∀ x : EuclideanSpace ℝ p, weightedNorm M x ≤ c₂ * ‖x‖ := by
  obtain ⟨c₂, hc₂, h⟩ := exists_formNorm_le_mul_of_finiteDimensional
    (isInnerProductForm_innerₗ (EuclideanSpace ℝ p))
    (isInnerProductForm_weightedBilinForm hM)
  exact ⟨c₂, hc₂, fun x ↦ by simpa [formNorm_innerₗ, weightedNorm_eq_formNorm] using h x⟩

/-- Convergence in `EuclideanSpace ℝ p` is equivalent to `‖u_j - v‖_M → 0`. -/
theorem tendsto_iff_tendsto_weightedNorm_sub {M : Matrix p p ℝ} (hM : M.PosDef)
    {α : Type*} {l : Filter α} {u : α → EuclideanSpace ℝ p} {v : EuclideanSpace ℝ p} :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun j ↦ weightedNorm M (u j - v)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨c₁, hc₁, hle₁⟩ := exists_mul_norm_le_weightedNorm hM
  obtain ⟨c₂, hc₂, hle₂⟩ := exists_weightedNorm_le_mul_norm hM
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlim : Tendsto (fun j ↦ c₂ * ‖u j - v‖) l (𝓝 0) := by
      have h1 := h.const_mul c₂
      rwa [mul_zero] at h1
    exact squeeze_zero (fun j ↦ weightedNorm_nonneg M _) (fun j ↦ hle₂ (u j - v)) hlim
  · have hlim : Tendsto (fun j ↦ weightedNorm M (u j - v) / c₁) l (𝓝 0) := by
      have h1 := h.div_const c₁
      rwa [zero_div] at h1
    refine squeeze_zero (fun j ↦ norm_nonneg _)
      (fun j ↦ (le_div_iff₀ hc₁).mpr (by rw [mul_comm]; exact hle₁ (u j - v))) hlim

theorem continuous_weightedInner (M : Matrix p p ℝ) :
    Continuous (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ p ↦ weightedInner M x.1 x.2) := by
  have hcont : Continuous (matVec M) :=
    (matVecLin M).continuous_of_finiteDimensional.congr (matVecLin_apply M)
  have h1 : Continuous (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ p ↦
      ⟪x.1, matVec M x.2⟫_ℝ) := continuous_fst.inner (hcont.comp continuous_snd)
  exact h1.congr fun x ↦ (weightedInner_def M x.1 x.2).symm

theorem continuous_weightedNorm (M : Matrix p p ℝ) :
    Continuous (weightedNorm M) := by
  have hcont : Continuous (matVec M) :=
    (matVecLin M).continuous_of_finiteDimensional.congr (matVecLin_apply M)
  have h1 : Continuous (fun x : EuclideanSpace ℝ p ↦ Real.sqrt ⟪x, matVec M x⟫_ℝ) :=
    Real.continuous_sqrt.comp (continuous_id.inner hcont)
  exact h1.congr fun x ↦ by rw [weightedNorm_def, weightedInner_def]

end WeightedNormAPI

/-! ### Proof of Lemma 1 (`lem: min dis`, `preliminary.tex:42-45`) -/

section MinimalDisplacement

variable {p : Type*} [Fintype p]

theorem IsWeightedAveraged.γ_pos {M : Matrix p p ℝ} {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T) :
    0 < γ := by
  rw [isWeightedAveraged_iff] at hT; exact hT.1.1

theorem IsWeightedAveraged.γ_lt_one {M : Matrix p p ℝ} {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T) :
    γ < 1 := by
  rw [isWeightedAveraged_iff] at hT; exact hT.1.2

/-- Rearranged `γ`-averaged inequality with positive coefficient `(1 - γ) / γ > 0`. -/
theorem IsWeightedAveraged.norm_sq_add_le {M : Matrix p p ℝ} {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₁ ζ₂ : EuclideanSpace ℝ p) :
    weightedNorm M (T ζ₁ - T ζ₂) ^ 2 +
        ((1 - γ) / γ) * weightedNorm M (ζ₁ - ζ₂ - T ζ₁ + T ζ₂) ^ 2 ≤
      weightedNorm M (ζ₁ - ζ₂) ^ 2 := by
  have h := (isWeightedAveraged_iff.mp hT).2 ζ₁ ζ₂
  have hrew : ((1 - γ) / γ) * weightedNorm M (ζ₁ - ζ₂ - T ζ₁ + T ζ₂) ^ 2 =
      -((γ - 1) / γ * weightedNorm M (ζ₁ - ζ₂ - T ζ₁ + T ζ₂) ^ 2) := by ring
  linarith

/-- Any `γ`-averaged operator with respect to `‖·‖_M` is nonexpansive with respect to `‖·‖_M`. -/
theorem IsWeightedAveraged.weightedNorm_sub_le {M : Matrix p p ℝ} {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₁ ζ₂ : EuclideanSpace ℝ p) :
    weightedNorm M (T ζ₁ - T ζ₂) ≤ weightedNorm M (ζ₁ - ζ₂) := by
  have hγ : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hT.γ_lt_one) hT.γ_pos
  have hsq : weightedNorm M (T ζ₁ - T ζ₂) * weightedNorm M (T ζ₁ - T ζ₂) ≤
      weightedNorm M (ζ₁ - ζ₂) * weightedNorm M (ζ₁ - ζ₂) := by
    nlinarith [hT.norm_sq_add_le ζ₁ ζ₂, sq_nonneg (weightedNorm M (ζ₁ - ζ₂ - T ζ₁ + T ζ₂))]
  exact nonneg_le_nonneg_of_sq_le_sq (weightedNorm_nonneg M _) hsq

/-- Any `γ`-averaged operator with respect to `‖·‖_M` (for positive definite `M`) is continuous. -/
theorem IsWeightedAveraged.continuous {M : Matrix p p ℝ} (hM : M.PosDef) {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T) :
    Continuous T := by
  obtain ⟨c₁, hc₁, hle₁⟩ := exists_mul_norm_le_weightedNorm hM
  obtain ⟨c₂, hc₂, hle₂⟩ := exists_weightedNorm_le_mul_norm hM
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (c₂ / c₁)) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : c₁ * ‖T x - T y‖ ≤ c₂ * ‖x - y‖ :=
    (hle₁ (T x - T y)).trans ((hT.weightedNorm_sub_le x y).trans (hle₂ (x - y)))
  rwa [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]

/-- Monotonicity of `I - T` with respect to `⟪·, ·⟫_M` for an `M`-averaged operator `T`. -/
theorem IsWeightedAveraged.weightedInner_displacement_nonneg {M : Matrix p p ℝ} (hM : M.PosDef)
    {γ : ℝ} {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (x y : EuclideanSpace ℝ p) :
    0 ≤ weightedInner M (x - y) ((T y - y) - (T x - x)) := by
  have hrew : (T y - y) - (T x - x) = (x - y) - (T x - T y) := by abel
  rw [hrew, weightedInner_sub_right, ← weightedNorm_sq hM, sq, sub_nonneg]
  exact (weightedInner_le_weightedNorm_mul hM (x - y) (T x - T y)).trans
    (mul_le_mul_of_nonneg_left (hT.weightedNorm_sub_le x y) (weightedNorm_nonneg M _))

/-- Existence of a resolvent fixed point `x_t` satisfying `x_t - ζ₀ = t • (T x_t - x_t)` for
any `t > 0`. -/
private lemma exists_resolvent_approx {M : Matrix p p ℝ} (hM : M.PosDef) {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₀ : EuclideanSpace ℝ p) {t : ℝ} (ht : 0 < t) :
    ∃ x : EuclideanSpace ℝ p, x - ζ₀ = t • (T x - x) := by
  let r : ℝ := t / (1 + t)
  have hr_pos : 0 < r := div_pos ht (by positivity)
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let S : EuclideanSpace ℝ p → EuclideanSpace ℝ p :=
    fun x ↦ (1 / (1 + t)) • ζ₀ + r • T x
  have hS_lip : ∀ x y, weightedNorm M (S x - S y) ≤ r * weightedNorm M (x - y) := fun x y ↦ by
    have hsub : S x - S y = r • (T x - T y) := by dsimp [S]; rw [smul_sub]; abel
    rw [hsub, weightedNorm_smul, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left (hT.weightedNorm_sub_le x y) hr_pos.le
  have hS_iter : ∀ n : ℕ,
      weightedNorm M (S^[n + 1] ζ₀ - S^[n] ζ₀) ≤
        weightedNorm M (S ζ₀ - ζ₀) * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc weightedNorm M (S^[n + 1 + 1] ζ₀ - S^[n + 1] ζ₀)
            = weightedNorm M (S (S^[n + 1] ζ₀) - S (S^[n] ζ₀)) := by
              rw [Function.iterate_succ_apply' S (n + 1) ζ₀,
                Function.iterate_succ_apply' S n ζ₀]
          _ ≤ r * weightedNorm M (S^[n + 1] ζ₀ - S^[n] ζ₀) := hS_lip _ _
          _ ≤ r * (weightedNorm M (S ζ₀ - ζ₀) * r ^ n) :=
              mul_le_mul_of_nonneg_left ih hr_pos.le
          _ = weightedNorm M (S ζ₀ - ζ₀) * r ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨c₁, hc₁, hle₁⟩ := exists_mul_norm_le_weightedNorm hM
  have hcauchy : CauchySeq (fun n : ℕ ↦ S^[n] ζ₀) := by
    refine cauchySeq_of_le_geometric r (weightedNorm M (S ζ₀ - ζ₀) / c₁) hr_lt fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
    exact (hle₁ _).trans (hS_iter n)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hS_cont : Continuous S :=
    continuous_const.add ((hT.continuous hM).const_smul r)
  have hSx : Tendsto (fun n : ℕ ↦ S^[n + 1] ζ₀) atTop (𝓝 (S x)) := by
    simp only [Function.iterate_succ_apply']
    exact (hS_cont.tendsto x).comp hx
  have hfix : S x = x := tendsto_nhds_unique hSx (hx.comp (tendsto_add_atTop_nat 1))
  refine ⟨x, ?_⟩
  have h1 : (1 + t) • x = ζ₀ + t • T x := by
    calc (1 + t) • x = (1 + t) • S x := by rw [hfix]
      _ = ((1 + t) * (1 / (1 + t))) • ζ₀ + ((1 + t) * r) • T x := by
          dsimp [S]; rw [smul_add, smul_smul, smul_smul]
      _ = ζ₀ + t • T x := by
          dsimp [r]
          rw [mul_one_div_cancel (by positivity), one_smul, mul_div_cancel₀ _ (by positivity)]
  rw [add_smul, one_smul] at h1
  have h2 : x = (ζ₀ + t • T x) - t • x := eq_sub_of_add_eq h1
  calc x - ζ₀ = ((ζ₀ + t • T x) - t • x) - ζ₀ := by nth_rw 1 [h2]
    _ = t • (T x - x) := by rw [smul_sub]; abel

/-- Key monotonicity inequality for resolvent displacements: if `x_s - ζ₀ = s • v_s` and
`x_t - ζ₀ = t • v_t` with `v_s = T x_s - x_s`, `v_t = T x_t - x_t`, and `0 < s ≤ t`, then
`‖v_s - v_t‖_M^2 ≤ ‖v_s‖_M^2 - ‖v_t‖_M^2`. -/
private lemma weightedNorm_resolvent_displacement_sub_sq_le {M : Matrix p p ℝ} (hM : M.PosDef)
    {γ : ℝ} {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    {ζ₀ xs xt : EuclideanSpace ℝ p} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hxs : xs - ζ₀ = s • (T xs - xs)) (hxt : xt - ζ₀ = t • (T xt - xt)) :
    weightedNorm M ((T xs - xs) - (T xt - xt)) ^ 2 ≤
      weightedNorm M (T xs - xs) ^ 2 - weightedNorm M (T xt - xt) ^ 2 := by
  have hmono := hT.weightedInner_displacement_nonneg hM xt xs
  have hdiff : xt - xs = (t - s) • (T xs - xs) - t • ((T xs - xs) - (T xt - xt)) := by
    calc xt - xs = (xt - ζ₀) - (xs - ζ₀) := by abel
      _ = t • (T xt - xt) - s • (T xs - xs) := by rw [hxt, hxs]
      _ = (t - s) • (T xs - xs) - t • ((T xs - xs) - (T xt - xt)) := by
          ext i; simp; ring
  set vs := T xs - xs
  set vt := T xt - xt
  rw [hdiff, weightedInner_sub_left, weightedInner_smul_left, weightedInner_smul_left,
    ← weightedNorm_sq hM] at hmono
  have hid : 2 * weightedInner M vs (vs - vt) =
      weightedNorm M vs ^ 2 - weightedNorm M vt ^ 2 + weightedNorm M (vs - vt) ^ 2 := by
    have hsq := weightedNorm_sub_sq hM vs (vs - vt)
    rw [show vs - (vs - vt) = vt by abel] at hsq
    linarith
  have hcomb : (t + s) * weightedNorm M (vs - vt) ^ 2 ≤
      (t - s) * (weightedNorm M vs ^ 2 - weightedNorm M vt ^ 2) := by
    nlinarith
  have hnonneg : 0 ≤ weightedNorm M vs ^ 2 - weightedNorm M vt ^ 2 := by
    by_cases hts : t = s
    · subst hts
      have h0 : weightedNorm M (vs - vt) ^ 2 = 0 := by nlinarith
      have hvs_eq : vs = vt := sub_eq_zero.mp ((weightedNorm_eq_zero_iff hM).mp
        (sq_eq_zero_iff.mp h0))
      simp [hvs_eq]
    · have hts_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hst (Ne.symm hts))
      have hprod : 0 ≤ (t - s) * (weightedNorm M vs ^ 2 - weightedNorm M vt ^ 2) :=
        le_trans (mul_nonneg (by linarith) (sq_nonneg _)) hcomb
      exact nonneg_of_mul_nonneg_right hprod hts_pos
  have hle : (t + s) * weightedNorm M (vs - vt) ^ 2 ≤
      (t + s) * (weightedNorm M vs ^ 2 - weightedNorm M vt ^ 2) := by
    calc (t + s) * weightedNorm M (vs - vt) ^ 2
        ≤ (t - s) * (weightedNorm M vs ^ 2 - weightedNorm M vt ^ 2) := hcomb
      _ ≤ (t + s) * (weightedNorm M vs ^ 2 - weightedNorm M vt ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hnonneg
  exact le_of_mul_le_mul_left hle (by linarith)

/-- Existence of the minimal-displacement vector `ζBar` satisfying
`‖ζBar‖_M^2 ≤ ⟪ζBar, T z - z⟫_M` for all `z : ℝ^p`, together with approximants `y_k` such that
`T y_k - y_k → ζBar`. -/
private lemma exists_minimal_displacement_vector {M : Matrix p p ℝ} (hM : M.PosDef) {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₀ : EuclideanSpace ℝ p) :
    ∃ ζBar : EuclideanSpace ℝ p,
      (∀ z : EuclideanSpace ℝ p, weightedNorm M ζBar ^ 2 ≤ weightedInner M ζBar (T z - z)) ∧
      (∀ ε > 0, ∃ z : EuclideanSpace ℝ p, weightedNorm M (T z - z) < weightedNorm M ζBar + ε) := by
  have hex : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ p, y - ζ₀ = ((k : ℝ) + 1) • (T y - y) :=
    fun k ↦ exists_resolvent_approx hM hT ζ₀ (by positivity)
  choose y hy using hex
  let w : ℕ → EuclideanSpace ℝ p := fun k ↦ T (y k) - y k
  have hstep : ∀ {k l : ℕ}, k ≤ l →
      weightedNorm M (w k - w l) ^ 2 ≤ weightedNorm M (w k) ^ 2 - weightedNorm M (w l) ^ 2 :=
    fun {k l} hkl ↦
      weightedNorm_resolvent_displacement_sub_sq_le hM hT (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hkl 1) (hy k) (hy l)
  have hanti : Antitone (fun k : ℕ ↦ weightedNorm M (w k) ^ 2) := fun k l hkl ↦ by
    have h := hstep hkl
    linarith [sq_nonneg (weightedNorm M (w k - w l))]
  have hlim_sq : Tendsto (fun k : ℕ ↦ weightedNorm M (w k) ^ 2) atTop
      (𝓝 (⨅ k : ℕ, weightedNorm M (w k) ^ 2)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have hcauchy_sq : CauchySeq (fun k : ℕ ↦ weightedNorm M (w k) ^ 2) := hlim_sq.cauchySeq
  obtain ⟨c₁, hc₁, hle₁⟩ := exists_mul_norm_le_weightedNorm hM
  have hcauchy_w : CauchySeq w := by
    rw [Metric.cauchySeq_iff] at hcauchy_sq ⊢
    intro ε hε
    have hε' : 0 < (c₁ * ε) ^ 2 := by positivity
    obtain ⟨N, hN⟩ := hcauchy_sq ((c₁ * ε) ^ 2) hε'
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have hdist_sq : weightedNorm M (w k - w l) ^ 2 < (c₁ * ε) ^ 2 := by
      rcases le_total k l with hkl | hlk
      · have h1 := hstep hkl
        have h2 := hN k hk l hl
        have hnonneg : 0 ≤ weightedNorm M (w k) ^ 2 - weightedNorm M (w l) ^ 2 :=
          sub_nonneg.mpr (hanti hkl)
        rw [Real.dist_eq, abs_of_nonneg hnonneg] at h2
        linarith
      · rw [weightedNorm_sub_comm]
        have h1 := hstep hlk
        have h2 := hN l hl k hk
        have hnonneg : 0 ≤ weightedNorm M (w l) ^ 2 - weightedNorm M (w k) ^ 2 :=
          sub_nonneg.mpr (hanti hlk)
        rw [Real.dist_eq, abs_of_nonneg hnonneg] at h2
        linarith
    have hnorm_lt : c₁ * ‖w k - w l‖ < c₁ * ε := by
      have h1 : (c₁ * ‖w k - w l‖) ^ 2 < (c₁ * ε) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (hle₁ (w k - w l)) 2).trans_lt hdist_sq
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left hnorm_lt hc₁.le
  obtain ⟨ζBar, hζBar⟩ := cauchySeq_tendsto_of_complete hcauchy_w
  refine ⟨ζBar, fun z ↦ ?_, fun ε hε ↦ ?_⟩
  · have hineq : ∀ k : ℕ,
        0 ≤ weightedInner M (w k) ((T z - z) - w k) +
          (1 / ((k : ℝ) + 1)) * weightedInner M (ζ₀ - z) ((T z - z) - w k) := fun k ↦ by
      have hm := hT.weightedInner_displacement_nonneg hM (y k) z
      have hyz : y k - z = ((k : ℝ) + 1) • w k + (ζ₀ - z) := by
        calc y k - z = (y k - ζ₀) + (ζ₀ - z) := by abel
          _ = ((k : ℝ) + 1) • w k + (ζ₀ - z) := by rw [hy k]
      rw [hyz, weightedInner_add_left, weightedInner_smul_left] at hm
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv := div_nonneg hm hk_pos.le
      rwa [add_div, mul_div_cancel_left₀ _ hk_pos.ne', ← one_div_mul_eq_div] at hdiv
    have hlim1 : Tendsto (fun k : ℕ ↦ weightedInner M (w k) ((T z - z) - w k)) atTop
        (𝓝 (weightedInner M ζBar ((T z - z) - ζBar))) :=
      (continuous_weightedInner M).tendsto (ζBar, (T z - z) - ζBar) |>.comp
        (hζBar.prodMk_nhds (tendsto_const_nhds.sub hζBar))
    have hlim2 : Tendsto (fun k : ℕ ↦
        (1 / ((k : ℝ) + 1)) * weightedInner M (ζ₀ - z) ((T z - z) - w k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ ↦ weightedInner M (ζ₀ - z) ((T z - z) - w k)) atTop
          (𝓝 (weightedInner M (ζ₀ - z) ((T z - z) - ζBar))) :=
        (continuous_weightedInner M).tendsto (ζ₀ - z, (T z - z) - ζBar) |>.comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.sub hζBar))
      have hmul := h1.mul h2
      rwa [zero_mul] at hmul
    have hlim : Tendsto (fun k : ℕ ↦
        weightedInner M (w k) ((T z - z) - w k) +
          (1 / ((k : ℝ) + 1)) * weightedInner M (ζ₀ - z) ((T z - z) - w k)) atTop
        (𝓝 (weightedInner M ζBar ((T z - z) - ζBar))) := by
      have hadd := hlim1.add hlim2
      rwa [add_zero] at hadd
    have hge : 0 ≤ weightedInner M ζBar ((T z - z) - ζBar) :=
      ge_of_tendsto hlim (Eventually.of_forall hineq)
    rw [weightedInner_sub_right, ← weightedNorm_sq hM, sub_nonneg] at hge
    exact hge
  · have hnorm_lim : Tendsto (fun k : ℕ ↦ weightedNorm M (w k)) atTop
        (𝓝 (weightedNorm M ζBar)) :=
      ((continuous_weightedNorm M).tendsto ζBar).comp hζBar
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) ε hε
    refine ⟨y N, ?_⟩
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.2]

/-- Orbit distance bound for an `M`-averaged operator `T`:
`‖T^[j] ζ₀ - ζ₀‖_M ≤ j * ‖T z - z‖_M + 2 * ‖ζ₀ - z‖_M`. -/
private lemma weightedNorm_iterate_sub_le {M : Matrix p p ℝ} (hM : M.PosDef) {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₀ z : EuclideanSpace ℝ p) (j : ℕ) :
    weightedNorm M (T^[j] ζ₀ - ζ₀) ≤
      (j : ℝ) * weightedNorm M (T z - z) + 2 * weightedNorm M (ζ₀ - z) := by
  have h1 : ∀ k : ℕ, weightedNorm M (T^[k] ζ₀ - T^[k] z) ≤ weightedNorm M (ζ₀ - z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (hT.weightedNorm_sub_le _ _).trans ih
  have h2 : ∀ k : ℕ, weightedNorm M (T^[k] z - z) ≤ (k : ℝ) * weightedNorm M (T z - z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have htri := weightedNorm_sub_le hM (T^[k + 1] z) (T z) z
        have hne : weightedNorm M (T^[k + 1] z - T z) ≤ weightedNorm M (T^[k] z - z) := by
          rw [Function.iterate_succ_apply']
          exact hT.weightedNorm_sub_le _ _
        push_cast
        linarith
  have htri1 := weightedNorm_sub_le hM (T^[j] ζ₀) (T^[j] z) ζ₀
  have htri2 := weightedNorm_sub_le hM (T^[j] z) z ζ₀
  rw [weightedNorm_sub_comm M z ζ₀] at htri2
  linarith [h1 j, h2 j]

/-- Lower inner-product bound along the orbit:
`j * ‖ζBar‖_M^2 ≤ ⟪ζBar, T^[j] ζ₀ - ζ₀⟫_M`. -/
private lemma mul_weightedNorm_sq_le_iterate_sub {M : Matrix p p ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} {ζBar : EuclideanSpace ℝ p}
    (hvar : ∀ z : EuclideanSpace ℝ p, weightedNorm M ζBar ^ 2 ≤ weightedInner M ζBar (T z - z))
    (ζ₀ : EuclideanSpace ℝ p) (j : ℕ) :
    (j : ℝ) * weightedNorm M ζBar ^ 2 ≤ weightedInner M ζBar (T^[j] ζ₀ - ζ₀) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hstep := hvar (T^[j] ζ₀)
      have hsplit : T^[j + 1] ζ₀ - ζ₀ = (T (T^[j] ζ₀) - T^[j] ζ₀) + (T^[j] ζ₀ - ζ₀) := by
        rw [Function.iterate_succ_apply']; abel
      rw [hsplit, weightedInner_add_right, Nat.cast_succ]
      linarith

/-- If `‖ζBar‖_M^2 ≤ ⟪u_j, ζBar⟫_M` for eventually all `j` and `‖u_j‖_M → ‖ζBar‖_M`, then
`u_j → ζBar`. -/
private lemma tendsto_of_weightedInner_ge_of_tendsto_weightedNorm {M : Matrix p p ℝ}
    (hM : M.PosDef) {u : ℕ → EuclideanSpace ℝ p} {ζBar : EuclideanSpace ℝ p}
    (hinner : ∀ᶠ j in atTop, weightedNorm M ζBar ^ 2 ≤ weightedInner M (u j) ζBar)
    (hnorm : Tendsto (fun j ↦ weightedNorm M (u j)) atTop (𝓝 (weightedNorm M ζBar))) :
    Tendsto u atTop (𝓝 ζBar) := by
  rw [tendsto_iff_tendsto_weightedNorm_sub hM]
  have hsq_lim : Tendsto (fun j ↦ weightedNorm M (u j) ^ 2 - weightedNorm M ζBar ^ 2) atTop
      (𝓝 0) := by
    have h1 := (hnorm.pow 2).sub_const (weightedNorm M ζBar ^ 2)
    rwa [sub_self] at h1
  have hsq_zero : Tendsto (fun j ↦ weightedNorm M (u j - ζBar) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_lim
      (Eventually.of_forall fun j ↦ sq_nonneg _) ?_
    filter_upwards [hinner] with j hj
    rw [weightedNorm_sub_sq hM]
    linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun j ↦ Real.sqrt_sq (weightedNorm_nonneg M _)

/-- If `‖ζBar‖_M^2 ≤ ⟪u, ζBar⟫_M`, then `‖ζBar‖_M ≤ ‖u‖_M`. -/
private lemma weightedNorm_le_of_sq_le_weightedInner {M : Matrix p p ℝ} (hM : M.PosDef)
    {u ζBar : EuclideanSpace ℝ p}
    (h : weightedNorm M ζBar ^ 2 ≤ weightedInner M u ζBar) :
    weightedNorm M ζBar ≤ weightedNorm M u := by
  have hcs := weightedInner_le_weightedNorm_mul hM u ζBar
  have hsq : weightedNorm M ζBar * weightedNorm M ζBar ≤
      weightedNorm M u * weightedNorm M u := by
    by_cases h0 : weightedNorm M ζBar = 0
    · rw [h0, mul_zero]; exact mul_self_nonneg _
    · have hpos : 0 < weightedNorm M ζBar :=
        lt_of_le_of_ne (weightedNorm_nonneg M ζBar) (Ne.symm h0)
      have hle : weightedNorm M ζBar ≤ weightedNorm M u := by
        nlinarith
      exact mul_self_le_mul_self (weightedNorm_nonneg M _) hle
  exact nonneg_le_nonneg_of_sq_le_sq (weightedNorm_nonneg M _) hsq

/-- Multi-step difference decay for a `γ`-averaged operator `T`: for every `m : ℕ` and
`Δ j = T^[j + 1] ζ₀ - T^[j] ζ₀`, `‖Δ (j + m) - Δ j‖_M → 0` as `j → ∞`, and
`‖T^[j + m] ζ₀ - T^[j] ζ₀‖_M ≤ ‖T^[m] ζ₀ - ζ₀‖_M` for all `j : ℕ`. -/
private lemma tendsto_weightedNorm_displacement_shift_sub {M : Matrix p p ℝ} {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₀ : EuclideanSpace ℝ p) (m : ℕ) :
    (∀ j : ℕ, weightedNorm M (T^[j + m] ζ₀ - T^[j] ζ₀) ≤ weightedNorm M (T^[m] ζ₀ - ζ₀)) ∧
    Tendsto (fun j : ℕ ↦
      weightedNorm M ((T^[j + m + 1] ζ₀ - T^[j + m] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀)))
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun j ↦ weightedNorm M (T^[j + m] ζ₀ - T^[j] ζ₀) ^ 2
  let d : ℕ → ℝ := fun j ↦
    weightedNorm M ((T^[j + m + 1] ζ₀ - T^[j + m] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀))
  have hc_pos : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hT.γ_lt_one) hT.γ_pos
  have hstep : ∀ j : ℕ, a (j + 1) + ((1 - γ) / γ) * d j ^ 2 ≤ a j := fun j ↦ by
    have h := hT.norm_sq_add_le (T^[j + m] ζ₀) (T^[j] ζ₀)
    have h1 : T (T^[j + m] ζ₀) = T^[j + m + 1] ζ₀ := (Function.iterate_succ_apply' T _ ζ₀).symm
    have h2 : T (T^[j] ζ₀) = T^[j + 1] ζ₀ := (Function.iterate_succ_apply' T _ ζ₀).symm
    have h3 : j + 1 + m = j + m + 1 := by omega
    have h4 : T^[j + m] ζ₀ - T^[j] ζ₀ - T (T^[j + m] ζ₀) + T (T^[j] ζ₀) =
        -((T^[j + m + 1] ζ₀ - T^[j + m] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀)) := by
      rw [h1, h2]; abel
    change weightedNorm M (T^[j + 1 + m] ζ₀ - T^[j + 1] ζ₀) ^ 2 +
        ((1 - γ) / γ) *
          weightedNorm M ((T^[j + m + 1] ζ₀ - T^[j + m] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀)) ^ 2 ≤
      weightedNorm M (T^[j + m] ζ₀ - T^[j] ζ₀) ^ 2
    rw [h3]
    rw [h4, weightedNorm_neg, h1, h2] at h
    exact h
  have hanti : Antitone a := antitone_nat_of_succ_le fun j ↦ by
    linarith [hstep j, sq_nonneg (d j), mul_nonneg hc_pos.le (sq_nonneg (d j))]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hle : a j ≤ a 0 := hanti (Nat.zero_le j)
    change weightedNorm M (T^[j + m] ζ₀ - T^[j] ζ₀) ^ 2 ≤
      weightedNorm M (T^[0 + m] ζ₀ - T^[0] ζ₀) ^ 2 at hle
    rw [Nat.zero_add, Function.iterate_zero_apply] at hle
    exact nonneg_le_nonneg_of_sq_le_sq (weightedNorm_nonneg M _)
      (by nlinarith)
  · have hlim_a : Tendsto a atTop (𝓝 (⨅ j : ℕ, a j)) :=
      tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨j, rfl⟩; exact sq_nonneg _⟩
    have hdiff_a : Tendsto (fun j : ℕ ↦ (γ / (1 - γ)) * (a j - a (j + 1))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun j : ℕ ↦ a j - a (j + 1)) atTop (𝓝 0) := by
        have h1 := hlim_a.sub (hlim_a.comp (tendsto_add_atTop_nat 1))
        rwa [sub_self] at h1
      have h1 := hsub.const_mul (γ / (1 - γ))
      rwa [mul_zero] at h1
    have hd_sq : Tendsto (fun j : ℕ ↦ d j ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_a
        (fun j ↦ sq_nonneg _) fun j ↦ ?_
      have h1 : ((1 - γ) / γ) * d j ^ 2 ≤ a j - a (j + 1) := by linarith [hstep j]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hT.γ_pos (sub_pos.mpr hT.γ_lt_one)).le
      have hcancel : (γ / (1 - γ)) * ((1 - γ) / γ) = 1 := by
        have hne1 : 1 - γ ≠ 0 := (sub_pos.mpr hT.γ_lt_one).ne'
        have hne2 : γ ≠ 0 := hT.γ_pos.ne'
        field_simp
      rwa [← mul_assoc, hcancel, one_mul] at h2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hd_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun j ↦ Real.sqrt_sq (weightedNorm_nonneg M _)

/-- Telescoping bound on step differences: for `Δ j = T^[j + 1] ζ₀ - T^[j] ζ₀` and `m : ℕ`,
`m * ‖Δ j‖_M ≤ ‖T^[m] ζ₀ - ζ₀‖_M + ∑ i ∈ Finset.range m, ‖Δ (j + i) - Δ j‖_M`. -/
private lemma mul_weightedNorm_displacement_le_sum {M : Matrix p p ℝ} (hM : M.PosDef) {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₀ : EuclideanSpace ℝ p) (m j : ℕ) :
    (m : ℝ) * weightedNorm M (T^[j + 1] ζ₀ - T^[j] ζ₀) ≤
      weightedNorm M (T^[m] ζ₀ - ζ₀) +
        ∑ i ∈ Finset.range m,
          weightedNorm M ((T^[j + i + 1] ζ₀ - T^[j + i] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀)) := by
  let Δ : ℕ → EuclideanSpace ℝ p := fun k ↦ T^[k + 1] ζ₀ - T^[k] ζ₀
  have htel : ∀ k : ℕ,
      (k : ℝ) • Δ j = (T^[j + k] ζ₀ - T^[j] ζ₀) - ∑ i ∈ Finset.range k, (Δ (j + i) - Δ j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ, add_smul, one_smul, ih]
        have h1 : T^[j + (k + 1)] ζ₀ - T^[j] ζ₀ = (T^[j + k] ζ₀ - T^[j] ζ₀) + Δ (j + k) := by
          change T^[j + (k + 1)] ζ₀ - T^[j] ζ₀ =
            (T^[j + k] ζ₀ - T^[j] ζ₀) + (T^[j + k + 1] ζ₀ - T^[j + k] ζ₀)
          rw [← Nat.add_assoc]; abel
        rw [h1]; abel
  have hnorm_sum : ∀ k : ℕ,
      weightedNorm M (∑ i ∈ Finset.range k, (Δ (j + i) - Δ j)) ≤
        ∑ i ∈ Finset.range k, weightedNorm M (Δ (j + i) - Δ j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have htri := weightedNorm_add_le hM
          (∑ i ∈ Finset.range k, (Δ (j + i) - Δ j)) (Δ (j + k) - Δ j)
        linarith
  have h1 : (m : ℝ) * weightedNorm M (Δ j) = weightedNorm M ((m : ℝ) • Δ j) := by
    rw [weightedNorm_smul, abs_of_nonneg (Nat.cast_nonneg m)]
  change (m : ℝ) * weightedNorm M (Δ j) ≤
    weightedNorm M (T^[m] ζ₀ - ζ₀) + ∑ i ∈ Finset.range m, weightedNorm M (Δ (j + i) - Δ j)
  rw [h1, htel m]
  have htri := weightedNorm_add_le hM (T^[j + m] ζ₀ - T^[j] ζ₀)
    (-(∑ i ∈ Finset.range m, (Δ (j + i) - Δ j)))
  rw [← sub_eq_add_neg, weightedNorm_neg] at htri
  have hshift := (tendsto_weightedNorm_displacement_shift_sub hT ζ₀ m).1 j
  linarith [hnorm_sum m]

/-- **Lemma 1** (`preliminary.tex:42-45`, `lem: min dis`, \cite[Lem. 5.1]{banjac2019infeasibility}):
Let `M ∈ ℝ^{p×p}` be symmetric positive definite and `T : ℝ^p → ℝ^p` be a `γ`-averaged operator for
some `γ ∈ (0, 1)` with respect to `‖·‖_M`. For any `ζ₀ ∈ ℝ^p` and `ζ (j + 1) = T (ζ j)` with
`ζ 0 = ζ₀`, there exists `ζBar ∈ ℝ^p` (the minimal-displacement vector of `T`) such that
`lim_{j→∞} ζ^j / j = lim_{j→∞} (ζ^{j+1} - ζ^j) = ζBar`. -/
theorem exists_minimal_displacement_tendsto {M : Matrix p p ℝ} (hM : M.PosDef) {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} (hT : IsWeightedAveraged M γ T)
    (ζ₀ : EuclideanSpace ℝ p) {ζ : ℕ → EuclideanSpace ℝ p} (hζ0 : ζ 0 = ζ₀)
    (hζ_succ : ∀ j : ℕ, ζ (j + 1) = T (ζ j)) :
    ∃ ζBar : EuclideanSpace ℝ p,
      Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • ζ j) atTop (𝓝 ζBar) ∧
      Tendsto (fun j : ℕ ↦ ζ (j + 1) - ζ j) atTop (𝓝 ζBar) := by
  have hζ_iter : ∀ j : ℕ, ζ j = T^[j] ζ₀ := by
    intro j
    induction j with
    | zero => exact hζ0
    | succ j ih => rw [hζ_succ j, ih, Function.iterate_succ_apply']
  obtain ⟨ζBar, hvar, hinf⟩ := exists_minimal_displacement_vector hM hT ζ₀
  -- Step 1: Show ‖(ζ j - ζ₀) / j‖_M → ‖ζBar‖_M, hence (ζ j - ζ₀) / j → ζBar.
  have hinner_cesaro : ∀ᶠ j : ℕ in atTop,
      weightedNorm M ζBar ^ 2 ≤ weightedInner M (((j : ℝ)⁻¹) • (ζ j - ζ₀)) ζBar := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_real : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    rw [weightedInner_symm hM, weightedInner_smul_right, hζ_iter j,
      inv_mul_eq_div, le_div_iff₀ hj_real, mul_comm]
    exact mul_weightedNorm_sq_le_iterate_sub hvar ζ₀ j
  have hnorm_cesaro : Tendsto (fun j : ℕ ↦ weightedNorm M (((j : ℝ)⁻¹) • (ζ j - ζ₀)))
      atTop (𝓝 (weightedNorm M ζBar)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨z, hz⟩ := hinf (ε / 2) (half_pos hε)
    have htail : Tendsto (fun j : ℕ ↦ (2 * weightedNorm M (ζ₀ - z)) / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
    refine ⟨max N 1, fun j hj ↦ ?_⟩
    have hj_pos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hj)
    have hj_real : (0 : ℝ) < j := Nat.cast_pos.mpr hj_pos
    have hlow : weightedNorm M ζBar ≤ weightedNorm M (((j : ℝ)⁻¹) • (ζ j - ζ₀)) := by
      refine weightedNorm_le_of_sq_le_weightedInner hM ?_
      rw [weightedInner_symm hM, weightedInner_smul_right, hζ_iter j,
        inv_mul_eq_div, le_div_iff₀ hj_real, mul_comm]
      exact mul_weightedNorm_sq_le_iterate_sub hvar ζ₀ j
    have hup : weightedNorm M (((j : ℝ)⁻¹) • (ζ j - ζ₀)) ≤
        weightedNorm M (T z - z) + (2 * weightedNorm M (ζ₀ - z)) / (j : ℝ) := by
      rw [weightedNorm_smul, abs_of_pos (inv_pos.mpr hj_real), hζ_iter j, inv_mul_eq_div,
        div_le_iff₀ hj_real, add_mul, div_mul_cancel₀ _ hj_real.ne', mul_comm _ (j : ℝ)]
      exact weightedNorm_iterate_sub_le hM hT ζ₀ z j
    have h1 := hN j ((le_max_left N 1).trans hj)
    have hdiv_nonneg : 0 ≤ (2 * weightedNorm M (ζ₀ - z)) / (j : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (weightedNorm_nonneg M _)) hj_real.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg] at h1
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hcesaro_sub : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • (ζ j - ζ₀)) atTop (𝓝 ζBar) :=
    tendsto_of_weightedInner_ge_of_tendsto_weightedNorm hM hinner_cesaro hnorm_cesaro
  have hζ₀_div : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • ζ₀) atTop (𝓝 0) := by
    have h1 :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const ζ₀
    rwa [zero_smul] at h1
  have hcesaro : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) • ζ j) atTop (𝓝 ζBar) := by
    have hadd := hcesaro_sub.add hζ₀_div
    rw [add_zero] at hadd
    exact hadd.congr fun j ↦ by rw [smul_sub, sub_add_cancel]
  -- Step 2: Show ‖ζ (j + 1) - ζ j‖_M → ‖ζBar‖_M, hence ζ (j + 1) - ζ j → ζBar.
  have hinner_diff : ∀ᶠ j : ℕ in atTop,
      weightedNorm M ζBar ^ 2 ≤ weightedInner M (ζ (j + 1) - ζ j) ζBar := by
    refine Eventually.of_forall fun j ↦ ?_
    rw [weightedInner_symm hM, hζ_succ j]
    exact hvar (ζ j)
  have hnorm_diff : Tendsto (fun j : ℕ ↦ weightedNorm M (ζ (j + 1) - ζ j))
      atTop (𝓝 (weightedNorm M ζBar)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hnorm_cesaro) (ε / 2) (half_pos hε)
    let m : ℕ := max M₁ 1
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M₁ 1)
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hm_lt : weightedNorm M (((m : ℝ)⁻¹) • (ζ m - ζ₀)) < weightedNorm M ζBar + ε / 2 := by
      have h := hM₁ m (le_max_left M₁ 1)
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.2]
    have hsum_zero : Tendsto (fun j : ℕ ↦
        (∑ i ∈ Finset.range m,
          weightedNorm M ((T^[j + i + 1] ζ₀ - T^[j + i] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀))) /
            (m : ℝ)) atTop (𝓝 0) := by
      have hsum : ∀ k : ℕ, Tendsto (fun j : ℕ ↦
          ∑ i ∈ Finset.range k,
            weightedNorm M ((T^[j + i + 1] ζ₀ - T^[j + i] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀)))
          atTop (𝓝 0) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            have h1 := ih.add (tendsto_weightedNorm_displacement_shift_sub hT ζ₀ k).2
            rw [add_zero] at h1
            exact h1.congr fun j ↦ (Finset.sum_range_succ _ k).symm
      have hdiv := (hsum m).div_const (m : ℝ)
      rwa [zero_div] at hdiv
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_zero) (ε / 2) (half_pos hε)
    refine ⟨N, fun j hj ↦ ?_⟩
    have hlow : weightedNorm M ζBar ≤ weightedNorm M (ζ (j + 1) - ζ j) := by
      refine weightedNorm_le_of_sq_le_weightedInner hM ?_
      rw [weightedInner_symm hM, hζ_succ j]
      exact hvar (ζ j)
    have hup : weightedNorm M (ζ (j + 1) - ζ j) ≤
        weightedNorm M (((m : ℝ)⁻¹) • (ζ m - ζ₀)) +
          (∑ i ∈ Finset.range m,
            weightedNorm M ((T^[j + i + 1] ζ₀ - T^[j + i] ζ₀) - (T^[j + 1] ζ₀ - T^[j] ζ₀))) /
              (m : ℝ) := by
      rw [hζ_iter (j + 1), hζ_iter j, hζ_iter m, weightedNorm_smul,
        abs_of_pos (inv_pos.mpr hm_real), inv_mul_eq_div, ← add_div, le_div_iff₀ hm_real,
        mul_comm]
      exact mul_weightedNorm_displacement_le_sum hM hT ζ₀ m j
    have h1 := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ weightedNorm_nonneg M _) hm_real.le)] at h1
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  exact ⟨ζBar, hcesaro,
    tendsto_of_weightedInner_ge_of_tendsto_weightedNorm hM hinner_diff hnorm_diff⟩

end MinimalDisplacement

/-! ### Proof of Remark 1 (`rem: alpha beta`, `method.tex:60-65`) -/

section RemarkAlphaBeta

variable {n m : ℕ}

/-- **Remark 1** (`method.tex:60-65`, `rem: alpha beta`): when `P ≠ 0` or `H ≠ 0`, the step-size
conditions `α > 0`, `β > 0`, and `α (‖P‖ + β ‖H‖^2) < 1` in Lemma 2 are equivalent to
`0 < α < 2 / (√(‖P‖^2 + 4 ω ‖H‖^2) + ‖P‖)` and `β = ω α` for some `ω > 0`. -/
theorem stepSize_iff_exists_omega {P : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin m) (Fin n) ℝ} (hPH : P ≠ 0 ∨ H ≠ 0) (α β : ℝ) :
    (0 < α ∧ 0 < β ∧ α * (‖P‖ + β * ‖H‖ ^ 2) < 1) ↔
      ∃ ω > 0, 0 < α ∧
        α < 2 / (Real.sqrt (‖P‖ ^ 2 + 4 * ω * ‖H‖ ^ 2) + ‖P‖) ∧ β = ω * α := by
  have hPH_pos : 0 < ‖P‖ ∨ 0 < ‖H‖ := by
    rcases hPH with hP | hH
    · exact Or.inl (norm_pos_iff.mpr hP)
    · exact Or.inr (norm_pos_iff.mpr hH)
  have hdenom_pos : ∀ {ω : ℝ}, 0 < ω → 0 < Real.sqrt (‖P‖ ^ 2 + 4 * ω * ‖H‖ ^ 2) + ‖P‖ := by
    intro ω hω
    have hrad_pos : 0 < ‖P‖ ^ 2 + 4 * ω * ‖H‖ ^ 2 := by
      rcases hPH_pos with hP | hH
      · positivity
      · positivity
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hrad_pos) (norm_nonneg P)
  have hquad_iff : ∀ {ω : ℝ}, 0 < ω → 0 < α →
      (α * (‖P‖ + (ω * α) * ‖H‖ ^ 2) < 1 ↔
        α < 2 / (Real.sqrt (‖P‖ ^ 2 + 4 * ω * ‖H‖ ^ 2) + ‖P‖)) := by
    intro ω hω hα
    set S := Real.sqrt (‖P‖ ^ 2 + 4 * ω * ‖H‖ ^ 2)
    have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S ^ 2 = ‖P‖ ^ 2 + 4 * ω * ‖H‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hS_ge : ‖P‖ ≤ S := by
      have : ‖P‖ * ‖P‖ ≤ S * S := by nlinarith
      exact nonneg_le_nonneg_of_sq_le_sq hS_nonneg this
    have hid : (2 - α * ‖P‖) ^ 2 - (α * S) ^ 2 =
        4 * (1 - α * (‖P‖ + (ω * α) * ‖H‖ ^ 2)) := by
      calc (2 - α * ‖P‖) ^ 2 - (α * S) ^ 2
          = (2 - α * ‖P‖) ^ 2 - α ^ 2 * S ^ 2 := by ring
        _ = (2 - α * ‖P‖) ^ 2 - α ^ 2 * (‖P‖ ^ 2 + 4 * ω * ‖H‖ ^ 2) := by rw [hS_sq]
        _ = 4 * (1 - α * (‖P‖ + (ω * α) * ‖H‖ ^ 2)) := by ring
    rw [lt_div_iff₀ (hdenom_pos hω)]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hterm_nonneg : 0 ≤ (ω * α) * ‖H‖ ^ 2 := by positivity
      have hαP_lt : α * ‖P‖ < 1 := by nlinarith
      have h2pos : 0 < 2 - α * ‖P‖ := by linarith
      have hsq_lt : (α * S) ^ 2 < (2 - α * ‖P‖) ^ 2 := by linarith
      have h_lt : α * S < 2 - α * ‖P‖ :=
        lt_of_pow_lt_pow_left₀ 2 h2pos.le hsq_lt
      linarith
    · have h_lt : α * S < 2 - α * ‖P‖ := by linarith
      have hαS_nonneg : 0 ≤ α * S := by positivity
      have hsq_lt : (α * S) ^ 2 < (2 - α * ‖P‖) ^ 2 := by nlinarith
      linarith
  refine ⟨fun ⟨hα, hβ, hlt⟩ ↦ ?_, fun ⟨ω, hω, hα, hlt, hβ⟩ ↦ ?_⟩
  · refine ⟨β / α, div_pos hβ hα, hα, ?_, (div_mul_cancel₀ β hα.ne').symm⟩
    rw [← hquad_iff (div_pos hβ hα) hα, div_mul_cancel₀ β hα.ne']
    exact hlt
  · refine ⟨hα, by rw [hβ]; positivity, ?_⟩
    rw [hβ, hquad_iff hω hα]
    exact hlt

end RemarkAlphaBeta

/-! ### Proof of Lemma 2 (`lem: nonexpansive`, `method.tex:45-54` & `appendix/lem.tex`) -/

section LemmaNonexpansive

variable {n m : ℕ}

/-- Explicit block decomposition of `matVec (blockMetricMatrix P H α β) (stackVec ξ η)`. -/
theorem matVec_blockMetricMatrix (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    matVec (blockMetricMatrix P H α β) (stackVec ξ η) =
      stackVec ((1 / α) • ξ - matVec P ξ - matVec Hᵀ η)
        (-matVec H ξ + (1 / β) • η) := by
  have h1 : (stackVec ξ η).ofLp ∘ Sum.inl = ξ.ofLp := by
    ext j; exact ofLp_stackVec_inl ξ η j
  have h2 : (stackVec ξ η).ofLp ∘ Sum.inr = η.ofLp := by
    ext j; exact ofLp_stackVec_inr ξ η j
  ext i
  rcases i with i | i
  · rw [ofLp_matVec, ofLp_stackVec_inl, blockMetricMatrix_def, Matrix.fromBlocks_mulVec,
      h1, h2, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
    simp [ofLp_matVec, sub_eq_add_neg, add_assoc]
  · rw [ofLp_matVec, ofLp_stackVec_inr, blockMetricMatrix_def, Matrix.fromBlocks_mulVec,
      h1, h2, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
    simp [ofLp_matVec, Matrix.neg_mulVec]

/-- Explicit block expansion of the weighted inner product `⟪ζ₁, ζ₂⟫_M` for
`M = blockMetricMatrix P H α β`. -/
theorem weightedInner_blockMetricMatrix (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    weightedInner (blockMetricMatrix P H α β) (stackVec ξ₁ η₁) (stackVec ξ₂ η₂) =
      (1 / α) * ⟪ξ₁, ξ₂⟫_ℝ - ⟪ξ₁, matVec P ξ₂⟫_ℝ - ⟪ξ₁, matVec Hᵀ η₂⟫_ℝ -
        ⟪η₁, matVec H ξ₂⟫_ℝ + (1 / β) * ⟪η₁, η₂⟫_ℝ := by
  rw [weightedInner_def, matVec_blockMetricMatrix, inner_stackVec]
  simp only [inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right]
  ring

/-- Schur-complement completion of squares for the quadratic form `⟪ζ, M ζ⟫`:
`⟪ζ, M ζ⟫ = (1/α) ‖ξ‖^2 - ⟪ξ, P ξ⟫ - β ‖H ξ‖^2 + (1/β) ‖η - β H ξ‖^2`. -/
theorem weightedInner_blockMetricMatrix_self (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) {α β : ℝ} (hβ : β ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    weightedInner (blockMetricMatrix P H α β) (stackVec ξ η) (stackVec ξ η) =
      (1 / α) * ‖ξ‖ ^ 2 - ⟪ξ, matVec P ξ⟫_ℝ - β * ‖matVec H ξ‖ ^ 2 +
        (1 / β) * ‖η - β • matVec H ξ‖ ^ 2 := by
  rw [weightedInner_blockMetricMatrix, inner_matVec_transpose,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm (matVec H ξ) η]
  field_simp [hβ]
  ring

/-- When `P` is symmetric, `blockMetricMatrix P H α β` is symmetric. -/
theorem isSymm_blockMetricMatrix {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (H : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) :
    (blockMetricMatrix P H α β).IsSymm := by
  rw [Matrix.IsSymm, blockMetricMatrix_def, Matrix.fromBlocks_transpose]
  simp [hP.eq]

/-- Under Assumption 1 and the step-size conditions `α, β > 0` and `α (‖P‖ + β ‖H‖^2) < 1`, the
block metric matrix `M = [[(1/α)I - P, -Hᵀ], [-H, (1/β)I]]` is symmetric positive definite. -/
theorem posDef_blockMetricMatrix {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (H : Matrix (Fin m) (Fin n) ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hstep : α * (‖P‖ + β * ‖H‖ ^ 2) < 1) :
    (blockMetricMatrix P H α β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isSymm_blockMetricMatrix hP.isHermitian H α β) fun x hx ↦ ?_
  let ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m) := WithLp.toLp 2 x
  have hζ : ζ ≠ 0 := fun h ↦ hx (by ext i; exact congrArg (·.ofLp i) h)
  have hdot : star x ⬝ᵥ (blockMetricMatrix P H α β).mulVec x =
      weightedInner (blockMetricMatrix P H α β) (stackVec (fstVec ζ) (sndVec ζ))
        (stackVec (fstVec ζ) (sndVec ζ)) := by
    rw [stackVec_fstVec_sndVec, weightedInner_def, inner_matVec_eq_dotProduct, star_trivial]
  rw [hdot, weightedInner_blockMetricMatrix_self P H hβ.ne' (fstVec ζ) (sndVec ζ)]
  set ξ := fstVec ζ
  set η := sndVec ζ
  have hζ_stack : stackVec ξ η = ζ := stackVec_fstVec_sndVec ζ
  have hP_le : ⟪ξ, matVec P ξ⟫_ℝ ≤ ‖P‖ * ‖ξ‖ ^ 2 := by
    calc ⟪ξ, matVec P ξ⟫_ℝ ≤ ‖ξ‖ * ‖matVec P ξ‖ := real_inner_le_norm ξ (matVec P ξ)
      _ ≤ ‖ξ‖ * (‖P‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (norm_matVec_le P ξ) (norm_nonneg ξ)
      _ = ‖P‖ * ‖ξ‖ ^ 2 := by ring
  have hH_le : ‖matVec H ξ‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have h1 := norm_matVec_le H ξ
    have h2 : ‖matVec H ξ‖ * ‖matVec H ξ‖ ≤ (‖H‖ * ‖ξ‖) * (‖H‖ * ‖ξ‖) :=
      mul_self_le_mul_self (norm_nonneg _) h1
    linarith
  have hcoef_pos : 0 < 1 / α - ‖P‖ - β * ‖H‖ ^ 2 := by
    have h1 : ‖P‖ + β * ‖H‖ ^ 2 < 1 / α := (lt_div_iff₀ hα).mpr (by linarith)
    linarith
  have hlow : (1 / α - ‖P‖ - β * ‖H‖ ^ 2) * ‖ξ‖ ^ 2 + (1 / β) * ‖η - β • matVec H ξ‖ ^ 2 ≤
      (1 / α) * ‖ξ‖ ^ 2 - ⟪ξ, matVec P ξ⟫_ℝ - β * ‖matVec H ξ‖ ^ 2 +
        (1 / β) * ‖η - β • matVec H ξ‖ ^ 2 := by
    nlinarith
  by_cases hξ : ξ = 0
  · have hη : η ≠ 0 := fun hη ↦ hζ (by rw [← hζ_stack, hξ, hη, stackVec_zero])
    have hpos : 0 < (1 / β) * ‖η - β • matVec H ξ‖ ^ 2 := by
      rw [hξ, matVec_zero, smul_zero, sub_zero]
      exact mul_pos (one_div_pos.mpr hβ) (sq_pos_of_pos (norm_pos_iff.mpr hη))
    have h0 : (1 / α - ‖P‖ - β * ‖H‖ ^ 2) * ‖ξ‖ ^ 2 = 0 := by simp [hξ]
    linarith
  · have hpos1 : 0 < (1 / α - ‖P‖ - β * ‖H‖ ^ 2) * ‖ξ‖ ^ 2 :=
      mul_pos hcoef_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    have hnonneg2 : 0 ≤ (1 / β) * ‖η - β • matVec H ξ‖ ^ 2 := by positivity
    linarith

/-- Equations (10a)–(10b) in Appendix A (`appendix/lem.tex:15-16`, `eqn: z1`, `eqn: z2`). -/
theorem xpipg_proj_z_ineq {P : Matrix (Fin n) (Fin n) ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hasp : BasicAssumption P D K)
    (H : Matrix (Fin m) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    let z₁ := xpipgZStep P H q D α ξ₁ η₁
    let z₂ := xpipgZStep P H q D α ξ₂ η₂
    0 ≤ ⟪(1 / α) • (z₁ - ξ₁) + matVec P ξ₁ + q + matVec Hᵀ η₁, z₂ - z₁⟫_ℝ := by
  intro z₁ z₂
  have hz₁_eq : z₁ = proj D (ξ₁ - α • (matVec P ξ₁ + q + matVec Hᵀ η₁)) :=
    xpipgZStep_def P H q D α ξ₁ η₁
  have hz₂ : z₂ ∈ D := by
    dsimp [z₂]; rw [xpipgZStep_def]
    exact proj_mem hasp.nonempty_D hasp.isClosed_D hasp.convex_D _
  have hvi := inner_sub_proj_le_zero hasp.nonempty_D hasp.isClosed_D hasp.convex_D
    (ξ₁ - α • (matVec P ξ₁ + q + matVec Hᵀ η₁)) hz₂
  rw [← hz₁_eq] at hvi
  have hrew : (1 / α) • (z₁ - ξ₁) + matVec P ξ₁ + q + matVec Hᵀ η₁ =
      -(1 / α) • ((ξ₁ - α • (matVec P ξ₁ + q + matVec Hᵀ η₁)) - z₁) := by
    have h1 : (1 / α) • ((ξ₁ - α • (matVec P ξ₁ + q + matVec Hᵀ η₁)) - z₁) =
        (1 / α) • ξ₁ - (matVec P ξ₁ + q + matVec Hᵀ η₁) - (1 / α) • z₁ := by
      rw [smul_sub, smul_sub, smul_smul, one_div_mul_cancel hα.ne', one_smul]
    rw [neg_smul, h1, smul_sub]
    abel
  rw [hrew, inner_smul_left, RCLike.conj_to_real]
  nlinarith [one_div_pos.mpr hα]

/-- Equations (10c)–(10d) in Appendix A (`appendix/lem.tex:17-18`, `eqn: w1`, `eqn: w2`). -/
theorem xpipg_proj_w_ineq (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin m))) {β : ℝ} (hβ : 0 < β)
    (ξ₁ z₁ ξ₂ z₂ : EuclideanSpace ℝ (Fin n)) (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    let w₁ := xpipgWStep H g K β ξ₁ z₁ η₁
    let w₂ := xpipgWStep H g K β ξ₂ z₂ η₂
    0 ≤ ⟪(1 / β) • (w₁ - η₁) - matVec H ((2 : ℝ) • z₁ - ξ₁) + g, w₂ - w₁⟫_ℝ := by
  intro w₁ w₂
  have hw₁_eq : w₁ = proj (polarCone K) (η₁ + β • (matVec H ((2 : ℝ) • z₁ - ξ₁) - g)) :=
    xpipgWStep_def H g K β ξ₁ z₁ η₁
  have hw₂ : w₂ ∈ polarCone K := by
    dsimp [w₂]; rw [xpipgWStep_def]
    exact proj_mem (nonempty_polarCone K) (isClosed_polarCone K)
      (isConvexCone_polarCone K).convex _
  have hvi := inner_sub_proj_le_zero (nonempty_polarCone K) (isClosed_polarCone K)
    (isConvexCone_polarCone K).convex (η₁ + β • (matVec H ((2 : ℝ) • z₁ - ξ₁) - g)) hw₂
  rw [← hw₁_eq] at hvi
  have hrew : (1 / β) • (w₁ - η₁) - matVec H ((2 : ℝ) • z₁ - ξ₁) + g =
      -(1 / β) • ((η₁ + β • (matVec H ((2 : ℝ) • z₁ - ξ₁) - g)) - w₁) := by
    have h1 : (1 / β) • ((η₁ + β • (matVec H ((2 : ℝ) • z₁ - ξ₁) - g)) - w₁) =
        (1 / β) • η₁ + (matVec H ((2 : ℝ) • z₁ - ξ₁) - g) - (1 / β) • w₁ := by
      rw [smul_sub, smul_add, smul_smul, one_div_mul_cancel hβ.ne', one_smul]
    rw [neg_smul, h1, smul_sub]
    abel
  rw [hrew, inner_smul_left, RCLike.conj_to_real]
  nlinarith [one_div_pos.mpr hβ]

/-- Equation (11) in Appendix A (`appendix/lem.tex:22-27`, `eqn: z1 & z2`). -/
theorem xpipg_sum_z_ineq {P : Matrix (Fin n) (Fin n) ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hasp : BasicAssumption P D K)
    (H : Matrix (Fin m) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    let z₁ := xpipgZStep P H q D α ξ₁ η₁
    let z₂ := xpipgZStep P H q D α ξ₂ η₂
    0 ≤ (1 / α) * ⟪z₁ - z₂, ξ₁ - ξ₂ - z₁ + z₂⟫_ℝ -
      ⟪z₁ - z₂, matVec P (ξ₁ - ξ₂)⟫_ℝ +
      ⟪z₁ - z₂, matVec Hᵀ (η₂ - η₁)⟫_ℝ := by
  intro z₁ z₂
  have h1 := xpipg_proj_z_ineq hasp H q hα ξ₁ ξ₂ η₁ η₂
  have h2 := xpipg_proj_z_ineq hasp H q hα ξ₂ ξ₁ η₂ η₁
  change 0 ≤ ⟪(1 / α) • (z₁ - ξ₁) + matVec P ξ₁ + q + matVec Hᵀ η₁, z₂ - z₁⟫_ℝ at h1
  change 0 ≤ ⟪(1 / α) • (z₂ - ξ₂) + matVec P ξ₂ + q + matVec Hᵀ η₂, z₁ - z₂⟫_ℝ at h2
  have hsum : ⟪(1 / α) • (z₁ - ξ₁) + matVec P ξ₁ + q + matVec Hᵀ η₁, z₂ - z₁⟫_ℝ +
      ⟪(1 / α) • (z₂ - ξ₂) + matVec P ξ₂ + q + matVec Hᵀ η₂, z₁ - z₂⟫_ℝ =
      (1 / α) * ⟪z₁ - z₂, ξ₁ - ξ₂ - z₁ + z₂⟫_ℝ -
        ⟪z₁ - z₂, matVec P (ξ₁ - ξ₂)⟫_ℝ +
        ⟪z₁ - z₂, matVec Hᵀ (η₂ - η₁)⟫_ℝ := by
    have hcomm1 : ⟪(1 / α) • (z₁ - ξ₁) + matVec P ξ₁ + q + matVec Hᵀ η₁, z₂ - z₁⟫_ℝ =
        -⟪z₁ - z₂, (1 / α) • (z₁ - ξ₁) + matVec P ξ₁ + q + matVec Hᵀ η₁⟫_ℝ := by
      rw [show z₂ - z₁ = -(z₁ - z₂) by abel, inner_neg_right, real_inner_comm]
    have hcomm2 : ⟪(1 / α) • (z₂ - ξ₂) + matVec P ξ₂ + q + matVec Hᵀ η₂, z₁ - z₂⟫_ℝ =
        ⟪z₁ - z₂, (1 / α) • (z₂ - ξ₂) + matVec P ξ₂ + q + matVec Hᵀ η₂⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm1, hcomm2, neg_add_eq_sub, ← inner_sub_right]
    have hvec : ((1 / α) • (z₂ - ξ₂) + matVec P ξ₂ + q + matVec Hᵀ η₂) -
        ((1 / α) • (z₁ - ξ₁) + matVec P ξ₁ + q + matVec Hᵀ η₁) =
        (1 / α) • (ξ₁ - ξ₂ - z₁ + z₂) - matVec P (ξ₁ - ξ₂) + matVec Hᵀ (η₂ - η₁) := by
      simp only [matVec_sub, smul_sub, smul_add]
      abel
    rw [hvec, inner_add_right, inner_sub_right, inner_smul_right]
  linarith

/-- Equation (12) in Appendix A (`appendix/lem.tex:29-34`, `eqn: w1 & w2`). -/
theorem xpipg_sum_w_ineq (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin m))) {β : ℝ} (hβ : 0 < β)
    (ξ₁ z₁ ξ₂ z₂ : EuclideanSpace ℝ (Fin n)) (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    let w₁ := xpipgWStep H g K β ξ₁ z₁ η₁
    let w₂ := xpipgWStep H g K β ξ₂ z₂ η₂
    0 ≤ (1 / β) * ⟪w₁ - w₂, η₁ - η₂ - w₁ + w₂⟫_ℝ -
      ⟪w₁ - w₂, matVec H (ξ₁ - ξ₂ - (2 : ℝ) • z₁ + (2 : ℝ) • z₂)⟫_ℝ := by
  intro w₁ w₂
  have h1 := xpipg_proj_w_ineq H g K hβ ξ₁ z₁ ξ₂ z₂ η₁ η₂
  have h2 := xpipg_proj_w_ineq H g K hβ ξ₂ z₂ ξ₁ z₁ η₂ η₁
  change 0 ≤ ⟪(1 / β) • (w₁ - η₁) - matVec H ((2 : ℝ) • z₁ - ξ₁) + g, w₂ - w₁⟫_ℝ at h1
  change 0 ≤ ⟪(1 / β) • (w₂ - η₂) - matVec H ((2 : ℝ) • z₂ - ξ₂) + g, w₁ - w₂⟫_ℝ at h2
  have hsum : ⟪(1 / β) • (w₁ - η₁) - matVec H ((2 : ℝ) • z₁ - ξ₁) + g, w₂ - w₁⟫_ℝ +
      ⟪(1 / β) • (w₂ - η₂) - matVec H ((2 : ℝ) • z₂ - ξ₂) + g, w₁ - w₂⟫_ℝ =
      (1 / β) * ⟪w₁ - w₂, η₁ - η₂ - w₁ + w₂⟫_ℝ -
        ⟪w₁ - w₂, matVec H (ξ₁ - ξ₂ - (2 : ℝ) • z₁ + (2 : ℝ) • z₂)⟫_ℝ := by
    have hcomm1 : ⟪(1 / β) • (w₁ - η₁) - matVec H ((2 : ℝ) • z₁ - ξ₁) + g, w₂ - w₁⟫_ℝ =
        -⟪w₁ - w₂, (1 / β) • (w₁ - η₁) - matVec H ((2 : ℝ) • z₁ - ξ₁) + g⟫_ℝ := by
      rw [show w₂ - w₁ = -(w₁ - w₂) by abel, inner_neg_right, real_inner_comm]
    have hcomm2 : ⟪(1 / β) • (w₂ - η₂) - matVec H ((2 : ℝ) • z₂ - ξ₂) + g, w₁ - w₂⟫_ℝ =
        ⟪w₁ - w₂, (1 / β) • (w₂ - η₂) - matVec H ((2 : ℝ) • z₂ - ξ₂) + g⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm1, hcomm2, neg_add_eq_sub, ← inner_sub_right]
    have hvec : ((1 / β) • (w₂ - η₂) - matVec H ((2 : ℝ) • z₂ - ξ₂) + g) -
        ((1 / β) • (w₁ - η₁) - matVec H ((2 : ℝ) • z₁ - ξ₁) + g) =
        (1 / β) • (η₁ - η₂ - w₁ + w₂) -
          matVec H (ξ₁ - ξ₂ - (2 : ℝ) • z₁ + (2 : ℝ) • z₂) := by
      simp only [matVec_sub, matVec_add, matVec_smul, smul_sub, smul_add]
      abel
    rw [hvec, inner_sub_right, inner_smul_right]
  linarith

/-- Equation (13) in Appendix A (`appendix/lem.tex:36-41`, `eqn: P`). -/
theorem xpipg_posSemidef_P_ineq {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (z₁ z₂ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) :
    -⟪z₁ - z₂, matVec P (ξ₁ - ξ₂)⟫_ℝ ≤
      -⟪z₁ - z₂, matVec P (ξ₁ - ξ₂ - z₁ + z₂)⟫_ℝ := by
  have hpsd := inner_matVec_self_nonneg hP (z₁ - z₂)
  have hsplit : matVec P (ξ₁ - ξ₂ - z₁ + z₂) =
      matVec P (ξ₁ - ξ₂) - matVec P (z₁ - z₂) := by
    rw [← matVec_sub]
    congr 1; abel
  rw [hsplit, inner_sub_right]
  linarith

/-- Equation (15) in Appendix A (`appendix/lem.tex:59-63`, `eqn: M inner`): firm nonexpansiveness
of the unrelaxed update `(ξ, η) ↦ (z^+, w^+)` in `⟪·, ·⟫_M`. -/
theorem xpipg_unrelaxed_weightedInner_nonneg {P : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hasp : BasicAssumption P D K) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    let z₁ := xpipgZStep P H q D α ξ₁ η₁
    let z₂ := xpipgZStep P H q D α ξ₂ η₂
    let w₁ := xpipgWStep H g K β ξ₁ z₁ η₁
    let w₂ := xpipgWStep H g K β ξ₂ z₂ η₂
    let ζ₁ := stackVec ξ₁ η₁
    let ζ₂ := stackVec ξ₂ η₂
    let y₁ := stackVec z₁ w₁
    let y₂ := stackVec z₂ w₂
    0 ≤ weightedInner (blockMetricMatrix P H α β) (y₁ - y₂) (ζ₁ - ζ₂ - y₁ + y₂) := by
  intro z₁ z₂ w₁ w₂ ζ₁ ζ₂ y₁ y₂
  have hz := xpipg_sum_z_ineq hasp H q hα ξ₁ ξ₂ η₁ η₂
  have hw := xpipg_sum_w_ineq H g K hβ ξ₁ z₁ ξ₂ z₂ η₁ η₂
  have hP := xpipg_posSemidef_P_ineq hasp.posSemidef_P z₁ z₂ ξ₁ ξ₂
  have hstack1 : y₁ - y₂ = stackVec (z₁ - z₂) (w₁ - w₂) := by
    dsimp [y₁, y₂]; rw [stackVec_sub]
  have hstack2 : ζ₁ - ζ₂ - y₁ + y₂ =
      stackVec (ξ₁ - ξ₂ - z₁ + z₂) (η₁ - η₂ - w₁ + w₂) := by
    dsimp [ζ₁, ζ₂, y₁, y₂]
    rw [← stackVec_sub, ← stackVec_sub, ← stackVec_add]
  rw [hstack1, hstack2, weightedInner_blockMetricMatrix]
  have hcross : ⟪z₁ - z₂, matVec Hᵀ (η₂ - η₁)⟫_ℝ -
      ⟪w₁ - w₂, matVec H (ξ₁ - ξ₂ - (2 : ℝ) • z₁ + (2 : ℝ) • z₂)⟫_ℝ =
      -⟪z₁ - z₂, matVec Hᵀ (η₁ - η₂ - w₁ + w₂)⟫_ℝ -
        ⟪w₁ - w₂, matVec H (ξ₁ - ξ₂ - z₁ + z₂)⟫_ℝ := by
    rw [inner_matVec_transpose, inner_matVec_transpose]
    have hH : matVec H (ξ₁ - ξ₂ - (2 : ℝ) • z₁ + (2 : ℝ) • z₂) =
        matVec H (ξ₁ - ξ₂ - z₁ + z₂) - matVec H (z₁ - z₂) := by
      rw [← matVec_sub]
      congr 1
      rw [two_smul, two_smul]
      abel
    have hη : η₂ - η₁ = -(η₁ - η₂ - w₁ + w₂) - (w₁ - w₂) := by abel
    rw [hη, inner_sub_right, inner_neg_right,
      real_inner_comm (w₁ - w₂) (matVec H (z₁ - z₂)), hH, inner_sub_right]
    ring
  linarith

/-- **Lemma 2** (`method.tex:45-54`, `lem: nonexpansive`, proved in Appendix A
`appendix/lem.tex:1-77`): under Assumption 1, if `α, β > 0`, `α (‖P‖ + β ‖H‖^2) < 1`, and
`ρ ∈ (0, 2)`, then `T = xpipgOperator P H q g D K α β ρ` is a `(ρ / 2)`-averaged operator with
respect to `‖·‖_M` where `M = blockMetricMatrix P H α β`. -/
theorem xpipg_isWeightedAveraged {P : Matrix (Fin n) (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hasp : BasicAssumption P D K) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    {α β ρ : ℝ} (hstep : StepSizeCondition P H α β ρ) :
    IsWeightedAveraged (blockMetricMatrix P H α β) (ρ / 2)
      (xpipgOperator P H q g D K α β ρ) := by
  set M := blockMetricMatrix P H α β
  have hM : M.PosDef := posDef_blockMetricMatrix hasp.posSemidef_P H
    hstep.α_pos hstep.β_pos hstep.step_lt_one
  have hρ0 : ρ ≠ 0 := hstep.ρ_pos.ne'
  rw [isWeightedAveraged_iff]
  refine ⟨⟨by linarith [hstep.ρ_pos], by linarith [hstep.ρ_lt_two]⟩, fun ζ₁ ζ₂ ↦ ?_⟩
  set ξ₁ := fstVec ζ₁
  set η₁ := sndVec ζ₁
  set ξ₂ := fstVec ζ₂
  set η₂ := sndVec ζ₂
  set z₁ := xpipgZStep P H q D α ξ₁ η₁
  set z₂ := xpipgZStep P H q D α ξ₂ η₂
  set w₁ := xpipgWStep H g K β ξ₁ z₁ η₁
  set w₂ := xpipgWStep H g K β ξ₂ z₂ η₂
  set y₁ := stackVec z₁ w₁
  set y₂ := stackVec z₂ w₂
  set ζ₁Plus := xpipgOperator P H q g D K α β ρ ζ₁
  set ζ₂Plus := xpipgOperator P H q g D K α β ρ ζ₂
  have hζ₁ : ζ₁ = stackVec ξ₁ η₁ := (stackVec_fstVec_sndVec ζ₁).symm
  have hζ₂ : ζ₂ = stackVec ξ₂ η₂ := (stackVec_fstVec_sndVec ζ₂).symm
  have hPlus₁ : ζ₁Plus = (1 - ρ) • ζ₁ + ρ • y₁ := by
    dsimp [ζ₁Plus, y₁, z₁, w₁, ξ₁, η₁]
    rw [xpipgOperator_apply]
    dsimp only
    rw [hζ₁, fstVec_stackVec, sndVec_stackVec, ← stackVec_smul, ← stackVec_smul, ← stackVec_add]
  have hPlus₂ : ζ₂Plus = (1 - ρ) • ζ₂ + ρ • y₂ := by
    dsimp [ζ₂Plus, y₂, z₂, w₂, ξ₂, η₂]
    rw [xpipgOperator_apply]
    dsimp only
    rw [hζ₂, fstVec_stackVec, sndVec_stackVec, ← stackVec_smul, ← stackVec_smul, ← stackVec_add]
  have hfirm : 0 ≤ weightedInner M (y₁ - y₂) (ζ₁ - ζ₂ - y₁ + y₂) := by
    rw [hζ₁, hζ₂]
    exact xpipg_unrelaxed_weightedInner_nonneg hasp H q g hstep.α_pos hstep.β_pos ξ₁ ξ₂ η₁ η₂
  set u := ζ₁ - ζ₂
  set v := ζ₁Plus - ζ₂Plus
  have hv_eq : v - u = ρ • (y₁ - y₂ - u) := by
    dsimp [u, v]
    rw [hPlus₁, hPlus₂]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hy_diff : y₁ - y₂ = u + (1 / ρ) • (v - u) := by
    rw [hv_eq, smul_smul, one_div_mul_cancel hρ0, one_smul, add_sub_cancel]
  have hrem_diff : ζ₁ - ζ₂ - y₁ + y₂ = -(1 / ρ) • (v - u) := by
    have h1 : ζ₁ - ζ₂ - y₁ + y₂ = u - (y₁ - y₂) := by dsimp [u]; abel
    rw [h1, hy_diff, neg_smul]
    abel
  rw [hy_diff, hrem_diff] at hfirm
  rw [weightedInner_add_left, weightedInner_smul_right, weightedInner_smul_left,
    weightedInner_smul_right, ← weightedNorm_sq hM] at hfirm
  -- Completion of squares (Appendix A, Eq. (16), `appendix/lem.tex:66-76`):
  have hcomp : 2 * weightedInner M u (v - u) =
      weightedNorm M v ^ 2 - weightedNorm M u ^ 2 - weightedNorm M (v - u) ^ 2 := by
    have hsq := weightedNorm_add_sq hM u (v - u)
    rw [add_sub_cancel] at hsq
    linarith
  have hnorm_comm : weightedNorm M (ζ₁ - ζ₂ - ζ₁Plus + ζ₂Plus) = weightedNorm M (v - u) := by
    have h1 : ζ₁ - ζ₂ - ζ₁Plus + ζ₂Plus = -(v - u) := by dsimp [u, v]; abel
    rw [h1, weightedNorm_neg]
  rw [hnorm_comm]
  have hρ_pos : 0 < ρ := hstep.ρ_pos
  have hmul := mul_nonneg (by positivity : 0 ≤ 2 * ρ ^ 2) hfirm
  have halg : (2 * ρ ^ 2) *
      (-(1 / ρ) * weightedInner M u (v - u) +
        (1 / ρ) * (-(1 / ρ) * weightedNorm M (v - u) ^ 2)) =
      -ρ * (2 * weightedInner M u (v - u)) - 2 * weightedNorm M (v - u) ^ 2 := by
    field_simp [hρ0]
    ring
  rw [halg, hcomp] at hmul
  have hdiv : (ρ / 2 - 1) / (ρ / 2) = (ρ - 2) / ρ := by
    field_simp [hρ0]
  rw [hdiv, div_mul_eq_mul_div, le_div_iff₀ hρ_pos]
  linarith

end LemmaNonexpansive

end Papers.arxiv_2203_04188

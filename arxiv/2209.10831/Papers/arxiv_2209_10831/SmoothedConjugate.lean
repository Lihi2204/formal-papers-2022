module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Boosting as Frank-Wolfe", arXiv:2209.10831 (v1), https://arxiv.org/abs/2209.10831.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10831.SimplexEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact

/-!
# Smoothed Fenchel Conjugate of the Capped Simplex Indicator

This module formalizes the entropy-smoothed Fenchel conjugate `f̃⋆(θ)` of the capped probability
simplex indicator from Section 2 (`preliminary.tex:68-81`), Section 3 (`contribution.tex:36-45,
134`), and Appendix A.1 (`appendix/technical_lemma.tex:157-165`) of Mitsuboshi, Hatano, and
Takimoto, *Boosting as Frank-Wolfe* (`arXiv:2209.10831v1`).

## Main declarations

- `smoothedConjPrimalTerm`: the strictly concave primal maximization objective
  `d ↦ d ⬝ᵥ θ - (1 / η) * Δ(d)`.
- `existsUnique_smoothedConjMax`, `smoothedConjGrad`, `smoothedConjReal`: existence and uniqueness
  of `∇f̃⋆(θ) = arg sup_{d ∈ 𝒫^m_ν} (d ⬝ᵥ θ - (1 / η) * Δ(d))` and real value `f̃⋆(θ)`.
- `smoothedConjGrad_zero` and `smoothedConjReal_zero`: exact evaluations `∇f̃⋆(0) = (1/m) 1` and
  `f̃⋆(0) = 0`.
- `smoothedConjPrimalTerm_sub_ge_quadratic` and `l1Norm_smoothedConjGrad_sub_le`: quadratic
  optimality gap and `η`-Lipschitz continuity of `∇f̃⋆` from `(ℓ∞)` to `(ℓ₁)`.
- `hasFDerivAt_smoothedConjReal`, `smoothedConjReal_isSmoothWithGradOn_linf`, and
  `smoothedConjReal_euclidean_isSmoothWrt`: Fréchet differentiability and `η`-smoothness of `f̃⋆`
  with respect to `linfNorm` (including `TauCeti.IsSmoothWrt` on `EuclideanSpace ℝ (Fin m)`).
- `fenchelConj_indicator_sub_half_eps_le_smoothedConjReal`: uniform approximation bound
  `f⋆(-A w) - ε / 2 ≤ f̃⋆(-A w) ≤ f⋆(-A w)` for `η ≥ 2 log(m / ν) / ε`.
-/

public section

namespace Papers.arxiv_2209_10831

/-! ### Existence, uniqueness, and exact evaluation at zero -/

/-- The primal regularized linear objective `d ↦ d ⬝ᵥ θ - (1 / η) * Δ(d)`. -/
@[expose] noncomputable def smoothedConjPrimalTerm {m : ℕ} (η : ℝ)
    (θ d : Fin m → ℝ) : ℝ :=
  d ⬝ᵥ θ - (1 / η) * uniformRelEntropy d

private lemma l1Norm_sub_comm {m : ℕ} (d₁ d₂ : Fin m → ℝ) :
    l1Norm (d₂ - d₁) = l1Norm (d₁ - d₂) := by
  rw [l1Norm_def, l1Norm_def]
  simp only [Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

private lemma continuous_smoothedConjPrimalTerm {m : ℕ} (η : ℝ) (θ : Fin m → ℝ) :
    Continuous (smoothedConjPrimalTerm η θ) := by
  have h_eq : smoothedConjPrimalTerm η θ =
      fun d ↦ (∑ i, d i * θ i) - (1 / η) * (∑ i, (d i * Real.log (d i)) + Real.log m) := rfl
  rw [h_eq]
  have hmul : ∀ i : Fin m, Continuous (fun d : Fin m → ℝ ↦ d i * Real.log (d i)) :=
    fun i ↦ Continuous.comp Real.continuous_mul_log (continuous_apply i)
  fun_prop

/-- Existence and uniqueness of `arg sup_{d ∈ 𝒫^m_ν} (d ⬝ᵥ θ - (1 / η) * Δ(d))`
(`preliminary.tex:73-79`, `contribution.tex:44-45`). -/
theorem existsUnique_smoothedConjMax {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ : Fin m → ℝ) :
    ∃! dStar ∈ cappedSimplex m ν,
      ∀ d ∈ cappedSimplex m ν, smoothedConjPrimalTerm η θ d ≤ smoothedConjPrimalTerm η θ dStar := by
  obtain ⟨dStar, hdStar, hmax⟩ := (isCompact_cappedSimplex m ν).exists_isMaxOn
    (nonempty_cappedSimplex hν_pos hν_le) (continuous_smoothedConjPrimalTerm η θ).continuousOn
  refine ⟨dStar, ⟨hdStar, fun d hd ↦ hmax hd⟩, ?_⟩
  rintro d' ⟨hd', hmax'⟩
  by_contra hne
  have hl1_pos : 0 < l1Norm (d' - dStar) := by
    refine lt_of_le_of_ne (l1Norm_nonneg _) fun h0 ↦ hne ?_
    ext i
    have hi0 : |d' i - dStar i| = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        h0.symm.le) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi0)
  let mid : Fin m → ℝ := ((1 / 2 : ℝ) • d') + ((1 / 2 : ℝ) • dStar)
  have hmid_mem : mid ∈ cappedSimplex m ν :=
    convex_cappedSimplex m ν hd' hdStar (by norm_num) (by norm_num) (by norm_num)
  have hsc := (TauCeti.isStronglyConvexWrt_iff.mp
      (scaled_uniformRelEntropy_isStronglyConvexWrt_l1 m ν hη)).2
    hd' hdStar (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have hmid_dot : mid ⬝ᵥ θ = (1 / 2 : ℝ) * (d' ⬝ᵥ θ) + (1 / 2 : ℝ) * (dStar ⬝ᵥ θ) := by
    simp only [mid, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hmid_ge : smoothedConjPrimalTerm η θ dStar +
      ((1 / 2) * (1 / 2) * (1 / η) / 2) * l1Norm (d' - dStar) ^ 2 ≤
      smoothedConjPrimalTerm η θ mid := by
    dsimp [smoothedConjPrimalTerm]
    have heq : smoothedConjPrimalTerm η θ d' = smoothedConjPrimalTerm η θ dStar :=
      le_antisymm (hmax hd') (hmax' dStar hdStar)
    dsimp [smoothedConjPrimalTerm] at heq
    linarith
  have hmid_le : smoothedConjPrimalTerm η θ mid ≤ smoothedConjPrimalTerm η θ dStar := hmax hmid_mem
  have hpos_quad : 0 < ((1 / 2) * (1 / 2) * (1 / η) / 2) * l1Norm (d' - dStar) ^ 2 := by
    positivity
  linarith

/-- Unique maximizer `∇f̃⋆(θ) = arg sup_{d ∈ 𝒫^m_ν} (d ⬝ᵥ θ - (1 / η) * Δ(d))`
(`preliminary.tex:76-78`, `contribution.tex:44-45`). -/
@[expose] noncomputable def smoothedConjGrad {m : ℕ} (ν η : ℝ) (θ : Fin m → ℝ) : Fin m → ℝ :=
  by classical exact
    if h : 0 < ν ∧ ν ≤ m ∧ 0 < η then
      Classical.choose (existsUnique_smoothedConjMax h.1 h.2.1 h.2.2 θ)
    else uniformDist m

/-- Real value `f̃⋆(θ) = sup_{d ∈ 𝒫^m_ν} (d ⬝ᵥ θ - (1 / η) * Δ(d))`. -/
@[expose] noncomputable def smoothedConjReal {m : ℕ} (ν η : ℝ) (θ : Fin m → ℝ) : ℝ :=
  smoothedConjPrimalTerm η θ (smoothedConjGrad ν η θ)

theorem smoothedConjGrad_mem_cappedSimplex {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ : Fin m → ℝ) :
    smoothedConjGrad ν η θ ∈ cappedSimplex m ν := by
  classical
  have hcond : 0 < ν ∧ ν ≤ m ∧ 0 < η := ⟨hν_pos, hν_le, hη⟩
  simp only [smoothedConjGrad, hcond]
  exact (Classical.choose_spec (existsUnique_smoothedConjMax hν_pos hν_le hη θ)).1.1

theorem smoothedConjGrad_isMaxOn {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : d ∈ cappedSimplex m ν) :
    smoothedConjPrimalTerm η θ d ≤ smoothedConjReal ν η θ := by
  classical
  have hcond : 0 < ν ∧ ν ≤ m ∧ 0 < η := ⟨hν_pos, hν_le, hη⟩
  dsimp [smoothedConjReal]
  simp only [smoothedConjGrad, hcond]
  exact (Classical.choose_spec (existsUnique_smoothedConjMax hν_pos hν_le hη θ)).1.2 d hd

theorem eq_smoothedConjGrad_of_isMaxOn {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : d ∈ cappedSimplex m ν)
    (hmax : ∀ d' ∈ cappedSimplex m ν,
      smoothedConjPrimalTerm η θ d' ≤ smoothedConjPrimalTerm η θ d) :
    d = smoothedConjGrad ν η θ := by
  classical
  have hcond : 0 < ν ∧ ν ≤ m ∧ 0 < η := ⟨hν_pos, hν_le, hη⟩
  simp only [smoothedConjGrad, hcond]
  exact (Classical.choose_spec (existsUnique_smoothedConjMax hν_pos hν_le hη θ)).2 d ⟨hd, hmax⟩

/-- Exact equality `f̃⋆(θ) = (smoothedConjReal ν η θ : EReal)`. -/
theorem fenchelConj_regularizedSimplexObj_eq {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ : Fin m → ℝ) :
    fenchelConj (regularizedSimplexObj m ν η) θ = (smoothedConjReal ν η θ : EReal) := by
  classical
  simp only [fenchelConj_apply, regularizedSimplexObj_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun d ↦ ?_
    split_ifs with hd
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact smoothedConjGrad_isMaxOn hν_pos hν_le hη θ hd
    · rw [EReal.sub_top]; exact bot_le
  · refine le_iSup_of_le (smoothedConjGrad ν η θ) ?_
    have hmem := smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη θ
    simp only [hmem, ↓reduceIte, ← EReal.coe_sub]
    rfl

/-- Exact maximizer at `θ = 0`: `∇f̃⋆(0) = (1/m) 1` (`contribution.tex:134`). -/
theorem smoothedConjGrad_zero {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) :
    smoothedConjGrad ν η (0 : Fin m → ℝ) = uniformDist m := by
  have hm1 : 1 ≤ m := Nat.cast_pos.mp (lt_of_lt_of_le hν_pos hν_le)
  symm
  refine eq_smoothedConjGrad_of_isMaxOn hν_pos hν_le hη 0
    (uniformDist_mem_cappedSimplex hν_pos hν_le) fun d' hd' ↦ ?_
  have h0 : smoothedConjPrimalTerm η 0 (uniformDist m) = 0 := by
    simp [smoothedConjPrimalTerm, uniformRelEntropy_uniformDist hm1]
  have hd'_nonneg : 0 ≤ uniformRelEntropy d' :=
    uniformRelEntropy_nonneg (cappedSimplex_subset_probSimplex m ν hd')
  have h1 : smoothedConjPrimalTerm η 0 d' = -(1 / η) * uniformRelEntropy d' := by
    simp [smoothedConjPrimalTerm]
  have hpos : 0 ≤ (1 / η) * uniformRelEntropy d' :=
    mul_nonneg (one_div_nonneg.mpr hη.le) hd'_nonneg
  linarith

/-- Exact value at `θ = 0`: `f̃⋆(0) = 0` (`contribution.tex:134`). -/
theorem smoothedConjReal_zero {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) :
    smoothedConjReal ν η (0 : Fin m → ℝ) = 0 := by
  have hm1 : 1 ≤ m := Nat.cast_pos.mp (lt_of_lt_of_le hν_pos hν_le)
  rw [smoothedConjReal, smoothedConjGrad_zero hν_pos hν_le hη]
  simp [smoothedConjPrimalTerm, uniformRelEntropy_uniformDist hm1]

/-! ### Quadratic optimality gap and Lipschitz gradient -/

/-- Quadratic optimality gap at `d* = smoothedConjGrad ν η θ`:
`(1 / (2 * η)) * ‖d - d*‖₁^2 ≤ ψ_θ(d*) - ψ_θ(d)` for every `d ∈ 𝒫^m_ν`. -/
theorem smoothedConjPrimalTerm_sub_ge_quadratic {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : d ∈ cappedSimplex m ν) :
    (1 / (2 * η)) * l1Norm (d - smoothedConjGrad ν η θ) ^ 2 ≤
      smoothedConjReal ν η θ - smoothedConjPrimalTerm η θ d := by
  let dStar := smoothedConjGrad ν η θ
  have hdStar : dStar ∈ cappedSimplex m ν :=
    smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη θ
  let A : ℝ := (1 / (2 * η)) * l1Norm (d - dStar) ^ 2
  let B : ℝ := smoothedConjReal ν η θ - smoothedConjPrimalTerm η θ d
  have hB_nonneg : 0 ≤ B := sub_nonneg.mpr (smoothedConjGrad_isMaxOn hν_pos hν_le hη θ hd)
  have hA_nonneg : 0 ≤ A := by positivity
  by_contra h_lt
  push Not at h_lt
  let t : ℝ := min (1 / 2) ((A - B) / (2 * A))
  have ht_pos : 0 < t := by
    refine lt_min (by norm_num) ?_
    have : 0 < A := lt_of_le_of_lt hB_nonneg h_lt
    positivity
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1t_nonneg : 0 ≤ 1 - t := by linarith
  let dt : Fin m → ℝ := (1 - t) • dStar + t • d
  have hdt : dt ∈ cappedSimplex m ν :=
    convex_cappedSimplex m ν hdStar hd h1t_nonneg ht_pos.le (by ring)
  have hsc := (TauCeti.isStronglyConvexWrt_iff.mp
      (scaled_uniformRelEntropy_isStronglyConvexWrt_l1 m ν hη)).2
    hdStar hd h1t_nonneg ht_pos.le (by ring)
  have hdt_dot : dt ⬝ᵥ θ = (1 - t) * (dStar ⬝ᵥ θ) + t * (d ⬝ᵥ θ) := by
    simp only [dt, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hmax_dt : smoothedConjPrimalTerm η θ dt ≤ smoothedConjReal ν η θ :=
    smoothedConjGrad_isMaxOn hν_pos hν_le hη θ hdt
  have h_step : t * ((1 - t) * A) ≤ t * B := by
    have h_quad_eq : ((1 - t) * t * (1 / η) / 2) * l1Norm (dStar - d) ^ 2 =
        t * ((1 - t) * A) := by
      rw [l1Norm_sub_comm]; dsimp [A]; ring
    dsimp [B, smoothedConjReal, smoothedConjPrimalTerm] at hmax_dt ⊢
    linarith
  have h_cancel : (1 - t) * A ≤ B := (mul_le_mul_iff_of_pos_left ht_pos).mp h_step
  have hA_pos : 0 < A := lt_of_le_of_lt hB_nonneg h_lt
  have ht_mul : t * (2 * A) ≤ A - B := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith

/-- `η`-Lipschitz continuity of `∇f̃⋆` from `(ℓ∞)` to `(ℓ₁)`:
`‖∇f̃⋆(θ₁) - ∇f̃⋆(θ₂)‖₁ ≤ η * ‖θ₁ - θ₂‖_∞`. -/
theorem l1Norm_smoothedConjGrad_sub_le {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ₁ θ₂ : Fin m → ℝ) :
    l1Norm (smoothedConjGrad ν η θ₁ - smoothedConjGrad ν η θ₂) ≤
      η * linfNorm (θ₁ - θ₂) := by
  let d₁ := smoothedConjGrad ν η θ₁
  let d₂ := smoothedConjGrad ν η θ₂
  have hq1 := smoothedConjPrimalTerm_sub_ge_quadratic hν_pos hν_le hη θ₁
    (smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη θ₂)
  have hq2 := smoothedConjPrimalTerm_sub_ge_quadratic hν_pos hν_le hη θ₂
    (smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη θ₁)
  have h_sum_quad : (1 / η) * l1Norm (d₁ - d₂) ^ 2 ≤ (d₁ - d₂) ⬝ᵥ (θ₁ - θ₂) := by
    dsimp [smoothedConjReal, smoothedConjPrimalTerm] at hq1 hq2
    change (1 / (2 * η)) * l1Norm (d₂ - d₁) ^ 2 ≤
      d₁ ⬝ᵥ θ₁ - 1 / η * uniformRelEntropy d₁ - (d₂ ⬝ᵥ θ₁ - 1 / η * uniformRelEntropy d₂) at hq1
    change (1 / (2 * η)) * l1Norm (d₁ - d₂) ^ 2 ≤
      d₂ ⬝ᵥ θ₂ - 1 / η * uniformRelEntropy d₂ - (d₁ ⬝ᵥ θ₂ - 1 / η * uniformRelEntropy d₁) at hq2
    rw [l1Norm_sub_comm] at hq1
    have h_two : (1 / (2 * η)) * l1Norm (d₁ - d₂) ^ 2 +
        (1 / (2 * η)) * l1Norm (d₁ - d₂) ^ 2 = (1 / η) * l1Norm (d₁ - d₂) ^ 2 := by ring
    have hdot : d₁ ⬝ᵥ θ₁ - d₂ ⬝ᵥ θ₁ + (d₂ ⬝ᵥ θ₂ - d₁ ⬝ᵥ θ₂) = (d₁ - d₂) ⬝ᵥ (θ₁ - θ₂) := by
      simp only [sub_dotProduct, dotProduct_sub]; ring
    linarith
  have h_holder : (d₁ - d₂) ⬝ᵥ (θ₁ - θ₂) ≤ l1Norm (d₁ - d₂) * linfNorm (θ₁ - θ₂) :=
    (le_abs_self _).trans (abs_dotProduct_le_l1Norm_mul_linfNorm _ _)
  by_cases h0 : l1Norm (d₁ - d₂) = 0
  · change l1Norm (d₁ - d₂) ≤ η * linfNorm (θ₁ - θ₂)
    rw [h0]
    exact mul_nonneg hη.le (linfNorm_nonneg _)
  · have hpos : 0 < l1Norm (d₁ - d₂) := lt_of_le_of_ne (l1Norm_nonneg _) (Ne.symm h0)
    have h1 : (1 / η) * l1Norm (d₁ - d₂) ^ 2 ≤ l1Norm (d₁ - d₂) * linfNorm (θ₁ - θ₂) :=
      h_sum_quad.trans h_holder
    have h2 : (1 / η) * l1Norm (d₁ - d₂) ≤ linfNorm (θ₁ - θ₂) := by nlinarith
    have h3 : l1Norm (d₁ - d₂) / η ≤ linfNorm (θ₁ - θ₂) := by
      simpa [one_div, div_eq_inv_mul] using h2
    have h4 : l1Norm (d₁ - d₂) ≤ linfNorm (θ₁ - θ₂) * η := (div_le_iff₀ hη).mp h3
    change l1Norm (d₁ - d₂) ≤ η * linfNorm (θ₁ - θ₂)
    linarith [mul_comm (linfNorm (θ₁ - θ₂)) η]

/-! ### Smoothness and Fréchet differentiability -/

private lemma smoothedConjReal_le_add_dotProduct_add_sq {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ₁ θ₂ : Fin m → ℝ) :
    smoothedConjReal ν η θ₂ ≤
      smoothedConjReal ν η θ₁ + (θ₂ - θ₁) ⬝ᵥ smoothedConjGrad ν η θ₁ +
        (η / 2) * linfNorm (θ₂ - θ₁) ^ 2 := by
  let d₁ := smoothedConjGrad ν η θ₁
  let d₂ := smoothedConjGrad ν η θ₂
  have hq1 := smoothedConjPrimalTerm_sub_ge_quadratic hν_pos hν_le hη θ₁
    (smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη θ₂)
  have h_diff : smoothedConjReal ν η θ₂ - smoothedConjReal ν η θ₁ - (θ₂ - θ₁) ⬝ᵥ d₁ ≤
      (d₂ - d₁) ⬝ᵥ (θ₂ - θ₁) - (1 / (2 * η)) * l1Norm (d₁ - d₂) ^ 2 := by
    dsimp [smoothedConjReal, smoothedConjPrimalTerm] at hq1 ⊢
    change (1 / (2 * η)) * l1Norm (d₂ - d₁) ^ 2 ≤
      d₁ ⬝ᵥ θ₁ - 1 / η * uniformRelEntropy d₁ - (d₂ ⬝ᵥ θ₁ - 1 / η * uniformRelEntropy d₂) at hq1
    change d₂ ⬝ᵥ θ₂ - 1 / η * uniformRelEntropy d₂ - (d₁ ⬝ᵥ θ₁ - 1 / η * uniformRelEntropy d₁) -
      (θ₂ - θ₁) ⬝ᵥ d₁ ≤ (d₂ - d₁) ⬝ᵥ (θ₂ - θ₁) - (1 / (2 * η)) * l1Norm (d₁ - d₂) ^ 2
    rw [l1Norm_sub_comm] at hq1
    have hdot : (d₂ ⬝ᵥ θ₂ - d₁ ⬝ᵥ θ₁) - (θ₂ - θ₁) ⬝ᵥ d₁ - (d₂ - d₁) ⬝ᵥ (θ₂ - θ₁) =
        d₂ ⬝ᵥ θ₁ - d₁ ⬝ᵥ θ₁ := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm _ d₁]; ring
    linarith
  have h_holder : (d₂ - d₁) ⬝ᵥ (θ₂ - θ₁) ≤ l1Norm (d₁ - d₂) * linfNorm (θ₂ - θ₁) := by
    rw [← l1Norm_sub_comm]
    exact (le_abs_self _).trans (abs_dotProduct_le_l1Norm_mul_linfNorm _ _)
  have h_complete_sq :
      l1Norm (d₁ - d₂) * linfNorm (θ₂ - θ₁) - (1 / (2 * η)) * l1Norm (d₁ - d₂) ^ 2 ≤
        (η / 2) * linfNorm (θ₂ - θ₁) ^ 2 := by
    have hsq : 0 ≤ (1 / (2 * η)) * (l1Norm (d₁ - d₂) - η * linfNorm (θ₂ - θ₁)) ^ 2 := by
      positivity
    have hid : (η / 2) * linfNorm (θ₂ - θ₁) ^ 2 -
        (l1Norm (d₁ - d₂) * linfNorm (θ₂ - θ₁) - (1 / (2 * η)) * l1Norm (d₁ - d₂) ^ 2) =
        (1 / (2 * η)) * (l1Norm (d₁ - d₂) - η * linfNorm (θ₂ - θ₁)) ^ 2 := by
      field_simp [hη.ne']; ring
    linarith
  change smoothedConjReal ν η θ₂ ≤ smoothedConjReal ν η θ₁ + (θ₂ - θ₁) ⬝ᵥ d₁ +
    (η / 2) * linfNorm (θ₂ - θ₁) ^ 2
  linarith

/-- Convexity subgradient lower bound for `smoothedConjReal ν η`:
`f̃⋆(θ₁) + (θ₂ - θ₁) ⬝ᵥ ∇f̃⋆(θ₁) ≤ f̃⋆(θ₂)`. -/
theorem smoothedConjReal_add_dotProduct_le {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ₁ θ₂ : Fin m → ℝ) :
    smoothedConjReal ν η θ₁ + (θ₂ - θ₁) ⬝ᵥ smoothedConjGrad ν η θ₁ ≤
      smoothedConjReal ν η θ₂ := by
  have hd₁ := smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη θ₁
  have hmax := smoothedConjGrad_isMaxOn hν_pos hν_le hη θ₂ hd₁
  dsimp [smoothedConjReal, smoothedConjPrimalTerm] at hmax ⊢
  have hdot : smoothedConjGrad ν η θ₁ ⬝ᵥ θ₁ + (θ₂ - θ₁) ⬝ᵥ smoothedConjGrad ν η θ₁ =
      smoothedConjGrad ν η θ₁ ⬝ᵥ θ₂ := by
    simp only [dotProduct_comm _ (smoothedConjGrad ν η θ₁), dotProduct_sub]; ring
  linarith

/-- Fréchet differentiability of `f̃⋆` with derivative `dotDual (smoothedConjGrad ν η θ)`
(`preliminary.tex:73-79`, `contribution.tex:44-45`). -/
theorem hasFDerivAt_smoothedConjReal {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) (θ : Fin m → ℝ) :
    HasFDerivAt (smoothedConjReal ν η) (dotDual (smoothedConjGrad ν η θ)) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨(2 * c) / η, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have h_lower := smoothedConjReal_add_dotProduct_le hν_pos hν_le hη θ (θ + h)
  have h_upper := smoothedConjReal_le_add_dotProduct_add_sq hν_pos hν_le hη θ (θ + h)
  simp only [add_sub_cancel_left] at h_lower h_upper
  have h_linf_nonneg : 0 ≤ linfNorm h := linfNorm_nonneg h
  have h_linf_le_norm : linfNorm h ≤ ‖h‖ :=
    (linfNorm_le_iff (norm_nonneg h)).mpr fun i ↦ norm_le_pi_norm h i
  have h_abs : |smoothedConjReal ν η (θ + h) - smoothedConjReal ν η θ -
      dotDual (smoothedConjGrad ν η θ) h| ≤ (η / 2) * ‖h‖ ^ 2 := by
    rw [dotDual_apply, abs_le]
    refine ⟨by linarith [show (0 : ℝ) ≤ (η / 2) * ‖h‖ ^ 2 by positivity], ?_⟩
    calc smoothedConjReal ν η (θ + h) - smoothedConjReal ν η θ - h ⬝ᵥ smoothedConjGrad ν η θ
        ≤ (η / 2) * linfNorm h ^ 2 := by linarith
      _ ≤ (η / 2) * ‖h‖ ^ 2 := by gcongr
  calc ‖smoothedConjReal ν η (θ + h) - smoothedConjReal ν η θ -
        dotDual (smoothedConjGrad ν η θ) h‖
      = |smoothedConjReal ν η (θ + h) - smoothedConjReal ν η θ -
          dotDual (smoothedConjGrad ν η θ) h| := Real.norm_eq_abs _
    _ ≤ (η / 2) * ‖h‖ ^ 2 := h_abs
    _ = ((η / 2) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hlt : ‖h‖ * η < 2 * c := (lt_div_iff₀ hη).mp hh
        linarith [mul_comm ‖h‖ η]

/-- **Conjugate smoothness (`preliminary.tex:68-71`, `contribution.tex:36-37`)**:
`f̃⋆` is `η`-smooth over `ℝ^m` with respect to `linfNorm` and gradient `smoothedConjGrad ν η`. -/
theorem smoothedConjReal_isSmoothWithGradOn_linf (m : ℕ) {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) :
    IsSmoothWithGradOn (Set.univ : Set (Fin m → ℝ)) η linfNorm
      (smoothedConjReal ν η) (smoothedConjGrad ν η) :=
  ⟨convex_univ,
    fun θ _ ↦ hasFDerivAt_smoothedConjReal hν_pos hν_le hη θ,
    fun θ₁ _ θ₂ _ ↦ smoothedConjReal_le_add_dotProduct_add_sq hν_pos hν_le hη θ₁ θ₂⟩

/-- Canonical `TauCeti.IsSmoothWrt` smoothness of `f̃⋆` on `EuclideanSpace ℝ (Fin m)` with
respect to the pullback `ℓ∞` seminorm (`preliminary.tex:68-71`, `contribution.tex:36-37`). -/
theorem smoothedConjReal_euclidean_isSmoothWrt (m : ℕ) {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η) :
    TauCeti.IsSmoothWrt Set.univ
      (fun θ : EuclideanSpace ℝ (Fin m) ↦ linfNorm (WithLp.equiv 2 (Fin m → ℝ) θ))
      η
      (fun θ ↦ smoothedConjReal ν η (WithLp.equiv 2 (Fin m → ℝ) θ)) := by
  let e : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap
  have he_apply : ∀ θ : EuclideanSpace ℝ (Fin m), e θ = WithLp.equiv 2 (Fin m → ℝ) θ :=
    fun _ ↦ rfl
  have hfderiv : ∀ θ : EuclideanSpace ℝ (Fin m),
      HasFDerivAt (fun x ↦ smoothedConjReal ν η (WithLp.equiv 2 (Fin m → ℝ) x))
        ((dotDual (smoothedConjGrad ν η (WithLp.equiv 2 (Fin m → ℝ) θ))).comp e) θ :=
    fun θ ↦ (hasFDerivAt_smoothedConjReal hν_pos hν_le hη (e θ)).comp θ e.hasFDerivAt
  rw [TauCeti.isSmoothWrt_iff]
  refine ⟨fun θ _ ↦ (hfderiv θ).differentiableAt, fun x _ y _ ↦ ?_⟩
  rw [(hfderiv x).bregmanDivergence_eq]
  simp only [ContinuousLinearMap.comp_apply, dotDual_apply, ← he_apply]
  rw [map_sub]
  have h_up := smoothedConjReal_le_add_dotProduct_add_sq hν_pos hν_le hη (e x) (e y)
  linarith

/-! ### Entropy-approximation bound for `-A w` -/

/-- **Entropy-approximation bound (`appendix/technical_lemma.tex:157-165`)**:
For `η ≥ 2 log(m / ν) / ε` (`η > 0`, `ε > 0`, `0 < ν ≤ m`),
`f⋆(-A w) - ε / 2 ≤ f̃⋆(-A w) ≤ f⋆(-A w)`. -/
theorem fenchelConj_indicator_sub_half_eps_le_smoothedConjReal {m n : ℕ} {ν ε η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hε : 0 < ε) (hη_pos : 0 < η)
    (hη : (2 * Real.log ((m : ℝ) / ν)) / ε ≤ η)
    (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) - ((ε / 2 : ℝ) : EReal) ≤
        (smoothedConjReal ν η (-(A.mulVec w)) : EReal) ∧
      (smoothedConjReal ν η (-(A.mulVec w)) : EReal) ≤
        fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) := by
  classical
  let θ := -(A.mulVec w)
  rw [← fenchelConj_regularizedSimplexObj_eq hν_pos hν_le hη_pos θ]
  have h_reg_bound : ∀ d ∈ cappedSimplex m ν,
      0 ≤ (1 / η) * uniformRelEntropy d ∧ (1 / η) * uniformRelEntropy d ≤ ε / 2 := by
    intro d hd
    have h_log_mul : 2 * Real.log ((m : ℝ) / ν) ≤ η * ε := (div_le_iff₀ hε).mp hη
    have h_inv_nonneg : 0 ≤ 1 / η := one_div_nonneg.mpr hη_pos.le
    refine ⟨mul_nonneg h_inv_nonneg
      (uniformRelEntropy_nonneg (cappedSimplex_subset_probSimplex m ν hd)), ?_⟩
    calc (1 / η) * uniformRelEntropy d
        ≤ (1 / η) * Real.log ((m : ℝ) / ν) :=
          mul_le_mul_of_nonneg_left (uniformRelEntropy_le_log_div hν_pos hd) h_inv_nonneg
      _ ≤ ε / 2 := by rw [one_div, inv_mul_le_iff₀ hη_pos]; linarith
  refine ⟨EReal.sub_le_of_le_add ?_, ?_⟩
  · simp only [fenchelConj_apply, indicatorCappedSimplex_def, regularizedSimplexObj_def]
    refine iSup_le fun d ↦ ?_
    split_ifs with hd
    · refine le_trans ?_ (add_le_add_left
        (le_iSup (fun u ↦ (((u ⬝ᵥ θ : ℝ) : EReal) -
          if u ∈ cappedSimplex m ν then (((1 / η) * uniformRelEntropy u : ℝ) : EReal) else ⊤)) d) _)
      simp only [hd, ↓reduceIte, sub_zero, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [(h_reg_bound d hd).2]
    · rw [EReal.sub_top]; exact bot_le
  · simp only [fenchelConj_apply, indicatorCappedSimplex_def, regularizedSimplexObj_def]
    refine iSup_le fun d ↦ ?_
    split_ifs with hd
    · refine le_trans ?_ (le_iSup (fun u ↦ (((u ⬝ᵥ θ : ℝ) : EReal) -
        if u ∈ cappedSimplex m ν then (0 : EReal) else ⊤)) d)
      simp only [hd, ↓reduceIte, sub_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [(h_reg_bound d hd).1]
    · rw [EReal.sub_top]; exact bot_le

end Papers.arxiv_2209_10831

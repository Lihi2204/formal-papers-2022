module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Quantum
   Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars",
   arXiv:2211.02228 (v2), https://arxiv.org/abs/2211.02228. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02228.DetectionLimitsAndRadar

/-!
# Arbitrary-State Quantum Radar Ensembles and Coherent-State Isometric Geometry

This module provides the arbitrary-state quantum radar density constructions and non-orthogonal
coherent-state overlap geometry supporting `Papers.arxiv_2211_02228.CoherentRadar` for Section 3 of
Yinan Hu and Quanyan Zhu, *Quantum Man-in-the-middle Attacks: a Game-theoretic Approach with
Applications to Radars* (`arXiv:2211.02228v2`, `MAIN_ICASSP_PAPER.tex:352-390`):

1. **Arbitrary-state quantum radar ensembles**: `radarStateH0` and `radarStateH1` build the
   hypothesis densities `ρ₀ = (1 - N_B) |v₀⟩⟨v₀| + N_B |vₖ⟩⟨vₖ|` and
   `ρ₁ = (1 - x) ρ₀ + x |vₗ⟩⟨vₗ|` for arbitrary pure state vectors
   `v₀, vₖ, vₗ : EuclideanSpace 𝕜 n`, without assuming orthogonality or commutativity, and
   specialize to `radarDensityH0` and `radarDensityH1` on `EuclideanSpace.basisFun`.
   `posDef_radarStateH1` proves strict positive definiteness whenever `v₀, vₖ, vₗ` have trivial
   common orthogonal complement.
2. **Coherent-state overlap geometry and isometric `Fin 3` embedding**: Using the real coherent
   overlap `coherentOverlap α β = exp (-((α - β)^2) / 2)` (so `|⟨α|β⟩|^2 = exp (-|α - β|^2)`), we
   prove strict positivity of the three-point Gaussian Gram determinant `coherentGramDet` for all
   pairwise distinct coherent parameters `α₀, αₖ, αₗ` and construct explicit unit vectors
   `coherentMode0`, `coherentMode1`, `coherentMode2` in `EuclideanSpace 𝕜 (Fin 3)` realizing the
   exact coherent overlaps `⟪vᵢ, vⱼ⟫ = coherentOverlap αᵢ αⱼ` with trivial common orthogonal
   complement (`coherentModes_span`).

## Main declarations

- `Papers.arxiv_2211_02228.radarStateH0`, `Papers.arxiv_2211_02228.radarStateH1`,
  `Papers.arxiv_2211_02228.radarStateH0_basisFun`, `Papers.arxiv_2211_02228.radarStateH1_basisFun`,
  `Papers.arxiv_2211_02228.isDensityMatrix_radarStateH0`,
  `Papers.arxiv_2211_02228.isDensityMatrix_radarStateH1`,
  `Papers.arxiv_2211_02228.posDef_radarStateH1`
- `Papers.arxiv_2211_02228.coherentOverlap`, `Papers.arxiv_2211_02228.coherentGramDet`,
  `Papers.arxiv_2211_02228.coherentGramDet_pos`,
  `Papers.arxiv_2211_02228.coherentGramDet_nonneg`,
  `Papers.arxiv_2211_02228.coherentMode0`, `Papers.arxiv_2211_02228.coherentMode1`,
  `Papers.arxiv_2211_02228.coherentMode2`,
  `Papers.arxiv_2211_02228.coherentMode0_eq_basisFun`,
  `Papers.arxiv_2211_02228.coherentMode0_apply`,
  `Papers.arxiv_2211_02228.coherentMode1_apply_zero`,
  `Papers.arxiv_2211_02228.coherentMode1_apply_one`,
  `Papers.arxiv_2211_02228.coherentMode1_apply_two`,
  `Papers.arxiv_2211_02228.coherentMode2_apply_zero`,
  `Papers.arxiv_2211_02228.coherentMode2_apply_one`,
  `Papers.arxiv_2211_02228.coherentMode2_apply_two`,
  `Papers.arxiv_2211_02228.coherentMode2_coord2_pos`,
  `Papers.arxiv_2211_02228.coherentModes_span`

## Source correspondence

- `MAIN_ICASSP_PAPER.tex`, Section 3 (`sec:quantum_radar`), lines 354–368:
  `radarStateH0`, `radarStateH1`, `coherentOverlap`, `coherentMode0`, `coherentMode1`,
  `coherentMode2`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2211_02228

/-! ### Section 1: Arbitrary-State Quantum Radar Ensembles -/

section ArbitraryStates

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- Null-hypothesis quantum radar mixed state `ρ₀ = (1 - N_B) |v₀⟩⟨v₀| + N_B |vₖ⟩⟨vₖ|` built from
arbitrary (not necessarily orthogonal) pure state vectors `v₀, vₖ : EuclideanSpace 𝕜 n`. -/
def radarStateH0 (N_B : ℝ) (v₀ vₖ : EuclideanSpace 𝕜 n) : Matrix n n 𝕜 :=
  (1 - N_B) • Matrix.ketBra v₀ + N_B • Matrix.ketBra vₖ

theorem radarStateH0_def (N_B : ℝ) (v₀ vₖ : EuclideanSpace 𝕜 n) :
    radarStateH0 N_B v₀ vₖ = (1 - N_B) • Matrix.ketBra v₀ + N_B • Matrix.ketBra vₖ := by rfl

/-- Alternative-hypothesis quantum radar mixed state `ρ₁ = (1 - x) ρ₀ + x |vₗ⟩⟨vₗ|` built from
arbitrary (not necessarily orthogonal) pure state vectors `v₀, vₖ, vₗ : EuclideanSpace 𝕜 n`. -/
def radarStateH1 (x N_B : ℝ) (v₀ vₖ vₗ : EuclideanSpace 𝕜 n) : Matrix n n 𝕜 :=
  (1 - x) • radarStateH0 N_B v₀ vₖ + x • Matrix.ketBra vₗ

theorem radarStateH1_def (x N_B : ℝ) (v₀ vₖ vₗ : EuclideanSpace 𝕜 n) :
    radarStateH1 x N_B v₀ vₖ vₗ =
      (1 - x) • radarStateH0 N_B v₀ vₖ + x • Matrix.ketBra vₗ := by rfl

theorem isHermitian_radarStateH0 (N_B : ℝ) (v₀ vₖ : EuclideanSpace 𝕜 n) :
    (radarStateH0 N_B v₀ vₖ).IsHermitian := by
  rw [radarStateH0_def]
  exact ((Matrix.isHermitian_ketBra v₀).smul (IsSelfAdjoint.all _)).add
    ((Matrix.isHermitian_ketBra vₖ).smul (IsSelfAdjoint.all _))

theorem isHermitian_radarStateH1 (x N_B : ℝ) (v₀ vₖ vₗ : EuclideanSpace 𝕜 n) :
    (radarStateH1 x N_B v₀ vₖ vₗ).IsHermitian := by
  rw [radarStateH1_def]
  exact ((isHermitian_radarStateH0 N_B v₀ vₖ).smul (IsSelfAdjoint.all _)).add
    ((Matrix.isHermitian_ketBra vₗ).smul (IsSelfAdjoint.all _))

section FintypeArbitraryStates

variable [Fintype n]

private lemma basisFun_ketBra_eq_single [DecidableEq n] (i : n) :
    Matrix.ketBra (EuclideanSpace.basisFun n 𝕜 i) = Matrix.single i i (1 : 𝕜) := by
  ext a b
  simp only [Matrix.ketBra_apply, EuclideanSpace.basisFun_apply, Matrix.single_apply]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b a with rfl | hba
    · simp
    · have hab : a ≠ b := hba.symm
      simp [hba, hab]
  · have hia : i ≠ a := hai.symm
    simp [hai, hia]

/-- On standard basis vectors `EuclideanSpace.basisFun n 𝕜`, `radarStateH0` coincides with the
orthonormal basis density `radarDensityH0`. -/
theorem radarStateH0_basisFun [DecidableEq n] (N_B : ℝ) (e₀ eₖ : n) :
    radarStateH0 N_B (EuclideanSpace.basisFun n 𝕜 e₀) (EuclideanSpace.basisFun n 𝕜 eₖ) =
      radarDensityH0 N_B e₀ eₖ := by
  rw [radarStateH0_def, radarDensityH0_def, basisFun_ketBra_eq_single, basisFun_ketBra_eq_single]

/-- On standard basis vectors `EuclideanSpace.basisFun n 𝕜`, `radarStateH1` coincides with the
orthonormal basis density `radarDensityH1`. -/
theorem radarStateH1_basisFun [DecidableEq n] (x N_B : ℝ) (e₀ eₖ eₗ : n) :
    radarStateH1 x N_B (EuclideanSpace.basisFun n 𝕜 e₀)
        (EuclideanSpace.basisFun n 𝕜 eₖ) (EuclideanSpace.basisFun n 𝕜 eₗ) =
      radarDensityH1 x N_B e₀ eₖ eₗ := by
  rw [radarStateH1_def, radarDensityH1_def, radarStateH0_basisFun, basisFun_ketBra_eq_single]

/-- For any unit state vectors `v₀, vₖ` and `N_B ∈ [0, 1]`, `radarStateH0 N_B v₀ vₖ` is a valid
density matrix. -/
theorem isDensityMatrix_radarStateH0 {N_B : ℝ} (hNB : N_B ∈ Set.Icc (0 : ℝ) 1)
    {v₀ vₖ : EuclideanSpace 𝕜 n} (hv₀ : ‖v₀‖ = 1) (hvₖ : ‖vₖ‖ = 1) :
    (radarStateH0 N_B v₀ vₖ).IsDensityMatrix :=
  Matrix.convex_setOf_isDensityMatrix (Matrix.isDensityMatrix_ketBra hv₀)
    (Matrix.isDensityMatrix_ketBra hvₖ) (sub_nonneg.mpr hNB.2) hNB.1 (sub_add_cancel 1 N_B)

/-- For any unit state vectors `v₀, vₖ, vₗ` and `x, N_B ∈ [0, 1]`, `radarStateH1 x N_B v₀ vₖ vₗ`
is a valid density matrix. -/
theorem isDensityMatrix_radarStateH1 {x N_B : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) {v₀ vₖ vₗ : EuclideanSpace 𝕜 n}
    (hv₀ : ‖v₀‖ = 1) (hvₖ : ‖vₖ‖ = 1) (hvₗ : ‖vₗ‖ = 1) :
    (radarStateH1 x N_B v₀ vₖ vₗ).IsDensityMatrix :=
  Matrix.convex_setOf_isDensityMatrix (isDensityMatrix_radarStateH0 hNB hv₀ hvₖ)
    (Matrix.isDensityMatrix_ketBra hvₗ) (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)

/-- Quadratic form of a rank-one projector `Matrix.ketBra v`. -/
theorem dotProduct_ketBra_mulVec (v : EuclideanSpace 𝕜 n) (w : n → 𝕜) :
    star w ⬝ᵥ (Matrix.ketBra v *ᵥ w) =
      ((‖⟪v, WithLp.toLp 2 w⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 : star w ⬝ᵥ (Matrix.ketBra v *ᵥ w) =
      (∑ i : n, star (w i) * v.ofLp i) * (∑ j : n, star (v.ofLp j) * w j) := by
    calc star w ⬝ᵥ (Matrix.ketBra v *ᵥ w)
        = ∑ i : n, star (w i) * ∑ j : n, (v.ofLp i * star (v.ofLp j)) * w j := by
          simp [dotProduct, Matrix.mulVec, Matrix.ketBra_apply]
      _ = ∑ i : n, ∑ j : n, (star (w i) * v.ofLp i) * (star (v.ofLp j) * w j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ i : n, star (w i) * v.ofLp i) * (∑ j : n, star (v.ofLp j) * w j) := by
          rw [Finset.sum_mul_sum]
  have hinner : ⟪v, WithLp.toLp 2 w⟫_𝕜 = ∑ j : n, star (v.ofLp j) * w j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hconj : star ⟪v, WithLp.toLp 2 w⟫_𝕜 = ∑ i : n, star (w i) * v.ofLp i := by
    rw [hinner, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, star_star, mul_comm]
  rw [h1, ← hinner, ← hconj, mul_comm]
  simpa [sq] using (RCLike.mul_conj ⟪v, WithLp.toLp 2 w⟫_𝕜)

/-- Whenever `v₀, vₖ, vₗ` have trivial common orthogonal complement (`∀ u, ⟪v₀, u⟫ = 0 →
⟪vₖ, u⟫ = 0 → ⟪vₗ, u⟫ = 0 → u = 0`) and `x, N_B ∈ (0, 1)`, `radarStateH1 x N_B v₀ vₖ vₗ` is
strictly positive definite. -/
theorem posDef_radarStateH1 {x N_B : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) {v₀ vₖ vₗ : EuclideanSpace 𝕜 n}
    (hspan : ∀ u : EuclideanSpace 𝕜 n, ⟪v₀, u⟫_𝕜 = 0 → ⟪vₖ, u⟫_𝕜 = 0 → ⟪vₗ, u⟫_𝕜 = 0 → u = 0) :
    (radarStateH1 x N_B v₀ vₖ vₗ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_radarStateH1 x N_B v₀ vₖ vₗ, fun w hw ↦ ?_⟩
  let u : EuclideanSpace 𝕜 n := WithLp.toLp 2 w
  have hu_ne : u ≠ 0 := fun hu ↦ hw (congrArg WithLp.ofLp hu)
  have hval : star w ⬝ᵥ (radarStateH1 x N_B v₀ vₖ vₗ *ᵥ w) =
      (((1 - x) * (1 - N_B) * ‖⟪v₀, u⟫_𝕜‖ ^ 2 + (1 - x) * N_B * ‖⟪vₖ, u⟫_𝕜‖ ^ 2 +
        x * ‖⟪vₗ, u⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [radarStateH1_def, radarStateH0_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_ketBra_mulVec, RCLike.real_smul_eq_coe_mul, u]
    push_cast
    ring
  rw [hval, RCLike.ofReal_pos]
  have h0_nn : 0 ≤ (1 - x) * (1 - N_B) * ‖⟪v₀, u⟫_𝕜‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hx.2).le (sub_pos.mpr hNB.2).le) (sq_nonneg _)
  have hk_nn : 0 ≤ (1 - x) * N_B * ‖⟪vₖ, u⟫_𝕜‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hx.2).le hNB.1.le) (sq_nonneg _)
  have hl_nn : 0 ≤ x * ‖⟪vₗ, u⟫_𝕜‖ ^ 2 := mul_nonneg hx.1.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have h0_eq : (1 - x) * (1 - N_B) * ‖⟪v₀, u⟫_𝕜‖ ^ 2 = 0 := by linarith
  have hk_eq : (1 - x) * N_B * ‖⟪vₖ, u⟫_𝕜‖ ^ 2 = 0 := by linarith
  have hl_eq : x * ‖⟪vₗ, u⟫_𝕜‖ ^ 2 = 0 := by linarith
  have hc0 : ⟪v₀, u⟫_𝕜 = 0 := by
    rcases mul_eq_zero.mp h0_eq with hcoef | hn
    · linarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hNB.2)]
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hck : ⟪vₖ, u⟫_𝕜 = 0 := by
    rcases mul_eq_zero.mp hk_eq with hcoef | hn
    · linarith [mul_pos (sub_pos.mpr hx.2) hNB.1]
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hcl : ⟪vₗ, u⟫_𝕜 = 0 := by
    rcases mul_eq_zero.mp hl_eq with hcoef | hn
    · linarith [hx.1]
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  exact hu_ne (hspan u hc0 hck hcl)

end FintypeArbitraryStates

end ArbitraryStates

/-! ### Section 2: Coherent-State Overlaps and Three-Mode Isometric Embedding -/

section CoherentGeometry

/-- Coherent-state inner-product overlap `⟨α | β⟩ = exp (-((α - β)^2) / 2)` for coherent states
with real amplitudes `α, β : ℝ` (so `|⟨α | β⟩|^2 = exp (-|α - β|^2)`). -/
def coherentOverlap (α β : ℝ) : ℝ :=
  Real.exp (-((α - β) ^ 2) / 2)

theorem coherentOverlap_def (α β : ℝ) :
    coherentOverlap α β = Real.exp (-((α - β) ^ 2) / 2) := by rfl

@[simp]
theorem coherentOverlap_self (α : ℝ) : coherentOverlap α α = 1 := by
  simp [coherentOverlap_def]

theorem coherentOverlap_symm (α β : ℝ) : coherentOverlap α β = coherentOverlap β α := by
  rw [coherentOverlap_def, coherentOverlap_def]
  congr 1
  ring

theorem coherentOverlap_pos (α β : ℝ) : 0 < coherentOverlap α β :=
  Real.exp_pos _

theorem coherentOverlap_le_one (α β : ℝ) : coherentOverlap α β ≤ 1 := by
  rw [coherentOverlap_def, Real.exp_le_one_iff]
  have hsq : 0 ≤ (α - β) ^ 2 := sq_nonneg _
  linarith

theorem coherentOverlap_lt_one_of_ne {α β : ℝ} (h : α ≠ β) : coherentOverlap α β < 1 := by
  rw [coherentOverlap_def, Real.exp_lt_one_iff]
  have hpos : 0 < (α - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  linarith

theorem coherentOverlap_sq (α β : ℝ) :
    (coherentOverlap α β) ^ 2 = Real.exp (-((α - β) ^ 2)) := by
  rw [coherentOverlap_def, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Determinant of the `3 × 3` coherent-state Gram matrix `G_{ij} = coherentOverlap αᵢ αⱼ` for
parameters `α₀, α₁, α₂ : ℝ`. -/
def coherentGramDet (α₀ α₁ α₂ : ℝ) : ℝ :=
  1 + 2 * coherentOverlap α₀ α₁ * coherentOverlap α₁ α₂ * coherentOverlap α₀ α₂ -
    (coherentOverlap α₀ α₁) ^ 2 - (coherentOverlap α₁ α₂) ^ 2 -
    (coherentOverlap α₀ α₂) ^ 2

theorem coherentGramDet_eq_factor (α₀ α₁ α₂ : ℝ) :
    coherentGramDet α₀ α₁ α₂ =
      (1 - (coherentOverlap α₀ α₁) ^ 2) * (1 - (coherentOverlap α₀ α₂) ^ 2) -
        (coherentOverlap α₁ α₂ - coherentOverlap α₀ α₁ * coherentOverlap α₀ α₂) ^ 2 := by
  unfold coherentGramDet
  ring

theorem coherentGramDet_symm_01 (α₀ α₁ α₂ : ℝ) :
    coherentGramDet α₀ α₁ α₂ = coherentGramDet α₁ α₀ α₂ := by
  unfold coherentGramDet
  rw [coherentOverlap_symm α₀ α₁, coherentOverlap_symm α₁ α₂, coherentOverlap_symm α₀ α₂]
  ring

theorem coherentGramDet_symm_12 (α₀ α₁ α₂ : ℝ) :
    coherentGramDet α₀ α₁ α₂ = coherentGramDet α₀ α₂ α₁ := by
  unfold coherentGramDet
  rw [coherentOverlap_symm α₁ α₂]
  ring

/-- For strictly ordered coherent amplitudes `α₀ < α₁ < α₂`, the `3 × 3` coherent-state Gram
determinant is strictly positive. -/
theorem coherentGramDet_pos_of_lt {α₀ α₁ α₂ : ℝ} (h01 : α₀ < α₁) (h12 : α₁ < α₂) :
    0 < coherentGramDet α₀ α₁ α₂ := by
  set u : ℝ := α₁ - α₀
  set v : ℝ := α₂ - α₁
  have hu : 0 < u := sub_pos.mpr h01
  have hv : 0 < v := sub_pos.mpr h12
  have hc01 : coherentOverlap α₀ α₁ = Real.exp (-(u ^ 2) / 2) := by
    rw [coherentOverlap_def]; congr 1; dsimp [u]; ring
  have hc12 : coherentOverlap α₁ α₂ = Real.exp (-(v ^ 2) / 2) := by
    rw [coherentOverlap_def]; congr 1; dsimp [v]; ring
  have hc02 : coherentOverlap α₀ α₂ =
      Real.exp (-(u ^ 2) / 2) * Real.exp (-(v ^ 2) / 2) * Real.exp (-(u * v)) := by
    rw [coherentOverlap_def, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [u, v]; ring
  set A : ℝ := Real.exp (u ^ 2)
  set B : ℝ := Real.exp (v ^ 2)
  set W : ℝ := Real.exp (-(u * v))
  have ha_sq : (coherentOverlap α₀ α₁) ^ 2 = A⁻¹ := by
    rw [hc01, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  have hb_sq : (coherentOverlap α₁ α₂) ^ 2 = B⁻¹ := by
    rw [hc12, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  have h02_eq : coherentOverlap α₀ α₂ = coherentOverlap α₀ α₁ * coherentOverlap α₁ α₂ * W := by
    rw [hc01, hc12, hc02]
  have hfactor : coherentGramDet α₀ α₁ α₂ =
      A⁻¹ * B⁻¹ * ((A - 1) * (B - 1) - (1 - W) ^ 2) := by
    unfold coherentGramDet
    have hA_ne : A ≠ 0 := Real.exp_ne_zero _
    have hB_ne : B ≠ 0 := Real.exp_ne_zero _
    rw [h02_eq]
    have hpow : (coherentOverlap α₀ α₁ * coherentOverlap α₁ α₂ * W) ^ 2 =
        (coherentOverlap α₀ α₁) ^ 2 * (coherentOverlap α₁ α₂) ^ 2 * W ^ 2 := by ring
    have hmid : 2 * coherentOverlap α₀ α₁ * coherentOverlap α₁ α₂ *
          (coherentOverlap α₀ α₁ * coherentOverlap α₁ α₂ * W) =
        2 * ((coherentOverlap α₀ α₁) ^ 2 * (coherentOverlap α₁ α₂) ^ 2) * W := by ring
    rw [hpow, hmid, ha_sq, hb_sq]
    field_simp
    ring
  rw [hfactor]
  refine mul_pos (mul_pos (inv_pos.mpr (Real.exp_pos _)) (inv_pos.mpr (Real.exp_pos _))) ?_
  have hu2 : u ^ 2 < A - 1 := by
    have := Real.add_one_lt_exp (sq_pos_of_ne_zero hu.ne').ne'
    linarith
  have hv2 : v ^ 2 < B - 1 := by
    have := Real.add_one_lt_exp (sq_pos_of_ne_zero hv.ne').ne'
    linarith
  have hw_pos : 0 < 1 - W := by
    refine sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)
    nlinarith
  have hw_lt : 1 - W < u * v := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr (mul_pos hu hv).ne')
    linarith
  have hsq_w : (1 - W) ^ 2 < (u * v) ^ 2 :=
    sq_lt_sq' (by linarith [mul_pos hu hv]) hw_lt
  have huv_lt : (u * v) ^ 2 < (A - 1) * (B - 1) := by
    have h1 : (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
    rw [h1]
    exact mul_lt_mul hu2 hv2.le (sq_pos_of_ne_zero hv.ne') (by linarith [sq_nonneg u])
  linarith

/-- For any pairwise distinct coherent amplitudes `α₀, α₁, α₂ : ℝ`, the `3 × 3` coherent-state
Gram determinant is strictly positive. -/
theorem coherentGramDet_pos {α₀ α₁ α₂ : ℝ}
    (h01 : α₀ ≠ α₁) (h02 : α₀ ≠ α₂) (h12 : α₁ ≠ α₂) :
    0 < coherentGramDet α₀ α₁ α₂ := by
  rcases lt_or_gt_of_ne h01 with hlt01 | hgt01
  · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
    · exact coherentGramDet_pos_of_lt hlt01 hlt12
    · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
      · rw [coherentGramDet_symm_12]
        exact coherentGramDet_pos_of_lt hlt02 hgt12
      · rw [coherentGramDet_symm_12, coherentGramDet_symm_01]
        exact coherentGramDet_pos_of_lt hgt02 hlt01
  · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
    · rw [coherentGramDet_symm_01]
      exact coherentGramDet_pos_of_lt hgt01 hlt02
    · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
      · rw [coherentGramDet_symm_01, coherentGramDet_symm_12]
        exact coherentGramDet_pos_of_lt hlt12 hgt02
      · rw [coherentGramDet_symm_12, coherentGramDet_symm_01]
        have h' : coherentGramDet α₂ α₀ α₁ = coherentGramDet α₂ α₁ α₀ :=
          coherentGramDet_symm_12 α₂ α₀ α₁
        rw [h']
        exact coherentGramDet_pos_of_lt hgt12 hgt01

/-- For all coherent amplitudes `α₀, α₁, α₂ : ℝ`, `0 ≤ coherentGramDet α₀ α₁ α₂`. -/
theorem coherentGramDet_nonneg (α₀ α₁ α₂ : ℝ) : 0 ≤ coherentGramDet α₀ α₁ α₂ := by
  by_cases h01 : α₀ = α₁
  · subst h01
    unfold coherentGramDet
    rw [coherentOverlap_self, coherentOverlap_symm α₀ α₂]
    have h0 : 1 + 2 * 1 * coherentOverlap α₂ α₀ * coherentOverlap α₂ α₀ -
        1 ^ 2 - (coherentOverlap α₂ α₀) ^ 2 - (coherentOverlap α₂ α₀) ^ 2 = 0 := by ring
    linarith
  · by_cases h02 : α₀ = α₂
    · subst h02
      unfold coherentGramDet
      rw [coherentOverlap_self, coherentOverlap_symm α₀ α₁]
      have h0 : 1 + 2 * coherentOverlap α₁ α₀ * coherentOverlap α₁ α₀ * 1 -
          (coherentOverlap α₁ α₀) ^ 2 - (coherentOverlap α₁ α₀) ^ 2 - 1 ^ 2 = 0 := by ring
      linarith
    · by_cases h12 : α₁ = α₂
      · subst h12
        unfold coherentGramDet
        rw [coherentOverlap_self]
        have h0 : 1 + 2 * coherentOverlap α₀ α₁ * 1 * coherentOverlap α₀ α₁ -
            (coherentOverlap α₀ α₁) ^ 2 - 1 ^ 2 - (coherentOverlap α₀ α₁) ^ 2 = 0 := by ring
        linarith
      · exact (coherentGramDet_pos h01 h02 h12).le

section IsometricModes

variable {𝕜 : Type*} [RCLike 𝕜]

/-- First coherent mode vector `|v₀⟩ = (1, 0, 0)` in `EuclideanSpace 𝕜 (Fin 3)`. -/
def coherentMode0 : EuclideanSpace 𝕜 (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) 𝕜 0

/-- Second coherent mode vector `|vₖ⟩ = (c₀ₖ, √(1 - c₀ₖ²), 0)` in `EuclideanSpace 𝕜 (Fin 3)`,
realizing `⟪v₀, vₖ⟫ = coherentOverlap α₀ αₖ`. -/
def coherentMode1 (α₀ αₖ : ℝ) : EuclideanSpace 𝕜 (Fin 3) :=
  WithLp.toLp 2
    ![(coherentOverlap α₀ αₖ : 𝕜),
      (Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) : 𝕜), 0]

/-- Second coordinate of the third coherent mode vector `coherentMode2`. -/
def coherentMode2Coord1 (α₀ αₖ αₗ : ℝ) : ℝ :=
  (coherentOverlap αₖ αₗ - coherentOverlap α₀ αₖ * coherentOverlap α₀ αₗ) /
    Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2)

theorem coherentMode2Coord1_def (α₀ αₖ αₗ : ℝ) :
    coherentMode2Coord1 α₀ αₖ αₗ =
      (coherentOverlap αₖ αₗ - coherentOverlap α₀ αₖ * coherentOverlap α₀ αₗ) /
        Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) := by rfl

private lemma coherentMode2_sq_le_one (α₀ αₖ αₗ : ℝ) :
    (coherentOverlap α₀ αₗ) ^ 2 + (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2 ≤ 1 := by
  by_cases h0k : α₀ = αₖ
  · subst h0k
    simp only [coherentMode2Coord1, coherentOverlap_self, one_pow, sub_self, Real.sqrt_zero,
      div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h0 : 0 ≤ coherentOverlap α₀ αₗ := (coherentOverlap_pos α₀ αₗ).le
    have h1 : coherentOverlap α₀ αₗ ≤ 1 := coherentOverlap_le_one α₀ αₗ
    nlinarith
  · have hc0k_lt : coherentOverlap α₀ αₖ < 1 := coherentOverlap_lt_one_of_ne h0k
    have h1mc_pos : 0 < 1 - (coherentOverlap α₀ αₖ) ^ 2 := by
      have h0 : 0 ≤ coherentOverlap α₀ αₖ := (coherentOverlap_pos α₀ αₖ).le
      nlinarith
    have hsq : Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) ^ 2 =
        1 - (coherentOverlap α₀ αₖ) ^ 2 := Real.sq_sqrt h1mc_pos.le
    have hnum : 1 - ((coherentOverlap α₀ αₗ) ^ 2 + (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2) =
        coherentGramDet α₀ αₖ αₗ / (1 - (coherentOverlap α₀ αₖ) ^ 2) := by
      rw [coherentGramDet_eq_factor, coherentMode2Coord1, div_pow, hsq]
      field_simp [h1mc_pos.ne']
      ring
    have hnn : 0 ≤ 1 - ((coherentOverlap α₀ αₗ) ^ 2 + (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2) := by
      rw [hnum]
      exact div_nonneg (coherentGramDet_nonneg α₀ αₖ αₗ) h1mc_pos.le
    linarith

/-- Third coherent mode vector `|vₗ⟩` in `EuclideanSpace 𝕜 (Fin 3)`, realizing exact overlaps
`⟪v₀, vₗ⟫ = coherentOverlap α₀ αₗ` and `⟪vₖ, vₗ⟫ = coherentOverlap αₖ αₗ`. -/
def coherentMode2 (α₀ αₖ αₗ : ℝ) : EuclideanSpace 𝕜 (Fin 3) :=
  WithLp.toLp 2
    ![(coherentOverlap α₀ αₗ : 𝕜),
      (coherentMode2Coord1 α₀ αₖ αₗ : 𝕜),
      (Real.sqrt (1 - (coherentOverlap α₀ αₗ) ^ 2 -
        (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2) : 𝕜)]

theorem coherentMode0_eq_basisFun :
    (coherentMode0 : EuclideanSpace 𝕜 (Fin 3)) = EuclideanSpace.basisFun (Fin 3) 𝕜 0 := by rfl

@[simp]
theorem coherentMode0_apply (i : Fin 3) :
    (coherentMode0 : EuclideanSpace 𝕜 (Fin 3)).ofLp i = if i = 0 then 1 else 0 := by
  simp [coherentMode0, EuclideanSpace.basisFun_apply]

@[simp]
theorem coherentMode1_apply_zero (α₀ αₖ : ℝ) :
    (coherentMode1 (𝕜 := 𝕜) α₀ αₖ).ofLp 0 = (coherentOverlap α₀ αₖ : 𝕜) := by
  simp [coherentMode1]

@[simp]
theorem coherentMode1_apply_one (α₀ αₖ : ℝ) :
    (coherentMode1 (𝕜 := 𝕜) α₀ αₖ).ofLp 1 =
      (Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) : 𝕜) := by
  simp [coherentMode1]

@[simp]
theorem coherentMode1_apply_two (α₀ αₖ : ℝ) :
    (coherentMode1 (𝕜 := 𝕜) α₀ αₖ).ofLp 2 = 0 := by
  simp [coherentMode1]

@[simp]
theorem coherentMode2_apply_zero (α₀ αₖ αₗ : ℝ) :
    (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 0 = (coherentOverlap α₀ αₗ : 𝕜) := by
  simp [coherentMode2]

@[simp]
theorem coherentMode2_apply_one (α₀ αₖ αₗ : ℝ) :
    (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 1 = (coherentMode2Coord1 α₀ αₖ αₗ : 𝕜) := by
  simp [coherentMode2]

@[simp]
theorem coherentMode2_apply_two (α₀ αₖ αₗ : ℝ) :
    (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2 =
      (Real.sqrt (1 - (coherentOverlap α₀ αₗ) ^ 2 -
        (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2) : 𝕜) := by
  simp [coherentMode2]

@[simp]
theorem norm_coherentMode0 : ‖(coherentMode0 : EuclideanSpace 𝕜 (Fin 3))‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) 𝕜).orthonormal.1 0

@[simp]
theorem norm_coherentMode1 (α₀ αₖ : ℝ) :
    ‖(coherentMode1 α₀ αₖ : EuclideanSpace 𝕜 (Fin 3))‖ = 1 := by
  have h1mc_nn : 0 ≤ 1 - (coherentOverlap α₀ αₖ) ^ 2 := by
    have h0 : 0 ≤ coherentOverlap α₀ αₖ := (coherentOverlap_pos α₀ αₖ).le
    have h1 : coherentOverlap α₀ αₖ ≤ 1 := coherentOverlap_le_one α₀ αₖ
    nlinarith
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [coherentMode1, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.norm_ofReal, norm_zero,
    sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.sq_sqrt h1mc_nn]
  ring

@[simp]
theorem norm_coherentMode2 (α₀ αₖ αₗ : ℝ) :
    ‖(coherentMode2 α₀ αₖ αₗ : EuclideanSpace 𝕜 (Fin 3))‖ = 1 := by
  have hnn : 0 ≤ 1 - (coherentOverlap α₀ αₗ) ^ 2 - (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2 := by
    linarith [coherentMode2_sq_le_one α₀ αₖ αₗ]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [coherentMode2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.norm_ofReal, sq_abs]
  rw [Real.sq_sqrt hnn]
  ring

@[simp]
theorem inner_coherentMode0_coherentMode1 (α₀ αₖ : ℝ) :
    ⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), coherentMode1 α₀ αₖ⟫_𝕜 =
      (coherentOverlap α₀ αₖ : 𝕜) := by
  simp [coherentMode0, coherentMode1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]

@[simp]
theorem inner_coherentMode0_coherentMode2 (α₀ αₖ αₗ : ℝ) :
    ⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), coherentMode2 α₀ αₖ αₗ⟫_𝕜 =
      (coherentOverlap α₀ αₗ : 𝕜) := by
  simp [coherentMode0, coherentMode2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]

@[simp]
theorem inner_coherentMode1_coherentMode2 (α₀ αₖ αₗ : ℝ) :
    ⟪(coherentMode1 α₀ αₖ : EuclideanSpace 𝕜 (Fin 3)), coherentMode2 α₀ αₖ αₗ⟫_𝕜 =
      (coherentOverlap αₖ αₗ : 𝕜) := by
  simp only [coherentMode1, coherentMode2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.star_def,
    RCLike.conj_ofReal, map_zero, mul_zero, add_zero]
  rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
  congr 1
  by_cases h0k : α₀ = αₖ
  · subst h0k
    simp [coherentOverlap_self]
  · have hc0k_lt : coherentOverlap α₀ αₖ < 1 := coherentOverlap_lt_one_of_ne h0k
    have h1mc_pos : 0 < 1 - (coherentOverlap α₀ αₖ) ^ 2 := by
      have h0 : 0 ≤ coherentOverlap α₀ αₖ := (coherentOverlap_pos α₀ αₖ).le
      nlinarith
    have hsq_ne : Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr h1mc_pos).ne'
    dsimp [coherentMode2Coord1]
    field_simp [hsq_ne]
    ring

/-- When `α₀, αₖ, αₗ` are pairwise distinct, the third coordinate of `coherentMode2 α₀ αₖ αₗ`
is strictly positive (as a real number). -/
theorem coherentMode2_coord2_pos {α₀ αₖ αₗ : ℝ}
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    0 < RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) := by
  have hc0k_lt : coherentOverlap α₀ αₖ < 1 := coherentOverlap_lt_one_of_ne h0k
  have h1mc_pos : 0 < 1 - (coherentOverlap α₀ αₖ) ^ 2 := by
    have h0 : 0 ≤ coherentOverlap α₀ αₖ := (coherentOverlap_pos α₀ αₖ).le
    nlinarith
  have hsq : Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) ^ 2 =
      1 - (coherentOverlap α₀ αₖ) ^ 2 := Real.sq_sqrt h1mc_pos.le
  have hpos : 0 < 1 - (coherentOverlap α₀ αₗ) ^ 2 - (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2 := by
    have heq : 1 - (coherentOverlap α₀ αₗ) ^ 2 - (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2 =
        coherentGramDet α₀ αₖ αₗ / (1 - (coherentOverlap α₀ αₖ) ^ 2) := by
      rw [coherentGramDet_eq_factor, coherentMode2Coord1, div_pow, hsq]
      field_simp [h1mc_pos.ne']
    rw [heq]
    exact div_pos (coherentGramDet_pos h0k h0l hkl) h1mc_pos
  simp only [coherentMode2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    RCLike.ofReal_re]
  exact Real.sqrt_pos.mpr hpos

/-- Pairwise distinct coherent parameters yield three vectors `coherentMode0`, `coherentMode1`,
`coherentMode2` with trivial common orthogonal complement in `EuclideanSpace 𝕜 (Fin 3)`. -/
theorem coherentModes_span {α₀ αₖ αₗ : ℝ}
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) (u : EuclideanSpace 𝕜 (Fin 3))
    (h0 : ⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), u⟫_𝕜 = 0)
    (hk : ⟪(coherentMode1 (𝕜 := 𝕜) α₀ αₖ), u⟫_𝕜 = 0)
    (hl : ⟪(coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ), u⟫_𝕜 = 0) : u = 0 := by
  have hu0 : u.ofLp 0 = 0 := by
    simpa [coherentMode0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      using h0
  have h1mc_pos : 0 < 1 - (coherentOverlap α₀ αₖ) ^ 2 := by
    have hpos := (coherentOverlap_pos α₀ αₖ).le
    have hlt := coherentOverlap_lt_one_of_ne h0k
    nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) := Real.sqrt_pos.mpr h1mc_pos
  have hu1 : u.ofLp 1 = 0 := by
    simp only [coherentMode1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.star_def,
      RCLike.conj_ofReal, hu0, zero_mul, zero_add, map_zero, mul_zero, add_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_right (RCLike.ofReal_ne_zero.mpr hsq_pos.ne')
  have hu2 : u.ofLp 2 = 0 := by
    have hc2_pos : 0 < RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) :=
      coherentMode2_coord2_pos h0k h0l hkl
    have hc2_ne : (Real.sqrt (1 - (coherentOverlap α₀ αₗ) ^ 2 -
        (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2) : 𝕜) ≠ 0 := by
      intro hzero
      have hre : Real.sqrt (1 - (coherentOverlap α₀ αₗ) ^ 2 -
          (coherentMode2Coord1 α₀ αₖ αₗ) ^ 2) = 0 := by
        simpa using congrArg RCLike.re hzero
      have hc2_eq : RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) = 0 := by
        simpa [coherentMode2] using hre
      linarith
    simp only [coherentMode2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.star_def,
      RCLike.conj_ofReal, hu0, hu1, zero_mul, zero_add] at hl
    exact (mul_eq_zero.mp hl).resolve_right hc2_ne
  ext i
  fin_cases i <;> simp [hu0, hu1, hu2]

end IsometricModes

end CoherentGeometry

end Papers.arxiv_2211_02228

module

public import Papers.arxiv_2201_07405.Neumann

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential Scales, Smoothing Pieces, and Product Estimates

Exponential scale sequences `scaleTheta`, dyadic smoothing pieces `smoothPiece`,
smoothing-piece Sobolev estimates (`Lemma \label{Tklem}`), shared matrix-sum and
two-factor tame product helpers, and operator product/difference estimates (`Lemma \label{Qllem}`).

## Main declarations

- **Exponential scales and smoothing pieces (`Lemma \label{Tklem}`)**:
  `Papers.arxiv_2201_07405.nashMoserTheta`, `Papers.arxiv_2201_07405.scaleTheta`,
  `smoothPiece`, `Papers.arxiv_2201_07405.sum_range_smoothPiece`,
  `Papers.arxiv_2201_07405.memSobolevInf_smoothPiece`,
  `Papers.arxiv_2201_07405.IsRealMatrix.smoothPiece`,
  `Papers.arxiv_2201_07405.sobolevNorm_smoothPiece_le_of_le`,
  `Papers.arxiv_2201_07405.sobolevNorm_smoothPiece_le_of_ge`,
  `Papers.arxiv_2201_07405.sobolevNorm_smoothPiece_ge_delta`,
  `Papers.arxiv_2201_07405.sobolevNorm_smoothPiece_lt_delta`,
  `Papers.arxiv_2201_07405.sobolevNorm_smoothPiece_le_of_step`.
- **Reusable product/sum helpers and `Lemma \label{Qllem}`**:
  `Papers.arxiv_2201_07405.rpow_cancel_le`, `Papers.arxiv_2201_07405.memSobolev_finset_sum`,
  `Papers.arxiv_2201_07405.sobolevNorm_sub_mainDiag_le`,
  `Papers.arxiv_2201_07405.geom_sum_le_inv_one_sub`,
  `Papers.arxiv_2201_07405.tame_two_rpow_le`, `Papers.arxiv_2201_07405.nashMoser_Ql_bounds`.

## Source correspondence

- `main.tex`:
  - Section 4, Eq. `\eqref{Tl}`: `scaleTheta`, `smoothPiece`, `sum_range_smoothPiece`.
  - Section 4.1, Lemma `\label{Qllem}` (`\eqref{Theta1}`, `\eqref{qlinlem}`-`\eqref{qlql1}`):
    `nashMoser_Ql_bounds`.
  - Section 4.1, Lemma `\label{Tklem}` (`\eqref{Tkls}`-`\eqref{Tkssd}`):
    `sobolevNorm_smoothPiece_le_of_le`, `sobolevNorm_smoothPiece_le_of_ge`,
    `sobolevNorm_smoothPiece_ge_delta`, `sobolevNorm_smoothPiece_lt_delta`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07405

/-! ### 1. Exponential scales and smoothing pieces (`Lemma \label{Tklem}`) -/

section ScalesAndPieces

variable {d : ℕ}

/-- Canonical scale ratio `Θ(d, δ, α₀) = max {8^{2/δ} C₀^{4/δ}, 10^{1/δ}, 10^{1/α₀}}`. -/
noncomputable def nashMoserTheta (d : ℕ) (α₀ δ : ℝ) : ℝ :=
  max ((8 : ℝ) ^ (2 / δ) * tameC0 d α₀ ^ (4 / δ))
    (max ((10 : ℝ) ^ (1 / δ)) ((10 : ℝ) ^ (1 / α₀)))

theorem nashMoserTheta_def (d : ℕ) (α₀ δ : ℝ) :
    nashMoserTheta d α₀ δ =
      max ((8 : ℝ) ^ (2 / δ) * tameC0 d α₀ ^ (4 / δ))
        (max ((10 : ℝ) ^ (1 / δ)) ((10 : ℝ) ^ (1 / α₀))) := rfl

theorem eight_mul_tameC0_sq_le_rpow {d : ℕ} {α₀ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hδ : 0 < δ) (hΘ : nashMoserTheta d α₀ δ ≤ Θ) :
    8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2) := by
  have hle : (8 : ℝ) ^ (2 / δ) * tameC0 d α₀ ^ (4 / δ) ≤ Θ :=
    (le_max_left _ _).trans hΘ
  have hC0 : 0 ≤ tameC0 d α₀ := (tameC0_pos hα₀).le
  have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ δ / 2)
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hC0 _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hC0] at hpow
  have h1 : (2 / δ) * (δ / 2) = 1 := by field_simp
  have h2 : (4 / δ) * (δ / 2) = 2 := by field_simp; ring
  rwa [h1, h2, Real.rpow_one, Real.rpow_two] at hpow

theorem ten_le_theta_rpow_delta {d : ℕ} {α₀ δ Θ : ℝ} (hδ : 0 < δ)
    (hΘ : nashMoserTheta d α₀ δ ≤ Θ) : (10 : ℝ) ≤ Θ ^ δ := by
  have hle : (10 : ℝ) ^ (1 / δ) ≤ Θ := ((le_max_left _ _).trans (le_max_right _ _)).trans hΘ
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

theorem ten_le_theta_rpow_alpha0 {d : ℕ} {α₀ δ Θ : ℝ} (hα₀ : 0 < α₀)
    (hΘ : nashMoserTheta d α₀ δ ≤ Θ) : (10 : ℝ) ≤ Θ ^ α₀ := by
  have hle : (10 : ℝ) ^ (1 / α₀) ≤ Θ := ((le_max_right _ _).trans (le_max_right _ _)).trans hΘ
  have hpow := Real.rpow_le_rpow (by positivity) hle hα₀.le
  rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα₀.ne', Real.rpow_one] at hpow

theorem one_lt_theta_of_eight_tameC0 {d : ℕ} {α₀ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hδ : 0 < δ) (hΘ0 : 0 ≤ Θ) (hΘ : 8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2)) : 1 < Θ := by
  have hC0 : 1 < tameC0 d α₀ := one_lt_tameC0 hα₀
  have hgt1 : (1 : ℝ) < Θ ^ (δ / 2) := by nlinarith
  by_contra! hle
  exact absurd (Real.rpow_le_one hΘ0 hle (by positivity)) (not_le_of_gt hgt1)

theorem one_lt_nashMoserTheta {d : ℕ} (α₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 < nashMoserTheta d α₀ δ := by
  have h10 : (1 : ℝ) < (10 : ℝ) ^ (1 / δ) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hδ)
  exact h10.trans_le ((le_max_left _ _).trans (le_max_right _ _))

/-- Exponential Nash-Moser scale sequence `θ_l = θ₀ * Θ^l`. -/
def scaleTheta (θ₀ Θ : ℝ) (l : ℕ) : ℝ := θ₀ * Θ ^ l

theorem scaleTheta_def (θ₀ Θ : ℝ) (l : ℕ) : scaleTheta θ₀ Θ l = θ₀ * Θ ^ l := rfl

@[simp, grind =] theorem scaleTheta_zero (θ₀ Θ : ℝ) : scaleTheta θ₀ Θ 0 = θ₀ := by
  simp [scaleTheta]

@[simp, grind =] theorem scaleTheta_succ (θ₀ Θ : ℝ) (l : ℕ) :
    scaleTheta θ₀ Θ (l + 1) = scaleTheta θ₀ Θ l * Θ := by
  rw [scaleTheta_def, scaleTheta_def, pow_succ]; ring

theorem scaleTheta_pos {θ₀ Θ : ℝ} (hθ₀ : 0 < θ₀) (hΘ : 0 < Θ) (l : ℕ) :
    0 < scaleTheta θ₀ Θ l :=
  mul_pos hθ₀ (pow_pos hΘ l)

theorem one_le_scaleTheta {θ₀ Θ : ℝ} (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ) (l : ℕ) :
    1 ≤ scaleTheta θ₀ Θ l :=
  one_le_mul_of_one_le_of_one_le hθ₀ (one_le_pow₀ hΘ)

theorem one_lt_scaleTheta {θ₀ Θ : ℝ} (hθ₀ : 1 < θ₀) (hΘ : 1 ≤ Θ) (l : ℕ) :
    1 < scaleTheta θ₀ Θ l :=
  lt_of_lt_of_le hθ₀ (le_mul_of_one_le_right (zero_le_one.trans hθ₀.le) (one_le_pow₀ hΘ))

theorem scaleTheta_le_succ {θ₀ Θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hΘ : 1 ≤ Θ) (l : ℕ) :
    scaleTheta θ₀ Θ l ≤ scaleTheta θ₀ Θ (l + 1) := by
  rw [scaleTheta_succ]
  exact le_mul_of_one_le_right (mul_nonneg hθ₀ (pow_nonneg (zero_le_one.trans hΘ) l)) hΘ

theorem scaleTheta_mono {θ₀ Θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hΘ : 1 ≤ Θ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    scaleTheta θ₀ Θ l₁ ≤ scaleTheta θ₀ Θ l₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (scaleTheta_le_succ hθ₀ hΘ _)

theorem theta0_le_scaleTheta {θ₀ Θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hΘ : 1 ≤ Θ) (l : ℕ) :
    θ₀ ≤ scaleTheta θ₀ Θ l := by
  simpa using scaleTheta_mono hθ₀ hΘ (Nat.zero_le l)

theorem scaleTheta_rpow_le_theta0 {θ₀ Θ a : ℝ} (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ) (ha : a ≤ 0) (l : ℕ) :
    scaleTheta θ₀ Θ l ^ a ≤ θ₀ ^ a :=
  Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hθ₀)
    (theta0_le_scaleTheta (zero_le_one.trans hθ₀) hΘ l) ha

theorem scaleTheta_rpow_le_succ {θ₀ Θ a : ℝ} (hθ₀ : 0 ≤ θ₀) (hΘ : 1 ≤ Θ) (ha : 0 ≤ a) (l : ℕ) :
    scaleTheta θ₀ Θ l ^ a ≤ scaleTheta θ₀ Θ (l + 1) ^ a :=
  Real.rpow_le_rpow (mul_nonneg hθ₀ (pow_nonneg (zero_le_one.trans hΘ) l))
    (scaleTheta_le_succ hθ₀ hΘ l) ha

theorem scaleTheta_rpow_eq_mul_succ {θ₀ Θ a : ℝ} (hθ₀ : 0 < θ₀) (hΘ : 0 < Θ) (l : ℕ) :
    scaleTheta θ₀ Θ l ^ a = Θ ^ (-a) * scaleTheta θ₀ Θ (l + 1) ^ a := by
  rw [scaleTheta_succ, Real.mul_rpow (scaleTheta_pos hθ₀ hΘ l).le hΘ.le,
    mul_comm (Θ ^ (-a)), mul_assoc, ← Real.rpow_add hΘ, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Dyadic smoothing piece `T_0 = S_{θ_0} T`, `T_{l+1} = (S_{θ_{l+1}} - S_{θ_l}) T`. -/
noncomputable def smoothPiece (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (θ₀ Θ : ℝ) :
    ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  | 0 => smoothOp θ₀ T
  | l + 1 => smoothOp (scaleTheta θ₀ Θ (l + 1)) T - smoothOp (scaleTheta θ₀ Θ l) T

theorem smoothPiece_def (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (θ₀ Θ : ℝ) :
    smoothPiece T θ₀ Θ 0 = smoothOp θ₀ T ∧
      ∀ l, smoothPiece T θ₀ Θ (l + 1) =
        smoothOp (scaleTheta θ₀ Θ (l + 1)) T - smoothOp (scaleTheta θ₀ Θ l) T :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem smoothPiece_zero (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (θ₀ Θ : ℝ) :
    smoothPiece T θ₀ Θ 0 = smoothOp θ₀ T := rfl

@[simp, grind =] theorem smoothPiece_succ (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (θ₀ Θ : ℝ)
    (l : ℕ) :
    smoothPiece T θ₀ Θ (l + 1) =
      smoothOp (scaleTheta θ₀ Θ (l + 1)) T - smoothOp (scaleTheta θ₀ Θ l) T := rfl

/-- Telescoping partial sum `∑_{i ≤ k} T_i = S_{θ_k} T`. -/
@[simp] theorem sum_range_smoothPiece (T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (θ₀ Θ : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), smoothPiece T θ₀ Θ i = smoothOp (scaleTheta θ₀ Θ k) T := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, smoothPiece_succ]; abel

theorem IsRealMatrix.smoothPiece (θ₀ Θ : ℝ) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : IsRealMatrix T) : ∀ l : ℕ, IsRealMatrix (smoothPiece T θ₀ Θ l)
  | 0 => hT.smoothOp θ₀
  | l + 1 => (hT.smoothOp (scaleTheta θ₀ Θ (l + 1))).sub (hT.smoothOp (scaleTheta θ₀ Θ l))

section SmoothPieceSobolev

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

theorem memToeplitz_smoothPiece (θ₀ Θ : ℝ) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemToeplitz B T) : ∀ l : ℕ, MemToeplitz B (smoothPiece T θ₀ Θ l)
  | 0 => memToeplitz_smoothOp θ₀ hT
  | _ + 1 => (memToeplitz_smoothOp _ hT).sub (memToeplitz_smoothOp _ hT)

theorem memSobolevInf_smoothPiece (θ₀ Θ : ℝ) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemToeplitz B T) : ∀ l : ℕ, MemSobolevInf B (smoothPiece T θ₀ Θ l)
  | 0 => memSobolevInf_smoothOp θ₀ hT
  | _ + 1 => (memSobolevInf_smoothOp _ hT).sub (memSobolevInf_smoothOp _ hT)

theorem memSobolev_smoothPiece (θ₀ Θ : ℝ) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemToeplitz B T) {s : ℝ} (hs : 0 ≤ s) (l : ℕ) :
    MemSobolev B s (smoothPiece T θ₀ Θ l) :=
  memSobolevInf_smoothPiece θ₀ Θ hT l s hs

private lemma diagElem_smoothPiece_succ {θ₀ Θ : ℝ} (hθ₀ : 0 ≤ θ₀) (hΘ : 1 ≤ Θ)
    {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hT : MemToeplitz B T) (k : ℕ) (p : Fin d → ℤ) :
    diagElem B (smoothPiece T θ₀ Θ (k + 1)) p =
      if scaleTheta θ₀ Θ k < ‖p‖ ∧ ‖p‖ ≤ scaleTheta θ₀ Θ (k + 1) then diagElem B T p else 0 := by
  have hle := scaleTheta_le_succ hθ₀ hΘ k
  rw [smoothPiece_succ,
    diagElem_sub (memToeplitz_smoothOp _ hT) (memToeplitz_smoothOp _ hT),
    diagElem_smoothOp, diagElem_smoothOp]
  by_cases h1 : ‖p‖ ≤ scaleTheta θ₀ Θ k
  · have h2 : ‖p‖ ≤ scaleTheta θ₀ Θ (k + 1) := h1.trans hle
    simp only [h1, h2, h1.not_gt, false_and, ↓reduceIte, sub_self]
  · have hgt : scaleTheta θ₀ Θ k < ‖p‖ := lt_of_not_ge h1
    by_cases h2 : ‖p‖ ≤ scaleTheta θ₀ Θ (k + 1)
    · simp only [h1, h2, hgt, true_and, ↓reduceIte, sub_zero]
    · simp only [h1, h2, and_false, ↓reduceIte, sub_self]

private lemma sobolevNorm_le_of_diagElem_sq {Y X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    {s s' c : ℝ} (hc : 0 ≤ c) (hY : MemSobolev B s Y) (hX : MemSobolev B s' X)
    (hpt : ∀ p : Fin d → ℤ, ‖diagElem B Y p‖ ^ 2 * japaneseBracket p ^ (2 * s) ≤
      c ^ 2 * (‖diagElem B X p‖ ^ 2 * japaneseBracket p ^ (2 * s'))) :
    sobolevNorm B s Y ≤ c * sobolevNorm B s' X := by
  have htsum := Summable.tsum_le_tsum hpt hY.summable (hX.summable.mul_left _)
  rw [tsum_mul_left, ← sobolevNorm_sq (B := B), ← sobolevNorm_sq (B := B), ← mul_pow] at htsum
  exact le_of_sq_le_sq htsum (mul_nonneg hc (sobolevNorm_nonneg _ _))

/-- Smoothing-piece Sobolev estimate for `s' ≤ s`. -/
theorem sobolevNorm_smoothPiece_le_of_le {θ₀ Θ s s' : ℝ} (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ)
    (hss : s' ≤ s) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hT : MemSobolev B s' T) (k : ℕ) :
    sobolevNorm B s (smoothPiece T θ₀ Θ k) ≤
      scaleTheta θ₀ Θ k ^ (s - s') * sobolevNorm B s' T := by
  cases k with
  | zero =>
    simpa only [smoothPiece_zero, scaleTheta_zero] using
      sobolevNorm_smoothOp_le hθ₀ hss hT
  | succ k =>
    have hs : 0 ≤ s := hT.nonneg.trans hss
    have hθk1 : 1 ≤ scaleTheta θ₀ Θ (k + 1) := one_le_scaleTheta hθ₀ hΘ (k + 1)
    have hY := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hs (k + 1)
    refine sobolevNorm_le_of_diagElem_sq (Real.rpow_nonneg (by positivity) _) hY hT fun p ↦ ?_
    rw [diagElem_smoothPiece_succ (zero_le_one.trans hθ₀) hΘ hT.memToeplitz k p]
    split_ifs with hp
    · have hbr : japaneseBracket p ≤ scaleTheta θ₀ Θ (k + 1) := max_le hθk1 hp.2
      have hexp : japaneseBracket p ^ (2 * s) ≤
          (scaleTheta θ₀ Θ (k + 1) ^ (s - s')) ^ 2 * japaneseBracket p ^ (2 * s') := by
        rw [show 2 * s = 2 * s' + 2 * (s - s') by ring, Real.rpow_add (japaneseBracket_pos p),
          ← Real.rpow_natCast (_ ^ (s - s')) 2, ← Real.rpow_mul (by positivity),
          show (s - s') * (2 : ℕ) = 2 * (s - s') by push_cast; ring, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (japaneseBracket_nonneg p) hbr (by linarith))
          (Real.rpow_nonneg (japaneseBracket_nonneg p) _)
      have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖diagElem B T p‖)
      linarith
    · rw [norm_zero, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_nonneg p) _))

/-- Smoothing-piece Sobolev estimate for `0 ≤ s ≤ s'` and `1 ≤ k`. -/
theorem sobolevNorm_smoothPiece_le_of_ge {θ₀ Θ s s' : ℝ} (hθ₀ : 0 < θ₀) (hΘ : 1 ≤ Θ)
    (hs : 0 ≤ s) (hss : s ≤ s') {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemSobolev B s' T) {k : ℕ} (hk : 1 ≤ k) :
    sobolevNorm B s (smoothPiece T θ₀ Θ k) ≤
      scaleTheta θ₀ Θ (k - 1) ^ (s - s') * sobolevNorm B s' T := by
  rcases k with _ | m
  · omega
  · rw [Nat.succ_sub_one]
    have hθm : 0 < scaleTheta θ₀ Θ m := scaleTheta_pos hθ₀ (zero_lt_one.trans_le hΘ) m
    have hY := memSobolev_smoothPiece θ₀ Θ hT.memToeplitz hs (m + 1)
    refine sobolevNorm_le_of_diagElem_sq (Real.rpow_nonneg hθm.le _) hY hT fun p ↦ ?_
    rw [diagElem_smoothPiece_succ hθ₀.le hΘ hT.memToeplitz m p]
    split_ifs with hp
    · have hbr : scaleTheta θ₀ Θ m ≤ japaneseBracket p :=
        hp.1.le.trans (norm_le_japaneseBracket p)
      have hexp : japaneseBracket p ^ (2 * s) ≤
          (scaleTheta θ₀ Θ m ^ (s - s')) ^ 2 * japaneseBracket p ^ (2 * s') := by
        rw [show 2 * s = 2 * s' + 2 * (s - s') by ring, Real.rpow_add (japaneseBracket_pos p),
          ← Real.rpow_natCast (_ ^ (s - s')) 2, ← Real.rpow_mul hθm.le,
          show (s - s') * (2 : ℕ) = 2 * (s - s') by push_cast; ring, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hθm hbr (by linarith))
          (Real.rpow_nonneg (japaneseBracket_nonneg p) _)
      have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖diagElem B T p‖)
      linarith
    · rw [norm_zero, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_nonneg p) _))

/-- High-regularity smoothing-piece bound when `‖T‖_{s' + δ} ≤ 1`. -/
theorem sobolevNorm_smoothPiece_ge_delta {θ₀ Θ s s' δ : ℝ} (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ)
    {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hT : MemSobolev B (s' + δ) T)
    (hT_le : sobolevNorm B (s' + δ) T ≤ 1) (hss : s' + δ ≤ s) (k : ℕ) :
    sobolevNorm B s (smoothPiece T θ₀ Θ k) ≤ scaleTheta θ₀ Θ k ^ (s - s' - δ) := by
  have h1 := sobolevNorm_smoothPiece_le_of_le hθ₀ hΘ hss hT k
  rw [show s - (s' + δ) = s - s' - δ by ring] at h1
  have h2 := mul_le_mul_of_nonneg_left hT_le (Real.rpow_nonneg
    (zero_le_one.trans (one_le_scaleTheta hθ₀ hΘ k)) (s - s' - δ))
  rw [mul_one] at h2
  exact h1.trans h2

/-- Low-regularity smoothing-piece bound when `‖T‖_{s' + δ} ≤ 1` and `Θ^{s' + δ - α₀} ≤ θ₀^δ`. -/
theorem sobolevNorm_smoothPiece_lt_delta {θ₀ Θ α₀ s s' δ : ℝ} (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ)
    (hα₀ : 0 ≤ α₀) (hδ : 0 ≤ δ) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemSobolev B (s' + δ) T) (hT_le : sobolevNorm B (s' + δ) T ≤ 1)
    (hθ₀_scale : Θ ^ (s' + δ - α₀) ≤ θ₀ ^ δ) (hα₀s : α₀ ≤ s) (hss : s ≤ s' + δ)
    {k : ℕ} (hk : 1 ≤ k) :
    sobolevNorm B s (smoothPiece T θ₀ Θ k) ≤ scaleTheta θ₀ Θ k ^ (s - s') := by
  rcases k with _ | m
  · omega
  · have hs : 0 ≤ s := hα₀.trans hα₀s
    have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans_le hθ₀
    have hΘ_pos : 0 < Θ := zero_lt_one.trans_le hΘ
    have hθm1_pos : 0 < scaleTheta θ₀ Θ (m + 1) := scaleTheta_pos hθ₀_pos hΘ_pos (m + 1)
    have h1 := sobolevNorm_smoothPiece_le_of_ge hθ₀_pos hΘ hs hss hT (Nat.succ_pos m)
    rw [Nat.succ_sub_one] at h1
    have h2 := mul_le_mul_of_nonneg_left hT_le (Real.rpow_nonneg
      (scaleTheta_pos hθ₀_pos hΘ_pos m).le (s - (s' + δ)))
    rw [mul_one] at h2
    have hsplit : scaleTheta θ₀ Θ m ^ (s - (s' + δ)) =
        Θ ^ (s' + δ - s) * scaleTheta θ₀ Θ (m + 1) ^ (-δ) *
          scaleTheta θ₀ Θ (m + 1) ^ (s - s') := by
      rw [scaleTheta_rpow_eq_mul_succ hθ₀_pos hΘ_pos m (a := s - (s' + δ)),
        show -(s - (s' + δ)) = s' + δ - s by ring, mul_assoc]
      congr 1
      rw [← Real.rpow_add hθm1_pos]; congr 1; ring
    have hΘ_le : Θ ^ (s' + δ - s) ≤ Θ ^ (s' + δ - α₀) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    have hθ_neg : scaleTheta θ₀ Θ (m + 1) ^ (-δ) ≤ θ₀ ^ (-δ) :=
      scaleTheta_rpow_le_theta0 hθ₀ hΘ (by linarith) (m + 1)
    have hprod : Θ ^ (s' + δ - s) * scaleTheta θ₀ Θ (m + 1) ^ (-δ) ≤ 1 := by
      calc
        Θ ^ (s' + δ - s) * scaleTheta θ₀ Θ (m + 1) ^ (-δ)
            ≤ Θ ^ (s' + δ - α₀) * θ₀ ^ (-δ) :=
          mul_le_mul hΘ_le hθ_neg (Real.rpow_nonneg hθm1_pos.le _) (Real.rpow_nonneg hΘ_pos.le _)
        _ ≤ θ₀ ^ δ * θ₀ ^ (-δ) :=
          mul_le_mul_of_nonneg_right hθ₀_scale (Real.rpow_nonneg hθ₀_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hθ₀_pos, add_neg_cancel, Real.rpow_zero]
    calc
      sobolevNorm B s (smoothPiece T θ₀ Θ (m + 1)) ≤ scaleTheta θ₀ Θ m ^ (s - (s' + δ)) :=
        h1.trans h2
      _ = Θ ^ (s' + δ - s) * scaleTheta θ₀ Θ (m + 1) ^ (-δ) *
            scaleTheta θ₀ Θ (m + 1) ^ (s - s') := hsplit
      _ ≤ 1 * scaleTheta θ₀ Θ (m + 1) ^ (s - s') :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hθm1_pos.le _)
      _ = scaleTheta θ₀ Θ (m + 1) ^ (s - s') := one_mul _

/-- Combined smoothing-piece bound for `s' = α + 3δ` and any `s ≥ α₀`. -/
theorem sobolevNorm_smoothPiece_le_of_step {θ₀ Θ α₀ α δ s : ℝ} (hθ₀ : 1 ≤ θ₀) (hΘ : 1 ≤ Θ)
    (hα₀ : 0 ≤ α₀) (hδ : 0 ≤ δ) {T : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hT : MemSobolev B (α + 4 * δ) T) (hT_le : sobolevNorm B (α + 4 * δ) T ≤ 1)
    (hθ₀_scale : Θ ^ (α + 4 * δ - α₀) ≤ θ₀ ^ δ) (hα₀s : α₀ ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    sobolevNorm B s (smoothPiece T θ₀ Θ k) ≤ scaleTheta θ₀ Θ k ^ (s - α - 3 * δ) := by
  have hT_le' : sobolevNorm B ((α + 3 * δ) + δ) T ≤ 1 := by
    simpa only [show (α + 3 * δ) + δ = α + 4 * δ by ring] using hT_le
  have hT' : MemSobolev B ((α + 3 * δ) + δ) T := by
    simpa only [show (α + 3 * δ) + δ = α + 4 * δ by ring] using hT
  have hsc' : Θ ^ ((α + 3 * δ) + δ - α₀) ≤ θ₀ ^ δ := by
    simpa only [show (α + 3 * δ) + δ - α₀ = α + 4 * δ - α₀ by ring] using hθ₀_scale
  by_cases hle : α + 4 * δ ≤ s
  · have h1 := sobolevNorm_smoothPiece_ge_delta hθ₀ hΘ hT' hT_le'
      (by linarith : (α + 3 * δ) + δ ≤ s) k
    have h2 : scaleTheta θ₀ Θ k ^ (s - (α + 3 * δ) - δ) ≤
        scaleTheta θ₀ Θ k ^ (s - α - 3 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_scaleTheta hθ₀ hΘ k) (by linarith)
    exact h1.trans h2
  · push Not at hle
    have h1 := sobolevNorm_smoothPiece_lt_delta hθ₀ hΘ hα₀ hδ hT' hT_le' hsc' hα₀s
      (by linarith : s ≤ (α + 3 * δ) + δ) hk
    simpa only [show s - (α + 3 * δ) = s - α - 3 * δ by ring] using h1

end SmoothPieceSobolev

end ScalesAndPieces

/-! ### 2. Shared helpers and `Lemma \label{Qllem}` -/

section ProductAndQl

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

theorem rpow_cancel_le {θ c r : ℝ} (hθ : 0 < θ) (h : c ≤ θ ^ r) :
    c * θ ^ (-r) ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hθ.le (-r))
  rwa [← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero] at h1

theorem memSobolev_finset_sum {ι : Type*} (I : Finset ι) {s : ℝ} (hs : 0 ≤ s)
    (F : ι → (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (hF : ∀ i ∈ I, MemSobolev B s (F i)) :
    MemSobolev B s (∑ i ∈ I, F i) ∧
      sobolevNorm B s (∑ i ∈ I, F i) ≤ ∑ i ∈ I, sobolevNorm B s (F i) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨MemSobolev.zero hs, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨hmem, hle⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have ha_mem := hF a (Finset.mem_insert_self a I)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_mem.add hmem, (sobolevNorm_add_le ha_mem hmem).trans (by gcongr)⟩

theorem sobolevNorm_sub_mainDiag_le {s : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hX : MemSobolev B s X) : sobolevNorm B s (X - mainDiag X) ≤ sobolevNorm B s X := by
  simpa only [one_mul] using
    sobolevNorm_le_of_diagElem_sq zero_le_one (hX.sub (memSobolev_mainDiag hX)) hX fun k ↦ by
      rw [one_pow, one_mul, diagElem_sub hX.memToeplitz (memToeplitz_mainDiag hX.memToeplitz),
        diagElem_mainDiag]
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg _) _)
      · simp [hk]

theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr h1r.le) (by linarith [pow_nonneg hr0 n])

private lemma listProdMatrix_append {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    {L₁ L₂ : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ)}
    (hL₁ : ∀ X ∈ L₁, MemSobolev B α₀ X) (hL₂ : ∀ X ∈ L₂, MemSobolev B α₀ X) :
    listProdMatrix d (L₁ ++ L₂) = mulMatrix (listProdMatrix d L₁) (listProdMatrix d L₂) := by
  induction L₁ with
  | nil => simp
  | cons X L₁ ih =>
    simp only [List.cons_append, listProdMatrix_cons]
    have hX := hL₁ X List.mem_cons_self
    rw [ih fun Y hY ↦ hL₁ Y (List.mem_cons_of_mem X hY), mulMatrix_assoc hα₀ hX
      (memSobolev_listProdMatrix hα₀ le_rfl fun Y hY ↦ hL₁ Y (List.mem_cons_of_mem X hY))
      (memSobolev_listProdMatrix hα₀ le_rfl hL₂)]

private lemma nat_sq_le_four_pow_pred' {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n - 1) := by
  have hnat : n ^ 2 ≤ 4 ^ (n - 1) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hpow : 4 ^ k = 4 * 4 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      rw [Nat.add_sub_cancel, hpow]; nlinarith
  exact_mod_cast hnat

theorem tame_two_rpow_le {α₀ α₁ s M₁ θ A₁ B₁ a b : ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hs : s ∈ Set.Icc α₀ α₁) (hθ : 0 < θ)
    (hM₁ : 0 ≤ M₁) (hK₁ : tameK1 d α₀ s ≤ M₁) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    {U Z : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hUs : MemSobolev B s U) (hZs : MemSobolev B s Z)
    (hUα : sobolevNorm B α₀ U ≤ A₁ * θ ^ a) (hUs' : sobolevNorm B s U ≤ A₁ * θ ^ (s - α₀ + a))
    (hZα : sobolevNorm B α₀ Z ≤ B₁ * θ ^ b) (hZs' : sobolevNorm B s Z ≤ B₁ * θ ^ (s - α₀ + b)) :
    sobolevNorm B s (mulMatrix U Z) ≤ 2 * (tameC0 d α₀ + M₁) * A₁ * B₁ * θ ^ (s - α₀ + a + b) := by
  have htm := sobolevNorm_mulMatrix_le hα₀ hs.1 hUs hZs
  have hC0p := tameC0_pos hα₀
  have hK0_lt := tameK0_lt_tameC0 hα₀
  have he1 : θ ^ a * θ ^ (s - α₀ + b) = θ ^ (s - α₀ + a + b) := by
    rw [← Real.rpow_add hθ]; congr 1; ring
  have he2 : θ ^ (s - α₀ + a) * θ ^ b = θ ^ (s - α₀ + a + b) := by
    rw [← Real.rpow_add hθ]
  have hp1 : sobolevNorm B α₀ U * sobolevNorm B s Z ≤ A₁ * B₁ * θ ^ (s - α₀ + a + b) := by
    calc _ ≤ (A₁ * θ ^ a) * (B₁ * θ ^ (s - α₀ + b)) :=
          mul_le_mul hUα hZs' (sobolevNorm_nonneg _ _) (mul_nonneg hA₁ (Real.rpow_nonneg hθ.le _))
      _ = A₁ * B₁ * (θ ^ a * θ ^ (s - α₀ + b)) := by ring
      _ = _ := by rw [he1]
  have hp2 : sobolevNorm B s U * sobolevNorm B α₀ Z ≤ A₁ * B₁ * θ ^ (s - α₀ + a + b) := by
    calc _ ≤ (A₁ * θ ^ (s - α₀ + a)) * (B₁ * θ ^ b) :=
          mul_le_mul hUs' hZα (sobolevNorm_nonneg _ _) (mul_nonneg hA₁ (Real.rpow_nonneg hθ.le _))
      _ = A₁ * B₁ * (θ ^ (s - α₀ + a) * θ ^ b) := by ring
      _ = _ := by rw [he2]
  have h1 : tameK0 d α₀ * sobolevNorm B α₀ U * sobolevNorm B s Z ≤
      tameC0 d α₀ * (A₁ * B₁ * θ ^ (s - α₀ + a + b)) := by
    have := mul_le_mul hK0_lt.le hp1 (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
      hC0p.le
    linarith
  have h2 : tameK1 d α₀ s * sobolevNorm B s U * sobolevNorm B α₀ Z ≤
      M₁ * (A₁ * B₁ * θ ^ (s - α₀ + a + b)) := by
    have := mul_le_mul hK₁ hp2 (mul_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _)) hM₁
    linarith
  have hnn : 0 ≤ A₁ * B₁ * θ ^ (s - α₀ + a + b) :=
    mul_nonneg (mul_nonneg hA₁ hB₁) (Real.rpow_nonneg hθ.le _)
  nlinarith

private lemma listProdMatrix_ql_bound {α₀ α₁ α τ δ θ₀ Θ M₁ : ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ) (hΘ : 8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2))
    (hθ₀ : 1 < θ₀) (hΘ1 : 1 ≤ Θ) (hM₁ : 1 ≤ M₁)
    (hK₁ : ∀ s ∈ Set.Icc α₀ α₁, tameK1 d α₀ s ≤ M₁)
    (hC₁ : M₁ * (1 + 2 * M₁) ≤ θ₀ ^ (δ / 2))
    {L : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ)} {l : ℕ} (hl : 1 ≤ l) (hlen : L.length = l)
    {s : ℝ} (hs : s ∈ Set.Icc α₀ α₁) (hL_mem : ∀ X ∈ L, MemSobolev B s X)
    (hL_α₀ : ∀ X ∈ L, sobolevNorm B α₀ X ≤ 2)
    (hL_s : ∀ X ∈ L, sobolevNorm B s X ≤
      1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) :
    sobolevNorm B s (listProdMatrix d L) ≤
      scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) := by
  have hθl1 : 1 ≤ scaleTheta θ₀ Θ (l - 1) := one_le_scaleTheta hθ₀.le hΘ1 (l - 1)
  have hθl1_pos : 0 < scaleTheta θ₀ Θ (l - 1) := zero_lt_one.trans_le hθl1
  have hK1_le := hK₁ s hs
  have hK1_pos := tameK1_pos hα₀ ((lt_of_le_of_lt (by positivity) hα₀).trans_le hs.1)
  have hθ₀_half : 1 ≤ θ₀ ^ (δ / 2) := Real.one_le_rpow hθ₀.le (by positivity)
  have hθ₀_full : θ₀ ^ (δ / 2) ≤ θ₀ ^ δ := Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith)
  rcases eq_or_lt_of_le hl with rfl | hl2
  · obtain ⟨X, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [listProdMatrix_singleton, Nat.sub_self]
    have hpow1 : 1 ≤ scaleTheta θ₀ Θ 0 ^ max (s - α + τ + 4 * δ) 0 :=
      Real.one_le_rpow hθl1 (le_max_right _ 0)
    have hX := hL_s X List.mem_cons_self
    have h1 : 1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ 0 ^ max (s - α + τ + 4 * δ) 0 ≤
        (1 + 2 * M₁) * scaleTheta θ₀ Θ 0 ^ max (s - α + τ + 4 * δ) 0 := by nlinarith
    have h2 : 1 + 2 * M₁ ≤ θ₀ ^ δ := by nlinarith
    calc sobolevNorm B s X ≤ (1 + 2 * M₁) * scaleTheta θ₀ Θ 0 ^ max (s - α + τ + 4 * δ) 0 :=
          hX.trans h1
      _ ≤ θ₀ ^ δ * scaleTheta θ₀ Θ 0 ^ max (s - α + τ + 4 * δ) 0 :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hθl1_pos.le _)
      _ = _ := by rw [scaleTheta_zero, Real.rpow_add (zero_lt_one.trans hθ₀), mul_comm]
  · have hne : L ≠ [] := by intro h; subst h; simp at hlen; omega
    have hprod := sobolevNorm_listProdMatrix_le hα₀ hs.1 hne hL_mem
    have hC0_gt1 := one_lt_tameC0 hα₀
    have hsum_le : (∑ i : Fin L.length, (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (L.get j)) *
          sobolevNorm B s (L.get i)) ≤ (l : ℝ) * (2 : ℝ) ^ (l - 1) *
          (1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) := by
      have hterm : ∀ i : Fin L.length, (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (L.get j)) *
            sobolevNorm B s (L.get i) ≤ (2 : ℝ) ^ (l - 1) *
            (1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) := by
        intro i
        have hpr : (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (L.get j)) ≤
            (2 : ℝ) ^ (l - 1) := by
          have hgen : ∀ S : Finset (Fin L.length),
              (∏ j ∈ S, sobolevNorm B α₀ (L.get j)) ≤ 2 ^ S.card := by
            intro S; induction S using Finset.induction with
            | empty => simp
            | @insert a S ha ih =>
              rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
              exact mul_le_mul (hL_α₀ _ (List.get_mem L a)) ih
                (Finset.prod_nonneg fun _ _ ↦ sobolevNorm_nonneg _ _) (by norm_num)
          have hpr0 := hgen (Finset.univ.erase i)
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin] at hpr0
          simpa only [hlen] using hpr0
        exact mul_le_mul hpr (hL_s _ (List.get_mem L i)) (sobolevNorm_nonneg _ _) (by positivity)
      calc _ ≤ ∑ _i : Fin L.length, _ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, nsmul_eq_mul]; ring
    have hcoeff_pow : (l : ℝ) ^ 2 * tameC0 d α₀ ^ l * (2 : ℝ) ^ (l - 1) ≤
        (8 * tameC0 d α₀ ^ 2) ^ (l - 1) := by
      have hC0_pow : tameC0 d α₀ ^ l ≤ (tameC0 d α₀ ^ 2) ^ (l - 1) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hC0_gt1.le (by omega)
      calc _ ≤ (4 : ℝ) ^ (l - 1) * (tameC0 d α₀ ^ 2) ^ (l - 1) * (2 : ℝ) ^ (l - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (nat_sq_le_four_pow_pred' hl2) hC0_pow
              (pow_nonneg (zero_le_one.trans hC0_gt1.le) l) (by positivity)) (by positivity)
        _ = _ := by rw [← mul_pow, ← mul_pow]; ring_nf
    have h8_le : (8 * tameC0 d α₀ ^ 2) ^ (l - 1) ≤ scaleTheta θ₀ Θ (l - 1) ^ (δ / 2) := by
      have h1 : (8 * tameC0 d α₀ ^ 2) ^ (l - 1) ≤ (Θ ^ (δ / 2)) ^ (l - 1) :=
        pow_le_pow_left₀ (by positivity) hΘ (l - 1)
      have h2 : (Θ ^ (δ / 2)) ^ (l - 1) = (Θ ^ (l - 1 : ℕ)) ^ (δ / 2) := by
        rw [← Real.rpow_natCast (Θ ^ (δ / 2)), ← Real.rpow_mul (zero_le_one.trans hΘ1),
          ← Real.rpow_natCast Θ, ← Real.rpow_mul (zero_le_one.trans hΘ1), mul_comm]
      have h3 : (Θ ^ (l - 1 : ℕ)) ^ (δ / 2) ≤ scaleTheta θ₀ Θ (l - 1) ^ (δ / 2) := by
        rw [scaleTheta_def, Real.mul_rpow (zero_le_one.trans hθ₀.le)
          (pow_nonneg (zero_le_one.trans hΘ1) _)]
        exact le_mul_of_one_le_left
          (Real.rpow_nonneg (pow_nonneg (zero_le_one.trans hΘ1) _) _) hθ₀_half
      exact h1.trans (h2.trans_le h3)
    have hpow1 : 1 ≤ scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0 :=
      Real.one_le_rpow hθl1 (le_max_right _ 0)
    have hK_le : tameK1 d α₀ s *
        (1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) ≤
        θ₀ ^ (δ / 2) * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0 := by
      have h1 : tameK1 d α₀ s *
          (1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) ≤
          M₁ * ((1 + 2 * M₁) * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) :=
        mul_le_mul hK1_le (by nlinarith) (by positivity) (zero_le_one.trans hM₁)
      exact h1.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hθl1_pos.le _))
    have hθ_half_le : θ₀ ^ (δ / 2) ≤ scaleTheta θ₀ Θ (l - 1) ^ (δ / 2) :=
      Real.rpow_le_rpow (zero_le_one.trans hθ₀.le)
        (theta0_le_scaleTheta (zero_le_one.trans hθ₀.le) hΘ1 (l - 1)) (by positivity)
    have hprod' : sobolevNorm B s (listProdMatrix d L) ≤
        (l : ℝ) * tameC0 d α₀ ^ l * tameK1 d α₀ s *
        ∑ i : Fin L.length, (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (L.get j)) *
          sobolevNorm B s (L.get i) := by
      calc _ ≤ _ := hprod
        _ = _ := by congr 2; rw [hlen]
    calc sobolevNorm B s (listProdMatrix d L)
        ≤ (l : ℝ) * tameC0 d α₀ ^ l * tameK1 d α₀ s * ((l : ℝ) * (2 : ℝ) ^ (l - 1) *
            (1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0)) :=
          hprod'.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = ((l : ℝ) ^ 2 * tameC0 d α₀ ^ l * (2 : ℝ) ^ (l - 1)) * (tameK1 d α₀ s *
            (1 + 2 * tameK1 d α₀ s *
              scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0)) := by ring
      _ ≤ scaleTheta θ₀ Θ (l - 1) ^ (δ / 2) * (scaleTheta θ₀ Θ (l - 1) ^ (δ / 2) *
            scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) :=
          mul_le_mul (hcoeff_pow.trans h8_le)
            (hK_le.trans (mul_le_mul_of_nonneg_right hθ_half_le (Real.rpow_nonneg hθl1_pos.le _)))
            (by positivity) (Real.rpow_nonneg hθl1_pos.le _)
      _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add hθl1_pos, ← Real.rpow_add hθl1_pos]; congr 1; ring

end ProductAndQl

section QlUniform

variable {d : ℕ}

/-- Iterated operator product and difference Sobolev estimates for `Q_l` and `Q_l⁻¹`. -/
theorem nashMoser_Ql_bounds {α₀ α₁ α τ δ Θ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hδ : 0 < δ) (hα : α₀ + τ + 5 * δ < α) (hα₁ : α₀ ≤ α₁)
    (hΘ : 8 * tameC0 d α₀ ^ 2 ≤ Θ ^ (δ / 2)) (hΘ0 : 0 ≤ Θ) :
    ∃ C > 0, ∀ {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
      [NormOneClass B] [TransInvSeqBanachAlgebra d B] {θ₀ : ℝ}, C ≤ θ₀ →
      ∀ {k : ℕ} {W Vinv Q Qinv : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ},
        Q 0 = idMatrix d → Qinv 0 = idMatrix d →
        (∀ l, 1 ≤ l → l ≤ k →
          Q l = mulMatrix (Q (l - 1)) (idMatrix d + W l) ∧
          Qinv l = mulMatrix (Vinv l) (Qinv (l - 1)) ∧
          ∀ s ∈ Set.Icc α₀ α₁,
            MemSobolev B s (W l) ∧
            sobolevNorm B s (W l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
            MemSobolev B s (Vinv l) ∧
            sobolevNorm B s (Vinv l - idMatrix d) ≤
              2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ)) →
        ∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
          MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
          sobolevNorm B s (Qinv l) ≤
            scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
          sobolevNorm B s (Q l) ≤
            scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
          sobolevNorm B s (Qinv l - Qinv (l - 1)) ≤
            scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) ∧
          sobolevNorm B s (Q l - Q (l - 1)) ≤
            scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) := by
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  have hΘ1 : 1 < Θ := one_lt_theta_of_eight_tameC0 hα₀ hδ hΘ0 hΘ
  obtain ⟨M₁, hM₁_pos, hK₁⟩ := exists_tameK1_le_on_Icc (d := d) hα₀ hα₀_pos hα₁
  have hM₁_gt1 : 1 < M₁ := (one_lt_tameK1 hα₀ hα₀_pos).trans_le (hK₁ α₀ (Set.left_mem_Icc.mpr hα₁))
  let C : ℝ := max 2 (max ((M₁ * (1 + 2 * M₁)) ^ (2 / δ))
    ((4 * (tameC0 d α₀ + M₁) * M₁) ^ (1 / δ)))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro B _ _ _ _ _ θ₀ hθ₀_ge k W Vinv Q Qinv hQ0 hQinv0 hstep
  have hθ₀ : 1 < θ₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hθ₀_ge)
  have hθ₀_pos : 0 < θ₀ := zero_lt_one.trans hθ₀
  have hC1 : M₁ * (1 + 2 * M₁) ≤ θ₀ ^ (δ / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hθ₀_ge) (by positivity : 0 ≤ δ / 2)
    rwa [← Real.rpow_mul (by positivity), show (2 / δ) * (δ / 2) = 1 by field_simp,
      Real.rpow_one] at hpow
  have hC2 : 4 * (tameC0 d α₀ + M₁) * M₁ ≤ θ₀ ^ δ := by
    have hpos : 0 ≤ 4 * (tameC0 d α₀ + M₁) * M₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (tameC0_pos hα₀).le hM₁_pos.le)) hM₁_pos.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hθ₀_ge) hδ.le
    rwa [← Real.rpow_mul hpos, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have h2M1_le : 2 * M₁ ≤ θ₀ ^ δ := by nlinarith [tameC0_pos hα₀]
  have hα₀_mem : α₀ ∈ Set.Icc α₀ α₁ := Set.left_mem_Icc.mpr hα₁
  have hV_mem_norm : ∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s (idMatrix d + W l) ∧
      sobolevNorm B s (idMatrix d + W l) ≤
        1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ∧
      sobolevNorm B s (Vinv l) ≤
        1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) := by
    intro l hl1 hlk s hs
    obtain ⟨_, _, hbd⟩ := hstep l hl1 hlk
    obtain ⟨hW, hW_le, hVi, hVi_le⟩ := hbd s hs
    have hI := memSobolev_idMatrix (B := B) (hα₀_pos.le.trans hs.1)
    have hK1_gt1 := one_lt_tameK1 hα₀ (hα₀_pos.trans_le hs.1)
    have hnn := Real.rpow_nonneg (scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (l - 1)).le
      (s - α + τ + 4 * δ)
    refine ⟨hI.add hW, ?_, ?_⟩
    · have htri := sobolevNorm_add_le hI hW
      rw [sobolevNorm_idMatrix] at htri
      have hmul : scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) ≤
          2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) :=
        le_mul_of_one_le_left hnn (by linarith)
      linarith
    · have heq : Vinv l = idMatrix d + (Vinv l - idMatrix d) := by abel
      have htri := sobolevNorm_add_le hI (hVi.sub hI)
      rw [← heq, sobolevNorm_idMatrix] at htri; linarith
  have hQ_list : ∀ l, l ≤ k →
      ∃ LQ LQinv : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ),
        LQ.length = l ∧ LQinv.length = l ∧
        Q l = listProdMatrix d LQ ∧ Qinv l = listProdMatrix d LQinv ∧
        (∀ X ∈ LQ, ∀ s ∈ Set.Icc α₀ α₁, MemSobolev B s X ∧ sobolevNorm B α₀ X ≤ 2 ∧
          sobolevNorm B s X ≤
            1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) ∧
        (∀ X ∈ LQinv, ∀ s ∈ Set.Icc α₀ α₁, MemSobolev B s X ∧ sobolevNorm B α₀ X ≤ 2 ∧
          sobolevNorm B s X ≤
            1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (l - 1) ^ max (s - α + τ + 4 * δ) 0) := by
    intro l hlk; induction l with
    | zero => exact ⟨[], [], rfl, rfl, hQ0, hQinv0, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    | succ m ih =>
      obtain ⟨LQ, LQinv, hL1, hL2, hQeq, hQieq, hLQ, hLQi⟩ := ih (by omega)
      obtain ⟨hQm, hQim, hstep_m⟩ := hstep (m + 1) (Nat.succ_pos m) hlk
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hup : ∀ s ∈ Set.Icc α₀ α₁, scaleTheta θ₀ Θ m ^ (s - α + τ + 4 * δ) ≤
          scaleTheta θ₀ Θ m ^ max (s - α + τ + 4 * δ) 0 := fun s _ ↦
        Real.rpow_le_rpow_of_exponent_le (one_le_scaleTheta hθ₀.le hΘ1.le m) (le_max_left _ 0)
      have hα₀_sm : 1 + 2 * tameK1 d α₀ α₀ * scaleTheta θ₀ Θ m ^ (α₀ - α + τ + 4 * δ) ≤ 2 := by
        have hneg : scaleTheta θ₀ Θ m ^ (α₀ - α + τ + 4 * δ) ≤ θ₀ ^ (-δ) :=
          (scaleTheta_rpow_le_theta0 hθ₀.le hΘ1.le (by linarith) m).trans
            (Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith))
        have h2M1_θ : 2 * M₁ * θ₀ ^ (-δ) ≤ 1 := rpow_cancel_le hθ₀_pos h2M1_le
        have hK1α := hK₁ α₀ hα₀_mem
        have hnn := Real.rpow_nonneg (zero_le_one.trans (one_le_scaleTheta hθ₀.le hΘ1.le m))
          (α₀ - α + τ + 4 * δ)
        nlinarith [tameK1_pos hα₀ hα₀_pos]
      have hlift : ∀ L : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ),
          (∀ X ∈ L, ∀ s ∈ Set.Icc α₀ α₁, MemSobolev B s X ∧ sobolevNorm B α₀ X ≤ 2 ∧
            sobolevNorm B s X ≤
              1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ (m - 1) ^ max (s - α + τ + 4 * δ) 0) →
          (∀ X ∈ L, ∀ s ∈ Set.Icc α₀ α₁, MemSobolev B s X ∧ sobolevNorm B α₀ X ≤ 2 ∧
            sobolevNorm B s X ≤
              1 + 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ m ^ max (s - α + τ + 4 * δ) 0) := by
        intro L hL X hX s hs; obtain ⟨hXm, hXα, hXs⟩ := hL X hX s hs
        refine ⟨hXm, hXα, hXs.trans ?_⟩
        have hK1_nn : 0 ≤ 2 * tameK1 d α₀ s :=
          mul_nonneg (by norm_num) (tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)).le
        have hsc := Real.rpow_le_rpow (zero_le_one.trans (one_le_scaleTheta hθ₀.le hΘ1.le (m - 1)))
          (scaleTheta_mono hθ₀_pos.le hΘ1.le (Nat.sub_le m 1))
          (le_max_right (s - α + τ + 4 * δ) 0)
        nlinarith
      refine ⟨LQ ++ [idMatrix d + W (m + 1)], Vinv (m + 1) :: LQinv, by simp [hL1], by simp [hL2],
        ?_, ?_, ?_, ?_⟩
      · rw [listProdMatrix_append hα₀ (fun X hX ↦ (hLQ X hX α₀ hα₀_mem).1) (fun X hX ↦ by
            rw [List.mem_singleton] at hX; subst hX
            exact (hV_mem_norm (m + 1) hm1 hlk α₀ hα₀_mem).1),
          ← hQeq, listProdMatrix_singleton, hQm, Nat.add_sub_cancel]
      · rw [listProdMatrix_cons, ← hQieq, hQim, Nat.add_sub_cancel]
      · intro X hX s hs; rcases List.mem_append.mp hX with hX' | hX'
        · exact hlift LQ hLQ X hX' s hs
        · rw [List.mem_singleton] at hX'; subst hX'
          obtain ⟨hVm, hVs, _⟩ := hV_mem_norm (m + 1) hm1 hlk s hs
          obtain ⟨_, hVα, _⟩ := hV_mem_norm (m + 1) hm1 hlk α₀ hα₀_mem
          rw [Nat.add_sub_cancel] at hVs hVα
          refine ⟨hVm, hVα.trans hα₀_sm, ?_⟩
          have hK1_nn : 0 ≤ 2 * tameK1 d α₀ s :=
            mul_nonneg (by norm_num) (tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)).le
          have hup' := hup s hs; rw [Nat.add_sub_cancel]; nlinarith
      · intro X hX s hs; rcases List.mem_cons.mp hX with rfl | hX'
        · obtain ⟨_, _, hVi_m, _⟩ := hstep_m s hs
          obtain ⟨_, _, hVis⟩ := hV_mem_norm (m + 1) hm1 hlk s hs
          obtain ⟨_, _, hViα⟩ := hV_mem_norm (m + 1) hm1 hlk α₀ hα₀_mem
          rw [Nat.add_sub_cancel] at hVis hViα
          refine ⟨hVi_m, hViα.trans hα₀_sm, ?_⟩
          have hK1_nn : 0 ≤ 2 * tameK1 d α₀ s :=
            mul_nonneg (by norm_num) (tameK1_pos hα₀ (hα₀_pos.trans_le hs.1)).le
          have hup' := hup s hs; rw [Nat.add_sub_cancel]; nlinarith
        · exact hlift LQinv hLQi X hX' s hs
  have hmain_bd : ∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Set.Icc α₀ α₁,
      MemSobolev B s (Q l) ∧ MemSobolev B s (Qinv l) ∧
      sobolevNorm B s (Qinv l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) ∧
      sobolevNorm B s (Q l) ≤ scaleTheta θ₀ Θ (l - 1) ^ (max (s - α + τ + 4 * δ) 0 + δ) := by
    intro l hl1 hlk s hs
    obtain ⟨LQ, LQinv, hL1, hL2, hQeq, hQieq, hLQ, hLQi⟩ := hQ_list l hlk
    refine ⟨by rw [hQeq]; exact memSobolev_listProdMatrix hα₀ hs.1 fun X hX ↦ (hLQ X hX s hs).1,
      by rw [hQieq]; exact memSobolev_listProdMatrix hα₀ hs.1 fun X hX ↦ (hLQi X hX s hs).1,
      ?_, ?_⟩
    · rw [hQieq]
      exact listProdMatrix_ql_bound (B := B) hα₀ hδ hΘ hθ₀ hΘ1.le hM₁_gt1.le
        hK₁ hC1 hl1 hL2 hs (fun X hX ↦ (hLQi X hX s hs).1) (fun X hX ↦ (hLQi X hX s hs).2.1)
        (fun X hX ↦ (hLQi X hX s hs).2.2)
    · rw [hQeq]
      exact listProdMatrix_ql_bound (B := B) hα₀ hδ hΘ hθ₀ hΘ1.le hM₁_gt1.le
        hK₁ hC1 hl1 hL1 hs (fun X hX ↦ (hLQ X hX s hs).1) (fun X hX ↦ (hLQ X hX s hs).2.1)
        (fun X hX ↦ (hLQ X hX s hs).2.2)
  intro l hl1 hlk s hs
  obtain ⟨hQm, hQim, hQib, hQb⟩ := hmain_bd l hl1 hlk s hs
  refine ⟨hQm, hQim, hQib, hQb, ?_, ?_⟩
  · rcases eq_or_lt_of_le hl1 with rfl | hl2
    · obtain ⟨_, hQinv1, hbd⟩ := hstep 1 le_rfl hlk
      obtain ⟨_, _, _, hVi_le⟩ := hbd s hs
      rw [hQinv1, Nat.sub_self, hQinv0, mulMatrix_idMatrix_right]
      have hnn := Real.rpow_nonneg (zero_le_one.trans (one_le_scaleTheta hθ₀.le hΘ1.le 0))
        (s - α + τ + 4 * δ)
      have h2δ : 2 * M₁ ≤ θ₀ ^ (2 * δ) :=
        h2M1_le.trans (Real.rpow_le_rpow_of_exponent_le hθ₀.le (by linarith))
      calc sobolevNorm B s (Vinv 1 - idMatrix d)
          ≤ 2 * tameK1 d α₀ s * scaleTheta θ₀ Θ 0 ^ (s - α + τ + 4 * δ) := hVi_le
        _ ≤ 2 * M₁ * scaleTheta θ₀ Θ 0 ^ (s - α + τ + 4 * δ) :=
          mul_le_mul_of_nonneg_right (by linarith [hK₁ s hs]) hnn
        _ ≤ θ₀ ^ (2 * δ) * scaleTheta θ₀ Θ 0 ^ (s - α + τ + 4 * δ) :=
          mul_le_mul_of_nonneg_right h2δ hnn
        _ = _ := by rw [scaleTheta_zero, ← Real.rpow_add hθ₀_pos]; congr 1; ring
    · obtain ⟨_, hQil_eq, hbd⟩ := hstep l hl1 hlk
      obtain ⟨_, _, hVi, hVi_le⟩ := hbd s hs
      obtain ⟨_, _, _, hViα_le⟩ := hbd α₀ hα₀_mem
      obtain ⟨_, hQpim, hQpib, _⟩ := hmain_bd (l - 1) (by omega) (by omega) s hs
      obtain ⟨_, hQpiαm, hQpiαb, _⟩ := hmain_bd (l - 1) (by omega) (by omega) α₀ hα₀_mem
      have hI := memSobolev_idMatrix (B := B) (hα₀_pos.le.trans hs.1)
      have hIα := memSobolev_idMatrix (B := B) hα₀_pos.le
      have hsub_eq : mulMatrix (Vinv l) (Qinv (l - 1)) - Qinv (l - 1) =
          mulMatrix (Vinv l - idMatrix d) (Qinv (l - 1)) := by
        rw [mulMatrix_sub_left hα₀ (hVi.mono hα₀_pos.le hs.1) hIα hQpiαm, mulMatrix_idMatrix_left]
      rw [hQil_eq, hsub_eq]
      have hθl_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (l - 1)
      have hθm_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (l - 2)
      have hθm_le := scaleTheta_mono hθ₀_pos.le hΘ1.le (by omega : l - 2 ≤ l - 1)
      have hXα : sobolevNorm B α₀ (Vinv l - idMatrix d) ≤
          2 * M₁ * scaleTheta θ₀ Θ (l - 1) ^ (α₀ - α + τ + 4 * δ) :=
        hViα_le.trans (mul_le_mul_of_nonneg_right (by linarith [hK₁ α₀ hα₀_mem])
          (Real.rpow_nonneg hθl_pos.le _))
      have hXs : sobolevNorm B s (Vinv l - idMatrix d) ≤
          2 * M₁ * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 4 * δ) :=
        hVi_le.trans (mul_le_mul_of_nonneg_right (by linarith [hK₁ s hs])
          (Real.rpow_nonneg hθl_pos.le _))
      have hYα : sobolevNorm B α₀ (Qinv (l - 1)) ≤ 1 * scaleTheta θ₀ Θ (l - 1) ^ δ := by
        have hmax : max (α₀ - α + τ + 4 * δ) 0 + δ = δ := by
          rw [max_eq_right (by linarith), zero_add]
        rw [show l - 1 - 1 = l - 2 by rfl, hmax] at hQpiαb
        simpa only [one_mul] using hQpiαb.trans (Real.rpow_le_rpow hθm_pos.le hθm_le hδ.le)
      have hYs : sobolevNorm B s (Qinv (l - 1)) ≤
          1 * scaleTheta θ₀ Θ (l - 1) ^ (s - α₀ + δ) := by
        have hexp : max (s - α + τ + 4 * δ) 0 + δ ≤ s - α₀ + δ := by
          rcases le_total (s - α + τ + 4 * δ) 0 with hle | hge
          · rw [max_eq_right hle]; linarith [hs.1]
          · rw [max_eq_left hge]; linarith
        rw [show l - 1 - 1 = l - 2 by rfl] at hQpib
        simpa only [one_mul] using hQpib.trans
          ((Real.rpow_le_rpow hθm_pos.le hθm_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (one_le_scaleTheta hθ₀.le hΘ1.le (l - 1)) hexp))
      have hXs' : sobolevNorm B s (Vinv l - idMatrix d) ≤
          2 * M₁ * scaleTheta θ₀ Θ (l - 1) ^ (s - α₀ + (α₀ - α + τ + 4 * δ)) := by
        simpa only [show s - α₀ + (α₀ - α + τ + 4 * δ) = s - α + τ + 4 * δ by ring] using hXs
      have h2 := tame_two_rpow_le hα₀ hs hθl_pos hM₁_pos.le (hK₁ s hs) (by positivity) zero_le_one
        (hVi.sub hI) hQpim hXα hXs' hYα hYs
      rw [show s - α₀ + (α₀ - α + τ + 4 * δ) + δ = (s - α + τ + 6 * δ) + (-δ) by ring,
        Real.rpow_add hθl_pos, mul_comm (scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ))] at h2
      have hneg := scaleTheta_rpow_le_theta0 hθ₀.le hΘ1.le (by linarith : -δ ≤ 0) (l - 1)
      have hC := rpow_cancel_le hθ₀_pos hC2
      have hC0p := tameC0_pos hα₀
      calc sobolevNorm B s (mulMatrix (Vinv l - idMatrix d) (Qinv (l - 1)))
          ≤ 2 * (tameC0 d α₀ + M₁) * (2 * M₁) * 1 *
              (θ₀ ^ (-δ) * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) :=
            h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneg
              (Real.rpow_nonneg hθl_pos.le _)) (by nlinarith [hM₁_pos]))
        _ = (4 * (tameC0 d α₀ + M₁) * M₁ * θ₀ ^ (-δ)) *
              scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) := by ring
        _ ≤ 1 * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hθl_pos.le _)
        _ = _ := one_mul _
  · rcases eq_or_lt_of_le hl1 with rfl | hl2
    · obtain ⟨hQ1, _, hbd⟩ := hstep 1 le_rfl hlk
      obtain ⟨_, hW_le, _, _⟩ := hbd s hs
      rw [hQ1, Nat.sub_self, hQ0, mulMatrix_idMatrix_left, add_sub_cancel_left]
      exact hW_le.trans (Real.rpow_le_rpow_of_exponent_le
        (one_le_scaleTheta hθ₀.le hΘ1.le 0) (by linarith))
    · obtain ⟨hQl_eq, _, hbd⟩ := hstep l hl1 hlk
      obtain ⟨hW, hW_le, _, _⟩ := hbd s hs
      obtain ⟨_, hWα_le, _, _⟩ := hbd α₀ hα₀_mem
      obtain ⟨hQpm, _, _, hQpb⟩ := hmain_bd (l - 1) (by omega) (by omega) s hs
      obtain ⟨hQpαm, _, _, hQpαb⟩ := hmain_bd (l - 1) (by omega) (by omega) α₀ hα₀_mem
      have hIα := memSobolev_idMatrix (B := B) hα₀_pos.le
      rw [hQl_eq, mulMatrix_add_right hα₀ hQpαm hIα (hW.mono hα₀_pos.le hs.1),
        mulMatrix_idMatrix_right, add_sub_cancel_left]
      have hθl_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (l - 1)
      have hθm_pos := scaleTheta_pos hθ₀_pos (zero_lt_one.trans hΘ1) (l - 2)
      have hθm_le := scaleTheta_mono hθ₀_pos.le hΘ1.le (by omega : l - 2 ≤ l - 1)
      have hXα : sobolevNorm B α₀ (Q (l - 1)) ≤ 1 * scaleTheta θ₀ Θ (l - 1) ^ δ := by
        have hmax : max (α₀ - α + τ + 4 * δ) 0 + δ = δ := by
          rw [max_eq_right (by linarith), zero_add]
        rw [show l - 1 - 1 = l - 2 by rfl, hmax] at hQpαb
        simpa only [one_mul] using hQpαb.trans (Real.rpow_le_rpow hθm_pos.le hθm_le hδ.le)
      have hXs : sobolevNorm B s (Q (l - 1)) ≤ 1 * scaleTheta θ₀ Θ (l - 1) ^ (s - α₀ + δ) := by
        have hexp : max (s - α + τ + 4 * δ) 0 + δ ≤ s - α₀ + δ := by
          rcases le_total (s - α + τ + 4 * δ) 0 with hle | hge
          · rw [max_eq_right hle]; linarith [hs.1]
          · rw [max_eq_left hge]; linarith
        rw [show l - 1 - 1 = l - 2 by rfl] at hQpb
        simpa only [one_mul] using hQpb.trans
          ((Real.rpow_le_rpow hθm_pos.le hθm_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (one_le_scaleTheta hθ₀.le hΘ1.le (l - 1)) hexp))
      have hW_s' : sobolevNorm B s (W l) ≤
          1 * scaleTheta θ₀ Θ (l - 1) ^ (s - α₀ + (α₀ - α + τ + 4 * δ)) := by
        simpa only [one_mul, show s - α₀ + (α₀ - α + τ + 4 * δ) = s - α + τ + 4 * δ by ring]
          using hW_le
      have h2 := tame_two_rpow_le hα₀ hs hθl_pos hM₁_pos.le (hK₁ s hs) zero_le_one (by norm_num)
        hQpm hW hXα hXs (by simpa only [one_mul] using hWα_le) hW_s'
      rw [show s - α₀ + δ + (α₀ - α + τ + 4 * δ) = (s - α + τ + 6 * δ) + (-δ) by ring,
        Real.rpow_add hθl_pos, mul_comm (scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ))] at h2
      have hneg := scaleTheta_rpow_le_theta0 hθ₀.le hΘ1.le (by linarith : -δ ≤ 0) (l - 1)
      have hC := rpow_cancel_le hθ₀_pos hC2
      have hC0p := tameC0_pos hα₀
      have h2_nn : 0 ≤ 2 * (tameC0 d α₀ + M₁) * 1 * 1 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (add_nonneg hC0p.le hM₁_pos.le)) zero_le_one) zero_le_one
      have hhmul : 2 * (tameC0 d α₀ + M₁) * 1 * 1 ≤ 4 * (tameC0 d α₀ + M₁) * M₁ := by
        have hsum_nn : 0 ≤ tameC0 d α₀ + M₁ := add_nonneg hC0p.le hM₁_pos.le
        calc 2 * (tameC0 d α₀ + M₁) * 1 * 1 = 2 * (tameC0 d α₀ + M₁) * 1 := mul_one _
          _ ≤ 2 * (tameC0 d α₀ + M₁) * (2 * M₁) :=
            mul_le_mul_of_nonneg_left (by linarith [hM₁_gt1]) (mul_nonneg (by norm_num) hsum_nn)
          _ = 4 * (tameC0 d α₀ + M₁) * M₁ := by ring
      have h2' : sobolevNorm B s (mulMatrix (Q (l - 1)) (W l)) ≤
          2 * (tameC0 d α₀ + M₁) * 1 * 1 *
            (θ₀ ^ (-δ) * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) :=
        h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneg
          (Real.rpow_nonneg hθl_pos.le _)) h2_nn)
      have h3' : 2 * (tameC0 d α₀ + M₁) * 1 * 1 *
            (θ₀ ^ (-δ) * scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ)) ≤
          (4 * (tameC0 d α₀ + M₁) * M₁ * θ₀ ^ (-δ)) *
            scaleTheta θ₀ Θ (l - 1) ^ (s - α + τ + 6 * δ) := by
        rw [← mul_assoc (2 * (tameC0 d α₀ + M₁) * 1 * 1)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hhmul (Real.rpow_nonneg hθ₀_pos.le _))
          (Real.rpow_nonneg hθl_pos.le _)
      exact (h2'.trans h3').trans ((mul_le_mul_of_nonneg_right hC
        (Real.rpow_nonneg hθl_pos.le _)).trans_eq (one_mul _))

end QlUniform

end Papers.arxiv_2201_07405
end

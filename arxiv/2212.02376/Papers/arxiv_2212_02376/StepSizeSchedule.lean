module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.HypergradientBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Size Schedule and Lyapunov Parameter Identities (`arXiv:2212.02376v4`)

Algebraic and asymptotic estimates for the decreasing step-size sequence `α_t = (ω + t)^{-1/3}`
and Lyapunov parameter identities and step-size ceiling bounds for `arXiv:2212.02376v4`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.rpow_three_cancel`,
  `Papers.arxiv_2212_02376.rpow_one_third_cube`,
  `Papers.arxiv_2212_02376.alphaSeq_pos`, `Papers.arxiv_2212_02376.alphaSeq_le_one`,
  `Papers.arxiv_2212_02376.alphaSeq_antitone`,
  `Papers.arxiv_2212_02376.one_div_alphaSeq_eq`, `Papers.arxiv_2212_02376.alphaSeq_cube`,
  `Papers.arxiv_2212_02376.alphaSeq_inv_sub_succ_le`,
  `Papers.arxiv_2212_02376.alphaSeq_inv_sub_prev_le`,
  `Papers.arxiv_2212_02376.alphaSeq_div_succ_le`,
  `Papers.arxiv_2212_02376.sum_alphaSeq_cube_le`: properties of `α_t = (ω + t)^{-1/3}`.
* `Papers.arxiv_2212_02376.cBarY_mul_cBeta`,
  `Papers.arxiv_2212_02376.sixteen_cBarY_L_y_sq_div_le_one`,
  `Papers.arxiv_2212_02376.eight_cBarY_L_y_sq_m_div_le_tenth`,
  `Papers.arxiv_2212_02376.cBarEta_ge_32`, `Papers.arxiv_2212_02376.cBarEta_ge_160`,
  `Papers.arxiv_2212_02376.cBarEta_ge_24`,
  `Papers.arxiv_2212_02376.cBarGamma_ge_32`, `Papers.arxiv_2212_02376.cBarGamma_ge_160`,
  `Papers.arxiv_2212_02376.cBarGamma_ge_24`,
  `Papers.arxiv_2212_02376.cBarU_mul_48_le_one`,
  `Papers.arxiv_2212_02376.cEta_identity`, `Papers.arxiv_2212_02376.cGamma_ge_bound`:
  Lyapunov weight identities and lower/upper bounds.
* `Papers.arxiv_2212_02376.alphaMax_le_b1` through
  `Papers.arxiv_2212_02376.alphaMax_le_b14`: projections onto the 14 components of `alphaMax`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec5_ConvergenceAnalysis.tex:140-162`: Lyapunov parameter definitions and
  step-size ceiling bounds (`cBarY_mul_cBeta`, `cEta_identity`, `cGamma_ge_bound`,
  `alphaMax_le_b1`--`alphaMax_le_b14`).
* `Sec5_ConvergenceAnalysis.tex:309`: cubic step-size sum bound `sum_alphaSeq_cube_le`.
-/

public section

namespace Papers.arxiv_2212_02376

/-! ### 1. Step-Size Sequence `α_t = (ω + t)^{-1/3}` Properties -/

section AlphaSeqProps

/-- Cube-root cancellation `(x ^ 3) ^ (1 / 3) = x` for nonnegative reals. -/
theorem rpow_three_cancel {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Cubing cancellation `(x ^ (1 / 3)) ^ 3 = x` for nonnegative reals. -/
theorem rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Strict positivity `0 < α_z` for all `z ≥ -1` when `ω ≥ 2`. -/
theorem alphaSeq_pos {ω_shift : ℝ} (hω : 2 ≤ ω_shift) {z : ℤ} (hz : -1 ≤ z) :
    0 < alphaSeq ω_shift z := by
  have hzR : (-1 : ℝ) ≤ z := by exact_mod_cast hz
  have hu : 0 < ω_shift + (z : ℝ) := by linarith
  rw [alphaSeq_apply]
  exact Real.rpow_pos_of_pos hu _

/-- Uniform bound `α_z ≤ 1` for all `z ≥ -1` when `ω ≥ 2`. -/
theorem alphaSeq_le_one {ω_shift : ℝ} (hω : 2 ≤ ω_shift) {z : ℤ} (hz : -1 ≤ z) :
    alphaSeq ω_shift z ≤ 1 := by
  have hzR : (-1 : ℝ) ≤ z := by exact_mod_cast hz
  have hu1 : 1 ≤ ω_shift + (z : ℝ) := by linarith
  rw [alphaSeq_apply, Real.rpow_neg (by linarith)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 (by norm_num))

/-- Antitonicity `α_{z₂} ≤ α_{z₁}` on `{z : ℤ | -1 ≤ z}` when `ω ≥ 2`. -/
theorem alphaSeq_antitone {ω_shift : ℝ} (hω : 2 ≤ ω_shift) {z₁ z₂ : ℤ}
    (hz₁ : -1 ≤ z₁) (hle : z₁ ≤ z₂) :
    alphaSeq ω_shift z₂ ≤ alphaSeq ω_shift z₁ := by
  have hz1R : (-1 : ℝ) ≤ z₁ := by exact_mod_cast hz₁
  have hleR : (z₁ : ℝ) ≤ z₂ := by exact_mod_cast hle
  have hu1 : 0 < ω_shift + (z₁ : ℝ) := by linarith
  rw [alphaSeq_apply, alphaSeq_apply]
  exact Real.rpow_le_rpow_of_nonpos hu1 (by linarith) (by norm_num)

/-- Reciprocal identity `1 / α_z = (ω + z)^{1/3}` for `z ≥ -1` when `ω ≥ 2`. -/
theorem one_div_alphaSeq_eq {ω_shift : ℝ} (hω : 2 ≤ ω_shift) {z : ℤ} (hz : -1 ≤ z) :
    1 / alphaSeq ω_shift z = (ω_shift + (z : ℝ)) ^ (1 / 3 : ℝ) := by
  have hzR : (-1 : ℝ) ≤ z := by exact_mod_cast hz
  have hu : 0 ≤ ω_shift + (z : ℝ) := by linarith
  rw [alphaSeq_apply, Real.rpow_neg hu, one_div, inv_inv]

/-- Exact cube identity `α_z^3 = 1 / (ω + z)` for `z ≥ -1` when `ω ≥ 2`. -/
theorem alphaSeq_cube {ω_shift : ℝ} (hω : 2 ≤ ω_shift) {z : ℤ} (hz : -1 ≤ z) :
    alphaSeq ω_shift z ^ 3 = 1 / (ω_shift + (z : ℝ)) := by
  have hzR : (-1 : ℝ) ≤ z := by exact_mod_cast hz
  have hu : 0 < ω_shift + (z : ℝ) := by linarith
  rw [alphaSeq_apply, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  norm_num [one_div]
  rw [Real.rpow_neg_one]

/-- Forward step-size inverse increment `1 / α_{t+1} - 1 / α_t ≤ α_t^2 / 3`. -/
theorem alphaSeq_inv_sub_succ_le {ω_shift : ℝ} (hω : 2 ≤ ω_shift) (t : ℕ) :
    1 / alphaSeq ω_shift ((t + 1 : ℕ) : ℤ) - 1 / alphaSeq ω_shift t ≤
      alphaSeq ω_shift t ^ 2 / 3 := by
  have hu : 2 ≤ ω_shift + (t : ℝ) := by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hu_pos : 0 < ω_shift + (t : ℝ) := by linarith
  set u : ℝ := ω_shift + (t : ℝ)
  set a : ℝ := u ^ (1 / 3 : ℝ)
  set b : ℝ := alphaSeq ω_shift t ^ 2 / 3
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg hu_pos.le _
  have hb_eq : b = u ^ (-(2 / 3 : ℝ)) / 3 := by
    dsimp [b]
    rw [alphaSeq_apply, Int.cast_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num [u]
  have ha_cube : a ^ 3 = u := rpow_one_third_cube hu_pos.le
  have ha2b : a ^ 2 * b = 1 / 3 := by
    rw [hb_eq]
    dsimp [a]
    rw [← Real.rpow_natCast (u ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hu_pos.le]
    norm_num
    rw [← mul_div_assoc, ← Real.rpow_add hu_pos]
    norm_num
  have hab2 : a * b ^ 2 = 1 / (9 * u) := by
    rw [hb_eq, div_pow]
    dsimp [a]
    rw [← Real.rpow_natCast (u ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hu_pos.le]
    norm_num
    rw [← mul_div_assoc, ← Real.rpow_add hu_pos]
    norm_num
    rw [Real.rpow_neg_one]
    ring
  have hb_nonneg : 0 ≤ b := div_nonneg (sq_nonneg _) (by norm_num)
  have hcube_ge : u + 1 ≤ (a + b) ^ 3 := by
    have hexp : (a + b) ^ 3 = a ^ 3 + 3 * (a ^ 2 * b) + 3 * (a * b ^ 2) + b ^ 3 := by ring
    rw [hexp, ha_cube, ha2b, hab2]
    have hrem : 0 ≤ 3 * (1 / (9 * u)) + b ^ 3 := by positivity
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hcube_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [rpow_three_cancel (add_nonneg ha_nonneg hb_nonneg)] at hrpow
  have h1 : 1 / alphaSeq ω_shift ((t + 1 : ℕ) : ℤ) = (u + 1) ^ (1 / 3 : ℝ) := by
    rw [one_div_alphaSeq_eq hω (by omega)]
    push_cast
    rw [show ω_shift + ((t : ℝ) + 1) = u + 1 by dsimp [u]; ring]
  have h2 : 1 / alphaSeq ω_shift t = a := by
    rw [one_div_alphaSeq_eq hω (by omega)]
    simp [a, u]
  rw [h1, h2]
  linarith

/-- Backward step-size inverse increment `1 / α_t - 1 / α_{t-1} ≤ α_t^2`. -/
theorem alphaSeq_inv_sub_prev_le {ω_shift : ℝ} (hω : 2 ≤ ω_shift) (t : ℕ) :
    1 / alphaSeq ω_shift t - 1 / alphaSeq ω_shift ((t : ℤ) - 1) ≤
      alphaSeq ω_shift t ^ 2 := by
  have hu : 2 ≤ ω_shift + (t : ℝ) := by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hu_pos : 0 < ω_shift + (t : ℝ) := by linarith
  set u : ℝ := ω_shift + (t : ℝ)
  set a : ℝ := u ^ (1 / 3 : ℝ)
  set b : ℝ := alphaSeq ω_shift t ^ 2
  have hb_eq : b = u ^ (-(2 / 3 : ℝ)) := by
    dsimp [b]
    rw [alphaSeq_apply, Int.cast_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num [u]
  have ha_cube : a ^ 3 = u := rpow_one_third_cube hu_pos.le
  have ha2b : a ^ 2 * b = 1 := by
    rw [hb_eq]
    dsimp [a]
    rw [← Real.rpow_natCast (u ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hu_pos.le]
    norm_num
    rw [← Real.rpow_add hu_pos]
    norm_num
  have hab2 : a * b ^ 2 = 1 / u := by
    rw [hb_eq]
    dsimp [a]
    rw [← Real.rpow_natCast (u ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hu_pos.le]
    norm_num
    rw [← Real.rpow_add hu_pos]
    norm_num [one_div]
    rw [Real.rpow_neg_one]
  have hb3 : b ^ 3 = 1 / u ^ 2 := by
    rw [hb_eq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num [one_div]
  have hba : b ≤ a := by
    rw [hb_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsub_nonneg : 0 ≤ a - b := sub_nonneg.mpr hba
  have hcube_le : (a - b) ^ 3 ≤ u - 1 := by
    have hexp : (a - b) ^ 3 = a ^ 3 - 3 * (a ^ 2 * b) + 3 * (a * b ^ 2) - b ^ 3 := by ring
    rw [hexp, ha_cube, ha2b, hab2, hb3]
    have hdiff : (u - 1) - (u - 3 + 3 * (1 / u) - 1 / u ^ 2) =
        (2 * u - 1) * (u - 1) / u ^ 2 := by
      field_simp [hu_pos.ne']
      ring
    have hnn : 0 ≤ (2 * u - 1) * (u - 1) / u ^ 2 := by
      have h1 : 0 ≤ 2 * u - 1 := by linarith
      have h2 : 0 ≤ u - 1 := by linarith
      positivity
    linarith
  have hrpow := Real.rpow_le_rpow (pow_nonneg hsub_nonneg 3) hcube_le
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [rpow_three_cancel hsub_nonneg] at hrpow
  have h1 : 1 / alphaSeq ω_shift t = a := by
    rw [one_div_alphaSeq_eq hω (by omega)]
    simp [a, u]
  have h2 : 1 / alphaSeq ω_shift ((t : ℤ) - 1) = (u - 1) ^ (1 / 3 : ℝ) := by
    rw [one_div_alphaSeq_eq hω (by omega)]
    push_cast
    rw [show ω_shift + ((t : ℝ) - 1) = u - 1 by dsimp [u]; ring]
  rw [h1, h2]
  linarith

/-- Consecutive step-size ratio bound `α_t / α_{t+1} ≤ 4 / 3` when `ω ≥ 2`. -/
theorem alphaSeq_div_succ_le {ω_shift : ℝ} (hω : 2 ≤ ω_shift) (t : ℕ) :
    alphaSeq ω_shift t / alphaSeq ω_shift ((t + 1 : ℕ) : ℤ) ≤ 4 / 3 := by
  have hu : 2 ≤ ω_shift + (t : ℝ) := by
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hu_pos : 0 < ω_shift + (t : ℝ) := by linarith
  have hpos_t : 0 < alphaSeq ω_shift t := alphaSeq_pos hω (by omega)
  have hpos_next : 0 < alphaSeq ω_shift ((t + 1 : ℕ) : ℤ) := alphaSeq_pos hω (by omega)
  have hid : alphaSeq ω_shift t / alphaSeq ω_shift ((t + 1 : ℕ) : ℤ) =
      (1 / alphaSeq ω_shift ((t + 1 : ℕ) : ℤ)) / (1 / alphaSeq ω_shift t) := by
    field_simp [hpos_t.ne', hpos_next.ne']
  rw [hid, one_div_alphaSeq_eq hω (by omega), one_div_alphaSeq_eq hω (by omega)]
  simp only [Int.cast_natCast]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hu_pos _)]
  have hpow : ω_shift + ((t + 1 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) ^ 3 * (ω_shift + (t : ℝ)) := by
    push_cast
    linarith
  have hrpow := Real.rpow_le_rpow (by push_cast; linarith) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (by positivity) hu_pos.le, rpow_three_cancel (by norm_num)] at hrpow
  exact hrpow

/-- Logarithmic harmonic-series bound `∑_{t < T} α_t^3 ≤ log (T + 1)` when `ω ≥ 2`. -/
theorem sum_alphaSeq_cube_le {ω_shift : ℝ} (hω : 2 ≤ ω_shift) (T : ℕ) :
    ∑ t ∈ Finset.range T, alphaSeq ω_shift t ^ 3 ≤ Real.log ((T : ℝ) + 1) := by
  have hterm : ∀ t : ℕ,
      alphaSeq ω_shift t ^ 3 ≤ Real.log ((t + 1 : ℕ) + 1 : ℝ) - Real.log ((t : ℝ) + 1) := by
    intro t
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    have h2 : (0 : ℝ) < (t : ℝ) + 2 := by linarith
    have hratio_pos : 0 < ((t : ℝ) + 2) / ((t : ℝ) + 1) := div_pos h2 h1
    have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
    rw [inv_div, Real.log_div h2.ne' h1.ne'] at hlog
    have h1sub : 1 - ((t : ℝ) + 1) / ((t : ℝ) + 2) = 1 / ((t : ℝ) + 2) := by
      field_simp [h2.ne']
      ring
    have hcub : alphaSeq ω_shift t ^ 3 ≤ 1 / ((t : ℝ) + 2) := by
      rw [alphaSeq_cube hω (by omega), Int.cast_natCast]
      exact one_div_le_one_div_of_le h2 (by linarith)
    push_cast
    rw [show (t : ℝ) + 1 + 1 = (t : ℝ) + 2 by ring]
    linarith
  calc ∑ t ∈ Finset.range T, alphaSeq ω_shift t ^ 3
      ≤ ∑ t ∈ Finset.range T, (Real.log (((t + 1 : ℕ) : ℝ) + 1) - Real.log ((t : ℝ) + 1)) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = Real.log ((T : ℝ) + 1) - Real.log ((0 : ℕ) + 1 : ℝ) :=
        Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) T
    _ = Real.log ((T : ℝ) + 1) := by simp

end AlphaSeqProps

/-! ### 2. Lyapunov Constant and Step-Size Ceiling Identities -/

section LyapunovConstants

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Product identity `cBarY * cBeta = 8 L_f² / (m L_μ_g)`. -/
theorem cBarY_mul_cBeta {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    {m : ℕ} (hm : 0 < m) :
    pm.cBarY m * pm.cBeta m = 8 * pm.L_f ^ 2 / ((m : ℝ) * pm.L_mu_g) := by
  have hcY := pm.cBarY_pos hlo hLf hm
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [BilevelParams.cBeta_def]
  field_simp [hcY.ne', hm_pos.ne', hLmu.ne']

/-- Upper bound `16 cBarY L_y² / (cBeta L_μ_g) ≤ 1`. -/
theorem sixteen_cBarY_L_y_sq_div_le_one {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    {m : ℕ} (hm : 0 < m) :
    16 * pm.cBarY m * pm.L_y ^ 2 / (pm.cBeta m * pm.L_mu_g) ≤ 1 := by
  have hcY := pm.cBarY_pos hlo hLf hm
  have hcB := pm.cBeta_pos hlo hμL hLf hm
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hLy := pm.L_y_pos hlo
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : pm.cBarY m ^ 2 ≤ pm.L_f ^ 2 / (2 * pm.L_y ^ 2 * (m : ℝ)) := by
    have hle : pm.cBarY m ≤ Real.sqrt (pm.L_f ^ 2 / (2 * pm.L_y ^ 2 * (m : ℝ))) := by
      rw [BilevelParams.cBarY_def]
      exact min_le_left _ _
    have hsq1 := pow_le_pow_left₀ hcY.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq1
  have h1 : 16 * pm.cBarY m * pm.L_y ^ 2 / (pm.cBeta m * pm.L_mu_g) =
      2 * (m : ℝ) * pm.L_y ^ 2 * pm.cBarY m ^ 2 / pm.L_f ^ 2 := by
    rw [BilevelParams.cBeta_def]
    field_simp [hcY.ne', hLmu.ne', hm_pos.ne', hLf.ne']
    ring
  rw [h1, div_le_one (sq_pos_of_pos hLf)]
  have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (m : ℝ) * pm.L_y ^ 2)
  have h3 : 2 * (m : ℝ) * pm.L_y ^ 2 * (pm.L_f ^ 2 / (2 * pm.L_y ^ 2 * (m : ℝ))) = pm.L_f ^ 2 := by
    field_simp [hm_pos.ne', hLy.ne']
  linarith

/-- Upper bound `8 cBarY L_y² m / (cBeta L_μ_g) ≤ 1 / 10`. -/
theorem eight_cBarY_L_y_sq_m_div_le_tenth {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    {m : ℕ} (hm : 0 < m) :
    8 * pm.cBarY m * pm.L_y ^ 2 * (m : ℝ) / (pm.cBeta m * pm.L_mu_g) ≤ 1 / 10 := by
  have hcY := pm.cBarY_pos hlo hLf hm
  have hcB := pm.cBeta_pos hlo hμL hLf hm
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hLy := pm.L_y_pos hlo
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : pm.cBarY m ^ 2 ≤ pm.L_f ^ 2 / (10 * pm.L_y ^ 2 * (m : ℝ) ^ 2) := by
    have hle : pm.cBarY m ≤ Real.sqrt (pm.L_f ^ 2 / (10 * pm.L_y ^ 2 * (m : ℝ) ^ 2)) := by
      rw [BilevelParams.cBarY_def]
      exact min_le_right _ _
    have hsq1 := pow_le_pow_left₀ hcY.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq1
  have h1 : 8 * pm.cBarY m * pm.L_y ^ 2 * (m : ℝ) / (pm.cBeta m * pm.L_mu_g) =
      (m : ℝ) ^ 2 * pm.L_y ^ 2 * pm.cBarY m ^ 2 / pm.L_f ^ 2 := by
    rw [BilevelParams.cBeta_def]
    field_simp [hcY.ne', hLmu.ne', hm_pos.ne', hLf.ne']
  rw [h1, div_le_div_iff₀ (sq_pos_of_pos hLf) (by norm_num : (0 : ℝ) < 10)]
  have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (m : ℝ) ^ 2 * pm.L_y ^ 2)
  have h3 : (m : ℝ) ^ 2 * pm.L_y ^ 2 * (pm.L_f ^ 2 / (10 * pm.L_y ^ 2 * (m : ℝ) ^ 2)) =
      pm.L_f ^ 2 / 10 := by
    field_simp [hm_pos.ne', hLy.ne']
  linarith

/-- First component lower bound `32 L_K² ≤ cBarEta`. -/
theorem cBarEta_ge_32 (pm : BilevelParams) (m K : ℕ) :
    32 * pm.L_K_sq K ≤ pm.cBarEta m K := by
  rw [BilevelParams.cBarEta_def pm m K]
  exact le_max_left _ _

/-- Second component lower bound `160 L_K² m ≤ cBarEta`. -/
theorem cBarEta_ge_160 (pm : BilevelParams) (m K : ℕ) :
    160 * pm.L_K_sq K * (m : ℝ) ≤ pm.cBarEta m K := by
  rw [BilevelParams.cBarEta_def pm m K]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- Third component lower bound `24 (μ_g + L_g) L_K² cBeta / cBarY ≤ cBarEta`. -/
theorem cBarEta_ge_24 (pm : BilevelParams) (m K : ℕ) :
    24 * (pm.μ_g + pm.L_g) * pm.L_K_sq K * pm.cBeta m / pm.cBarY m ≤ pm.cBarEta m K := by
  rw [BilevelParams.cBarEta_def pm m K]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- First component lower bound `32 L_g² ≤ cBarGamma`. -/
theorem cBarGamma_ge_32 (pm : BilevelParams) (m : ℕ) :
    32 * pm.L_g ^ 2 ≤ pm.cBarGamma m := by
  rw [BilevelParams.cBarGamma_def pm m]
  exact le_max_left _ _

/-- Second component lower bound `160 L_g² m ≤ cBarGamma`. -/
theorem cBarGamma_ge_160 (pm : BilevelParams) (m : ℕ) :
    160 * pm.L_g ^ 2 * (m : ℝ) ≤ pm.cBarGamma m := by
  rw [BilevelParams.cBarGamma_def pm m]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- Third component lower bound `24 (μ_g + L_g) L_g² cBeta / cBarY ≤ cBarGamma`. -/
theorem cBarGamma_ge_24 (pm : BilevelParams) (m : ℕ) :
    24 * (pm.μ_g + pm.L_g) * pm.L_g ^ 2 * pm.cBeta m / pm.cBarY m ≤ pm.cBarGamma m := by
  rw [BilevelParams.cBarGamma_def pm m]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Upper bound `48 cBarU L_K² ≤ 1`. -/
theorem cBarU_mul_48_le_one (pm : BilevelParams) (m K : ℕ) (hLK : 0 < pm.L_K_sq K) :
    48 * pm.cBarU m K * pm.L_K_sq K ≤ 1 := by
  have hle : pm.cBarU m K ≤ 1 / (48 * pm.L_K_sq K) := by
    rw [BilevelParams.cBarU_def]
    exact min_le_left _ _
  calc 48 * pm.cBarU m K * pm.L_K_sq K
      ≤ 48 * (1 / (48 * pm.L_K_sq K)) * pm.L_K_sq K := by gcongr
    _ = 1 := by field_simp [hLK.ne']

/-- Exact identity `cEta / cBarEta - 3 cBarU cEta = 2 / m + 1 / (3 L_f cBarEta)`. -/
theorem cEta_identity {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] :
    pm.cEta m K / pm.cBarEta m K - 3 * pm.cBarU m K * pm.cEta m K =
      2 / (m : ℝ) + 1 / (3 * pm.L_f * pm.cBarEta m K) := by
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hden := pm.one_sub_three_cBarU_cBarEta_ge_half hup hlo hμL hLf m K
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hne : 1 - 3 * pm.cBarU m K * pm.cBarEta m K ≠ 0 := by linarith
  have hmul : pm.cEta m K * (1 - 3 * pm.cBarU m K * pm.cBarEta m K) =
      (6 * pm.L_f * pm.cBarEta m K + (m : ℝ)) / (3 * pm.L_f * (m : ℝ)) := by
    rw [BilevelParams.cEta_def, ← div_div, div_mul_cancel₀ _ hne]
  have hcomb : pm.cEta m K / pm.cBarEta m K - 3 * pm.cBarU m K * pm.cEta m K =
      pm.cEta m K * (1 - 3 * pm.cBarU m K * pm.cBarEta m K) / pm.cBarEta m K := by
    field_simp [hcE.ne']
  rw [hcomb, hmul]
  field_simp [hcE.ne', hm_pos.ne', hLf.ne']
  ring

/-- Lower bound on `cGamma / cBarGamma` covering the `EG_t` bucket terms. -/
theorem cGamma_ge_bound {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (_hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) {m : ℕ} (hm : 0 < m) (K : ℕ) :
    (1 / (3 * pm.L_f) + 8 * pm.L_g ^ 2 * pm.cBeta m ^ 2) / pm.cBarGamma m +
      pm.cBeta m * pm.cBarY m / pm.L_mu_g +
      8 * pm.L_K_sq K * pm.cBeta m ^ 2 / pm.cBarEta m K +
      12 * pm.L_K_sq K * pm.cBarU m K * pm.cBeta m ^ 2 ≤
      pm.cGamma m K / pm.cBarGamma m := by
  have hcG := pm.cBarGamma_pos hlo hμL m
  have hcB := pm.cBeta_pos hlo hμL hLf hm
  have hcY := pm.cBarY_pos hlo hLf hm
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hle : pm.cBeta m * pm.cBarY m / pm.L_mu_g ≤ 2 * pm.cBeta m * pm.cBarY m / pm.L_mu_g := by
    have hnn : 0 ≤ pm.cBeta m * pm.cBarY m / pm.L_mu_g := by positivity
    have h2 : 2 * pm.cBeta m * pm.cBarY m / pm.L_mu_g =
        2 * (pm.cBeta m * pm.cBarY m / pm.L_mu_g) := by ring
    linarith
  conv_rhs => rw [BilevelParams.cGamma_def, add_div, mul_div_cancel_left₀ _ hcG.ne']
  linarith

/-- Projection onto the 1st ceiling component of `alphaMax`. -/
theorem alphaMax_le_b1 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ Real.sqrt ((m : ℝ) / (2 * pm.L_l ^ 2)) := by
  rw [BilevelParams.alphaMax_def pm m K lam]; exact min_le_left _ _

/-- Projection onto the 2nd ceiling component of `alphaMax`. -/
theorem alphaMax_le_b2 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ pm.cBarU m K * (1 - lam) ^ 3 / 40 := by
  rw [BilevelParams.alphaMax_def pm m K lam]; exact min_le_of_right_le (min_le_left _ _)

/-- Projection onto the 3rd ceiling component of `alphaMax`. -/
theorem alphaMax_le_b3 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤
      pm.cBarU m K * (1 - lam) * pm.L_mu_g * pm.cBeta m / (40 * pm.L_y ^ 2 * pm.cBarY m) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_left _ _))

/-- Projection onto the 4th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b4 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ pm.cBarU m K * (1 - lam) * pm.cBarEta m K / (80 * pm.L_K_sq K) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))

/-- Projection onto the 5th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b5 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ pm.cBarU m K * (1 - lam) * pm.cBarGamma m / (80 * pm.L_g ^ 2) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_left _ _))))

/-- Projection onto the 6th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b6 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ 1 / (5 * pm.L_l) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_left _ _)))))

/-- Projection onto the 7th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b7 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ 1 / (3 * pm.L_f) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))))

/-- Projection onto the 8th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b8 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ Real.sqrt ((1 - lam) ^ 2 / (120 * pm.L_K_sq K)) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))))))

/-- Projection onto the 9th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b9 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ (1 - lam) / (240 * pm.cBarU m K * pm.L_K_sq K * (m : ℝ)) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_left _ _))))))))

/-- Projection onto the 10th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b10 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤
      pm.cBarY m * (1 - lam) / (36 * (pm.μ_g + pm.L_g) * pm.cBarU m K * pm.L_K_sq K *
        pm.cBeta m) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_left _ _)))))))))

/-- Projection onto the 11th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b11 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ (1 - lam) / 2 := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))))))))

/-- Projection onto the 12th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b12 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ 1 / Real.sqrt (pm.cEta m K) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))))))))))

/-- Projection onto the 13th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b13 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ 1 / Real.sqrt (pm.cGamma m K) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
        (min_le_left _ _))))))))))))

/-- Projection onto the 14th ceiling component of `alphaMax`. -/
theorem alphaMax_le_b14 (pm : BilevelParams) (m K : ℕ) (lam : ℝ) :
    pm.alphaMax m K lam ≤ 1 / (pm.cBeta m * (pm.μ_g + pm.L_g)) := by
  rw [BilevelParams.alphaMax_def pm m K lam]
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
        (min_le_right _ _))))))))))))

end LyapunovConstants

end Papers.arxiv_2212_02376

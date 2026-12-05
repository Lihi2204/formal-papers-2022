module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07110.ResolventSystem

/-!
# Damped-Segment Resolvent and Interface Trace Bounds (`arXiv:2212.07110v1`, §5)

Under standard Lean axioms, this module formalizes the high-frequency resolvent estimates on the
damped sub-interval `(ℓ₀, ℓ)` and the pointwise transmission-interface trace bounds at `x = ℓ₀`
from §5 (Lemmas 5.2 and 5.3) of `arXiv:2212.07110v1`:

* **Lemma 5.2**: `damped_w_deriv_resolvent_bound` (`\eqref{wxest}`),
  `damped_w_d4_coarse_resolvent_bound` (`\eqref{wxxxxest}`), `damped_w_sq_resolvent_bound`,
  `damped_w_d3_sq_resolvent_bound`, `damped_wVel_sq_resolvent_bound`,
  `damped_energy_resolvent_bound`, and `damped_w_d2_add_wVel_resolvent_bound`.
* **Lemma 5.3**: `damped_wVel_d2_resolvent_bound` (`\eqref{WXXest}`),
  `damped_w_d4_resolvent_bound` (`\eqref{wxxxxest2}`), `interface_wVel_sq_bound` (`\eqref{P1}`),
  `interface_wVel_deriv_sq_bound` (`\eqref{P2}`), `interface_w_d2_sq_bound` (`\eqref{P3}`),
  `interface_w_d3_sq_bound` (`\eqref{P4}`), and `interface_damped_trace_bounds`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Poincaré, Gagliardo–Nirenberg, and Scaling Helpers -/

private abbrev dΩ (ℓ₀ ℓ : ℝ) : Opens ℝ := intervalOpens ℓ₀ ℓ
private abbrev resState {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : BeamState ℓ₀ ℓ hℓ₀ hℓ := beamResolventSol hℓ₀ hℓ lam zHat
private abbrev resW2 {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : H2Right ℓ₀ ℓ hℓ := domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)
private abbrev resW4 {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : HkOpen1D (intervalOpens ℓ₀ ℓ) 4 :=
  domainW4 (beamResolventSol hℓ₀ hℓ lam zHat)

private lemma norm_imag_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ℝ) (u : E) : ‖(Complex.I * (lam : ℂ)) • u‖ = |lam| * ‖u‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_hkOpen1D_one_le_of_eval_right {a b : ℝ} (hab : a < b)
    (f : HkOpen1D (dΩ a b) 1) (hb : hkIterEvalL hab zero_lt_one (rightEndpt hab) f = 0) :
    ‖f‖ ≤ (b - a + 1) * ‖hkIterDerivL (dΩ a b) 1 1 le_rfl f‖ := by
  have hval := norm_hkValueL_le_of_eval_right_eq_zero hab le_rfl f hb
  have hsum : ‖f‖ ^ 2 =
      ‖hkValueL (dΩ a b) 1 f‖ ^ 2 + ‖hkIterDerivL (dΩ a b) 1 1 le_rfl f‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using norm_sq_hkOpen1D_eq_sum (dΩ a b) 1 f
  have h0 := norm_nonneg (hkValueL (dΩ a b) 1 f)
  have h1 := norm_nonneg (hkIterDerivL (dΩ a b) 1 1 le_rfl f)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith [sub_pos.mpr hab]) h1) ?_
  rw [hsum]
  exact (by nlinarith : ‖hkValueL (dΩ a b) 1 f‖ ^ 2 + ‖hkIterDerivL (dΩ a b) 1 1 le_rfl f‖ ^ 2 ≤
      (‖hkValueL (dΩ a b) 1 f‖ + ‖hkIterDerivL (dΩ a b) 1 1 le_rfl f‖) ^ 2).trans
    (pow_le_pow_left₀ (add_nonneg h0 h1) (by linarith) 2)

private lemma norm_eval_left_sq_le_of_eval_right_zero {a b : ℝ} (hab : a < b)
    (f : HkOpen1D (dΩ a b) 1) (hb : hkIterEvalL hab zero_lt_one (rightEndpt hab) f = 0) :
    ‖hkIterEvalL hab zero_lt_one (leftEndpt hab) f‖ ^ 2 ≤
      ((hkGagliardoConst a b) ^ 2 * (b - a + 1)) *
        ‖hkValueL (dΩ a b) 1 f‖ * ‖hkIterDerivL (dΩ a b) 1 1 le_rfl f‖ := by
  have hgn := norm_hkIterEvalL_sq_le_gagliardo hab (le_rfl : 0 + 1 ≤ 1) (leftEndpt hab) f
  rw [hkIterDerivL_zero] at hgn
  have hpoinc := norm_hkValueL_le_of_eval_right_eq_zero hab le_rfl f hb
  have hm := mul_le_mul_of_nonneg_left
    (by linarith : ‖hkValueL (dΩ a b) 1 f‖ + ‖hkIterDerivL (dΩ a b) 1 1 le_rfl f‖ ≤
      (b - a + 1) * ‖hkIterDerivL (dΩ a b) 1 1 le_rfl f‖)
    (mul_nonneg (sq_nonneg (hkGagliardoConst a b)) (norm_nonneg (hkValueL (dΩ a b) 1 f)))
  exact hgn.trans (hm.trans_eq (by ring))

private lemma norm_hkLowerOrderLeL_zero_eq {Ω : Opens ℝ} {m : ℕ} (f : HkOpen1D Ω m) :
    ‖hkLowerOrderLeL Ω 0 m (Nat.zero_le m) f‖ = ‖hkValueL Ω m f‖ := by
  have heq : hkLowerOrderLeL Ω 0 m (Nat.zero_le m) f = (hkZeroEquivLp Ω).symm (hkValueL Ω m f) :=
    hkValueL_injective Ω 0 (by rw [hkValueL_hkLowerOrderLeL, hkValueL_zero_symm_hkZeroEquivLp])
  rw [heq, LinearIsometryEquiv.norm_map]

private lemma hkDerivL_const_one {a b : ℝ} (hab : a < b) (k : ℕ) :
    hkDerivL (dΩ a b) k (hkOfContDiff hab (k + 1) (fun _ : ℝ ↦ (1 : ℂ)) contDiff_const) = 0 := by
  apply hkValueL_injective (dΩ a b) k; rw [map_zero, hkDerivL_hkOfContDiff, Lp.ext_iff]
  filter_upwards [hkIterDerivL_hkOfContDiff_ae hab (j := 0) (k := k) (Nat.zero_le k)
      (deriv (fun _ : ℝ ↦ (1 : ℂ)))
      ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp contDiff_const).2.2,
    Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).restrict (dΩ a b))] with t ht h0
  rw [hkIterDerivL_zero, iteratedDeriv_zero] at ht; rw [ht, h0, deriv_const, Pi.zero_apply]

private lemma add_sq_le_two_mul_sq_add_sq (X Y : ℝ) : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by
  nlinarith [sq_nonneg (X - Y)]
private lemma norm_le_sqrt_rpow_of_sq_le {U X Y c L α β : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hL : 0 < L) (hαβ : 2 * α = β)
    (hsq : U ^ 2 ≤ c * L ^ β * (X ^ 2 + Y ^ 2)) : U ≤ Real.sqrt c * L ^ α * (X + Y) := by
  have hL2α : (L ^ α) ^ 2 = L ^ β := by
    rw [← Real.rpow_natCast (L ^ α) 2, ← Real.rpow_mul hL.le, ← hαβ]; congr 1; push_cast; ring
  have hnn := mul_nonneg (mul_nonneg (Real.sqrt_nonneg c) (Real.rpow_pos_of_pos hL α).le)
    (add_nonneg hX hY)
  refine le_of_pow_le_pow_left₀ two_ne_zero hnn (hsq.trans ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hc, hL2α]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hX hY])
    (mul_nonneg hc (Real.rpow_pos_of_pos hL β).le)
private lemma norm_le_sqrt_neg_rpow_of_sq_div {U X Y c L α β : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hL : 0 < L) (hαβ : 2 * α = -β)
    (hsq : U ^ 2 ≤ c / L ^ β * (X ^ 2 + Y ^ 2)) : U ≤ Real.sqrt c * L ^ α * (X + Y) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hL.le] at hsq
  exact norm_le_sqrt_rpow_of_sq_le hX hY hc hL hαβ hsq
private lemma mul_lam_of_sq_div_two_thirds {U X Y c L : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hL₁ : 1 ≤ L)
    (hsq : U ^ 2 ≤ c / L ^ (2 / 3 : ℝ) * (X ^ 2 + Y ^ 2)) :
    L * U ≤ Real.sqrt c * L ^ (2 / 3 : ℝ) * (X + Y) := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL₁
  have hm := mul_le_mul_of_nonneg_left (norm_le_sqrt_neg_rpow_of_sq_div hX hY hc hL
    (by norm_num : 2 * (-1 / 3 : ℝ) = -(2 / 3 : ℝ)) hsq) hL.le
  have hL_comb : L * L ^ (-1 / 3 : ℝ) = L ^ (2 / 3 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]; norm_num
  refine hm.trans_eq ?_
  calc L * (Real.sqrt c * L ^ (-1 / 3 : ℝ) * (X + Y))
      = Real.sqrt c * (L * L ^ (-1 / 3 : ℝ)) * (X + Y) := by ring
    _ = Real.sqrt c * L ^ (2 / 3 : ℝ) * (X + Y) := by rw [hL_comb]
private lemma le_rpow_mul_add_of_le_right {V X Y L : ℝ} (α : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL₁ : 1 ≤ L) (hα : 0 ≤ α) (hV : V ≤ Y) : V ≤ L ^ α * (X + Y) :=
  (hV.trans (by linarith : Y ≤ X + Y)).trans
    (le_mul_of_one_le_left (add_nonneg hX hY) (Real.one_le_rpow hL₁ hα))
private lemma interp_rpow_step {U A B c_int c₁ c₂ L S α β θ₁ θ₂ γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc_int : 0 ≤ c_int) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hL : 0 < L) (hS : 0 ≤ S) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ : θ₁ + θ₂ = 1)
    (hU : U ≤ c_int * A ^ θ₁ * B ^ θ₂)
    (hbA : A ≤ c₁ * L ^ α * S) (hbB : B ≤ c₂ * L ^ β * S) (hγ : α * θ₁ + β * θ₂ = γ) :
    U ≤ (c_int * c₁ ^ θ₁ * c₂ ^ θ₂) * L ^ γ * S := by
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA hbA hθ₁.le) hc_int)
    (Real.rpow_le_rpow hB hbB hθ₂.le) (Real.rpow_nonneg hB _)
    (mul_nonneg hc_int (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg hc₁ (Real.rpow_pos_of_pos hL α).le) hS) _))
  refine hU.trans (hmul.trans_eq ?_)
  rw [Real.mul_rpow (mul_nonneg hc₁ (Real.rpow_pos_of_pos hL α).le) hS,
    Real.mul_rpow hc₁ (Real.rpow_pos_of_pos hL α).le,
    Real.mul_rpow (mul_nonneg hc₂ (Real.rpow_pos_of_pos hL β).le) hS,
    Real.mul_rpow hc₂ (Real.rpow_pos_of_pos hL β).le,
    ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le]
  have hS_comb : S ^ θ₁ * S ^ θ₂ = S := by
    rcases eq_or_lt_of_le hS with rfl | hSp
    · rw [Real.zero_rpow hθ₁.ne', zero_mul]
    · rw [← Real.rpow_add hSp, hθ, Real.rpow_one]
  have hL_comb : L ^ (α * θ₁) * L ^ (β * θ₂) = L ^ γ := by rw [← Real.rpow_add hL, hγ]
  calc c_int * (c₁ ^ θ₁ * L ^ (α * θ₁) * S ^ θ₁) * (c₂ ^ θ₂ * L ^ (β * θ₂) * S ^ θ₂)
      = (c_int * c₁ ^ θ₁ * c₂ ^ θ₂) * (L ^ (α * θ₁) * L ^ (β * θ₂)) * (S ^ θ₁ * S ^ θ₂) := by ring
    _ = (c_int * c₁ ^ θ₁ * c₂ ^ θ₂) * L ^ γ * S := by rw [hL_comb, hS_comb]
private lemma sq_le_two_mul_rpow_of_le {U K L X Y α β : ℝ}
    (hU : 0 ≤ U) (hL : 0 < L) (hβ : 2 * α = β) (hb : U ≤ K * L ^ α * (X + Y)) :
    U ^ 2 ≤ (2 * K ^ 2) * L ^ β * (X ^ 2 + Y ^ 2) := by
  have hsq := pow_le_pow_left₀ hU hb 2
  have hL_sq : (L ^ α) ^ 2 = L ^ β := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le, ← hβ]; congr 1; push_cast; ring
  rw [mul_pow, mul_pow, hL_sq] at hsq
  exact hsq.trans ((mul_le_mul_of_nonneg_left (add_sq_le_two_mul_sq_add_sq X Y)
    (mul_nonneg (sq_nonneg K) (Real.rpow_pos_of_pos hL β).le)).trans_eq (by ring))
private lemma sq_le_two_div_rpow_of_le {U K L X Y α β : ℝ}
    (hU : 0 ≤ U) (hL : 0 < L) (hβ : 2 * α = -β) (hb : U ≤ K * L ^ α * (X + Y)) :
    U ^ 2 ≤ (2 * K ^ 2) / L ^ β * (X ^ 2 + Y ^ 2) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hL.le]; exact sq_le_two_mul_rpow_of_le hU hL hβ hb

private lemma gagliardo_rpow_prod_bound {E U V c_gn c₁ c₂ L X Y α β γ : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hc_gn : 0 ≤ c_gn) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hL₁ : 1 ≤ L) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hαβ : α ≤ β) (hγ : α + β = γ)
    (hgn : E ≤ c_gn * U * (U + V))
    (hbU : U ≤ c₁ * L ^ α * (X + Y)) (hbV : V ≤ c₂ * L ^ β * (X + Y)) :
    E ≤ (2 * c_gn * c₁ * (c₁ + c₂)) * L ^ γ * (X ^ 2 + Y ^ 2) := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL₁
  have hS : 0 ≤ X + Y := add_nonneg hX hY
  have hU_coarse := hbU.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL₁ hαβ) hc₁) hS)
  have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hbU hc_gn)
    (by linarith : U + V ≤ (c₁ + c₂) * L ^ β * (X + Y)) (add_nonneg hU hV)
    (mul_nonneg hc_gn (mul_nonneg (mul_nonneg hc₁ (Real.rpow_pos_of_pos hL α).le) hS))
  have hL_comb : L ^ α * L ^ β = L ^ γ := by rw [← Real.rpow_add hL, hγ]
  have hrew : c_gn * (c₁ * L ^ α * (X + Y)) * ((c₁ + c₂) * L ^ β * (X + Y)) =
      (c_gn * c₁ * (c₁ + c₂) * L ^ γ) * (X + Y) ^ 2 := by rw [← hL_comb]; ring
  have hm2 := mul_le_mul_of_nonneg_left (add_sq_le_two_mul_sq_add_sq X Y)
    (mul_nonneg (mul_nonneg (mul_nonneg hc_gn hc₁) (add_nonneg hc₁ hc₂))
      (Real.rpow_pos_of_pos hL γ).le)
  exact (hgn.trans (hm1.trans_eq hrew)).trans (hm2.trans_eq (by ring))

private lemma omega_interp_algebra {W Om H Wx D3 A X Y L r_d3 c_int c_top len : ℝ}
    (hL₁ : 1 ≤ L) (hr_d3 : 0 ≤ r_d3) (hc_top : 0 ≤ c_top) (hlen : 0 ≤ len)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hW : 0 ≤ W) (hOm : 0 ≤ Om) (hH : 0 ≤ H) (hWx : 0 ≤ Wx)
    (htri : Om ≤ Wx + D3 + A) (hWx_le : Wx ≤ X + Y) (hdiss : (X + Y) * Wx ≤ 2 * (X ^ 2 + Y ^ 2))
    (hd3 : D3 ≤ r_d3 * L ^ (1 / 3 : ℝ) * (X + Y)) (hant : A ≤ len * (X + Y))
    (hint : L * W ≤ c_int * Om ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))
    (htop : H ≤ c_top * (Om + L * Wx)) :
    W ^ 2 ≤ (c_int ^ 2 * c_top * (2 * (1 + r_d3 + len) ^ 2 + 2 * (1 + r_d3 + len))) /
      L ^ (2 / 3 : ℝ) * (X ^ 2 + Y ^ 2) := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL₁
  have hsq_half : ∀ r : ℝ, 0 ≤ r → (r ^ (1 / 2 : ℝ)) ^ 2 = r := fun r hr ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr]; push_cast; norm_num
  have hs1 : L ^ 2 * W ^ 2 ≤ c_int ^ 2 * Om * H := by
    have hs := pow_le_pow_left₀ (mul_nonneg hL.le hW) hint 2
    rwa [mul_pow, mul_pow, mul_pow, hsq_half Om hOm, hsq_half H hH] at hs
  have hstep : L ^ 2 * W ^ 2 ≤ c_int ^ 2 * c_top * (Om ^ 2 + L * Om * Wx) :=
    hs1.trans ((mul_le_mul_of_nonneg_left htop (mul_nonneg (sq_nonneg c_int) hOm)).trans_eq
      (by ring))
  let K := 1 + r_d3 + len
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have h1len : (1 + len) * (X + Y) ≤ (1 + len) * L ^ (1 / 3 : ℝ) * (X + Y) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.one_le_rpow hL₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)) (by linarith : 0 ≤ 1 + len))
      (add_nonneg hX hY)
  have hOm_bd : Om ≤ K * L ^ (1 / 3 : ℝ) * (X + Y) := by dsimp [K]; linarith
  have hOm2 : Om ^ 2 ≤ 2 * K ^ 2 * L ^ (4 / 3 : ℝ) * (X ^ 2 + Y ^ 2) :=
    (sq_le_two_mul_rpow_of_le hOm hL (by norm_num : 2 * (1 / 3 : ℝ) = 2 / 3) hOm_bd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
        (mul_nonneg zero_le_two (sq_nonneg K))) (add_nonneg (sq_nonneg X) (sq_nonneg Y)))
  have hL43 : L * L ^ (1 / 3 : ℝ) = L ^ (4 / 3 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]; norm_num
  have hOmWx : L * Om * Wx ≤ 2 * K * L ^ (4 / 3 : ℝ) * (X ^ 2 + Y ^ 2) := by
    have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOm_bd hL.le) hWx
    have hrew : L * (K * L ^ (1 / 3 : ℝ) * (X + Y)) * Wx =
        K * L ^ (4 / 3 : ℝ) * ((X + Y) * Wx) := by
      calc _ = K * (L * L ^ (1 / 3 : ℝ)) * ((X + Y) * Wx) := by ring
        _ = _ := by rw [hL43]
    exact (hm1.trans_eq hrew).trans ((mul_le_mul_of_nonneg_left hdiss
      (mul_nonneg hK (Real.rpow_pos_of_pos hL _).le)).trans_eq (by ring))
  have hcomb : L ^ 2 * W ^ 2 ≤
      c_int ^ 2 * c_top * (2 * K ^ 2 + 2 * K) * L ^ (4 / 3 : ℝ) * (X ^ 2 + Y ^ 2) :=
    hstep.trans ((mul_le_mul_of_nonneg_left (add_le_add hOm2 hOmWx)
      (mul_nonneg (sq_nonneg c_int) hc_top)).trans_eq (by ring))
  have hL2 : L ^ (4 / 3 : ℝ) * L ^ (2 / 3 : ℝ) = L ^ 2 := by
    rw [← Real.rpow_add hL, show (4 / 3 : ℝ) + 2 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hm := mul_le_mul_of_nonneg_right hcomb (Real.rpow_pos_of_pos hL (2 / 3 : ℝ)).le
  have hm' : L ^ 2 * (W ^ 2 * L ^ (2 / 3 : ℝ)) ≤
      L ^ 2 * (c_int ^ 2 * c_top * (2 * K ^ 2 + 2 * K) * (X ^ 2 + Y ^ 2)) := by
    calc L ^ 2 * (W ^ 2 * L ^ (2 / 3 : ℝ)) = L ^ 2 * W ^ 2 * L ^ (2 / 3 : ℝ) := by ring
      _ ≤ _ := hm
      _ = c_int ^ 2 * c_top * (2 * K ^ 2 + 2 * K) * (L ^ (4 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) *
            (X ^ 2 + Y ^ 2) := by ring
      _ = _ := by rw [hL2]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hL (2 / 3 : ℝ))]
  exact le_of_mul_le_mul_left hm' (sq_pos_of_pos hL)

private lemma norm_wVel_d1_le_add {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖ ≤
      ‖resState lam zHat‖ + ‖zHat‖ := by
  have hdiss := norm_sq_wVel_deriv_beamResolventSol_le hℓ₀ hℓ lam zHat
  have hX := norm_nonneg (resState lam zHat); have hY := norm_nonneg zHat
  exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hX hY)
    (hdiss.trans (by nlinarith [mul_nonneg hX hY]))
private lemma mul_add_norm_wVel_d1_le {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (‖resState lam zHat‖ + ‖zHat‖) * ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖ ≤
      2 * (‖resState lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
  have hdiss := norm_sq_wVel_deriv_beamResolventSol_le hℓ₀ hℓ lam zHat
  have hS := add_nonneg (norm_nonneg (resState lam zHat)) (norm_nonneg zHat)
  have h2W := le_of_pow_le_pow_left₀ two_ne_zero hS
    (by nlinarith [sq_nonneg (‖resState lam zHat‖ - ‖zHat‖)])
  nlinarith [sq_nonneg (‖resState lam zHat‖ - ‖zHat‖), mul_le_mul_of_nonneg_left h2W hS]
private lemma clamped_trace_dissip_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    {E V K : ℝ} (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (hK : 0 ≤ K)
    (hgn : E ≤ ((hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1)) * V *
      ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖)
    (hV : V ≤ K * (‖resState lam zHat‖ + ‖zHat‖)) :
    E ≤ 2 * ((hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1)) * K *
      (‖resState lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
  have hc_fac : 0 ≤ (hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1) :=
    mul_nonneg (sq_nonneg _) (by linarith [sub_pos.mpr hℓ])
  have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hc_fac)
    (norm_nonneg (hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val))
  have hm2 := mul_le_mul_of_nonneg_left (mul_add_norm_wVel_d1_le hℓ₀ hℓ lam zHat)
    (mul_nonneg hc_fac hK)
  have hrew : (hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1) *
        (K * (‖resState lam zHat‖ + ‖zHat‖)) *
        ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖ =
      ((hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1) * K) *
        ((‖resState lam zHat‖ + ‖zHat‖) *
          ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖) := by ring
  exact (hgn.trans (hm1.trans_eq hrew)).trans (hm2.trans_eq (by ring))
private lemma norm_wVel_d2_le_tri {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ‖hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (resW2 lam zHat).val‖ ≤
      |lam| * ‖(resState lam zHat).w‖ + ‖zHat.w‖ := by
  have hR3 := beamResolventSol_R3s_deriv hℓ₀ hℓ lam zHat 2 le_rfl
  have heq : hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (resW2 lam zHat).val =
      (Complex.I * (lam : ℂ)) • hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (resState lam zHat).w.val -
        hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl zHat.w.val := by rw [← hR3]; abel
  rw [heq]; exact (norm_sub_le _ _).trans_eq
    (by rw [norm_imag_mul_smul, ← H2Right.norm_def, ← H2Right.norm_def])
private lemma norm_w_d4_le_tri {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ‖hkIterDerivL (dΩ ℓ₀ ℓ) 4 4 le_rfl (resW4 lam zHat)‖ ≤
      ‖zHat.wVel‖ + |lam| * ‖(resState lam zHat).wVel‖ +
        ‖hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (resW2 lam zHat).val‖ := by
  have hR4 := beamResolventSol_R4s hℓ₀ hℓ lam zHat
  have heq : hkIterDerivL (dΩ ℓ₀ ℓ) 4 4 le_rfl (resW4 lam zHat) =
      (zHat.wVel - (Complex.I * (lam : ℂ)) • (resState lam zHat).wVel) +
        hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (resW2 lam zHat).val := by rw [← hR4]; abel
  rw [heq]; exact (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans_eq (by rw [norm_imag_mul_smul])) le_rfl)
private lemma resW4_bound_of_lower_and_top {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ}
    {j : ℕ} (hj : j ≤ 4) {c_top c_j c_d4 lam α β : ℝ} {zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ}
    (hc_top : 0 ≤ c_top) (hc_j : 0 ≤ c_j) (hlam : 1 ≤ |lam|) (hαβ : α ≤ β)
    (htop : ‖resW4 lam zHat‖ ≤ c_top * (‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) j 4 hj (resW4 lam zHat)‖ +
      ‖hkIterDerivL (dΩ ℓ₀ ℓ) 4 4 le_rfl (resW4 lam zHat)‖))
    (hb_j : ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) j 4 hj (resW4 lam zHat)‖ ≤
      c_j * |lam| ^ α * (‖resState lam zHat‖ + ‖zHat‖))
    (hd4 : ‖hkIterDerivL (dΩ ℓ₀ ℓ) 4 4 le_rfl (resW4 lam zHat)‖ ≤
      c_d4 * |lam| ^ β * (‖resState lam zHat‖ + ‖zHat‖)) :
    ‖resW4 lam zHat‖ ≤ (c_top * (c_j + c_d4)) * |lam| ^ β * (‖resState lam zHat‖ + ‖zHat‖) := by
  have hS := add_nonneg (norm_nonneg (resState lam zHat)) (norm_nonneg zHat)
  have hb_j' := hb_j.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlam hαβ) hc_j) hS)
  exact htop.trans ((mul_le_mul_of_nonneg_left (add_le_add hb_j' hd4) hc_top).trans_eq (by ring))

/-! ### 2. Damped-Segment Energy Estimates (Lemma 5.2) -/

/-- First-derivative estimate `‖w_x‖_{L²(ℓ₀, ℓ)} ≤ (c / |λ|) * (‖z‖_ℋ + ‖ẑ‖_ℋ)` for `λ ≠ 0`. -/
theorem damped_w_deriv_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), lam ≠ 0 → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega) (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.val‖ ≤
        c / |lam| * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by
  refine ⟨1 + hkClampedPoincareConst ℓ₀ ℓ,
    by linarith [hkClampedPoincareConst_pos ℓ₀ ℓ], fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have heq := sub_eq_iff_eq_add'.mp (beamResolventSol_R3s_deriv hℓ₀ hℓ lam zHat 1 (by omega))
  have htri : |lam| * ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resState lam zHat).w.val‖ ≤
      ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖ +
        ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) zHat.w.val‖ := by
    rw [← norm_imag_mul_smul, heq]; exact norm_add_le _ _
  have hWx := norm_wVel_d1_le_add hℓ₀ hℓ lam zHat
  have hwHat : ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) zHat.w.val‖ ≤
      hkClampedPoincareConst ℓ₀ ℓ * ‖zHat‖ :=
    (norm_hkIterDerivL_le _ 1 2 (by omega) zHat.w.val).trans ((norm_val_h2Right_le zHat.w).trans
      (mul_le_mul_of_nonneg_left (norm_w_le zHat) (hkClampedPoincareConst_pos ℓ₀ ℓ).le))
  have hcX := mul_nonneg (hkClampedPoincareConst_pos ℓ₀ ℓ).le (norm_nonneg (resState lam zHat))
  rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hlam), mul_comm]; linarith

/-- Coarse fourth-derivative bound `‖w_xxxx‖_{L²(ℓ₀, ℓ)} ≤ c * |λ| * (‖z‖ + ‖ẑ‖)`. -/
theorem damped_w_d4_coarse_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl (domainW4 z)‖ ≤
        c * |lam| * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by
  refine ⟨2, two_pos, fun lam hlam zHat ↦ ?_⟩
  dsimp only; have hL : 0 ≤ |lam| := by linarith
  have hw_le := mul_le_mul_of_nonneg_left (norm_w_le (resState lam zHat)) hL
  have hwV_le := mul_le_mul_of_nonneg_left (norm_wVel_le (resState lam zHat)) hL
  have hzHat1 := (norm_w_le zHat).trans (le_mul_of_one_le_left (norm_nonneg zHat) hlam)
  have hzHat2 := (norm_wVel_le zHat).trans (le_mul_of_one_le_left (norm_nonneg zHat) hlam)
  have hWxx := norm_wVel_d2_le_tri hℓ₀ hℓ lam zHat
  have hw4 := norm_w_d4_le_tri hℓ₀ hℓ lam zHat
  linarith

private lemma exists_damped_h1_and_h4_coarse_bounds {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ (c₁ c₄ : ℝ), 0 < c₁ ∧ 0 < c₄ ∧
      ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
        ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) 1 4 (by omega) (resW4 lam zHat)‖ ≤
            c₁ * |lam| ^ (-1 : ℝ) * (‖resState lam zHat‖ + ‖zHat‖) ∧
          ‖resW4 lam zHat‖ ≤ c₄ * |lam| ^ (1 : ℝ) * (‖resState lam zHat‖ + ‖zHat‖) := by
  obtain ⟨c_wx, hc_wx, hwx⟩ := damped_w_deriv_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_d4, hc_d4, hd4⟩ := damped_w_d4_coarse_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_top, hc_top, htop⟩ := exists_norm_hkOpen1D_le_lower_add_topDeriv hℓ (by omega : 1 ≤ 4)
  have hlen : 0 < ℓ - ℓ₀ + 1 := by linarith [sub_pos.mpr hℓ]
  have hc₁ : 0 < (ℓ - ℓ₀ + 1) * c_wx := mul_pos hlen hc_wx
  refine ⟨(ℓ - ℓ₀ + 1) * c_wx, c_top * ((ℓ - ℓ₀ + 1) * c_wx + c_d4),
    hc₁, mul_pos hc_top (add_pos hc₁ hc_d4), fun lam hlam zHat ↦ ?_⟩
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  let w₁ := hkLowerOrderLeL (dΩ ℓ₀ ℓ) 1 4 (by omega) (resW4 lam zHat)
  have hw₁_right : hkIterEvalL hℓ zero_lt_one (rightEndpt hℓ) w₁ = 0 := by
    rw [hkIterEvalL_hkLowerOrderLeL hℓ zero_lt_one (by omega : 1 ≤ 4) (rightEndpt hℓ)]
    exact domainW4_eval_right _
  have hw₁_d1 : hkIterDerivL (dΩ ℓ₀ ℓ) 1 1 le_rfl w₁ =
      hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resState lam zHat).w.val := by
    rw [hkIterDerivL_hkLowerOrderLeL _ (le_rfl : 1 ≤ 1) (by omega : 1 ≤ 4),
      ← domainW4_spec (beamResolventSol hℓ₀ hℓ lam zHat),
      hkIterDerivL_hkLowerOrderLeL _ (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)]
  have hb₁ : ‖w₁‖ ≤ (ℓ - ℓ₀ + 1) * c_wx * |lam| ^ (-1 : ℝ) * (‖resState lam zHat‖ + ‖zHat‖) := by
    have hpoinc : ‖w₁‖ ≤
        (ℓ - ℓ₀ + 1) * ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resState lam zHat).w.val‖ := by
      rw [← hw₁_d1]; exact norm_hkOpen1D_one_le_of_eval_right hℓ w₁ hw₁_right
    have h1 := mul_le_mul_of_nonneg_left (hwx lam (abs_pos.mp hL_pos) zHat) hlen.le
    rw [Real.rpow_neg hL_pos.le, Real.rpow_one, ← div_eq_mul_inv]
    exact hpoinc.trans (h1.trans_eq (by ring))
  exact ⟨hb₁, resW4_bound_of_lower_and_top (by omega) hc_top.le hc₁.le hlam (by norm_num)
    (htop (resW4 lam zHat)) hb₁ (by simpa only [Real.rpow_one] using hd4 lam hlam zHat)⟩
private lemma damped_interp_h1_h4_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    {k : ℕ} (hk1 : 1 < k) (hk4 : k < 4) {θ₁ θ₂ γ : ℝ}
    (hθ₁_eq : 1 - ((k : ℝ) - (1 : ℕ)) / ((4 : ℕ) - (1 : ℕ)) = θ₁)
    (hθ₂_eq : ((k : ℝ) - (1 : ℕ)) / ((4 : ℕ) - (1 : ℕ)) = θ₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ : θ₁ + θ₂ = 1) (hγ : (-1 : ℝ) * θ₁ + 1 * θ₂ = γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) k 4 hk4.le (resW4 lam zHat)‖ ≤
        c * |lam| ^ γ * (‖resState lam zHat‖ + ‖zHat‖) := by
  obtain ⟨c₁, c₄, hc₁, hc₄, h14⟩ := exists_damped_h1_and_h4_coarse_bounds hℓ₀ hℓ
  obtain ⟨c_int, hc_int, hint⟩ := interpolation_hkOpen1D_interval hℓ hk1 hk4
  refine ⟨c_int * c₁ ^ θ₁ * c₄ ^ θ₂, mul_pos (mul_pos hc_int (Real.rpow_pos_of_pos hc₁ θ₁))
    (Real.rpow_pos_of_pos hc₄ θ₂), fun lam hlam zHat ↦ ?_⟩
  obtain ⟨hb₁, hb₄⟩ := h14 lam hlam zHat
  have hint_w := hint (resW4 lam zHat); rw [hθ₁_eq, hθ₂_eq] at hint_w
  exact interp_rpow_step (norm_nonneg _) (norm_nonneg _) hc_int.le hc₁.le hc₄.le
    (lt_of_lt_of_le one_pos hlam) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    hθ₁ hθ₂ hθ hint_w hb₁ hb₄ hγ

/-- Damped-segment deflection bound `‖w‖²_{H²_r(ℓ₀, ℓ)} ≤ c / |λ|^{2/3} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)`. -/
theorem damped_w_sq_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).w‖ ^ 2 ≤
        c / |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := damped_interp_h1_h4_bound hℓ₀ hℓ (k := 2) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (-1 : ℝ) * (2 / 3) + 1 * (1 / 3) = -1 / 3)
  refine ⟨2 * K ^ 2, mul_pos two_pos (sq_pos_of_pos hK), fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hw_le : ‖(resState lam zHat).w‖ ≤
      ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) 2 4 (by omega) (resW4 lam zHat)‖ := by
    rw [domainW4_spec, H2Right.norm_def]; exact norm_hkIterDerivL_le _ 2 2 le_rfl _
  exact sq_le_two_div_rpow_of_le (norm_nonneg _) (lt_of_lt_of_le one_pos hlam) (by norm_num)
    (hw_le.trans (hbd lam hlam zHat))

/-- Third-derivative bound `‖w_xxx‖²_{L²(ℓ₀, ℓ)} ≤ c * |λ|^{2/3} * (‖z‖² + ‖ẑ‖²)`. -/
theorem damped_w_d3_sq_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 3 4 (by omega) (domainW4 z)‖ ^ 2 ≤
        c * |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨K, hK, hbd⟩ := damped_interp_h1_h4_bound hℓ₀ hℓ (k := 3) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (-1 : ℝ) * (1 / 3) + 1 * (2 / 3) = 1 / 3)
  refine ⟨2 * K ^ 2, mul_pos two_pos (sq_pos_of_pos hK), fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hd3_le : ‖hkIterDerivL (dΩ ℓ₀ ℓ) 3 4 (by omega) (resW4 lam zHat)‖ ≤
      ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) 3 4 (by omega) (resW4 lam zHat)‖ := by
    rw [← hkIterDerivL_hkLowerOrderLeL _ (le_rfl : 3 ≤ 3) (by omega : 3 ≤ 4)]
    exact norm_hkIterDerivL_le _ 3 3 le_rfl _
  exact sq_le_two_mul_rpow_of_le (norm_nonneg _) (lt_of_lt_of_le one_pos hlam) (by norm_num)
    (hd3_le.trans (hbd lam hlam zHat))
private def dampedOmega1 {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : HkOpen1D (dΩ ℓ₀ ℓ) 1 :=
  hkDerivL (dΩ ℓ₀ ℓ) 1 (resW2 lam zHat).val -
    hkDerivL (dΩ ℓ₀ ℓ) 1 (hkDerivL (dΩ ℓ₀ ℓ) 2 (hkDerivL (dΩ ℓ₀ ℓ) 3 (resW4 lam zHat))) +
    leftAntiderivHkL hℓ 0 ((hkZeroEquivLp (dΩ ℓ₀ ℓ)).symm zHat.wVel)
private def dampedOmega2 {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : HkOpen1D (dΩ ℓ₀ ℓ) 2 :=
  leftAntiderivHkL hℓ 1 ((Complex.I * (lam : ℂ)) •
      hkLowerOrderLeL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val) +
    hkIterEvalL hℓ zero_lt_one (leftEndpt hℓ) (dampedOmega1 lam zHat) •
      hkOfContDiff hℓ 2 (fun _ : ℝ ↦ (1 : ℂ)) contDiff_const
private lemma dampedOmega2_specs {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkValueL (dΩ ℓ₀ ℓ) 2 (dampedOmega2 lam zHat) =
        hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val -
          hkIterDerivL (dΩ ℓ₀ ℓ) 3 4 (by omega) (resW4 lam zHat) +
          hkValueL (dΩ ℓ₀ ℓ) 1 (leftAntiderivHkL hℓ 0 ((hkZeroEquivLp (dΩ ℓ₀ ℓ)).symm zHat.wVel)) ∧
      hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (dampedOmega2 lam zHat) =
        (Complex.I * (lam : ℂ)) • (resState lam zHat).wVel ∧
      hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (dampedOmega2 lam zHat) =
        (Complex.I * (lam : ℂ)) • hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val := by
  have hω₂_deriv : hkDerivL (dΩ ℓ₀ ℓ) 1 (dampedOmega2 lam zHat) =
      (Complex.I * (lam : ℂ)) • hkLowerOrderLeL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val := by
    unfold dampedOmega2
    rw [map_add, hkDerivL_leftAntiderivHkL, map_smul, hkDerivL_const_one, smul_zero, add_zero]
  have hd1_ω₂ : hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (dampedOmega2 lam zHat) =
      (Complex.I * (lam : ℂ)) • (resState lam zHat).wVel := by
    rw [hkIterDerivL_succ_apply, hω₂_deriv, hkIterDerivL_zero, map_smul,
      hkValueL_hkLowerOrderLeL, domainW2_spec]
  have hd2_ω₂ : hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (dampedOmega2 lam zHat) =
      (Complex.I * (lam : ℂ)) • hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val := by
    rw [hkIterDerivL_succ_apply, hω₂_deriv, map_smul, hkIterDerivL_hkLowerOrderLeL]
  have hd1_ω₁ : hkIterDerivL (dΩ ℓ₀ ℓ) 1 1 le_rfl (dampedOmega1 lam zHat) =
      (Complex.I * (lam : ℂ)) • (resState lam zHat).wVel := by
    unfold dampedOmega1; rw [map_add, map_sub]
    have ht3 : hkIterDerivL (dΩ ℓ₀ ℓ) 1 1 le_rfl
        (leftAntiderivHkL hℓ 0 ((hkZeroEquivLp (dΩ ℓ₀ ℓ)).symm zHat.wVel)) = zHat.wVel := by
      rw [hkIterDerivL_succ_apply, hkDerivL_leftAntiderivHkL, hkIterDerivL_zero,
        hkValueL_zero_symm_hkZeroEquivLp]
    rw [ht3]
    change hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (resW2 lam zHat).val -
      hkIterDerivL (dΩ ℓ₀ ℓ) 4 4 le_rfl (resW4 lam zHat) + zHat.wVel = _
    rw [← beamResolventSol_R4s hℓ₀ hℓ lam zHat]; abel
  let d := hkLowerOrderL (dΩ ℓ₀ ℓ) 1 (dampedOmega2 lam zHat) - dampedOmega1 lam zHat
  have hd_left : hkIterEvalL hℓ zero_lt_one (leftEndpt hℓ) d = 0 := by
    have hant0 : hkIterEvalL hℓ (by omega : 0 < 2) (leftEndpt hℓ)
        (leftAntiderivHkL hℓ 1 ((Complex.I * (lam : ℂ)) •
          hkLowerOrderLeL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val)) = 0 :=
      hkIterEvalL_zero_leftAntiderivHkL_left hℓ 1 _
    dsimp only [d]
    rw [map_sub, ← hkLowerOrderLeL_succ_self (dΩ ℓ₀ ℓ) 1,
      hkIterEvalL_hkLowerOrderLeL hℓ zero_lt_one (by omega : 1 ≤ 2) (leftEndpt hℓ)]
    unfold dampedOmega2
    rw [map_add, hant0, zero_add, map_smul, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero,
      smul_eq_mul, mul_one, sub_self]
  have hval_d := norm_hkValueL_le_of_eval_left_eq_zero hℓ le_rfl d hd_left
  rw [show hkIterDerivL (dΩ ℓ₀ ℓ) 1 1 le_rfl d = 0 by
    rw [map_sub, hkIterDerivL_hkLowerOrderL, hd1_ω₂, hd1_ω₁, sub_self],
    norm_zero, mul_zero, norm_le_zero_iff, map_sub, hkValueL_hkLowerOrderL, sub_eq_zero] at hval_d
  refine ⟨?_, hd1_ω₂, hd2_ω₂⟩
  rw [hval_d]; unfold dampedOmega1; rw [map_add, map_sub]; rfl

/-- Damped-segment velocity bound `‖W‖²_{L²(ℓ₀, ℓ)} ≤ c / |λ|^{2/3} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)`. -/
theorem damped_wVel_sq_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel‖ ^ 2 ≤
        c / |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_d3, hc_d3, hd3⟩ := damped_w_d3_sq_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_int, hc_int, hint⟩ :=
    interpolation_hkOpen1D_interval hℓ (j := 0) (k := 1) (m := 2) zero_lt_one one_lt_two
  obtain ⟨c_top, hc_top, htop⟩ := exists_norm_hkOpen1D_le_value_add_topDeriv hℓ 2
  have hc_om := add_pos (add_pos one_pos (Real.sqrt_pos.mpr hc_d3)) (sub_pos.mpr hℓ)
  refine ⟨_, mul_pos (mul_pos (sq_pos_of_pos hc_int) hc_top)
    (add_pos (mul_pos two_pos (sq_pos_of_pos hc_om)) (mul_pos two_pos hc_om)),
    fun lam hlam zHat ↦ ?_⟩
  dsimp only
  obtain ⟨hval_ω₂, hd1_ω₂, hd2_ω₂⟩ := dampedOmega2_specs hℓ₀ hℓ lam zHat
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  have hX := norm_nonneg (resState lam zHat)
  have hY := norm_nonneg zHat
  have hd3_norm := norm_le_sqrt_rpow_of_sq_le hX hY hc_d3.le hL_pos
    (by norm_num : 2 * (1 / 3 : ℝ) = 2 / 3) (hd3 lam hlam zHat)
  have hant_norm : ‖hkValueL (dΩ ℓ₀ ℓ) 1
        (leftAntiderivHkL hℓ 0 ((hkZeroEquivLp (dΩ ℓ₀ ℓ)).symm zHat.wVel))‖ ≤
      (ℓ - ℓ₀) * (‖resState lam zHat‖ + ‖zHat‖) := by
    have hpoinc := norm_hkValueL_le_of_eval_left_eq_zero hℓ le_rfl
      (leftAntiderivHkL hℓ 0 ((hkZeroEquivLp (dΩ ℓ₀ ℓ)).symm zHat.wVel))
      (hkIterEvalL_zero_leftAntiderivHkL_left hℓ 0 _)
    rw [hkIterDerivL_succ_apply, hkDerivL_leftAntiderivHkL, hkIterDerivL_zero,
      hkValueL_zero_symm_hkZeroEquivLp] at hpoinc
    exact hpoinc.trans (mul_le_mul_of_nonneg_left
      ((norm_wVel_le zHat).trans (by linarith)) (sub_pos.mpr hℓ).le)
  have htri : ‖hkValueL (dΩ ℓ₀ ℓ) 2 (dampedOmega2 lam zHat)‖ ≤
      ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖ +
        ‖hkIterDerivL (dΩ ℓ₀ ℓ) 3 4 (by omega) (resW4 lam zHat)‖ +
        ‖hkValueL (dΩ ℓ₀ ℓ) 1
          (leftAntiderivHkL hℓ 0 ((hkZeroEquivLp (dΩ ℓ₀ ℓ)).symm zHat.wVel))‖ := by
    rw [hval_ω₂]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hint_om := hint (dampedOmega2 lam zHat)
  rw [show 1 - ((1 : ℕ) - (0 : ℕ) : ℝ) / ((2 : ℕ) - (0 : ℕ) : ℝ) = 1 / 2 by norm_num,
    show ((1 : ℕ) - (0 : ℕ) : ℝ) / ((2 : ℕ) - (0 : ℕ) : ℝ) = 1 / 2 by norm_num,
    norm_hkLowerOrderLeL_zero_eq] at hint_om
  have hd1_le : |lam| * ‖(resState lam zHat).wVel‖ ≤
      ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) 1 2 (by omega) (dampedOmega2 lam zHat)‖ := by
    rw [← norm_imag_mul_smul, ← hd1_ω₂,
      ← hkIterDerivL_hkLowerOrderLeL _ (le_rfl : 1 ≤ 1) (by omega : 1 ≤ 2)]
    exact norm_hkIterDerivL_le _ 1 1 le_rfl _
  have hom_h2 : ‖dampedOmega2 lam zHat‖ ≤ c_top *
      (‖hkValueL (dΩ ℓ₀ ℓ) 2 (dampedOmega2 lam zHat)‖ +
        |lam| * ‖hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val‖) := by
    simpa only [hd2_ω₂, norm_imag_mul_smul] using htop (dampedOmega2 lam zHat)
  exact omega_interp_algebra hlam (Real.sqrt_nonneg _) hc_top.le (sub_pos.mpr hℓ).le
    hX hY (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    htri (norm_wVel_d1_le_add hℓ₀ hℓ lam zHat) (mul_add_norm_wVel_d1_le hℓ₀ hℓ lam zHat)
    hd3_norm hant_norm (hd1_le.trans hint_om) hom_h2

/-- Combined damped-segment energy bound
`‖w‖²_{H²_r(ℓ₀, ℓ)} + ‖W‖²_{L²(ℓ₀, ℓ)} ≤ c / |λ|^{2/3} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)` (`|λ| ≥ 1`). -/
theorem damped_energy_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).w‖ ^ 2 + ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel‖ ^ 2 ≤
        c / |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c₁, hc₁, hw⟩ := damped_w_sq_resolvent_bound hℓ₀ hℓ
  obtain ⟨c₂, hc₂, hW⟩ := damped_wVel_sq_resolvent_bound hℓ₀ hℓ
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, fun lam hlam zHat ↦ ?_⟩
  dsimp only; rw [add_div, add_mul]
  exact add_le_add (hw lam hlam zHat) (hW lam hlam zHat)

/-- Explicit `L²(ℓ₀, ℓ)` second-derivative form of `damped_energy_resolvent_bound`. -/
theorem damped_w_d2_add_wVel_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.val‖ ^ 2 +
          ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel‖ ^ 2 ≤
        c / |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c, hc, hbd⟩ := damped_energy_resolvent_bound hℓ₀ hℓ
  refine ⟨c, hc, fun lam hlam zHat ↦ ?_⟩
  dsimp only; simpa only [← H2Right.norm_def] using hbd lam hlam zHat

/-! ### 3. Refined Top-Order Estimates and Interface Trace Bounds at `x = ℓ₀` (Lemma 5.3) -/

/-- Pointwise left-interface velocity bound `|W(ℓ₀)|² ≤ c / |λ|^{1/3} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)`. -/
theorem interface_wVel_sq_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖h2RightEvalLeftL hℓ (domainW2 z)‖ ^ 2 ≤
        c / |lam| ^ (1 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_W, hc_W, hW_sq⟩ := damped_wVel_sq_resolvent_bound hℓ₀ hℓ
  have hc_fac : 0 < (hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1) :=
    mul_pos (sq_pos_of_pos (hkGagliardoConst_pos hℓ)) (by linarith [sub_pos.mpr hℓ])
  refine ⟨2 * ((hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1)) * Real.sqrt c_W,
    mul_pos (mul_pos two_pos hc_fac) (Real.sqrt_pos.mpr hc_W), fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  let f₁ := hkLowerOrderLeL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val
  have hf₁_right : hkIterEvalL hℓ zero_lt_one (rightEndpt hℓ) f₁ = 0 := by
    rw [hkIterEvalL_hkLowerOrderLeL hℓ zero_lt_one (by omega : 1 ≤ 2) (rightEndpt hℓ)]
    exact (resW2 lam zHat).eval_right
  have hgn := norm_eval_left_sq_le_of_eval_right_zero hℓ f₁ hf₁_right
  rw [hkIterEvalL_hkLowerOrderLeL hℓ zero_lt_one (by omega : 1 ≤ 2) (leftEndpt hℓ),
    ← h2RightEvalLeftL_apply, hkValueL_hkLowerOrderLeL, domainW2_spec,
    hkIterDerivL_hkLowerOrderLeL _ (le_rfl : 1 ≤ 1) (by omega : 1 ≤ 2)] at hgn
  have hW_norm : ‖(resState lam zHat).wVel‖ ≤
      (Real.sqrt c_W / |lam| ^ (1 / 3 : ℝ)) * (‖resState lam zHat‖ + ‖zHat‖) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
    exact norm_le_sqrt_neg_rpow_of_sq_div (norm_nonneg _) (norm_nonneg _) hc_W.le hL_pos
      (by norm_num) (hW_sq lam hlam zHat)
  exact (clamped_trace_dissip_bound hℓ₀ hℓ lam zHat
    (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hL_pos _).le) hgn hW_norm).trans_eq
    (by ring)

/-- Refined second-derivative velocity bound `‖W_xx‖_{L²(ℓ₀, ℓ)} ≤ c * |λ|^{2/3} * (‖z‖ + ‖ẑ‖)`. -/
theorem damped_wVel_d2_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl (domainW2 z).val‖ ≤
        c * |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by
  obtain ⟨c_w, hc_w, hw_sq⟩ := damped_w_sq_resolvent_bound hℓ₀ hℓ
  refine ⟨Real.sqrt c_w + 1, add_pos (Real.sqrt_pos.mpr hc_w) one_pos, fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hm1 := mul_lam_of_sq_div_two_thirds (norm_nonneg _) (norm_nonneg _) hc_w.le hlam
    (hw_sq lam hlam zHat)
  have hm2 := le_rpow_mul_add_of_le_right (2 / 3 : ℝ) (norm_nonneg (resState lam zHat))
    (norm_nonneg zHat) hlam (by norm_num) (norm_w_le zHat)
  exact (norm_wVel_d2_le_tri hℓ₀ hℓ lam zHat).trans ((add_le_add hm1 hm2).trans_eq (by ring))

/-- Pointwise left-interface slope bound `|W_x(ℓ₀)|² ≤ c * |λ|^{2/3} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)`. -/
theorem interface_wVel_deriv_sq_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖h2RightDerivEvalLeftL hℓ (domainW2 z)‖ ^ 2 ≤
        c * |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_Wxx, hc_Wxx, hWxx⟩ := damped_wVel_d2_resolvent_bound hℓ₀ hℓ
  have hc_fac : 0 < (hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1) :=
    mul_pos (sq_pos_of_pos (hkGagliardoConst_pos hℓ)) (by linarith [sub_pos.mpr hℓ])
  refine ⟨2 * ((hkGagliardoConst ℓ₀ ℓ) ^ 2 * (ℓ - ℓ₀ + 1)) * c_Wxx,
    mul_pos (mul_pos two_pos hc_fac) hc_Wxx, fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  let f₂ := hkDerivL (dΩ ℓ₀ ℓ) 1 (resW2 lam zHat).val
  have hf₂_right : hkIterEvalL hℓ zero_lt_one (rightEndpt hℓ) f₂ = 0 := by
    simpa only [hkIterEvalL_succ_apply] using (resW2 lam zHat).deriv_eval_right
  have hgn := norm_eval_left_sq_le_of_eval_right_zero hℓ f₂ hf₂_right
  rw [show hkIterEvalL hℓ zero_lt_one (leftEndpt hℓ) f₂ = h2RightDerivEvalLeftL hℓ (resW2 lam zHat)
      by rw [h2RightDerivEvalLeftL_apply, hkIterEvalL_succ_apply],
    show hkValueL (dΩ ℓ₀ ℓ) 1 f₂ = hkIterDerivL (dΩ ℓ₀ ℓ) 1 2 (by omega) (resW2 lam zHat).val
      by rw [hkIterDerivL_succ_apply, hkIterDerivL_zero]] at hgn
  change _ ≤ _ * _ * ‖hkIterDerivL (dΩ ℓ₀ ℓ) 2 2 le_rfl (resW2 lam zHat).val‖ at hgn
  rw [mul_right_comm] at hgn
  exact (clamped_trace_dissip_bound hℓ₀ hℓ lam zHat
    (mul_nonneg hc_Wxx.le (Real.rpow_pos_of_pos hL_pos _).le) hgn (hWxx lam hlam zHat)).trans_eq
    (by ring)

/-- Refined fourth-derivative bound `‖w_xxxx‖_{L²(ℓ₀, ℓ)} ≤ c * |λ|^{2/3} * (‖z‖_ℋ + ‖ẑ‖_ℋ)`. -/
theorem damped_w_d4_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl (domainW4 z)‖ ≤
        c * |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by
  obtain ⟨c_W, hc_W, hW_sq⟩ := damped_wVel_sq_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_Wxx, hc_Wxx, hWxx⟩ := damped_wVel_d2_resolvent_bound hℓ₀ hℓ
  refine ⟨Real.sqrt c_W + c_Wxx + 1,
    add_pos (add_pos (Real.sqrt_pos.mpr hc_W) hc_Wxx) one_pos, fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hm1 := mul_lam_of_sq_div_two_thirds (norm_nonneg _) (norm_nonneg _) hc_W.le hlam
    (hW_sq lam hlam zHat)
  have hm2 := hWxx lam hlam zHat
  have hm3 := le_rpow_mul_add_of_le_right (2 / 3 : ℝ) (norm_nonneg (resState lam zHat))
    (norm_nonneg zHat) hlam (by norm_num) (norm_wVel_le zHat)
  exact (norm_w_d4_le_tri hℓ₀ hℓ lam zHat).trans
    ((add_le_add (add_le_add hm3 hm1) hm2).trans_eq (by ring))

private lemma exists_refined_w_d3_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      ‖hkIterDerivL (dΩ ℓ₀ ℓ) 3 4 (by omega) (resW4 lam zHat)‖ ≤
        c * |lam| ^ (1 / 6 : ℝ) * (‖resState lam zHat‖ + ‖zHat‖) := by
  obtain ⟨c_w, hc_w, hw_sq⟩ := damped_w_sq_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_d4, hc_d4, hd4⟩ := damped_w_d4_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_top, hc_top, htop⟩ := exists_norm_hkOpen1D_le_lower_add_topDeriv hℓ (by omega : 2 ≤ 4)
  obtain ⟨c_int, hc_int, hint⟩ :=
    interpolation_hkOpen1D_interval hℓ (j := 2) (k := 3) (m := 4) (by omega) (by omega)
  have hc₂ := mul_pos (hkClampedPoincareConst_pos ℓ₀ ℓ) (Real.sqrt_pos.mpr hc_w)
  have hc₄ := mul_pos hc_top (add_pos hc₂ hc_d4)
  refine ⟨_, mul_pos (mul_pos hc_int (Real.rpow_pos_of_pos hc₂ (1 / 2 : ℝ)))
    (Real.rpow_pos_of_pos hc₄ (1 / 2 : ℝ)), fun lam hlam zHat ↦ ?_⟩
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  have hw_norm := norm_le_sqrt_neg_rpow_of_sq_div (norm_nonneg _) (norm_nonneg _) hc_w.le hL_pos
    (by norm_num : 2 * (-1 / 3 : ℝ) = -(2 / 3 : ℝ)) (hw_sq lam hlam zHat)
  have hb₂ : ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) 2 4 (by omega) (resW4 lam zHat)‖ ≤
      (hkClampedPoincareConst ℓ₀ ℓ * Real.sqrt c_w) * |lam| ^ (-1 / 3 : ℝ) *
        (‖resState lam zHat‖ + ‖zHat‖) := by
    rw [domainW4_spec]
    exact (norm_val_h2Right_le _).trans
      ((mul_le_mul_of_nonneg_left hw_norm (hkClampedPoincareConst_pos ℓ₀ ℓ).le).trans_eq (by ring))
  have hb₄ := resW4_bound_of_lower_and_top (by omega) hc_top.le hc₂.le hlam (by norm_num)
    (htop (resW4 lam zHat)) hb₂ (hd4 lam hlam zHat)
  have hd3_le : ‖hkIterDerivL (dΩ ℓ₀ ℓ) 3 4 (by omega) (resW4 lam zHat)‖ ≤
      ‖hkLowerOrderLeL (dΩ ℓ₀ ℓ) 3 4 (by omega) (resW4 lam zHat)‖ := by
    rw [← hkIterDerivL_hkLowerOrderLeL _ (le_rfl : 3 ≤ 3) (by omega : 3 ≤ 4)]
    exact norm_hkIterDerivL_le _ 3 3 le_rfl _
  have hint_w := hint (resW4 lam zHat)
  rw [show 1 - ((3 : ℕ) - (2 : ℕ) : ℝ) / ((4 : ℕ) - (2 : ℕ) : ℝ) = 1 / 2 by norm_num,
    show ((3 : ℕ) - (2 : ℕ) : ℝ) / ((4 : ℕ) - (2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hint_w
  exact interp_rpow_step (norm_nonneg _) (norm_nonneg _) hc_int.le hc₂.le hc₄.le hL_pos
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num) (by norm_num) (by norm_num)
    (hd3_le.trans hint_w) hb₂ hb₄ (by norm_num : (-1 / 3 : ℝ) * (1 / 2) + (2 / 3) * (1 / 2) = 1 / 6)

/-- Pointwise left-interface bending-moment bound `|w_xx(ℓ₀)|² ≤ c / |λ|^{1/6} * (‖z‖² + ‖ẑ‖²)`. -/
theorem interface_w_d2_sq_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ) (domainW4 z)‖ ^ 2 ≤
        c / |lam| ^ (1 / 6 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_w, hc_w, hw_sq⟩ := damped_w_sq_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_d3, hc_d3, hd3⟩ := exists_refined_w_d3_resolvent_bound hℓ₀ hℓ
  have hc_gn : 0 < (hkGagliardoConst ℓ₀ ℓ) ^ 2 := sq_pos_of_pos (hkGagliardoConst_pos hℓ)
  refine ⟨_, mul_pos (mul_pos (mul_pos two_pos hc_gn) (Real.sqrt_pos.mpr hc_w))
    (add_pos (Real.sqrt_pos.mpr hc_w) hc_d3), fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  have hgn := norm_hkIterEvalL_sq_le_gagliardo hℓ (by omega : 2 + 1 ≤ 4)
    (leftEndpt hℓ) (resW4 lam zHat)
  rw [← hkIterDerivL_hkLowerOrderLeL _ (le_rfl : 2 ≤ 2) (by omega : 2 ≤ 4), domainW4_spec,
    ← H2Right.norm_def] at hgn
  have hw_norm := norm_le_sqrt_neg_rpow_of_sq_div (norm_nonneg _) (norm_nonneg _) hc_w.le hL_pos
    (by norm_num : 2 * (-1 / 3 : ℝ) = -(2 / 3 : ℝ)) (hw_sq lam hlam zHat)
  rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, show -(1 / 6 : ℝ) = -1 / 6 by norm_num]
  exact gagliardo_rpow_prod_bound (norm_nonneg _) (norm_nonneg _) hc_gn.le (Real.sqrt_nonneg _)
    hc_d3.le hlam (norm_nonneg _) (norm_nonneg _) (by norm_num) (by norm_num) hgn hw_norm
    (hd3 lam hlam zHat)

/-- Pointwise left-interface shear-force bound `|w_xxx(ℓ₀)|² ≤ c * |λ|^{5/6} * (‖z‖² + ‖ẑ‖²)`. -/
theorem interface_w_d3_sq_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterEvalL hℓ (by omega : 3 < 4) (leftEndpt hℓ) (domainW4 z)‖ ^ 2 ≤
        c * |lam| ^ (5 / 6 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_d3, hc_d3, hd3⟩ := exists_refined_w_d3_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_d4, hc_d4, hd4⟩ := damped_w_d4_resolvent_bound hℓ₀ hℓ
  have hc_gn : 0 < (hkGagliardoConst ℓ₀ ℓ) ^ 2 := sq_pos_of_pos (hkGagliardoConst_pos hℓ)
  refine ⟨_, mul_pos (mul_pos (mul_pos two_pos hc_gn) hc_d3) (add_pos hc_d3 hc_d4),
    fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hgn := norm_hkIterEvalL_sq_le_gagliardo hℓ (by omega : 3 + 1 ≤ 4)
    (leftEndpt hℓ) (resW4 lam zHat)
  exact gagliardo_rpow_prod_bound (norm_nonneg _) (norm_nonneg _) hc_gn.le hc_d3.le hc_d4.le hlam
    (norm_nonneg _) (norm_nonneg _) (by norm_num) (by norm_num) hgn (hd3 lam hlam zHat)
    (hd4 lam hlam zHat)

/-- Combined transmission-interface trace bounds at `x = ℓ₀` for `|W(ℓ₀)|²`, `|W_x(ℓ₀)|²`,
`|w_xx(ℓ₀)|²`, and `|w_xxx(ℓ₀)|²` with a single constant `c > 0` independent of `λ` and `ẑ`. -/
theorem interface_damped_trace_bounds {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖h2RightEvalLeftL hℓ (domainW2 z)‖ ^ 2 ≤
          c / |lam| ^ (1 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) ∧
        ‖h2RightDerivEvalLeftL hℓ (domainW2 z)‖ ^ 2 ≤
          c * |lam| ^ (2 / 3 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) ∧
        ‖hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ) (domainW4 z)‖ ^ 2 ≤
          c / |lam| ^ (1 / 6 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) ∧
        ‖hkIterEvalL hℓ (by omega : 3 < 4) (leftEndpt hℓ) (domainW4 z)‖ ^ 2 ≤
          c * |lam| ^ (5 / 6 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c₁, hc₁, hp₁⟩ := interface_wVel_sq_bound hℓ₀ hℓ
  obtain ⟨c₂, hc₂, hp₂⟩ := interface_wVel_deriv_sq_bound hℓ₀ hℓ
  obtain ⟨c₃, hc₃, hp₃⟩ := interface_w_d2_sq_bound hℓ₀ hℓ
  obtain ⟨c₄, hc₄, hp₄⟩ := interface_w_d3_sq_bound hℓ₀ hℓ
  refine ⟨c₁ + c₂ + c₃ + c₄, by linarith, fun lam hlam zHat ↦ ?_⟩
  dsimp only
  have hQ : 0 ≤ ‖resState lam zHat‖ ^ 2 + ‖zHat‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  exact ⟨(hp₁ lam hlam zHat).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hL_pos _).le) hQ),
    (hp₂ lam hlam zHat).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hL_pos _).le) hQ),
    (hp₃ lam hlam zHat).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hL_pos _).le) hQ),
    (hp₄ lam hlam zHat).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hL_pos _).le) hQ)⟩

end Papers.arxiv_2212_07110

end

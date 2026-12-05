module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, Yandi Cao, Weidong
   Li, David Gesbert, "A Partial Reciprocity-based Channel Prediction Framework for FDD Massive
   MIMO with High Mobility", arXiv:2202.05564 (v1), https://arxiv.org/abs/2202.05564, DOI:
   https://doi.org/10.1109/TWC.2022.3178499. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05564.RefutedPerformance

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymptotic Performance Refutation, On-Grid Exact Recovery, and Linear-Scale Bounds

Establishes standard-Lean-axiom refutations and repaired linear-scale / on-grid counterparts for
Theorem 2 and Remark 2 in Section 5.1 and Appendices C–D of `arXiv:2202.05564v1`:

1. **Theorem 2** (`\ref{Thereom M}`, Section 5.1 / Appendix C): for any physical UPA with odd
   `N_f ≥ 3` and off-grid single-path delay `τ = 1 / (2 f_Δ)`, the relative projection error and
   `jaddLinearNMSE` are at least `5 / 9` for every DFT column and rotation angle
   (`theorem2_asymptotic_false`, `theorem2_not_tendsto_zero`, `exists_physical_offGrid_channel`),
   whereas on-grid parameters achieve exact recovery (`theorem2_onGrid_exact_recovery`) and
   end-to-end JADD recovery across arbitrary CSI delay `T_d`
   (`theorem2_onGrid_endToEnd_exact_recovery`).
2. **Remark 2** (`\ref{remark M}`, Section 5.1 / Appendix D): the literal dB-vs-linear bound
   fails (`remark2_literal_false`), whereas the exact linear-scale NMSE decomposition and
   two-sided bounds hold (`remark2_linearNMSE_eq`, `remark2_linearNMSE_bounds`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2202_05564

private lemma star_mul_self_eq_ofReal_normSq' (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

private lemma pinv_eq_conjTranspose_of_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {D : Matrix m n ℂ} (hD : Dᴴ * D = 1) : D.pinv = Dᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hD, Matrix.mul_one]
  · rw [hD, Matrix.one_mul]
  · exact Matrix.isHermitian_mul_conjTranspose_self D
  · rw [hD]; exact Matrix.isHermitian_one

/-! ### 3. Theorem 2: Asymptotic Lower-Bound Refutation and On-Grid Exact Recovery -/

private lemma single_col_proj_eq_smul {m : Type*} [Fintype m]
    (D : Matrix m (Fin 1) ℂ) (d : m → ℂ) (hcol : ∀ r : m, D r 0 = d r)
    (hd : ∑ r : m, ‖d r‖ ^ 2 = 1) (h : m → ℂ) :
    (D * D.pinv) *ᵥ h = (star d ⬝ᵥ h) • d := by
  have hD2 : Dᴴ * D = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [Matrix.conjTranspose_apply, hcol, star_mul_self_eq_ofReal_normSq']
    rw [← Complex.ofReal_sum, hd, Complex.ofReal_one]
  have hpinv : D.pinv = Dᴴ := pinv_eq_conjTranspose_of_conjTranspose_mul hD2
  ext r
  rw [hpinv, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hcol,
    Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dotProduct]
  simp only [Matrix.conjTranspose_apply, hcol, Pi.star_apply]
  ring

private lemma single_col_proj_normSq_diff {m : Type*} [Fintype m] (d h : m → ℂ)
    (hd : ∑ r : m, ‖d r‖ ^ 2 = 1) :
    ∑ r : m, ‖h r - ((star d ⬝ᵥ h) • d) r‖ ^ 2 =
      (∑ r : m, ‖h r‖ ^ 2) - ‖star d ⬝ᵥ h‖ ^ 2 := by
  let c : ℂ := star d ⬝ᵥ h
  have hsum_c : ∑ r : m, star (h r) * d r = star c := by
    rw [show c = star d ⬝ᵥ h from rfl, dotProduct, star_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]
  have hsum_d : ∑ r : m, star (d r) * d r = 1 := by
    simp_rw [star_mul_self_eq_ofReal_normSq', ← Complex.ofReal_sum, hd, Complex.ofReal_one]
  have hre_h : ∑ r : m, star (h r) * h r = ((∑ r : m, ‖h r‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [star_mul_self_eq_ofReal_normSq', ← Complex.ofReal_sum]
  have hcalc :
      ((∑ r : m, ‖h r - ((star d ⬝ᵥ h) • d) r‖ ^ 2 : ℝ) : ℂ) =
        (((∑ r : m, ‖h r‖ ^ 2) - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ r : m,
        ((‖h r - ((star d ⬝ᵥ h) • d) r‖ ^ 2 : ℝ) : ℂ) =
          star (h r) * h r - star c * (star (d r) * h r) - c * (star (h r) * d r) +
            (star c * c) * (star (d r) * d r) := fun r ↦ by
      rw [← star_mul_self_eq_ofReal_normSq']
      change star (h r - c * d r) * (h r - c * d r) = _
      rw [star_sub, star_mul']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hre_h, show ∑ r : m, star (d r) * h r = c from rfl, hsum_c, hsum_d, Complex.ofReal_sub,
      ← star_mul_self_eq_ofReal_normSq']
    ring
  exact Complex.ofReal_injective hcalc

private lemma odd_sub_half_geom_bound {N_f : ℕ} (hNf3 : 3 ≤ N_f) (hNfOdd : Odd N_f)
    (kf : Fin N_f) :
    let δ : ℝ := (kf : ℝ) / (N_f : ℝ) - 1 / 2
    let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ))
    ‖∑ n : Fin N_f, z ^ (n : ℕ)‖ ^ 2 ≤ (4 / 9 : ℝ) * (N_f : ℝ) ^ 2 := by
  intro δ z
  have hNf_pos : (0 : ℝ) < N_f := by positivity
  have hNf_ne : (N_f : ℝ) ≠ 0 := hNf_pos.ne'
  have ⟨m, hm⟩ := hNfOdd
  have h2kf_ne : (2 * (kf : ℤ) - (N_f : ℤ)) ≠ 0 := by omega
  have h2kf_ge : (1 : ℝ) ≤ |2 * (kf : ℝ) - (N_f : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |2 * (kf : ℤ) - (N_f : ℤ)| := Int.one_le_abs h2kf_ne
    exact_mod_cast h1
  have h2kf_eq : 2 * (kf : ℝ) - (N_f : ℝ) = 2 * (N_f : ℝ) * δ := by
    dsimp [δ]
    field_simp [hNf_ne]
  have habs_δ_ge : 1 / (2 * (N_f : ℝ)) ≤ |δ| := by
    rw [h2kf_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N_f)] at h2kf_ge
    rw [div_le_iff₀' (by positivity : (0 : ℝ) < 2 * N_f)]
    exact h2kf_ge
  have habs_δ_le : |δ| ≤ 1 / 2 := by
    have hkf0 : (0 : ℝ) ≤ kf := Nat.cast_nonneg _
    have hkf1 : (kf : ℝ) ≤ N_f := by exact_mod_cast kf.isLt.le
    have hdiv0 : (0 : ℝ) ≤ (kf : ℝ) / N_f := div_nonneg hkf0 hNf_pos.le
    have hdiv1 : (kf : ℝ) / N_f ≤ 1 := (div_le_one hNf_pos).mpr hkf1
    rw [abs_le]
    dsimp [δ]
    constructor <;> linarith
  let x : ℝ := Real.pi * |δ|
  let a : ℝ := Real.pi / (2 * (N_f : ℝ))
  have ha_le_x : a ≤ x := by
    dsimp [a, x]
    calc Real.pi / (2 * (N_f : ℝ)) = Real.pi * (1 / (2 * (N_f : ℝ))) := by ring
      _ ≤ Real.pi * |δ| := mul_le_mul_of_nonneg_left habs_δ_ge Real.pi_pos.le
  have hx_le : x ≤ Real.pi / 2 := by
    dsimp [x]
    calc Real.pi * |δ| ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left habs_δ_le Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hsin_mono : Real.sin a ≤ Real.sin x :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, ha0], ha_le_x.trans hx_le⟩
      ⟨by linarith [Real.pi_pos, ha0, ha_le_x], hx_le⟩ ha_le_x
  have hsin_conc : 3 / (2 * (N_f : ℝ)) ≤ Real.sin a := by
    let t : ℝ := 3 / (N_f : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one hNf_pos]
      exact_mod_cast hNf3
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 6) = a := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      dsimp [t, a]
      ring
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := (0 : ℝ)) (y := Real.pi / 6)
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      h1mt ht0 (by ring : (1 - t) + t = 1)
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.sin_zero, Real.sin_pi_div_six, mul_zero,
      zero_add] at hconc
    calc 3 / (2 * (N_f : ℝ)) = t * (1 / 2) := by dsimp [t]; ring
      _ ≤ Real.sin a := hconc
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin x := by
    rcases le_total 0 δ with hδ | hδ
    · have hpiδ0 : 0 ≤ Real.pi * δ := mul_nonneg Real.pi_pos.le hδ
      have hpiδ1 : Real.pi * δ ≤ Real.pi := by
        have h1 : δ ≤ 1 := by
          have := (abs_le.mp habs_δ_le).2
          linarith
        nlinarith [Real.pi_pos]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpiδ0 hpiδ1),
        show x = Real.pi * δ by dsimp [x]; rw [abs_of_nonneg hδ]]
    · have hpiδ0 : 0 ≤ -(Real.pi * δ) := by nlinarith [Real.pi_pos]
      have hpiδ1 : -(Real.pi * δ) ≤ Real.pi := by
        have h1 : -δ ≤ 1 / 2 := by rw [← abs_of_nonpos hδ]; exact habs_δ_le
        nlinarith [Real.pi_pos]
      have hx_eq : x = -(Real.pi * δ) := by dsimp [x]; rw [abs_of_nonpos hδ]; ring
      have hsin_le : Real.sin (Real.pi * δ) ≤ 0 := by
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi hpiδ0 hpiδ1, Real.sin_neg (Real.pi * δ)]
      rw [abs_of_nonpos hsin_le, hx_eq, Real.sin_neg]
  have hNf_sin : (3 / 2 : ℝ) ≤ (N_f : ℝ) * |Real.sin (Real.pi * δ)| := by
    rw [hsin_abs]
    have hle : 3 / (2 * (N_f : ℝ)) ≤ Real.sin x := hsin_conc.trans hsin_mono
    calc (3 / 2 : ℝ) = (N_f : ℝ) * (3 / (2 * (N_f : ℝ))) := by field_simp [hNf_ne]
      _ ≤ (N_f : ℝ) * Real.sin x := mul_le_mul_of_nonneg_left hle hNf_pos.le
  have hNf_sin_sq : (9 / 4 : ℝ) ≤ (N_f : ℝ) ^ 2 * Real.sin (Real.pi * δ) ^ 2 := by
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ ((N_f : ℝ) * |Real.sin (Real.pi * δ)|) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hNf_sin 2
    rw [mul_pow, sq_abs] at hsq
    linarith
  have hzpow : z ^ N_f = -1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : (N_f : ℂ) * (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) =
        ((kf : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) -
          (N_f : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp [δ]
      push_cast
      have hNfc : (N_f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNf_ne
      field_simp [hNfc]
    rw [harg, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I, hNfOdd.neg_one_pow]
    norm_num
  have hgeom : (∑ n : Fin N_f, z ^ (n : ℕ)) * (z - 1) = -2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ z ^ n), geom_sum_mul z N_f, hzpow]
    norm_num
  have hz_norm : ‖z - 1‖ ^ 2 = 4 * Real.sin (Real.pi * δ) ^ 2 := by
    have hz_eq : z = Complex.exp (((2 * (Real.pi * δ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]
      congr 1
      push_cast
      ring
    rw [hz_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcs := Real.cos_sq_add_sin_sq (2 * (Real.pi * δ))
    have hcos2 : Real.cos (2 * (Real.pi * δ)) = 1 - 2 * Real.sin (Real.pi * δ) ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq (Real.pi * δ)]
    nlinarith
  have hprod_norm : ‖∑ n : Fin N_f, z ^ (n : ℕ)‖ ^ 2 * Real.sin (Real.pi * δ) ^ 2 = 1 := by
    have h1 : ‖(∑ n : Fin N_f, z ^ (n : ℕ)) * (z - 1)‖ ^ 2 = 4 := by
      rw [hgeom]
      norm_num
    rw [norm_mul, mul_pow, hz_norm] at h1
    linarith
  have hmul : ‖∑ n : Fin N_f, z ^ (n : ℕ)‖ ^ 2 * (9 / 4 : ℝ) ≤ (N_f : ℝ) ^ 2 := by
    calc ‖∑ n : Fin N_f, z ^ (n : ℕ)‖ ^ 2 * (9 / 4 : ℝ)
        ≤ ‖∑ n : Fin N_f, z ^ (n : ℕ)‖ ^ 2 * ((N_f : ℝ) ^ 2 * Real.sin (Real.pi * δ) ^ 2) :=
          mul_le_mul_of_nonneg_left hNf_sin_sq (sq_nonneg _)
      _ = (‖∑ n : Fin N_f, z ^ (n : ℕ)‖ ^ 2 * Real.sin (Real.pi * δ) ^ 2) * (N_f : ℝ) ^ 2 := by
          ring
      _ = (N_f : ℝ) ^ 2 := by rw [hprod_norm, one_mul]
  linarith

private lemma singlePath_dlChannelVec_eq_smul (arr : UpaArray) (harr : arr.IsPhysical)
    (ch : MultipathChannel 1) (hch : ch.IsPhysical) (t_p : ℝ) :
    let α : ℂ := ch.dlGain 0 *
      Complex.exp (Complex.I * ((-2 * Real.pi * arr.dlCenterFreq * ch.delay 0 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((dopplerShift ch.velocity (ch.speedAngleCos 0)
        arr.dlCenterFreq arr.speedOfLight * t_p : ℝ) : ℂ))
    0 < ‖α‖ ^ 2 ∧
      dlChannelVec arr ch t_p = α • dlAngleDelayAtom arr.numSubcarriers arr.numHoriz
        arr.numVert arr.subcarrierSpacing arr.horizSpacing arr.vertSpacing arr.dlCenterFreq
        arr.speedOfLight (ch.delay 0) (ch.zenith 0) (ch.azimuth 0) ∧
      ∑ r, ‖dlChannelVec arr ch t_p r‖ ^ 2 =
        (arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) * ‖α‖ ^ 2 ∧
      0 < ∑ r, ‖dlChannelVec arr ch t_p r‖ ^ 2 := by
  intro α
  rcases arr.isPhysical_iff.mp harr with ⟨hNf, hNh, hNv, _, _, _, _, _, _⟩
  rcases ch.isPhysical_iff.mp hch with ⟨_, _, _, _, _, hdl⟩
  have hα_norm : ‖α‖ = ‖ch.dlGain 0‖ := by
    dsimp [α]
    rw [norm_mul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  have hα_pos : 0 < ‖α‖ ^ 2 := by
    rw [hα_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hdl 0))
  have h_eq : dlChannelVec arr ch t_p = α • dlAngleDelayAtom arr.numSubcarriers arr.numHoriz
      arr.numVert arr.subcarrierSpacing arr.horizSpacing arr.vertSpacing arr.dlCenterFreq
      arr.speedOfLight (ch.delay 0) (ch.zenith 0) (ch.azimuth 0) := by
    ext r
    simpa [α] using congrFun (dlChannelVec_eq_sum arr ch t_p) r
  have hsum : ∑ r, ‖dlChannelVec arr ch t_p r‖ ^ 2 =
      (arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) * ‖α‖ ^ 2 := by
    have hterm : ∀ r, ‖dlChannelVec arr ch t_p r‖ ^ 2 = ‖α‖ ^ 2 := fun r ↦ by
      rw [h_eq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_dlAngleDelayAtom, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hNf_pos : (0 : ℝ) < arr.numSubcarriers := Nat.cast_pos.mpr hNf
  have hNh_pos : (0 : ℝ) < arr.numHoriz := Nat.cast_pos.mpr hNh
  have hNv_pos : (0 : ℝ) < arr.numVert := Nat.cast_pos.mpr hNv
  exact ⟨hα_pos, h_eq, hsum, by rw [hsum]; positivity⟩

private lemma singlePath_onGrid_eq_mulVec (arr : UpaArray) (harr : arr.IsPhysical)
    (ch : MultipathChannel 1) (hch : ch.IsPhysical) (s : ℝ)
    (k : Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert))
    (hf : ch.delay 0 * arr.subcarrierSpacing = (k.1 : ℝ) / (arr.numSubcarriers : ℝ))
    (hh : arr.horizSpacing * arr.ulCenterFreq / arr.speedOfLight *
      Real.cos (ch.zenith 0) * Real.cos (ch.azimuth 0) = (k.2.1 : ℝ) / (arr.numHoriz : ℝ))
    (hv : arr.vertSpacing * arr.ulCenterFreq / arr.speedOfLight *
      Real.cos (ch.zenith 0) = (k.2.2 : ℝ) / (arr.numVert : ℝ)) :
    let D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ ch.zenith 0) (fun _ ↦ ch.azimuth 0)
    let wD : Fin 1 → Fin 1 → ℝ := fun _ _ ↦
      dopplerShift ch.velocity (ch.speedAngleCos 0) arr.dlCenterFreq arr.speedOfLight
    let a : Fin 1 × Fin 1 → ℂ := fun _ ↦
      ch.dlGain 0 *
        Complex.exp (Complex.I * ((-2 * Real.pi * arr.dlCenterFreq * ch.delay 0 : ℝ) : ℂ)) *
        (Real.sqrt (arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) : ℂ)
    dlChannelVec arr ch s = (D₁ * dlDopplerMatrix 1 1 wD s) *ᵥ a := by
  dsimp only
  rcases arr.isPhysical_iff.mp harr with ⟨hNf, hNh, hNv, _, _, _, _, _, _⟩
  have : NeZero arr.numSubcarriers := ⟨hNf.ne'⟩
  have : NeZero arr.numHoriz := ⟨hNh.ne'⟩
  have : NeZero arr.numVert := ⟨hNv.ne'⟩
  have hsp := singlePath_dlChannelVec_eq_smul arr harr ch hch s
  dsimp only at hsp
  rcases hsp with ⟨_, h_eq, _, _⟩
  have hgrid := onGrid_dlBasisFromUlVec_eq (fD := arr.dlCenterFreq) hf hh hv
  rw [angleDelayMatrix_mulVec_single] at hgrid
  ext r
  rw [h_eq, ← hgrid, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [dlBasisMatrixFromGrid_apply, dlDopplerMatrix_apply, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul, Complex.real_smul]
  ring

/-- Asymptotic refutation of Theorem 2 (`\ref{Thereom M}`, Eq. `\eqref{Theorem M asymptotic}`):
for `P = 1`, `N_s = 1`, `M = 1`, `σ = 0`, ANY physical UPA array with odd `N_f ≥ 3`, ANY
single-path physical channel with off-grid delay `τ = 1 / (2 f_Δ)`, ANY DFT column index `k`, and
ANY rotation angles `(θ_j, φ_j)`, the relative projection error and `jaddLinearNMSE` are bounded
below by `5 / 9`, so no asymptotic limit as `N_t, N_f → ∞` (through odd `N_f`) can converge to `0`.
-/
theorem theorem2_asymptotic_false (arr : UpaArray) (harr : arr.IsPhysical)
    (hNf_ge : 3 ≤ arr.numSubcarriers) (hNf_odd : Odd arr.numSubcarriers)
    (ch : MultipathChannel 1) (hch : ch.IsPhysical)
    (hτ : ch.delay 0 = 1 / (2 * arr.subcarrierSpacing))
    (t_p : ℝ) (k : Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert))
    (θ_j φ_j : ℝ) (wD : Fin 1 → Fin 1 → ℝ)
    (S : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) (hS : S * Sᴴ = 1) :
    let h_tp := dlChannelVec arr ch t_p
    let D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ θ_j) (fun _ ↦ φ_j)
    let E₁ := dlDopplerMatrix 1 1 wD t_p
    0 < ∑ r, ‖h_tp r‖ ^ 2 ∧
      (5 / 9 : ℝ) ≤
        (∑ r, ‖h_tp r - ((D₁ * D₁.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r, ‖h_tp r‖ ^ 2) ∧
      (5 / 9 : ℝ) ≤ jaddLinearNMSE D₁ E₁ S 0 h_tp := by
  dsimp only
  rcases arr.isPhysical_iff.mp harr with ⟨hNf, hNh, hNv, hfΔ, _, _, _, _, _⟩
  have : NeZero arr.numSubcarriers := ⟨hNf.ne'⟩
  have : NeZero arr.numHoriz := ⟨hNh.ne'⟩
  have : NeZero arr.numVert := ⟨hNv.ne'⟩
  have hNf_pos : (0 : ℝ) < arr.numSubcarriers := Nat.cast_pos.mpr hNf
  have hNh_pos : (0 : ℝ) < arr.numHoriz := Nat.cast_pos.mpr hNh
  have hNv_pos : (0 : ℝ) < arr.numVert := Nat.cast_pos.mpr hNv
  set h_tp := dlChannelVec arr ch t_p
  set d := dlBasisFromUlVec arr.numSubcarriers arr.numHoriz arr.numVert
    arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
    θ_j φ_j (angleDelayCol arr.numSubcarriers arr.numHoriz arr.numVert k)
  set D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
    arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
    (fun _ ↦ k) (fun _ ↦ θ_j) (fun _ ↦ φ_j)
  let α : ℂ := ch.dlGain 0 *
    Complex.exp (Complex.I * ((-2 * Real.pi * arr.dlCenterFreq * ch.delay 0 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((dopplerShift ch.velocity (ch.speedAngleCos 0)
      arr.dlCenterFreq arr.speedOfLight * t_p : ℝ) : ℂ))
  have hsp := singlePath_dlChannelVec_eq_smul arr harr ch hch t_p
  dsimp only at hsp
  change 0 < ‖α‖ ^ 2 ∧
      h_tp = α • dlAngleDelayAtom arr.numSubcarriers arr.numHoriz arr.numVert
        arr.subcarrierSpacing arr.horizSpacing arr.vertSpacing arr.dlCenterFreq
        arr.speedOfLight (ch.delay 0) (ch.zenith 0) (ch.azimuth 0) ∧
      ∑ r, ‖h_tp r‖ ^ 2 = (arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) * ‖α‖ ^ 2 ∧
      0 < ∑ r, ‖h_tp r‖ ^ 2 at hsp
  rcases hsp with ⟨_, h_tp_eq, h_tp_normSq, hnorm_pos⟩
  have hd_norm : ∑ r, ‖d r‖ ^ 2 = 1 :=
    unit_norm_dlBasisFromUlVec arr.numSubcarriers arr.numHoriz arr.numVert
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      θ_j φ_j k
  have hD1_col : ∀ r, D₁ r 0 = d r := fun _ ↦ by
    simp only [D₁, dlBasisMatrixFromGrid_apply, d]
  have hD1_cols : ∀ j : Fin 1, ∑ r, ‖D₁ r j‖ ^ 2 = 1 :=
    dlBasisMatrixFromGrid_sum_normSq_col arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ θ_j) (fun _ ↦ φ_j)
  let s : Fin arr.numHoriz × Fin arr.numVert → ℂ := fun ij ↦
    (horizRotMatrix arr.numHoriz arr.horizSpacing arr.ulCenterFreq arr.dlCenterFreq
        arr.speedOfLight θ_j φ_j ij.1 ij.1 *
      (Matrix.unitaryDFT1D arr.numHoriz)ᴴ ij.1 k.2.1) *
    (vertRotMatrix arr.numVert arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq
        arr.speedOfLight θ_j ij.2 ij.2 *
      (Matrix.unitaryDFT1D arr.numVert)ᴴ ij.2 k.2.2)
  have hs_norm : ∀ ij, ‖s ij‖ =
      (Real.sqrt (arr.numHoriz : ℝ))⁻¹ * (Real.sqrt (arr.numVert : ℝ))⁻¹ := fun ij ↦ by
    dsimp [s]
    simp only [horizRotMatrix_apply, vertRotMatrix_apply, ↓reduceIte, Matrix.unitaryDFT1D_apply,
      norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
      one_mul]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((k.2.1 : ℕ) : ℂ) * ((ij.1 : ℕ) : ℂ) /
        (arr.numHoriz : ℂ)) =
        ((-(2 * Real.pi * (k.2.1 : ℝ) * (ij.1 : ℝ) / (arr.numHoriz : ℝ)) : ℝ) : ℂ) *
          Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show -(2 * (Real.pi : ℂ) * Complex.I * ((k.2.2 : ℕ) : ℂ) * ((ij.2 : ℕ) : ℂ) /
        (arr.numVert : ℂ)) =
        ((-(2 * Real.pi * (k.2.2 : ℝ) * (ij.2 : ℝ) / (arr.numVert : ℝ)) : ℝ) : ℂ) *
          Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let δ : ℝ := (k.1 : ℝ) / (arr.numSubcarriers : ℝ) - 1 / 2
  let z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ))
  let Tf : ℂ := ∑ n : Fin arr.numSubcarriers, z ^ (n : ℕ)
  let Ts : ℂ := ∑ ij : Fin arr.numHoriz × Fin arr.numVert,
    star (s ij) * steerVec arr.numHoriz arr.numVert arr.horizSpacing arr.vertSpacing
      arr.dlCenterFreq arr.speedOfLight (ch.zenith 0) (ch.azimuth 0) ij
  have hdot_eq : star d ⬝ᵥ h_tp = α * (Real.sqrt (arr.numSubcarriers : ℝ) : ℂ)⁻¹ * Tf * Ts := by
    rw [dotProduct, Fintype.sum_prod_type]
    have hterm : ∀ nf : Fin arr.numSubcarriers, ∀ ij : Fin arr.numHoriz × Fin arr.numVert,
        star (d (nf, ij)) * h_tp (nf, ij) =
          (α * (Real.sqrt (arr.numSubcarriers : ℝ) : ℂ)⁻¹ * z ^ (nf : ℕ)) *
            (star (s ij) * steerVec arr.numHoriz arr.numVert arr.horizSpacing arr.vertSpacing
              arr.dlCenterFreq arr.speedOfLight (ch.zenith 0) (ch.azimuth 0) ij) := by
      intro nf ij
      have hd_eq : d (nf, ij) = Matrix.unitaryDFT1D arr.numSubcarriers nf k.1 * s ij :=
        dlBasisFromUlVec_col_apply arr.numSubcarriers arr.numHoriz arr.numVert
          arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
          θ_j φ_j k (nf, ij)
      rw [hd_eq, h_tp_eq, Pi.smul_apply, smul_eq_mul, dlAngleDelayAtom_apply, delayVec_apply,
        star_mul']
      have hfreq :
          star (Matrix.unitaryDFT1D arr.numSubcarriers nf k.1) *
            Complex.exp (Complex.I *
              ((-2 * Real.pi * ch.delay 0 * (nf : ℝ) * arr.subcarrierSpacing : ℝ) : ℂ)) =
            (Real.sqrt (arr.numSubcarriers : ℝ) : ℂ)⁻¹ * z ^ (nf : ℕ) := by
        rw [Matrix.unitaryDFT1D_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
          ← Complex.exp_conj, mul_assoc, ← Complex.exp_add]
        congr 1
        dsimp [z]
        rw [← Complex.exp_nat_mul]
        congr 1
        have hτ_mul : (-2 * Real.pi * ch.delay 0 * (nf : ℝ) * arr.subcarrierSpacing : ℝ) =
            -(Real.pi * (nf : ℝ)) := by
          rw [hτ]
          field_simp [hfΔ.ne']
        rw [hτ_mul]
        simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast]
        dsimp [δ]
        push_cast
        have hNfc : (arr.numSubcarriers : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNf_pos.ne'
        field_simp [hNfc]
        ring
      calc star (Matrix.unitaryDFT1D arr.numSubcarriers nf k.1) * star (s ij) *
            (α * (Complex.exp (Complex.I *
              ((-2 * Real.pi * ch.delay 0 * (nf : ℝ) * arr.subcarrierSpacing : ℝ) : ℂ)) *
              steerVec arr.numHoriz arr.numVert arr.horizSpacing arr.vertSpacing
                arr.dlCenterFreq arr.speedOfLight (ch.zenith 0) (ch.azimuth 0) ij))
          = α * (star (Matrix.unitaryDFT1D arr.numSubcarriers nf k.1) *
              Complex.exp (Complex.I *
                ((-2 * Real.pi * ch.delay 0 * (nf : ℝ) * arr.subcarrierSpacing : ℝ) : ℂ))) *
              (star (s ij) * steerVec arr.numHoriz arr.numVert arr.horizSpacing arr.vertSpacing
                arr.dlCenterFreq arr.speedOfLight (ch.zenith 0) (ch.azimuth 0) ij) := by
              ring
        _ = (α * (Real.sqrt (arr.numSubcarriers : ℝ) : ℂ)⁻¹ * z ^ (nf : ℕ)) *
              (star (s ij) * steerVec arr.numHoriz arr.numVert arr.horizSpacing arr.vertSpacing
                arr.dlCenterFreq arr.speedOfLight (ch.zenith 0) (ch.azimuth 0) ij) := by
              rw [hfreq]; ring
    have hsum1 :
        ∑ nf : Fin arr.numSubcarriers, ∑ ij : Fin arr.numHoriz × Fin arr.numVert,
            star (d (nf, ij)) * h_tp (nf, ij) =
          ∑ nf : Fin arr.numSubcarriers,
            (α * (Real.sqrt (arr.numSubcarriers : ℝ) : ℂ)⁻¹ * z ^ (nf : ℕ)) * Ts := by
      refine Finset.sum_congr rfl fun nf _ ↦ ?_
      dsimp [Ts]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ij _ ↦ hterm nf ij
    simp_rw [Pi.star_apply]
    rw [hsum1, ← Finset.sum_mul, ← Finset.mul_sum]
  have hTs_sq : ‖Ts‖ ^ 2 ≤ (arr.numHoriz * arr.numVert : ℝ) := by
    have hnorm_le : ‖Ts‖ ≤ (arr.numHoriz * arr.numVert : ℝ) *
        ((Real.sqrt (arr.numHoriz : ℝ))⁻¹ * (Real.sqrt (arr.numVert : ℝ))⁻¹) := by
      calc ‖Ts‖
          ≤ ∑ ij : Fin arr.numHoriz × Fin arr.numVert,
              ‖star (s ij) * steerVec arr.numHoriz arr.numVert arr.horizSpacing arr.vertSpacing
                arr.dlCenterFreq arr.speedOfLight (ch.zenith 0) (ch.azimuth 0) ij‖ :=
            norm_sum_le _ _
        _ = ∑ _ij : Fin arr.numHoriz × Fin arr.numVert,
              ((Real.sqrt (arr.numHoriz : ℝ))⁻¹ * (Real.sqrt (arr.numVert : ℝ))⁻¹) := by
            refine Finset.sum_congr rfl fun ij _ ↦ ?_
            rw [norm_mul, norm_star, hs_norm ij, norm_steerVec, mul_one]
        _ = (arr.numHoriz * arr.numVert : ℝ) *
              ((Real.sqrt (arr.numHoriz : ℝ))⁻¹ * (Real.sqrt (arr.numVert : ℝ))⁻¹) := by
            simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    simp only [mul_pow, inv_pow, Real.sq_sqrt hNh_pos.le, Real.sq_sqrt hNv_pos.le] at hsq
    calc ‖Ts‖ ^ 2
        ≤ (arr.numHoriz : ℝ) ^ 2 * (arr.numVert : ℝ) ^ 2 *
            ((arr.numHoriz : ℝ)⁻¹ * (arr.numVert : ℝ)⁻¹) := hsq
      _ = (arr.numHoriz * arr.numVert : ℝ) := by
          field_simp [hNh_pos.ne', hNv_pos.ne']
  have hTf_sq : ‖Tf‖ ^ 2 ≤ (4 / 9 : ℝ) * (arr.numSubcarriers : ℝ) ^ 2 :=
    odd_sub_half_geom_bound hNf_ge hNf_odd k.1
  have hdot_sq : ‖star d ⬝ᵥ h_tp‖ ^ 2 ≤ (4 / 9 : ℝ) * ∑ r, ‖h_tp r‖ ^ 2 := by
    have hinv_sq : ‖(Real.sqrt (arr.numSubcarriers : ℝ) : ℂ)⁻¹‖ ^ 2 =
        (arr.numSubcarriers : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hNf_pos.le]
    rw [hdot_eq, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, hinv_sq, h_tp_normSq]
    have hprod1 : ‖α‖ ^ 2 * (arr.numSubcarriers : ℝ)⁻¹ * ‖Tf‖ ^ 2 ≤
        ‖α‖ ^ 2 * (arr.numSubcarriers : ℝ)⁻¹ * ((4 / 9 : ℝ) * (arr.numSubcarriers : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hTf_sq (by positivity)
    have hprod2 : ‖α‖ ^ 2 * (arr.numSubcarriers : ℝ)⁻¹ * ‖Tf‖ ^ 2 * ‖Ts‖ ^ 2 ≤
        ‖α‖ ^ 2 * (arr.numSubcarriers : ℝ)⁻¹ * ((4 / 9 : ℝ) * (arr.numSubcarriers : ℝ) ^ 2) *
          (arr.numHoriz * arr.numVert : ℝ) :=
      mul_le_mul hprod1 hTs_sq (sq_nonneg _) (by positivity)
    calc ‖α‖ ^ 2 * (arr.numSubcarriers : ℝ)⁻¹ * ‖Tf‖ ^ 2 * ‖Ts‖ ^ 2
        ≤ ‖α‖ ^ 2 * (arr.numSubcarriers : ℝ)⁻¹ * ((4 / 9 : ℝ) * (arr.numSubcarriers : ℝ) ^ 2) *
            (arr.numHoriz * arr.numVert : ℝ) := hprod2
      _ = (4 / 9 : ℝ) * ((arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) * ‖α‖ ^ 2) := by
          field_simp [hNf_pos.ne']
  have hdiff_eq :
      ∑ r, ‖h_tp r - ((D₁ * D₁.pinv) *ᵥ h_tp) r‖ ^ 2 =
        (∑ r, ‖h_tp r‖ ^ 2) - ‖star d ⬝ᵥ h_tp‖ ^ 2 := by
    rw [single_col_proj_eq_smul D₁ d hD1_col hd_norm h_tp]
    exact single_col_proj_normSq_diff d h_tp hd_norm
  have hrel : (5 / 9 : ℝ) ≤
      (∑ r, ‖h_tp r - ((D₁ * D₁.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r, ‖h_tp r‖ ^ 2) := by
    rw [hdiff_eq, le_div_iff₀ hnorm_pos]
    linarith
  have hnmse : jaddLinearNMSE D₁ (dlDopplerMatrix 1 1 wD t_p) S 0 h_tp =
      (∑ r, ‖h_tp r - ((D₁ * D₁.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r, ‖h_tp r‖ ^ 2) := by
    rw [jaddLinearNMSE_eq_add Nat.one_pos D₁ hD1_cols wD t_p S hS 0 h_tp]
    simp
  refine ⟨hnorm_pos, hrel, ?_⟩
  rw [hnmse]
  exact hrel

/-- Limit negation for Theorem 2 (`\ref{Thereom M}`, Eq. `\eqref{Theorem M asymptotic}`): for
any physical array parameters `(f_Δ, f^u, f^d, l_h, l_v, c)`, any sequences of UPA sizes with
`N_f(n) = 2 n + 3 → ∞` and `N_h(n), N_v(n) ≥ 1`, any single-path physical channel with off-grid
delay `τ = 1 / (2 f_Δ)`, and any sequence of DFT column selections, rotation angles, and unitary
pilot matrices, the JADD linear NMSE never converges to `0` as `n → ∞` (and is nonzero for every
`n`). -/
theorem theorem2_not_tendsto_zero {fΔ fU fD lh lv c : ℝ}
    (hfΔ : 0 < fΔ) (hfU : 0 < fU) (hfD : 0 < fD) (hlh : 0 < lh) (hlv : 0 < lv) (hc : 0 < c)
    (N_h N_v : ℕ → ℕ) (hNh : ∀ n, 0 < N_h n) (hNv : ∀ n, 0 < N_v n)
    (ch : MultipathChannel 1) (hch : ch.IsPhysical)
    (hτ : ch.delay 0 = 1 / (2 * fΔ)) (t_p : ℝ)
    (k : ∀ n : ℕ, Fin (2 * n + 3) × (Fin (N_h n) × Fin (N_v n)))
    (θ φ : ℕ → ℝ) (wD : ℕ → Fin 1 → Fin 1 → ℝ)
    (S : ℕ → Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) (hS : ∀ n, S n * (S n)ᴴ = 1) :
    let arr : ℕ → UpaArray := fun n ↦
      ⟨2 * n + 3, N_h n, N_v n, fΔ, fU, fD, lh, lv, c⟩
    let err : ℕ → ℝ := fun n ↦
      jaddLinearNMSE
        (dlBasisMatrixFromGrid (2 * n + 3) (N_h n) (N_v n) 1 lh lv fU fD c
          (fun _ ↦ k n) (fun _ ↦ θ n) (fun _ ↦ φ n))
        (dlDopplerMatrix 1 1 (wD n) t_p) (S n) 0 (dlChannelVec (arr n) ch t_p)
    (∀ n : ℕ, (arr n).IsPhysical ∧ err n ≠ 0) ∧
      ¬ Filter.Tendsto err Filter.atTop (nhds 0) := by
  intro arr err
  have hphys : ∀ n : ℕ, (arr n).IsPhysical := fun n ↦
    (UpaArray.isPhysical_iff (arr n)).mpr
      ⟨by dsimp [arr]; omega, hNh n, hNv n, hfΔ, hfU, hfD, hlh, hlv, hc⟩
  have hbound : ∀ n : ℕ, (5 / 9 : ℝ) ≤ err n := fun n ↦
    (theorem2_asymptotic_false (arr n) (hphys n) (by dsimp [arr]; omega)
      ⟨n + 1, by dsimp [arr]; omega⟩ ch hch hτ t_p (k n) (θ n) (φ n) (wD n) (S n) (hS n)).2.2
  refine ⟨fun n ↦ ⟨hphys n, ?_⟩, ?_⟩
  · have hn := hbound n
    linarith
  · intro hlim
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop'.mp hlim) (Set.Iio (5 / 9 : ℝ))
      (isOpen_Iio.mem_nhds (by norm_num))
    have hlt : err N < 5 / 9 := hN N le_rfl
    have hge : (5 / 9 : ℝ) ≤ err N := hbound N
    linarith

/-- Concrete physical single-path off-grid channel witness for `theorem2_not_tendsto_zero`. -/
theorem exists_physical_offGrid_channel {fΔ : ℝ} (hfΔ : 0 < fΔ) :
    ∃ ch : MultipathChannel 1, ch.IsPhysical ∧ ch.delay 0 = 1 / (2 * fΔ) := by
  let ch : MultipathChannel 1 := {
    ulGain := fun _ ↦ 1, dlGain := fun _ ↦ 1, zenith := fun _ ↦ Real.pi / 4,
    azimuth := fun _ ↦ Real.pi / 6, delay := fun _ ↦ 1 / (2 * fΔ),
    speedAngleCos := fun _ ↦ 1, velocity := 100
  }
  refine ⟨ch, ?_, rfl⟩
  rw [MultipathChannel.isPhysical_iff]
  exact ⟨Nat.one_pos, by norm_num, fun _ ↦ (div_pos one_pos (by positivity)).le,
    fun _ ↦ by norm_num, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero⟩

/-- On-grid exact recovery for Theorem 2 (`\ref{Thereom M}`): when the single-path parameters
`(τ, θ, φ)` lie on DFT grid bin `k = (k_f, (k_h, k_v))`, `N_s = 1`, `M = 1`, and `σ = 0`, the
projected channel recovers `h^d` with zero error for all `N_f, N_h, N_v ≥ 1`. -/
theorem theorem2_onGrid_exact_recovery (arr : UpaArray) (harr : arr.IsPhysical)
    (ch : MultipathChannel 1) (hch : ch.IsPhysical) (t_p : ℝ)
    (k : Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert))
    (hf : ch.delay 0 * arr.subcarrierSpacing = (k.1 : ℝ) / (arr.numSubcarriers : ℝ))
    (hh : arr.horizSpacing * arr.ulCenterFreq / arr.speedOfLight *
      Real.cos (ch.zenith 0) * Real.cos (ch.azimuth 0) = (k.2.1 : ℝ) / (arr.numHoriz : ℝ))
    (hv : arr.vertSpacing * arr.ulCenterFreq / arr.speedOfLight *
      Real.cos (ch.zenith 0) = (k.2.2 : ℝ) / (arr.numVert : ℝ))
    (wD : Fin 1 → Fin 1 → ℝ)
    (S : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) (hS : S * Sᴴ = 1) :
    let h_tp := dlChannelVec arr ch t_p
    let D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ ch.zenith 0) (fun _ ↦ ch.azimuth 0)
    let E₁ := dlDopplerMatrix 1 1 wD t_p
    0 < ∑ r, ‖h_tp r‖ ^ 2 ∧
      h_tp - (D₁ * D₁.pinv) *ᵥ h_tp = 0 ∧
      (∑ r, ‖h_tp r - ((D₁ * D₁.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r, ‖h_tp r‖ ^ 2) = 0 ∧
      jaddLinearNMSE D₁ E₁ S 0 h_tp = 0 := by
  dsimp only
  rcases arr.isPhysical_iff.mp harr with ⟨hNf, hNh, hNv, _, _, _, _, _, _⟩
  have : NeZero arr.numSubcarriers := ⟨hNf.ne'⟩
  have : NeZero arr.numHoriz := ⟨hNh.ne'⟩
  have : NeZero arr.numVert := ⟨hNv.ne'⟩
  set h_tp := dlChannelVec arr ch t_p
  set D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
    arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
    (fun _ ↦ k) (fun _ ↦ ch.zenith 0) (fun _ ↦ ch.azimuth 0)
  let α : ℂ := ch.dlGain 0 *
    Complex.exp (Complex.I * ((-2 * Real.pi * arr.dlCenterFreq * ch.delay 0 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((dopplerShift ch.velocity (ch.speedAngleCos 0)
      arr.dlCenterFreq arr.speedOfLight * t_p : ℝ) : ℂ))
  have hsp := singlePath_dlChannelVec_eq_smul arr harr ch hch t_p
  dsimp only at hsp
  change 0 < ‖α‖ ^ 2 ∧
      h_tp = α • dlAngleDelayAtom arr.numSubcarriers arr.numHoriz arr.numVert
        arr.subcarrierSpacing arr.horizSpacing arr.vertSpacing arr.dlCenterFreq
        arr.speedOfLight (ch.delay 0) (ch.zenith 0) (ch.azimuth 0) ∧
      ∑ r, ‖h_tp r‖ ^ 2 = (arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) * ‖α‖ ^ 2 ∧
      0 < ∑ r, ‖h_tp r‖ ^ 2 at hsp
  rcases hsp with ⟨_, h_tp_eq, _, hnorm_pos⟩
  have hgrid := onGrid_dlBasisFromUlVec_eq (fD := arr.dlCenterFreq) hf hh hv
  rw [angleDelayMatrix_mulVec_single] at hgrid
  set d := dlBasisFromUlVec arr.numSubcarriers arr.numHoriz arr.numVert
    arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
    (ch.zenith 0) (ch.azimuth 0) (angleDelayCol arr.numSubcarriers arr.numHoriz arr.numVert k)
  have h_tp_smul : h_tp = (α * (Real.sqrt (arr.numSubcarriers * arr.numHoriz *
      arr.numVert : ℝ) : ℂ)) • d := by
    rw [h_tp_eq, ← hgrid]
    ext r
    simp [Complex.real_smul, d]
    ring
  have h_tp_mulVec : h_tp = D₁ *ᵥ (fun _ : Fin 1 ↦
      α * (Real.sqrt (arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) : ℂ)) := by
    ext r
    rw [h_tp_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp only [D₁, dlBasisMatrixFromGrid_apply, d, Pi.smul_apply, smul_eq_mul]
    ring
  have hproj : (D₁ * D₁.pinv) *ᵥ h_tp = h_tp := by
    conv_lhs => rw [h_tp_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.mul_pinv_mul_self, ← h_tp_mulVec]
  have hsub0 : h_tp - (D₁ * D₁.pinv) *ᵥ h_tp = 0 := by rw [hproj, sub_self]
  have hrel0 :
      (∑ r, ‖h_tp r - ((D₁ * D₁.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r, ‖h_tp r‖ ^ 2) = 0 := by
    simp [hproj]
  have hD1_cols : ∀ j : Fin 1, ∑ r, ‖D₁ r j‖ ^ 2 = 1 :=
    dlBasisMatrixFromGrid_sum_normSq_col arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ ch.zenith 0) (fun _ ↦ ch.azimuth 0)
  have hnmse0 : jaddLinearNMSE D₁ (dlDopplerMatrix 1 1 wD t_p) S 0 h_tp = 0 := by
    rw [jaddLinearNMSE_eq_add Nat.one_pos D₁ hD1_cols wD t_p S hS 0 h_tp, hrel0]
    simp
  exact ⟨hnorm_pos, hsub0, hrel0, hnmse0⟩

/-- End-to-end on-grid exact recovery for Theorem 2 (`\ref{Thereom M}`) across arbitrary CSI
delay `T_d`: for a physical UPA and single-path physical channel whose delay and angles lie on
DFT grid bin `k`, setting `D₁` to the single rotated DFT column at `(k, θ₀, φ₀)`, `M = 1`,
`wD _ _ = ω^d`, and `σ = 0`, noiseless JADD amplitude estimation at pilot time `t` predicts
`h^d(t + T_d)` with zero error (`(D₁ * E(t + T_d)) *ᵥ â^d = h^d(t + T_d)` and
`jaddLinearNMSE = 0`) for every `T_d : ℝ`. -/
theorem theorem2_onGrid_endToEnd_exact_recovery (arr : UpaArray) (harr : arr.IsPhysical)
    (ch : MultipathChannel 1) (hch : ch.IsPhysical) (t T_d : ℝ)
    (k : Fin arr.numSubcarriers × (Fin arr.numHoriz × Fin arr.numVert))
    (hf : ch.delay 0 * arr.subcarrierSpacing = (k.1 : ℝ) / (arr.numSubcarriers : ℝ))
    (hh : arr.horizSpacing * arr.ulCenterFreq / arr.speedOfLight *
      Real.cos (ch.zenith 0) * Real.cos (ch.azimuth 0) = (k.2.1 : ℝ) / (arr.numHoriz : ℝ))
    (hv : arr.vertSpacing * arr.ulCenterFreq / arr.speedOfLight *
      Real.cos (ch.zenith 0) = (k.2.2 : ℝ) / (arr.numVert : ℝ))
    (S : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) (hS : S * Sᴴ = 1) :
    let h_t := dlChannelVec arr ch t
    let h_tp := dlChannelVec arr ch (t + T_d)
    let D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ ch.zenith 0) (fun _ ↦ ch.azimuth 0)
    let wD : Fin 1 → Fin 1 → ℝ := fun _ _ ↦
      dopplerShift ch.velocity (ch.speedAngleCos 0) arr.dlCenterFreq arr.speedOfLight
    let E_t := dlDopplerMatrix 1 1 wD t
    let E_tp := dlDopplerMatrix 1 1 wD (t + T_d)
    let y := (Sᵀ * (D₁ * E_t).pinv) *ᵥ h_t
    0 < ∑ r, ‖h_tp r‖ ^ 2 ∧
      (D₁ * E_tp) *ᵥ dlAmplitudeEstimate S E_t y = h_tp ∧
      jaddLinearNMSE D₁ E_tp S 0 h_tp = 0 := by
  dsimp only
  rcases arr.isPhysical_iff.mp harr with ⟨hNf, hNh, hNv, _, _, _, _, _, _⟩
  have : NeZero arr.numSubcarriers := ⟨hNf.ne'⟩
  have : NeZero arr.numHoriz := ⟨hNh.ne'⟩
  have : NeZero arr.numVert := ⟨hNv.ne'⟩
  set D₁ := dlBasisMatrixFromGrid arr.numSubcarriers arr.numHoriz arr.numVert 1
    arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
    (fun _ ↦ k) (fun _ ↦ ch.zenith 0) (fun _ ↦ ch.azimuth 0)
  let wD : Fin 1 → Fin 1 → ℝ := fun _ _ ↦
    dopplerShift ch.velocity (ch.speedAngleCos 0) arr.dlCenterFreq arr.speedOfLight
  let a : Fin 1 × Fin 1 → ℂ := fun _ ↦
    ch.dlGain 0 *
      Complex.exp (Complex.I * ((-2 * Real.pi * arr.dlCenterFreq * ch.delay 0 : ℝ) : ℂ)) *
      (Real.sqrt (arr.numSubcarriers * arr.numHoriz * arr.numVert : ℝ) : ℂ)
  have h_t_eq : dlChannelVec arr ch t = (D₁ * dlDopplerMatrix 1 1 wD t) *ᵥ a :=
    singlePath_onGrid_eq_mulVec arr harr ch hch t k hf hh hv
  have h_tp_eq : dlChannelVec arr ch (t + T_d) = (D₁ * dlDopplerMatrix 1 1 wD (t + T_d)) *ᵥ a :=
    singlePath_onGrid_eq_mulVec arr harr ch hch (t + T_d) k hf hh hv
  have hD1_cols : ∀ j : Fin 1, ∑ r, ‖D₁ r j‖ ^ 2 = 1 :=
    dlBasisMatrixFromGrid_sum_normSq_col arr.numSubcarriers arr.numHoriz arr.numVert 1
      arr.horizSpacing arr.vertSpacing arr.ulCenterFreq arr.dlCenterFreq arr.speedOfLight
      (fun _ ↦ k) (fun _ ↦ ch.zenith 0) (fun _ ↦ ch.azimuth 0)
  have hD1_gram : D₁ᴴ * D₁ = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [Matrix.conjTranspose_apply, star_mul_self_eq_ofReal_normSq']
    rw [← Complex.ofReal_sum, hD1_cols 0, Complex.ofReal_one]
  have hD1_left : D₁.pinv * D₁ = 1 := by
    rw [pinv_eq_conjTranspose_of_conjTranspose_mul hD1_gram, hD1_gram]
  have hrec := jadd_exact_recovery_of_single_doppler D₁ hD1_left wD t T_d S hS a
  dsimp only at hrec
  rw [← h_t_eq, ← h_tp_eq] at hrec
  obtain ⟨hnorm_pos, _, _, hnmse0⟩ :=
    theorem2_onGrid_exact_recovery arr harr ch hch (t + T_d) k hf hh hv wD S hS
  exact ⟨hnorm_pos, hrec, hnmse0⟩

/-! ### 4. Remark 2: Literal Disproof and Exact Linear-Scale Bounds -/

/-- Literal refutation of Remark 2 (`\ref{remark M}`, Eq. (782)): on `nrN65Array` with
`N_s = 1`, `M = 1`, `L = 1`, `N_L = 2` (satisfying `M ≤ L ≤ N_L - L`), `S = 1`, `σ = 1`, and
`h^d = 10 • d₀` (`‖h^d‖² = 100`), `jaddDbError = -20` while the literal Remark 2 LHS equals
`-1 / 100`, so `ε < LHS` (contradicting `LHS ≤ ε`). -/
theorem remark2_literal_false (wD₁ : Fin 1 → Fin 1 → ℝ) (t_p : ℝ) :
    let N_s : ℕ := 1
    let M : ℕ := 1
    let L : ℕ := 1
    let N_L : ℕ := 2
    let σ : ℝ := 1
    let k₀ : Fin nrN65Array.numSubcarriers × (Fin nrN65Array.numHoriz × Fin nrN65Array.numVert) :=
      (⟨0, by rw [nrN65Array_numSubcarriers]; decide⟩,
        (⟨0, by rw [nrN65Array_numHoriz]; decide⟩, ⟨0, by rw [nrN65Array_numVert]; decide⟩))
    let d₀ := dlBasisFromUlVec nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert
      nrN65Array.horizSpacing nrN65Array.vertSpacing nrN65Array.ulCenterFreq
      nrN65Array.dlCenterFreq nrN65Array.speedOfLight (Real.pi / 2) (Real.pi / 2)
      (angleDelayCol nrN65Array.numSubcarriers nrN65Array.numHoriz nrN65Array.numVert k₀)
    let D₁ := dlBasisMatrixFromGrid nrN65Array.numSubcarriers nrN65Array.numHoriz
      nrN65Array.numVert N_s nrN65Array.horizSpacing nrN65Array.vertSpacing
      nrN65Array.ulCenterFreq nrN65Array.dlCenterFreq nrN65Array.speedOfLight
      (fun _ ↦ k₀) (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2)
    let E₁ := dlDopplerMatrix N_s M wD₁ t_p
    let h_tp := (10 : ℂ) • d₀
    let signalRelErr :=
      (∑ r, ‖h_tp r - ((D₁ * D₁.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r, ‖h_tp r‖ ^ 2)
    let noiseTerm := (N_s * M : ℝ) * σ ^ 2 / (∑ r, ‖h_tp r‖ ^ 2)
    let remark2Lhs := signalRelErr - noiseTerm
    M ≤ L ∧ L ≤ N_L - L ∧
      ∑ r, ‖h_tp r‖ ^ 2 = 100 ∧
      jaddDbError D₁ E₁ 1 σ h_tp = -20 ∧
      remark2Lhs = -1 / 100 ∧
      jaddDbError D₁ E₁ 1 σ h_tp < remark2Lhs ∧
      ¬ (remark2Lhs ≤ jaddDbError D₁ E₁ 1 σ h_tp) ∧
      (∃ ch : MultipathChannel 1,
        ch.IsPhysical ∧ dlChannelVec nrN65Array ch 0 = (10 : ℂ) • d₀) := by
  intro N_s M L N_L σ k₀ d₀ D₁ E₁ h_tp signalRelErr noiseTerm remark2Lhs
  rcases singleCol_dlBasis_props nrN65Array isPhysical_nrN65Array k₀ (Real.pi / 2) (Real.pi / 2)
    with ⟨hd_norm, hD1_cols, hproj1⟩
  change ∑ r, ‖d₀ r‖ ^ 2 = 1 at hd_norm
  change ∀ j : Fin 1, ∑ r, ‖D₁ r j‖ ^ 2 = 1 at hD1_cols
  change (D₁ * D₁.pinv) *ᵥ d₀ = d₀ at hproj1
  have h_norm100 : ∑ r, ‖h_tp r‖ ^ 2 = 100 := by
    have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
    simp only [h_tp, Pi.smul_apply, smul_eq_mul, norm_mul, h10, mul_pow]
    rw [← Finset.mul_sum, hd_norm]
    norm_num
  have hproj : (D₁ * D₁.pinv) *ᵥ h_tp = h_tp := by
    dsimp only [h_tp]
    rw [Matrix.mulVec_smul, hproj1]
  have hnmse : jaddLinearNMSE D₁ E₁ 1 σ h_tp = 1 / 100 := by
    dsimp only [E₁, N_s, M, σ]
    rw [jaddLinearNMSE_eq_add Nat.one_pos D₁ hD1_cols wD₁ t_p 1 (by simp) 1 h_tp,
      hproj, h_norm100]
    norm_num
  have hdb : jaddDbError D₁ E₁ 1 σ h_tp = -20 := by
    rw [jaddDbError_def, hnmse, show (1 / 100 : ℝ) = ((10 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
      Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
    norm_num
  have hlhs : remark2Lhs = -1 / 100 := by
    dsimp only [remark2Lhs, signalRelErr, noiseTerm, N_s, M, σ]
    rw [hproj, h_norm100]
    norm_num
  have hlt : jaddDbError D₁ E₁ 1 σ h_tp < remark2Lhs := by
    rw [hdb, hlhs]
    norm_num
  exact ⟨le_rfl, le_rfl, h_norm100, hdb, hlhs, hlt, not_le_of_gt hlt,
    exists_nrN65Array_physical_channel_eq_smul_d0 (by norm_num : (0 : ℝ) < 10)⟩

/-- Exact linear-scale NMSE decomposition for Remark 2 (`\ref{remark M}`): for any `D` with
unit-norm columns, `0 < M`, unitary `S`, any `σ`, and `h_tp ≠ 0`, `jaddLinearNMSE` decomposes into
the signal projection relative error plus the noise term `N_s * M * σ² / ‖h_tp‖²`. -/
theorem remark2_linearNMSE_eq {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (hD : ∀ j : Fin N_s, ∑ r : m, ‖D r j‖ ^ 2 = 1)
    (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (σ : ℝ) {h_tp : m → ℂ} (hh : h_tp ≠ 0) :
    0 < ∑ r : m, ‖h_tp r‖ ^ 2 ∧
      jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp =
        (∑ r : m, ‖h_tp r - ((D * D.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r : m, ‖h_tp r‖ ^ 2) +
          (N_s * M : ℝ) * σ ^ 2 / (∑ r : m, ‖h_tp r‖ ^ 2) :=
  ⟨sum_normSq_pos_of_ne_zero hh, jaddLinearNMSE_eq_add hM D hD wD t_p S hS σ h_tp⟩

/-- Repaired linear-scale two-sided NMSE bounds for Remark 2 (`\ref{remark M}`): for any `D` with
unit-norm columns, `0 < M`, unitary `S`, any `σ`, and `h_tp ≠ 0`, `jaddLinearNMSE` satisfies the
linear-scale upper and lower bounds around the signal projection relative error. -/
theorem remark2_linearNMSE_bounds {m : Type*} [Fintype m] {N_s M : ℕ} (hM : 0 < M)
    (D : Matrix m (Fin N_s) ℂ) (hD : ∀ j : Fin N_s, ∑ r : m, ‖D r j‖ ^ 2 = 1)
    (wD : Fin N_s → Fin M → ℝ) (t_p : ℝ)
    (S : Matrix (Fin N_s × Fin M) (Fin N_s × Fin M) ℂ) (hS : S * Sᴴ = 1)
    (σ : ℝ) {h_tp : m → ℂ} (hh : h_tp ≠ 0) :
    let signalRelErr :=
      (∑ r : m, ‖h_tp r - ((D * D.pinv) *ᵥ h_tp) r‖ ^ 2) / (∑ r : m, ‖h_tp r‖ ^ 2)
    let noiseTerm := (N_s * M : ℝ) * σ ^ 2 / (∑ r : m, ‖h_tp r‖ ^ 2)
    0 < ∑ r : m, ‖h_tp r‖ ^ 2 ∧
      signalRelErr - noiseTerm ≤ jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp ∧
      jaddLinearNMSE D (dlDopplerMatrix N_s M wD t_p) S σ h_tp ≤ signalRelErr + noiseTerm := by
  dsimp only
  obtain ⟨hnorm_pos, heq⟩ := remark2_linearNMSE_eq hM D hD wD t_p S hS σ hh
  have hnoise_nonneg : 0 ≤ (N_s * M : ℝ) * σ ^ 2 / (∑ r : m, ‖h_tp r‖ ^ 2) := by positivity
  refine ⟨hnorm_pos, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2202_05564

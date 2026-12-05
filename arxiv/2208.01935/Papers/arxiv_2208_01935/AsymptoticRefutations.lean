module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weidong Li, Haifan Yin, Ziao Qin, Yandi
   Cao, Merouane Debbah, "A Multi-Dimensional Matrix Pencil-Based Channel Prediction Method for
   Massive MIMO with Mobility", arXiv:2208.01935 (v1), https://arxiv.org/abs/2208.01935.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01935.PerformanceAnalysis

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Asymptotic Refutations of Theorems 1 & 2 and Matrix Equation Counterexamples

This module formalizes standard-Lean-axiom refutations of Theorem 1 (`disproof_theorem1`) and
Theorem 2 (`disproof_theorem2_aliasing` and `disproof_theorem2_rank_collapse`) with full
`KnownChannelSystemParams` passed to the channel predictors, together with formal
counterexamples for the transpose typo in the time-domain matrix definition (Eq. (22)) and the
sum-of-powers rank claim in Appendix B (`arXiv:2208.01935v1`, Section IV & Appendices).
-/

public section

open Matrix Filter
open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2208_01935

/-- Causal channel predictor mapping known BS/OFDM parameters `(c, f_c, d_h, d_v, f_1, Δf, T)`,
array dimensions `(N_h, N_v, N_f, N_s)`, and `N_s` observed channel matrices `H̃_u(n_s T)` to a
predicted vectorized channel at `t + t_τ` (Theorem 1). -/
abbrev CausalPredictor : Type :=
  KnownChannelSystemParams → (N_h N_v N_f N_s : ℕ) →
    (Fin N_s → Matrix (Fin N_h × Fin N_v) (Fin N_f) ℂ) → (Fin N_h × Fin N_v) × Fin N_f → ℂ

/-- Two-sample channel predictor mapping known BS/OFDM parameters, spatial dimensions `(N_h, N_v)`,
and two observed channel matrices `H̃_u(n_{s_1} T)`, `H̃_u(n_{s_2} T)` at `N_f = 2` to a predicted
vectorized channel at `t + t_τ` (Theorem 2). -/
abbrev TwoSamplePredictor : Type :=
  KnownChannelSystemParams → (N_h N_v : ℕ) → Matrix (Fin N_h × Fin N_v) (Fin 2) ℂ →
    Matrix (Fin N_h × Fin N_v) (Fin 2) ℂ → (Fin N_h × Fin N_v) × Fin 2 → ℂ

private theorem exp_I_mul_nat_two_pi (k : ℕ) :
    Complex.exp (Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) = Real.pi * Complex.I + Real.pi * Complex.I := by ring
  have hexp2pi : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
    rw [h2, Complex.exp_add, Complex.exp_pi_mul_I]; norm_num
  rw [show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (k : ℕ) * (2 * Real.pi * Complex.I)
    by push_cast; ring, Complex.exp_nat_mul, hexp2pi, one_pow]

private theorem exp_I_mul_nat_pi (k : ℕ) :
    Complex.exp (Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
  rw [show Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) = (k : ℕ) * (Real.pi * Complex.I)
    by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private theorem not_tendsto_pair_zero {α : Type*} (F : Filter α) [F.NeBot]
    {f g : α → ℝ} (c : ℝ) (hc : 0 < c) (hfg : ∀ᶠ x in F, c ≤ max (f x) (g x)) :
    ¬ (Filter.Tendsto f F (𝓝 0) ∧ Filter.Tendsto g F (𝓝 0)) := by
  rintro ⟨hf, hg⟩; linarith [ge_of_tendsto (by simpa using hf.max hg) hfg]

private theorem rank_all_ones_le_one {α β : Type*} [Fintype β]
    (A : Matrix α β ℂ) (hA : ∀ i j, A i j = 1) : A.rank ≤ 1 := by
  let B : Matrix α (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let C : Matrix (Fin 1) β ℂ := Matrix.of fun _ _ ↦ 1
  rw [show A = B * C by ext i j; simp [B, C, Matrix.mul_apply, hA i j]]
  exact le_trans (Matrix.rank_mul_le_left B C) (by simpa using Matrix.rank_le_card_width B)

private noncomputable def aliasStatArray : WidebandMimoArray :=
  { speedOfLight := 3e8, carrierFreq := 1e9, numHoriz := 5, numVert := 5, numSubcarriers := 5,
    horizSpacing := 3e8 / (2 * 1e9), vertSpacing := 3e8 / (2 * 1e9),
    firstSubcarrier := 1e9, subcarrierSpacing := 1e7, samplePeriod := 1,
    uePos := ![0, 0, 0], speed := 0, velElev := 0, velAzim := 0 }

private noncomputable def aliasMovArray : WidebandMimoArray :=
  { aliasStatArray with speed := 60 }

private noncomputable def aliasPaths : Fin 2 → PropagationPath
  | 0 => { amplitude := 1, eoa := 0, aoa := Real.pi / 3, eod := 0, aod := 0, initDelay := 0 }
  | 1 => { amplitude := 1 / 3, eoa := 0, aoa := -Real.pi / 3, eod := 0, aod := Real.pi / 6,
           initDelay := 0 }

private theorem aliasPaths_angles_ne :
    ((aliasPaths 0).eod, (aliasPaths 0).aod) ≠ ((aliasPaths 1).eod, (aliasPaths 1).aod) ∧
      ((aliasPaths 0).eoa, (aliasPaths 0).aoa) ≠ ((aliasPaths 1).eoa, (aliasPaths 1).aoa) := by
  refine ⟨?_, ?_⟩
  · intro h; have h2 := congrArg Prod.snd h; dsimp [aliasPaths] at h2; linarith [Real.pi_pos]
  · intro h; have h2 := congrArg Prod.snd h; dsimp [aliasPaths] at h2; linarith [Real.pi_pos]

private theorem alias_isPhysical (N_h N_v N_f : ℕ) (hh : 1 ≤ N_h) (hv : 1 ≤ N_v)
    (hf : 1 ≤ N_f) :
    (withDims aliasStatArray N_h N_v N_f).IsPhysical ∧
      (withDims aliasMovArray N_h N_v N_f).IsPhysical := by
  rw [WidebandMimoArray.isPhysical_def, WidebandMimoArray.isPhysical_def]
  simp only [aliasStatArray, aliasMovArray]
  exact ⟨⟨by norm_num, by norm_num, hh, hv, hf, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, ⟨by norm_num, by norm_num, hh, hv, hf, by norm_num, by norm_num, by norm_num,
    by norm_num⟩⟩

private theorem alias_horiz_inj_of (arr : WidebandMimoArray) (hw : arr.wavelength ≠ 0)
    (hdh : arr.horizSpacing = arr.wavelength / 2) :
    Function.Injective (fun p ↦ (horizSignature arr (aliasPaths p),
      vertSignature arr (aliasPaths p))) := by
  have hs0 : horizSignature arr (aliasPaths 0) = 1 := by
    rw [horizSignature_def]; simp [aliasPaths]
  have hs1 : horizSignature arr (aliasPaths 1) = Complex.I := by
    rw [horizSignature_def, hdh]; simp only [aliasPaths, Real.cos_zero, Real.sin_pi_div_six]
    have harg : Complex.I * ((2 * Real.pi * (arr.wavelength / 2 * 1 * (1 / 2)) /
        arr.wavelength : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
      field_simp; push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · have hre := congrArg Complex.re (hs0.symm.trans ((congrArg Prod.fst hij).trans hs1))
    simp at hre
  · have hre := congrArg Complex.re (hs0.symm.trans ((congrArg Prod.fst hij.symm).trans hs1))
    simp at hre
  · rfl

private theorem alias_horiz_inj (N_h N_v N_f : ℕ) :
    Function.Injective (fun p ↦
      (horizSignature (withDims aliasStatArray N_h N_v N_f) (aliasPaths p),
       vertSignature (withDims aliasStatArray N_h N_v N_f) (aliasPaths p))) :=
  alias_horiz_inj_of _
    (by rw [WidebandMimoArray.wavelength_def]; simp [aliasStatArray]; norm_num)
    (by rw [WidebandMimoArray.wavelength_def]; simp [aliasStatArray]; norm_num)

private theorem alias_horiz_inj_mov (N_h N_v N_f : ℕ) :
    Function.Injective (fun p ↦
      (horizSignature (withDims aliasMovArray N_h N_v N_f) (aliasPaths p),
       vertSignature (withDims aliasMovArray N_h N_v N_f) (aliasPaths p))) :=
  alias_horiz_inj_of _
    (by rw [WidebandMimoArray.wavelength_def]; simp [aliasMovArray, aliasStatArray]; norm_num)
    (by rw [WidebandMimoArray.wavelength_def]; simp [aliasMovArray, aliasStatArray]; norm_num)

private theorem alias_tx1_exp (arr : WidebandMimoArray)
    (hc : arr.speedOfLight = 3e8) (hfc : arr.carrierFreq = 1e9)
    (hdh : arr.horizSpacing = 3e8 / (2 * 1e9)) (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    Complex.exp (Complex.I * (2 * Real.pi *
      ((aliasPaths 1).txUnitVec ⬝ᵥ arr.bsAntennaPos s_h s_v) / arr.wavelength : ℝ)) =
      Complex.I ^ (s_h : ℕ) := by
  have hdot : (aliasPaths 1).txUnitVec ⬝ᵥ arr.bsAntennaPos s_h s_v =
      (3e8 / (2 * 1e9)) * (1 / 2) * (s_h : ℝ) := by
    simp [PropagationPath.txUnitVec_def, sphericalUnitVec_def, WidebandMimoArray.bsAntennaPos_def,
      hdh, aliasPaths, dotProduct, Fin.sum_univ_three]; ring
  rw [hdot, show Complex.I * ((2 * Real.pi * ((3e8 / (2 * 1e9)) * (1 / 2) * (s_h : ℝ)) /
      arr.wavelength : ℝ) : ℂ) = (s_h : ℕ) * ((Real.pi / 2 : ℂ) * Complex.I)
    by rw [WidebandMimoArray.wavelength_def, hc, hfc]; push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

private theorem alias_stat_response (N_h N_v N_f : ℕ) (t f : ℝ)
    (s_h : Fin N_h) (s_v : Fin N_v) :
    channelResponse (withDims aliasStatArray N_h N_v N_f) aliasPaths t f s_h s_v =
      1 + (1 / 3 : ℂ) * Complex.I ^ (s_h : ℕ) := by
  rw [channelResponse_def, Fin.sum_univ_two,
    alias_tx1_exp (withDims aliasStatArray N_h N_v N_f) rfl rfl rfl s_h s_v]
  simp [dopplerFreq_def, pathDelay_def, delayRate_def, WidebandMimoArray.velocityVec_def,
    PropagationPath.txUnitVec_def, sphericalUnitVec_def, WidebandMimoArray.bsAntennaPos_def,
    aliasStatArray, aliasPaths, dotProduct, Fin.sum_univ_three]

private theorem alias_mov_response_eq (N_h N_v N_f : ℕ) (t : ℝ)
    (n_f : Fin N_f) (s_h : Fin N_h) (s_v : Fin N_v) :
    channelResponse (withDims aliasMovArray N_h N_v N_f) aliasPaths t
        ((withDims aliasMovArray N_h N_v N_f).subcarrierFreq n_f) s_h s_v =
      channelResponse (withDims aliasStatArray N_h N_v N_f) aliasPaths t
        ((withDims aliasStatArray N_h N_v N_f).subcarrierFreq n_f) s_h s_v *
      Complex.exp (Complex.I * ((2 * Real.pi * (200 + (n_f : ℝ)) * t : ℝ) : ℂ)) := by
  rw [alias_stat_response, channelResponse_def, Fin.sum_univ_two]
  have hd : ∀ p : Fin 2, dopplerFreq (withDims aliasMovArray N_h N_v N_f) (aliasPaths p) = 100 ∧
      pathDelay (withDims aliasMovArray N_h N_v N_f) (aliasPaths p) t = -1e-7 * t := fun p ↦ by
    fin_cases p <;>
    · simp [dopplerFreq_def, pathDelay_def, delayRate_def, WidebandMimoArray.velocityVec_def,
        WidebandMimoArray.wavelength_def, PropagationPath.rxUnitVec_def, sphericalUnitVec_def,
        aliasMovArray, aliasStatArray, aliasPaths, dotProduct, Fin.sum_univ_three, neg_div]
      norm_num
  have hphase : Complex.exp (Complex.I * ((2 * Real.pi * 100 * t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((2 * Real.pi *
        (withDims aliasMovArray N_h N_v N_f).subcarrierFreq n_f * (-1e-7 * t) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (200 + (n_f : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [WidebandMimoArray.subcarrierFreq_def, aliasMovArray, aliasStatArray]; push_cast; ring
  have hdot0 : ∀ p : Fin 2, (aliasPaths p).rxUnitVec ⬝ᵥ
      (withDims aliasMovArray N_h N_v N_f).uePos = 0 := fun p ↦ by
    fin_cases p <;> simp [aliasMovArray, aliasStatArray, dotProduct, Fin.sum_univ_three]
  have htx0 : (aliasPaths 0).txUnitVec ⬝ᵥ
      (withDims aliasMovArray N_h N_v N_f).bsAntennaPos s_h s_v = 0 := by
    simp [PropagationPath.txUnitVec_def, sphericalUnitVec_def, WidebandMimoArray.bsAntennaPos_def,
      aliasPaths, dotProduct, Fin.sum_univ_three]
  rw [alias_tx1_exp (withDims aliasMovArray N_h N_v N_f) rfl rfl rfl s_h s_v,
    (hd 0).1, (hd 0).2, (hd 1).1, (hd 1).2, hdot0 0, hdot0 1, htx0]
  simp only [aliasPaths, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
    mul_one, one_mul, one_div]
  linear_combination (1 + (3 : ℂ)⁻¹ * Complex.I ^ (s_h : ℕ)) * hphase

private theorem alias_sample_eq (N_h N_v N_f n_s : ℕ) :
    channelMat (withDims aliasStatArray N_h N_v N_f) aliasPaths
        ((n_s : ℝ) * aliasStatArray.samplePeriod) =
      channelMat (withDims aliasMovArray N_h N_v N_f) aliasPaths
        ((n_s : ℝ) * aliasMovArray.samplePeriod) := by
  ext ⟨s_h, s_v⟩ n_f; rw [channelMat_apply, channelMat_apply, alias_mov_response_eq]
  have hper : (n_s : ℝ) * aliasMovArray.samplePeriod = (n_s : ℝ) := by
    simp [aliasMovArray, aliasStatArray]
  rw [show (2 * Real.pi * (200 + (n_f : ℝ)) * ((n_s : ℝ) * aliasMovArray.samplePeriod) : ℝ) =
      (((200 + n_f.1) * n_s : ℕ) : ℝ) * (2 * Real.pi) by rw [hper]; push_cast; ring,
    exp_I_mul_nat_two_pi, mul_one]; rfl

private theorem alias_half_period_eq (N_h N_v N_f : ℕ)
    (s : Fin N_h × Fin N_v) (n_f : Fin N_f) :
    vecChannel (withDims aliasMovArray N_h N_v N_f) aliasPaths (1 / 2) (s, n_f) =
      (-1 : ℂ) ^ (n_f : ℕ) *
        vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2) (s, n_f) := by
  rw [vecChannel_apply, vecChannel_apply, channelMat_apply, channelMat_apply,
    alias_mov_response_eq, show (2 * Real.pi * (200 + (n_f : ℝ)) * (1 / 2 : ℝ) : ℝ) =
      (((200 + n_f.1 : ℕ) : ℝ) * Real.pi) by push_cast; ring,
    exp_I_mul_nat_pi, pow_add, show (-1 : ℂ) ^ 200 = 1 by norm_num, one_mul, mul_comm]

private theorem alias_stat_norm_pos (N_h N_v N_f : ℕ) (hh : 1 ≤ N_h) (hv : 1 ≤ N_v)
    (hf : 1 ≤ N_f) :
    0 < sqL2Norm (vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2)) := by
  refine sqL2Norm_pos_of_exists_ne_zero ⟨((⟨0, hh⟩, ⟨0, hv⟩), ⟨0, hf⟩), ?_⟩
  rw [vecChannel_apply, channelMat_apply, alias_stat_response]; simp only [pow_zero,
    mul_one]; norm_num

private theorem alias_pair_sqError_ge (N_h N_v N_f : ℕ) (hh : 1 ≤ N_h) (hv : 1 ≤ N_v)
    (hf : 2 ≤ N_f) :
    (4 : ℝ) * (N_f / 2 : ℕ) / (N_f : ℝ) ≤
      normalizedSqError (vecChannel (withDims aliasMovArray N_h N_v N_f) aliasPaths (1 / 2))
        (vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2)) := by
  let S : Fin N_h × Fin N_v → ℝ := fun s ↦ ‖(1 : ℂ) + (1 / 3 : ℂ) * Complex.I ^ (s.1 : ℕ)‖ ^ 2
  have hStat_entry : ∀ (s : Fin N_h × Fin N_v) (n_f : Fin N_f),
      ‖vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2) (s, n_f)‖ ^ 2 = S s :=
    fun s n_f ↦ by rw [vecChannel_apply, channelMat_apply, alias_stat_response]
  have hStat_norm : sqL2Norm (vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2)) =
      (∑ s : Fin N_h × Fin N_v, S s) * (N_f : ℝ) := by
    rw [sqL2Norm_def, Fintype.sum_prod_type]
    simp only [hStat_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, mul_comm (N_f : ℝ)]
  have hDiff_entry : ∀ (s : Fin N_h × Fin N_v) (n_f : Fin N_f),
      ‖vecChannel (withDims aliasMovArray N_h N_v N_f) aliasPaths (1 / 2) (s, n_f) -
        vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2) (s, n_f)‖ ^ 2 =
        S s * (if n_f.1 % 2 = 1 then (4 : ℝ) else 0) := by
    intro s n_f
    rw [alias_half_period_eq, ← sub_one_mul, norm_mul, mul_pow, hStat_entry s n_f, mul_comm (S s)]
    congr 1; rcases Nat.even_or_odd' n_f.1 with ⟨k, hk | hk⟩
    · simp [show n_f.1 % 2 ≠ 1 by omega, show (-1 : ℂ) ^ n_f.1 = 1 by rw [hk, pow_mul]; norm_num]
    · simp only [show n_f.1 % 2 = 1 by omega, ↓reduceIte,
        show (-1 : ℂ) ^ n_f.1 = -1 by rw [hk, pow_add, pow_mul]; norm_num]; norm_num
  have hDiff_norm : sqL2Norm (fun idx ↦
      vecChannel (withDims aliasMovArray N_h N_v N_f) aliasPaths (1 / 2) idx -
      vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2) idx) =
      (∑ s : Fin N_h × Fin N_v, S s) * (∑ n_f : Fin N_f, if n_f.1 % 2 = 1 then (4 : ℝ) else 0) := by
    rw [sqL2Norm_def, Fintype.sum_prod_type]; simp_rw [hDiff_entry, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have hodd_sum : (4 : ℝ) * (N_f / 2 : ℕ) ≤
      ∑ n_f : Fin N_f, if n_f.1 % 2 = 1 then (4 : ℝ) else 0 := by
    let f : Fin (N_f / 2) → Fin N_f := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    calc (4 : ℝ) * (N_f / 2 : ℕ) = ∑ _k : Fin (N_f / 2), (4 : ℝ) := by simp [mul_comm]
      _ = ∑ n_f ∈ Finset.univ.image f, if n_f.1 % 2 = 1 then (4 : ℝ) else 0 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [show (f k).1 % 2 = 1 by dsimp [f]; omega]
      _ ≤ ∑ n_f : Fin N_f, if n_f.1 % 2 = 1 then (4 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ by split_ifs <;> norm_num
  have hS_pos : 0 < ∑ s : Fin N_h × Fin N_v, S s := by
    have hpos := alias_stat_norm_pos N_h N_v N_f hh hv (by omega)
    rw [hStat_norm] at hpos; exact pos_of_mul_pos_left hpos (Nat.cast_nonneg N_f)
  rw [normalizedSqError_def, hDiff_norm, hStat_norm, mul_div_mul_left _ _ (ne_of_gt hS_pos)]
  exact div_le_div_of_nonneg_right hodd_sum (Nat.cast_nonneg N_f)

private theorem alias_max_predictor_err_ge {N_h N_v N_f : ℕ} (hh : 1 ≤ N_h) (hv : 1 ≤ N_v)
    (hf : 2 ≤ N_f) (c : ℝ) (hc : c ≤ (4 : ℝ) * (N_f / 2 : ℕ) / (N_f : ℝ))
    (hHat : (Fin N_h × Fin N_v) × Fin N_f → ℂ) :
    c / 4 ≤ max
      (normalizedSqError hHat (vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2)))
      (normalizedSqError hHat (vecChannel (withDims aliasMovArray N_h N_v N_f) aliasPaths (1 / 2)))
        := by
  let vS := vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (1 / 2)
  let vM := vecChannel (withDims aliasMovArray N_h N_v N_f) aliasPaths (1 / 2)
  have hc' := le_trans hc (alias_pair_sqError_ge N_h N_v N_f hh hv hf)
  have hnorm_pos := alias_stat_norm_pos N_h N_v N_f hh hv (by omega)
  have hnorm_eq : sqL2Norm vM = sqL2Norm vS := Finset.sum_congr rfl fun ⟨s, n_f⟩ _ ↦ by
    dsimp only [vM, vS]; rw [alias_half_period_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
  have htri := sqL2Norm_sub_le vM vS hHat
  have hsymm : sqL2Norm (fun i ↦ vM i - hHat i) = sqL2Norm (fun i ↦ hHat i - vM i) := by
    simp only [sqL2Norm_def, norm_sub_rev]
  rw [hsymm] at htri; rw [normalizedSqError_def] at hc'
  have hdiv : c ≤ 2 * (normalizedSqError hHat vM + normalizedSqError hHat vS) := by
    rw [normalizedSqError_def, normalizedSqError_def, hnorm_eq, ← add_div, mul_div_assoc']
    exact le_trans hc' (div_le_div_of_nonneg_right htri (le_of_lt hnorm_pos))
  linarith [le_max_left (normalizedSqError hHat vS) (normalizedSqError hHat vM),
    le_max_right (normalizedSqError hHat vS) (normalizedSqError hHat vM)]

private theorem alias_ranks_thm1 (N_h N_v N_f : ℕ)
    (hL : 3 ≤ (withDims aliasStatArray N_h N_v N_f).numHoriz)
    (hR : 3 ≤ (withDims aliasStatArray N_h N_v N_f).numVert)
    (hK : 3 ≤ (withDims aliasStatArray N_h N_v N_f).numSubcarriers)
    (hh : 5 ≤ N_h) (hv : 5 ≤ N_v) (hf : 5 ≤ N_f) :
    (2 < 3 ∧ 3 < N_h - 2 + 1) ∧ (2 < 3 ∧ 3 < N_v - 2 + 1) ∧
    (2 < 3 ∧ 3 < N_f - 2 + 1) ∧ (2 < 3 ∧ 3 < 6 - 2 + 1) ∧
    (mp3dAngleDelay (withDims aliasStatArray N_h N_v N_f) aliasPaths 0 3 3 3 hL hR hK).rank = 2 ∧
    (mp3dAngleDoppler (withDims aliasStatArray N_h N_v N_f) aliasPaths 3 3 3 6 hL hR).rank = 2 ∧
    (mp3dAngleDelay (withDims aliasMovArray N_h N_v N_f) aliasPaths 0 3 3 3 hL hR hK).rank = 2 ∧
    (mp3dAngleDoppler (withDims aliasMovArray N_h N_v N_f) aliasPaths 3 3 3 6 hL hR).rank = 2 := by
  have hamp : ∀ p : Fin 2, (aliasPaths p).amplitude ≠ 0 :=
    fun p ↦ by fin_cases p <;> simp [aliasPaths]
  have h1 : 2 ≤ (withDims aliasStatArray N_h N_v N_f).numHoriz - 3 + 1 := by
    rw [withDims_numHoriz]; omega
  have h2 : 2 ≤ (withDims aliasStatArray N_h N_v N_f).numVert - 3 + 1 := by
    rw [withDims_numVert]; omega
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩,
    rank_mp3dAngleDelay_eq (withDims aliasStatArray N_h N_v N_f) aliasPaths 0 hL hR hK
      (by decide) (by decide) h1 h2 (by decide) (alias_horiz_inj N_h N_v N_f) hamp,
    rank_mp3dAngleDoppler_eq (withDims aliasStatArray N_h N_v N_f) aliasPaths hL hR
      (by decide) (by decide) h1 h2 (by decide) (alias_horiz_inj N_h N_v N_f) hamp,
    rank_mp3dAngleDelay_eq (withDims aliasMovArray N_h N_v N_f) aliasPaths 0
      (by rw [withDims_numHoriz]; omega)
      (by rw [withDims_numVert]; omega)
      (by rw [withDims_numSubcarriers]; omega)
      (by decide) (by decide) h1 h2 (by decide) (alias_horiz_inj_mov N_h N_v N_f) hamp,
    rank_mp3dAngleDoppler_eq (withDims aliasMovArray N_h N_v N_f) aliasPaths
      (by rw [withDims_numHoriz]; omega)
      (by rw [withDims_numVert]; omega)
      (by decide) (by decide) h1 h2 (by decide) (alias_horiz_inj_mov N_h N_v N_f) hamp⟩

private theorem alias_thm1_err_ge (Φ : CausalPredictor) (N_h N_v N_f : ℕ)
    (hh : 5 ≤ N_h) (hv : 5 ≤ N_v) (hf : 5 ≤ N_f) :
    (1 / 3 : ℝ) ≤ max
      (normalizedSqError (Φ aliasStatArray.knownParams N_h N_v N_f 6 (fun k ↦
        channelMat (withDims aliasStatArray N_h N_v N_f) aliasPaths
          ((k.1 : ℝ) * aliasStatArray.samplePeriod)))
        (vecChannel (withDims aliasStatArray N_h N_v N_f) aliasPaths (0 + 1 / 2)))
      (normalizedSqError (Φ aliasMovArray.knownParams N_h N_v N_f 6 (fun k ↦
        channelMat (withDims aliasMovArray N_h N_v N_f) aliasPaths
          ((k.1 : ℝ) * aliasMovArray.samplePeriod)))
        (vecChannel (withDims aliasMovArray N_h N_v N_f) aliasPaths (0 + 1 / 2))) := by
  have hkp : aliasMovArray.knownParams = aliasStatArray.knownParams := rfl
  have hobs : (fun k : Fin 6 ↦ channelMat (withDims aliasStatArray N_h N_v N_f) aliasPaths
        ((k.1 : ℝ) * aliasStatArray.samplePeriod)) =
      (fun k : Fin 6 ↦ channelMat (withDims aliasMovArray N_h N_v N_f) aliasPaths
        ((k.1 : ℝ) * aliasMovArray.samplePeriod)) := by
    ext k s n_f; exact congr_fun (congr_fun (alias_sample_eq N_h N_v N_f k.1) s) n_f
  rw [hkp, ← hobs, zero_add]
  have hcast : (N_f : ℝ) ≤ 3 * ((N_f / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N_f ≤ 3 * (N_f / 2))
  have h43 : (4 / 3 : ℝ) ≤ 4 * ((N_f / 2 : ℕ) : ℝ) / (N_f : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by linarith)
  linarith [alias_max_predictor_err_ge (by omega) (by omega) (by omega) (4 / 3) h43
    (Φ aliasStatArray.knownParams N_h N_v N_f 6 (fun k ↦
      channelMat (withDims aliasStatArray N_h N_v N_f) aliasPaths
        ((k.1 : ℝ) * aliasStatArray.samplePeriod)))]

/-- Refutation of Theorem 1: `arrStat` (`v = 0`) and `arrMov` (`v = 60 m/s`)
share all known BS/OFDM parameters `KnownChannelSystemParams`, produce identical noiseless
channel matrices `H_u(n_s T)` for every `N_h, N_v, N_f, n_s`, satisfy Assumption 1 and full
3-D MP rank `= 2` for all `N_h, N_v, N_f ≥ 5`, yet for ANY `Φ : CausalPredictor`,
`max errStat errMov ≥ 1 / 3` and prediction error cannot converge to `0` on both channels. -/
theorem disproof_theorem1 :
    ∃ (arrStat arrMov : WidebandMimoArray) (paths : Fin 2 → PropagationPath)
      (t t_τ : ℝ) (N_s L R K Q : ℕ),
      arrStat.knownParams = arrMov.knownParams ∧
      arrStat.speed ≠ arrMov.speed ∧
      (∀ N_h N_v N_f, 1 ≤ N_h → 1 ≤ N_v → 1 ≤ N_f →
        (withDims arrStat N_h N_v N_f).IsPhysical ∧ (withDims arrMov N_h N_v N_f).IsPhysical) ∧
      (∀ p : Fin 2, (paths p).amplitude ≠ 0) ∧
      ((paths 0).eod, (paths 0).aod) ≠ ((paths 1).eod, (paths 1).aod) ∧
      ((paths 0).eoa, (paths 0).aoa) ≠ ((paths 1).eoa, (paths 1).aoa) ∧
      (∀ n_s : ℕ,
        SatisfiesAssumption1 arrStat paths ((n_s : ℝ) * arrStat.samplePeriod)
          (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 0) ∧
        SatisfiesAssumption1 arrMov paths ((n_s : ℝ) * arrMov.samplePeriod)
          (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 0)) ∧
      (∀ N_h N_v N_f n_s : ℕ,
        channelMat (withDims arrStat N_h N_v N_f) paths ((n_s : ℝ) * arrStat.samplePeriod) =
          channelMat (withDims arrMov N_h N_v N_f) paths ((n_s : ℝ) * arrMov.samplePeriod)) ∧
      (∀ (N_h N_v N_f : ℕ) (hL : L ≤ N_h) (hR : R ≤ N_v) (hK : K ≤ N_f),
        5 ≤ N_h → 5 ≤ N_v → 5 ≤ N_f →
        (2 < L ∧ L < N_h - 2 + 1) ∧ (2 < R ∧ R < N_v - 2 + 1) ∧
        (2 < K ∧ K < N_f - 2 + 1) ∧ (2 < Q ∧ Q < N_s - 2 + 1) ∧
        (mp3dAngleDelay (withDims arrStat N_h N_v N_f) paths t L R K hL hR hK).rank = 2 ∧
        (mp3dAngleDoppler (withDims arrStat N_h N_v N_f) paths L R Q N_s hL hR).rank = 2 ∧
        (mp3dAngleDelay (withDims arrMov N_h N_v N_f) paths t L R K hL hR hK).rank = 2 ∧
        (mp3dAngleDoppler (withDims arrMov N_h N_v N_f) paths L R Q N_s hL hR).rank = 2) ∧
      ∀ (Φ : CausalPredictor),
        let errStat : ℕ → ℕ → ℕ → ℝ := fun N_h N_v N_f ↦
          normalizedSqError
            (Φ arrStat.knownParams N_h N_v N_f N_s (fun k ↦
              channelMat (withDims arrStat N_h N_v N_f) paths ((k.1 : ℝ) * arrStat.samplePeriod)))
            (vecChannel (withDims arrStat N_h N_v N_f) paths (t + t_τ))
        let errMov : ℕ → ℕ → ℕ → ℝ := fun N_h N_v N_f ↦
          normalizedSqError
            (Φ arrMov.knownParams N_h N_v N_f N_s (fun k ↦
              channelMat (withDims arrMov N_h N_v N_f) paths ((k.1 : ℝ) * arrMov.samplePeriod)))
            (vecChannel (withDims arrMov N_h N_v N_f) paths (t + t_τ))
        (∀ N_h N_v N_f, 5 ≤ N_h → 5 ≤ N_v → 5 ≤ N_f →
          (1 / 3 : ℝ) ≤ max (errStat N_h N_v N_f) (errMov N_h N_v N_f)) ∧
        ¬ (Filter.Tendsto (fun d : ℕ × ℕ × ℕ ↦ errStat d.1 d.2.1 d.2.2)
            (Filter.atTop ×ˢ (Filter.atTop ×ˢ Filter.atTop)) (𝓝 0) ∧
          Filter.Tendsto (fun d : ℕ × ℕ × ℕ ↦ errMov d.1 d.2.1 d.2.2)
            (Filter.atTop ×ˢ (Filter.atTop ×ˢ Filter.atTop)) (𝓝 0)) := by
  refine ⟨aliasStatArray, aliasMovArray, aliasPaths, 0, 1 / 2, 6, 3, 3, 3, 3, rfl,
    by simp [aliasStatArray, aliasMovArray], alias_isPhysical,
    fun p ↦ by fin_cases p <;> simp [aliasPaths],
    aliasPaths_angles_ne.1, aliasPaths_angles_ne.2,
    fun _ ↦ ⟨(satisfiesAssumption1_zero_noise aliasStatArray aliasPaths _ 5).1,
      (satisfiesAssumption1_zero_noise aliasMovArray aliasPaths _ 5).1⟩,
    alias_sample_eq, alias_ranks_thm1, fun Φ ↦ ⟨alias_thm1_err_ge Φ,
      not_tendsto_pair_zero _ (1 / 3) (by norm_num) (by
        filter_upwards [(eventually_atTop.mpr ⟨5, fun _ h ↦ h⟩).prod_mk
          ((eventually_atTop.mpr ⟨5, fun _ h ↦ h⟩).prod_mk
            (eventually_atTop.mpr ⟨5, fun _ h ↦ h⟩))] with d ⟨h1, h2, h3⟩
        exact alias_thm1_err_ge Φ d.1 d.2.1 d.2.2 h1 h2 h3)⟩⟩

private theorem alias_thm2_err_ge (Ψ : TwoSamplePredictor) (n_s1 n_s2 N_h N_v : ℕ)
    (hh : 5 ≤ N_h) (hv : 5 ≤ N_v) :
    (1 / 2 : ℝ) ≤ max
      (normalizedSqError (Ψ aliasStatArray.knownParams N_h N_v
        (channelMat (withDims aliasStatArray N_h N_v 2) aliasPaths
          ((n_s1 : ℝ) * aliasStatArray.samplePeriod))
        (channelMat (withDims aliasStatArray N_h N_v 2) aliasPaths
          ((n_s2 : ℝ) * aliasStatArray.samplePeriod)))
        (vecChannel (withDims aliasStatArray N_h N_v 2) aliasPaths (0 + 1 / 2)))
      (normalizedSqError (Ψ aliasMovArray.knownParams N_h N_v
        (channelMat (withDims aliasMovArray N_h N_v 2) aliasPaths
          ((n_s1 : ℝ) * aliasMovArray.samplePeriod))
        (channelMat (withDims aliasMovArray N_h N_v 2) aliasPaths
          ((n_s2 : ℝ) * aliasMovArray.samplePeriod)))
        (vecChannel (withDims aliasMovArray N_h N_v 2) aliasPaths (0 + 1 / 2))) := by
  have hkp : aliasMovArray.knownParams = aliasStatArray.knownParams := rfl
  rw [hkp, ← alias_sample_eq N_h N_v 2 n_s1, ← alias_sample_eq N_h N_v 2 n_s2, zero_add]
  linarith [alias_max_predictor_err_ge (by omega) (by omega) (by decide) 2 (by norm_num)
    (Ψ aliasStatArray.knownParams N_h N_v
      (channelMat (withDims aliasStatArray N_h N_v 2) aliasPaths
        ((n_s1 : ℝ) * aliasStatArray.samplePeriod))
      (channelMat (withDims aliasStatArray N_h N_v 2) aliasPaths
        ((n_s2 : ℝ) * aliasStatArray.samplePeriod)))]

/-- Temporal-aliasing refutation of Theorem 2: with fixed `N_f = 2` and non-neighboring
samples `n_{s_1} = 0`, `n_{s_2} = 2`, `(aliasStatArray, aliasMovArray)` shares all known system
parameters and produces identical observed matrices for all `(N_h, N_v)`, yet for ANY
`Ψ : TwoSamplePredictor`, `max errStat errMov ≥ 1 / 2` for all `N_h, N_v ≥ 5`. -/
theorem disproof_theorem2_aliasing :
    ∃ (arrStat arrMov : WidebandMimoArray) (paths : Fin 2 → PropagationPath)
      (t t_τ : ℝ) (n_s1 n_s2 L R : ℕ),
      arrStat.knownParams = arrMov.knownParams ∧
      arrStat.speed ≠ arrMov.speed ∧ n_s1 ≠ n_s2 ∧
      (∀ N_h N_v, 1 ≤ N_h → 1 ≤ N_v →
        (withDims arrStat N_h N_v 2).IsPhysical ∧ (withDims arrMov N_h N_v 2).IsPhysical) ∧
      (∀ p : Fin 2, (paths p).amplitude ≠ 0) ∧
      ((paths 0).eod, (paths 0).aod) ≠ ((paths 1).eod, (paths 1).aod) ∧
      ((paths 0).eoa, (paths 0).aoa) ≠ ((paths 1).eoa, (paths 1).aoa) ∧
      SatisfiesAssumption1FixedNf arrStat paths ((n_s1 : ℝ) * arrStat.samplePeriod) 2
        (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      SatisfiesAssumption1FixedNf arrStat paths ((n_s2 : ℝ) * arrStat.samplePeriod) 2
        (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      SatisfiesAssumption1FixedNf arrMov paths ((n_s1 : ℝ) * arrMov.samplePeriod) 2
        (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      SatisfiesAssumption1FixedNf arrMov paths ((n_s2 : ℝ) * arrMov.samplePeriod) 2
        (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      (∀ N_h N_v n_s : ℕ,
        channelMat (withDims arrStat N_h N_v 2) paths ((n_s : ℝ) * arrStat.samplePeriod) =
          channelMat (withDims arrMov N_h N_v 2) paths ((n_s : ℝ) * arrMov.samplePeriod)) ∧
      (∀ N_h N_v, 5 ≤ N_h → 5 ≤ N_v → (2 < L ∧ L < N_h - 2 + 1) ∧ (2 < R ∧ R < N_v - 2 + 1)) ∧
      ∀ (Ψ : TwoSamplePredictor),
        let errStat : ℕ → ℕ → ℝ := fun N_h N_v ↦
          normalizedSqError
            (Ψ arrStat.knownParams N_h N_v
              (channelMat (withDims arrStat N_h N_v 2) paths ((n_s1 : ℝ) * arrStat.samplePeriod))
              (channelMat (withDims arrStat N_h N_v 2) paths ((n_s2 : ℝ) * arrStat.samplePeriod)))
            (vecChannel (withDims arrStat N_h N_v 2) paths (t + t_τ))
        let errMov : ℕ → ℕ → ℝ := fun N_h N_v ↦
          normalizedSqError
            (Ψ arrMov.knownParams N_h N_v
              (channelMat (withDims arrMov N_h N_v 2) paths ((n_s1 : ℝ) * arrMov.samplePeriod))
              (channelMat (withDims arrMov N_h N_v 2) paths ((n_s2 : ℝ) * arrMov.samplePeriod)))
            (vecChannel (withDims arrMov N_h N_v 2) paths (t + t_τ))
        (∀ N_h N_v, 5 ≤ N_h → 5 ≤ N_v → (1 / 2 : ℝ) ≤ max (errStat N_h N_v) (errMov N_h N_v)) ∧
        ¬ (Filter.Tendsto (fun d : ℕ × ℕ ↦ errStat d.1 d.2)
            (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) ∧
          Filter.Tendsto (fun d : ℕ × ℕ ↦ errMov d.1 d.2)
            (Filter.atTop ×ˢ Filter.atTop) (𝓝 0)) := by
  refine ⟨aliasStatArray, aliasMovArray, aliasPaths, 0, 1 / 2, 0, 2, 3, 3, rfl,
    by simp [aliasStatArray, aliasMovArray], by decide,
    fun N_h N_v hh hv ↦ alias_isPhysical N_h N_v 2 hh hv (by decide),
    fun p ↦ by fin_cases p <;> simp [aliasPaths],
    aliasPaths_angles_ne.1, aliasPaths_angles_ne.2,
    (satisfiesAssumption1_zero_noise aliasStatArray aliasPaths _ 2).2,
    (satisfiesAssumption1_zero_noise aliasStatArray aliasPaths _ 2).2,
    (satisfiesAssumption1_zero_noise aliasMovArray aliasPaths _ 2).2,
    (satisfiesAssumption1_zero_noise aliasMovArray aliasPaths _ 2).2,
    fun N_h N_v n_s ↦ alias_sample_eq N_h N_v 2 n_s,
    fun N_h N_v hh hv ↦ ⟨by omega, by omega⟩, fun Ψ ↦ ⟨alias_thm2_err_ge Ψ 0 2,
      not_tendsto_pair_zero _ (1 / 2) (by norm_num) (by
        filter_upwards [(eventually_atTop.mpr ⟨5, fun _ h ↦ h⟩).prod_mk
          (eventually_atTop.mpr ⟨5, fun _ h ↦ h⟩)] with d ⟨h1, h2⟩
        exact alias_thm2_err_ge Ψ 0 2 d.1 d.2 h1 h2)⟩⟩

private noncomputable def rankCollapsePaths : Fin 2 → PropagationPath
  | 0 => { amplitude := 1, eoa := 0, aoa := 0, eod := 0, aod := 0, initDelay := 0 }
  | 1 => { amplitude := 1 / 2, eoa := 0, aoa := Real.pi / 4, eod := 0, aod := Real.pi,
           initDelay := 0 }

/-- Spatial rank-collapse refutation of Theorem 2 (Appendix B):
on a physical 2-path array with `(θ_0, φ_0) = (0, 0) ≠ (0, π) = (θ_1, φ_1)` and `N_s = Q = 2`,
both `mp2dLeftFactor` and `mp3dAngleDoppler` collapse to rank `≤ 1 < 2 = P`. -/
theorem disproof_theorem2_rank_collapse :
    ∃ (arr0 : WidebandMimoArray) (paths : Fin 2 → PropagationPath),
      (∀ N_h N_v, 1 ≤ N_h → 1 ≤ N_v → (withDims arr0 N_h N_v 2).IsPhysical) ∧
      (∀ p : Fin 2, (paths p).amplitude ≠ 0) ∧
      ((paths 0).eod, (paths 0).aod) ≠ ((paths 1).eod, (paths 1).aod) ∧
      ∀ (N_h N_v L R : ℕ) (hL : L ≤ (withDims arr0 N_h N_v 2).numHoriz)
        (hR : R ≤ (withDims arr0 N_h N_v 2).numVert),
        (N_h - 2 + 1 > L ∧ L > 2) → (N_v - 2 + 1 > R ∧ R > 2) →
        (mp2dLeftFactor L R (withDims arr0 N_h N_v 2) paths).rank ≤ 1 ∧
        (mp3dAngleDoppler (withDims arr0 N_h N_v 2) paths L R 2 2 hL hR).rank ≤ 1 ∧
        (mp3dAngleDoppler (withDims arr0 N_h N_v 2) paths L R 2 2 hL hR).rank < 2 := by
  refine ⟨withDims aliasStatArray 5 5 2, rankCollapsePaths,
    fun N_h N_v hh hv ↦ (alias_isPhysical N_h N_v 2 hh hv (by decide)).1,
    fun p ↦ by fin_cases p <;> simp [rankCollapsePaths], ?_, ?_⟩
  · intro h; have h2 := congrArg Prod.snd h; dsimp [rankCollapsePaths] at h2
    exact Real.pi_ne_zero h2.symm
  · intro N_h N_v L R hL hR _ _
    have hsig : ∀ p : Fin 2,
        horizSignature (withDims (withDims aliasStatArray 5 5 2) N_h N_v 2)
          (rankCollapsePaths p) = 1 ∧
        vertSignature (withDims (withDims aliasStatArray 5 5 2) N_h N_v 2)
          (rankCollapsePaths p) = 1 := fun p ↦ by
      fin_cases p <;> simp [horizSignature_def, vertSignature_def, aliasStatArray,
        rankCollapsePaths]
    have hleft : (mp2dLeftFactor L R (withDims (withDims aliasStatArray 5 5 2) N_h N_v 2)
        rankCollapsePaths).rank ≤ 1 :=
      rank_all_ones_le_one _ fun ⟨r_1, l⟩ p ↦ by
        rw [mp2dLeftFactor_apply, (hsig p).1, (hsig p).2, one_pow, one_pow, mul_one]
    have hright : (mp3dDopplerRightFactor L R 2 2
        (withDims (withDims aliasStatArray 5 5 2) N_h N_v 2) rankCollapsePaths).rank ≤ 1 :=
      rank_all_ones_le_one _ fun p ⟨q_2, r_2, c⟩ ↦ by
        have hq0 : q_2.1 = 0 := by omega
        rw [mp3dDopplerRightFactor_apply, hq0, pow_zero, one_mul, mp2dRightFactor_apply,
          (hsig p).1, (hsig p).2, one_pow, one_pow, mul_one]
    have h3d : (mp3dAngleDoppler (withDims (withDims aliasStatArray 5 5 2) N_h N_v 2)
        rankCollapsePaths L R 2 2 hL hR).rank ≤ 1 := by
      rw [mp3dAngleDoppler_eq_factorization]; exact le_trans (Matrix.rank_mul_le_right _ _) hright
    exact ⟨hleft, h3d, lt_of_le_of_lt h3d (by decide)⟩

private noncomputable def erratumTimeArray : WidebandMimoArray :=
  { speedOfLight := 1, carrierFreq := 1, numHoriz := 2, numVert := 2, numSubcarriers := 2,
    horizSpacing := 1 / 2, vertSpacing := 1 / 2, firstSubcarrier := 1, subcarrierSpacing := 1,
    samplePeriod := 1, uePos := ![0, 0, 0], speed := 1 / 4, velElev := 0, velAzim := 0 }

private noncomputable def erratumTimePaths : Fin 2 → PropagationPath
  | 0 => { amplitude := 1, eoa := 0, aoa := Real.pi / 2, eod := 0, aod := 0, initDelay := 0 }
  | 1 => { amplitude := 2, eoa := 0, aoa := 0, eod := 0, aod := Real.pi / 6, initDelay := 0 }

/-- Counterexample to the literal transposed definition of `F_u` in Eq. (22): on a physical 2-path
array with `P = N_f = 2`, transposing `timePhaseMatrix` (`E_u ⊙ F_uᵀ`) produces a different matrix
from `channelMat`. -/
theorem erratum_timeMatrix_transpose_counterexample :
    ∃ (arr0 : WidebandMimoArray) (paths : Fin 2 → PropagationPath) (t : ℝ),
      let arr := withDims arr0 2 2 2
      arr.IsPhysical ∧ (∀ p : Fin 2, (paths p).amplitude ≠ 0) ∧
      ((paths 0).eod, (paths 0).aod) ≠ ((paths 1).eod, (paths 1).aod) ∧
      channelMat arr paths t ≠
        steeringMatrix arr paths * initialGainDiag arr paths *
          (initialDelayMatrix arr paths ⊙ (timePhaseMatrix arr paths t)ᵀ) := by
  refine ⟨erratumTimeArray, erratumTimePaths, 1, ?_,
    fun p ↦ by fin_cases p <;> simp [erratumTimePaths], ?_, ?_⟩
  · rw [WidebandMimoArray.isPhysical_def]; simp only [erratumTimeArray]; norm_num
  · intro h; have h2 := congrArg Prod.snd h; dsimp [erratumTimePaths] at h2; linarith [Real.pi_pos]
  · intro heq; rw [channelMat_eq_angularTime] at heq
    have hentry := congr_fun (congr_fun heq ((0 : Fin 2), (0 : Fin 2))) (1 : Fin 2)
    have hf01 : timePhaseMatrix (withDims erratumTimeArray 2 2 2) erratumTimePaths 1 0 1 = 1 := by
      simp [dopplerFreq_def, delayRate_def, WidebandMimoArray.velocityVec_def,
        PropagationPath.rxUnitVec_def, sphericalUnitVec_def, erratumTimeArray, erratumTimePaths,
        dotProduct, Fin.sum_univ_three]
    have hf10 : timePhaseMatrix (withDims erratumTimeArray 2 2 2) erratumTimePaths 1 1 0 = -1 := by
      rw [timePhaseMatrix_apply, show (2 * Real.pi *
          (dopplerFreq (withDims erratumTimeArray 2 2 2) (erratumTimePaths 1) -
            (withDims erratumTimeArray 2 2 2).subcarrierFreq 0 *
              delayRate (withDims erratumTimeArray 2 2 2) (erratumTimePaths 1)) * 1 : ℝ) = Real.pi
        by simp [dopplerFreq_def, delayRate_def, WidebandMimoArray.velocityVec_def,
             WidebandMimoArray.wavelength_def, WidebandMimoArray.subcarrierFreq_def,
             PropagationPath.rxUnitVec_def, sphericalUnitVec_def, erratumTimeArray,
             erratumTimePaths, dotProduct, Fin.sum_univ_three]; ring,
        mul_comm Complex.I, Complex.exp_pi_mul_I]
    have hsteer : ∀ p : Fin 2,
        steeringMatrix (withDims erratumTimeArray 2 2 2) erratumTimePaths (0, 0) p = 1 :=
      fun p ↦ by rw [steeringMatrix_apply, steeringVec_apply]; simp
    have hinit : ∀ p : Fin 2,
        initialDelayMatrix (withDims erratumTimeArray 2 2 2) erratumTimePaths p 1 = 1 :=
      fun p ↦ by fin_cases p <;> simp [erratumTimePaths]
    have hg0 : initialGainVec (withDims erratumTimeArray 2 2 2) erratumTimePaths 0 = 1 := by
      simp [erratumTimeArray, erratumTimePaths, dotProduct, Fin.sum_univ_three]
    have hg1 : initialGainVec (withDims erratumTimeArray 2 2 2) erratumTimePaths 1 = 2 := by
      simp [erratumTimeArray, erratumTimePaths, dotProduct, Fin.sum_univ_three]
    have hd01 : Matrix.diagonal
        (initialGainVec (withDims erratumTimeArray 2 2 2) erratumTimePaths) 0 1 = 0 :=
      Matrix.diagonal_apply_ne _ (by decide)
    have hd10 : Matrix.diagonal
        (initialGainVec (withDims erratumTimeArray 2 2 2) erratumTimePaths) 1 0 = 0 :=
      Matrix.diagonal_apply_ne _ (by decide)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, initialGainDiag_def, Matrix.hadamard_apply,
      Matrix.transpose_apply, hsteer, hinit, hd01, hd10] at hentry
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hg0, hg1, hf01, hf10] at hentry
    have hre := congrArg Complex.re hentry; norm_num at hre

private noncomputable def erratumAppendixBArray : WidebandMimoArray :=
  { erratumTimeArray with speed := 1 / 2 }

/-- Counterexample to the sum-of-powers rank claim in Appendix B:
on a physical 2-path array with `ω_{τ_p} * T = 1 / 2` for both paths and `Q = 2`,
`∑ q : Fin 2, dopplerPhaseDiag arr paths ^ (q : ℕ) = 0`, so its rank is `0 < 2 = P`. -/
theorem erratum_appendixB_sum_rank_counterexample :
    ∃ (arr : WidebandMimoArray) (paths : Fin 2 → PropagationPath),
      arr.IsPhysical ∧ (∀ p : Fin 2, (paths p).amplitude ≠ 0) ∧
      ((paths 0).eod, (paths 0).aod) ≠ ((paths 1).eod, (paths 1).aod) ∧
      ((paths 0).eoa, (paths 0).aoa) ≠ ((paths 1).eoa, (paths 1).aoa) ∧
      (∑ q : Fin 2, dopplerPhaseDiag arr paths ^ (q : ℕ)).rank = 0 ∧
      (∑ q : Fin 2, dopplerPhaseDiag arr paths ^ (q : ℕ)).rank < 2 := by
  refine ⟨erratumAppendixBArray, aliasPaths, ?_,
    fun p ↦ by fin_cases p <;> simp [aliasPaths],
    aliasPaths_angles_ne.1, aliasPaths_angles_ne.2, ?_⟩
  · rw [WidebandMimoArray.isPhysical_def]; simp only [erratumAppendixBArray, erratumTimeArray]
    norm_num
  · have hphase : ∀ p : Fin 2, dopplerPhase erratumAppendixBArray (aliasPaths p) = -1 := fun p ↦ by
      rw [dopplerPhase_def, show (2 * Real.pi * dopplerShiftFreq erratumAppendixBArray
          (aliasPaths p) * erratumAppendixBArray.samplePeriod : ℝ) = Real.pi by
        fin_cases p <;>
        · simp [dopplerShiftFreq_def, dopplerFreq_def, delayRate_def,
            WidebandMimoArray.velocityVec_def, WidebandMimoArray.wavelength_def,
            PropagationPath.rxUnitVec_def, sphericalUnitVec_def, erratumAppendixBArray,
            erratumTimeArray, aliasPaths, dotProduct, Fin.sum_univ_three, neg_div]; ring,
        mul_comm Complex.I, Complex.exp_pi_mul_I]
    have hzero : (∑ q : Fin 2, dopplerPhaseDiag erratumAppendixBArray aliasPaths ^ (q : ℕ)) =
      0 := by
      rw [Fin.sum_univ_two, dopplerPhaseDiag_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hphase]
    rw [hzero, Matrix.rank_zero]; exact ⟨rfl, by decide⟩

end Papers.arxiv_2208_01935

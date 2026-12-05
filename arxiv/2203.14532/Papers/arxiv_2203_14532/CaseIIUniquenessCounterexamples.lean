module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Chong He, Shaodan
   Ma, Wen Chen, "Joint Active and Passive Beamforming Design for IRS-Aided
   Radar-Communication", arXiv:2203.14532 (v1), https://arxiv.org/abs/2203.14532. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14532.CaseIISDR
public import Papers.arxiv_2203_14532.CaseISDR

import Mathlib.Analysis.Matrix.PosDef

/-!
# Case II Non-Uniqueness Counterexamples (Theorems 3 and 4)

Constructs a single shared `K = 1, L = 2, M = 2, Nt = 2, Nr = 2` `IrsRadcomChannels.ofULA`
instance with all physical channel vectors/matrices nonzero, `B(v') ≠ 0` for every unit-modulus
`v'`, simple positive eigenvalues of `Aᴴ A`, and non-orthogonal user channels for every `v'`,
showing that globally optimal solutions of `(P1)` without cross-correlation (`ISACV4.tex:636-641`)
and of `(P3)` (`ISACV4.tex:642`) can still satisfy `wr 0 ≠ 0` and `Z ≠ 0`.
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

private lemma hasSimplePosEigenvalues_of_charpoly_fin2
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) {a b : ℂ} (hab : a ≠ b)
    (hcp : M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    HasSimplePosEigenvalues M hM := by
  rw [hasSimplePosEigenvalues_iff]
  intro i j _ hij; by_contra hne
  have h01 : hM.eigenvalues 0 = hM.eigenvalues 1 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | exact hij | exact hij.symm
  have hroots : Multiset.map (RCLike.ofReal ∘ hM.eigenvalues) Finset.univ.val = {a, b} := by
    rw [← hM.roots_charpoly_eq_eigenvalues, hcp, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  rw [show (Finset.univ : Finset (Fin 2)).val = {0, 1} by decide, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Function.comp_apply, Function.comp_apply,
    h01] at hroots
  have hnd : Multiset.Nodup ({a, b} : Multiset ℂ) := by
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
    exact ⟨by simp [hab], Multiset.nodup_singleton _⟩
  rw [← hroots, Multiset.nodup_cons] at hnd; exact hnd.1 (Multiset.mem_singleton_self _)

private noncomputable def ceIVHd : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 : ℂ))

private noncomputable def ceIVHr : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))

private def ceIVGt : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ ((i.val + 1 : ℕ) : ℂ) * if j = 0 then 1 else -1

private def ceIVGr : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1

private def ceIVBeta : Fin 2 → ℂ := fun l : Fin 2 ↦ if l = 0 then 10 else 1

private noncomputable def ceIVTheta : Fin 2 → ℝ := fun l : Fin 2 ↦ if l = 0 then 0 else Real.pi / 2

private noncomputable def ceIVUlaChannel : IrsRadcomChannels 1 2 2 2 2 :=
  IrsRadcomChannels.ofULA ceIVHd ceIVHr ceIVGt ceIVGr ceIVBeta ceIVTheta
    (1 / 2) 1 1 (fun _ ↦ 1) 80000 0

private noncomputable def ceIVP₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)

private noncomputable def ceIVP₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else -1

private lemma ceIV_P_props :
    ceIVP₀ + ceIVP₁ = 1 ∧ ceIVP₀ * ceIVP₀ = ceIVP₀ ∧ ceIVP₁ * ceIVP₁ = ceIVP₁ ∧
      ceIVP₀ * ceIVP₁ = 0 ∧ ceIVP₁ * ceIVP₀ = 0 ∧
      ceIVP₀.PosSemidef ∧ ceIVP₁.PosSemidef := by
  have hP0 : ceIVP₀ =
      (1 / 2 : ℝ) • outerVec (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceIVP₀, outerVec_apply]
  have hP1 : ceIVP₁ = (1 / 2 : ℝ) •
      outerVec (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceIVP₁, outerVec_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_,
    hP0 ▸ (outerVec_posSemidef _).smul (by norm_num),
    hP1 ▸ (outerVec_posSemidef _).smul (by norm_num)⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceIVP₀, ceIVP₁, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;> norm_num

private lemma ceIV_steer_zero :
    ulaSteeringVec 2 (1 / 2) 1 0 = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ)) := by
  refine PiLp.ext fun i ↦ ?_; simp [ulaSteeringVec_apply]

private lemma ceIV_steer_pi_div_two :
    ulaSteeringVec 2 (1 / 2) 1 (Real.pi / 2) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i
  · simp [ulaSteeringVec_apply]
  · simp only [ulaSteeringVec_apply, Real.sin_pi_div_two, Nat.cast_one]
    rw [show (2 * Real.pi * (1 / 2 : ℝ) * 1 * 1 / 1 : ℝ) = Real.pi by ring,
      mul_comm Complex.I _, Complex.exp_pi_mul_I]; rfl

private lemma ceIV_A_eq :
    ceIVUlaChannel.targetMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then (11 : ℂ) else 9 := by
  rw [ceIVUlaChannel, IrsRadcomChannels.ofULA_targetMatrix, targetResponseMatrix_def]
  ext i j; rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp only [ceIVBeta, ceIVTheta, ↓reduceIte, one_ne_zero, ceIV_steer_zero,
    ceIV_steer_pi_div_two, Matrix.smul_apply, Matrix.vecMulVec_apply, WithLp.ofLp_toLp,
    Pi.star_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma ceIV_B_eq (v' : Fin 2 → ℂ) :
    irsInterferenceMatrix ceIVUlaChannel v' = (2 * (v' 0 + 2 * v' 1)) • ceIVP₁ := by
  rw [irsInterferenceMatrix_def, ceIVUlaChannel, IrsRadcomChannels.ofULA_irsBsRxChannel,
    IrsRadcomChannels.ofULA_bsIrsTxChannel]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ceIVGr, ceIVGt, ceIVP₁, irsMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.real_smul] <;> ring

private lemma ceIV_isWellPosed : ceIVUlaChannel.IsWellPosed := by
  rw [IrsRadcomChannels.isWellPosed_iff]; refine ⟨?_, fun _ ↦ ?_, ?_, ?_⟩ <;>
    norm_num [ceIVUlaChannel]

private lemma ceIV_fields_ne_zero :
    (∀ k : Fin 1, ceIVUlaChannel.directUserChannel k ≠ 0) ∧
      (∀ k : Fin 1, ceIVUlaChannel.irsUserChannel k ≠ 0) ∧
      ceIVUlaChannel.irsBsRxChannel ≠ 0 ∧ ceIVUlaChannel.bsIrsTxChannel ≠ 0 := by
  refine ⟨fun k h0 ↦ ?_, fun k h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0
    rw [ceIVUlaChannel, IrsRadcomChannels.ofULA_directUserChannel] at h; simp [ceIVHd] at h
  · have h := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0
    rw [ceIVUlaChannel, IrsRadcomChannels.ofULA_irsUserChannel] at h; simp [ceIVHr] at h
  · have h := congrFun (congrFun h0 0) 0
    rw [ceIVUlaChannel, IrsRadcomChannels.ofULA_irsBsRxChannel] at h; simp [ceIVGr] at h
  · have h := congrFun (congrFun h0 0) 0
    rw [ceIVUlaChannel, IrsRadcomChannels.ofULA_bsIrsTxChannel] at h; simp [ceIVGt] at h

private lemma ceIV_B_ne_zero (v' : Fin 2 → ℂ) (hv' : isUnitModulus v') :
    irsInterferenceMatrix ceIVUlaChannel v' ≠ 0 := fun h0 ↦ by
  have h00 := congrFun (congrFun h0 0) 0
  rw [ceIV_B_eq] at h00
  simp only [Matrix.smul_apply, smul_eq_mul, ceIVP₁, Complex.real_smul, Matrix.of_apply,
    ↓reduceIte, Matrix.zero_apply] at h00
  have hne : (2 : ℂ) * (((1 / 2 : ℝ) : ℂ) * 1) ≠ 0 := by norm_num
  have hz : v' 0 + 2 * v' 1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hne; linear_combination h00
  have hnorm : ‖(2 * v' 1 : ℂ)‖ ≤ ‖v' 0 + 2 * v' 1‖ + ‖(-v' 0 : ℂ)‖ := by
    calc ‖(2 * v' 1 : ℂ)‖ = ‖(v' 0 + 2 * v' 1) + (-v' 0)‖ := by ring_nf
      _ ≤ ‖v' 0 + 2 * v' 1‖ + ‖(-v' 0 : ℂ)‖ := norm_add_le _ _
  rw [hz, norm_zero, zero_add, norm_neg, norm_mul, isUnitModulus_iff.mp hv' 0,
    isUnitModulus_iff.mp hv' 1, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnorm
  norm_num at hnorm

private lemma ceIV_eff_unit (i : Fin 2) :
    effUserChannel ceIVUlaChannel (fun _ ↦ 1) 0 i = if i = 0 then (6 : ℂ) else 0 := by
  fin_cases i <;>
    simp [effUserChannel_apply, ceIVUlaChannel, ceIVHd, ceIVHr, ceIVGt] <;> norm_num

private lemma ceIV_radar_ge_of_cov {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hcov : R = (100 : ℂ) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) :
    ceIVUlaChannel.radarSinrMin ≤ radarSinr ceIVUlaChannel (fun _ ↦ 1) R := by
  have hBRB : irsInterferenceMatrix ceIVUlaChannel (fun _ ↦ 1) * R *
      (irsInterferenceMatrix ceIVUlaChannel (fun _ ↦ 1))ᴴ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceIV_B_eq, ceIVP₁, hcov, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
  have hQinv : ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv; simp
  rw [radarSinr_def, hBRB, zero_add, show (ceIVUlaChannel.noiseVar : ℂ) = 1 by
      simp [ceIVUlaChannel], hQinv, Matrix.mul_one, hcov, ceIV_A_eq]
  simp [ceIVUlaChannel, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, map_ofNat]
  norm_num

private lemma ceIV_crossCorr_le_of_cov {R : Matrix (Fin 2) (Fin 2) ℂ}
    (hcov : R = (100 : ℂ) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) :
    crossCorrPenalty ceIVUlaChannel R ≤ ceIVUlaChannel.crossCorrBound := by
  rw [hcov, crossCorrPenalty_def, ceIVUlaChannel, IrsRadcomChannels.ofULA_crossCorrBound,
    IrsRadcomChannels.ofULA_targetSteer]
  have h0 : ulaSteeringVec 2 (1 / 2) 1 (ceIVTheta 0) =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ)) := by
    simpa [ceIVTheta] using ceIV_steer_zero
  have h1 : ulaSteeringVec 2 (1 / 2) 1 (ceIVTheta 1) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) := by
    simpa [ceIVTheta] using ceIV_steer_pi_div_two
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_lt_one,
    Nat.not_lt_zero, lt_self_iff_false, ↓reduceIte]
  rw [h0, h1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma ceIV_trace_lower_bound {v' : Fin 2 → ℂ}
    {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R.PosSemidef)
    (hrad : ceIVUlaChannel.radarSinrMin ≤ radarSinr ceIVUlaChannel v' R) :
    200 ≤ R.trace.re := by
  rcases ceIV_P_props with ⟨hsum, h00, h11, h01, h10, hP0_psd, hP1_psd⟩
  have hP0_herm := hP0_psd.isHermitian
  have hP1_herm := hP1_psd.isHermitian
  have hR_herm := hR.isHermitian
  have htr1_real : (ceIVP₁ * R).trace = (((ceIVP₁ * R).trace.re : ℝ) : ℂ) := by
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hR_herm.eq,
      hP1_herm.eq, Matrix.trace_mul_comm]
  have htr1_nn : 0 ≤ (ceIVP₁ * R).trace.re := by
    simpa [Matrix.hermTraceInner_def, hP1_herm.eq] using hP1_psd.hermTraceInner_nonneg hR
  have htr0_nn : 0 ≤ (ceIVP₀ * R).trace.re := by
    simpa [Matrix.hermTraceInner_def, hP0_herm.eq] using hP0_psd.hermTraceInner_nonneg hR
  have hP1RP1 : ceIVP₁ * R * ceIVP₁ = (ceIVP₁ * R).trace • ceIVP₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceIVP₁, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, Complex.real_smul] <;>
      ring
  let z : ℂ := 2 * (v' 0 + 2 * v' 1)
  let c : ℝ := ‖z‖ ^ 2 * (ceIVP₁ * R).trace.re
  have hc_nn : 0 ≤ c := mul_nonneg (sq_nonneg _) htr1_nn
  have hBRB : irsInterferenceMatrix ceIVUlaChannel v' * R *
      (irsInterferenceMatrix ceIVUlaChannel v')ᴴ = (c : ℂ) • ceIVP₁ := by
    rw [ceIV_B_eq, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      hP1_herm.eq, hP1RP1, smul_smul, smul_smul, htr1_real, RCLike.star_def,
      show starRingEnd ℂ z * z * ((ceIVP₁ * R).trace.re : ℂ) = (c : ℂ) by
        rw [mul_comm (starRingEnd ℂ z) z, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul]]
  have hQinv : (irsInterferenceMatrix ceIVUlaChannel v' * R *
      (irsInterferenceMatrix ceIVUlaChannel v')ᴴ +
      (ceIVUlaChannel.noiseVar : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      ceIVP₀ + (((1 + c)⁻¹ : ℝ) : ℂ) • ceIVP₁ := by
    apply Matrix.inv_eq_right_inv
    rw [hBRB, show (ceIVUlaChannel.noiseVar : ℂ) = 1 by simp [ceIVUlaChannel], one_smul, ← hsum]
    have hden : (1 + c : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + c ≠ 0)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h00, h11, h01, h10, smul_zero, add_zero, zero_add]
    rw [smul_add, smul_smul, ← add_smul,
      show (((1 + c : ℝ)⁻¹ : ℝ) : ℂ) * (c : ℂ) + (((1 + c : ℝ)⁻¹ : ℝ) : ℂ) = 1 by
        push_cast; field_simp; ring, one_smul, hsum]
  have htr : radarSinr ceIVUlaChannel v' R =
      400 * (ceIVP₀ * R).trace.re + (4 / (1 + c)) * (ceIVP₁ * R).trace.re := by
    have hA_diag : ceIVUlaChannel.targetMatrix = (20 : ℂ) • ceIVP₀ + (2 : ℂ) • ceIVP₁ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ceIV_A_eq, ceIVP₀, ceIVP₁, Complex.real_smul] <;> norm_num
    have hAh_eq : ceIVUlaChannel.targetMatrixᴴ = ceIVUlaChannel.targetMatrix := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ceIV_A_eq, Matrix.conjTranspose_apply]
    rw [radarSinr_def, hQinv, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, hAh_eq, hA_diag]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, h00, h11, h01, h10, smul_zero, add_zero, zero_add, smul_smul]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
      smul_eq_mul,
      show ((20 : ℂ) * 20 * (ceIVP₀ * R).trace).re = 400 * (ceIVP₀ * R).trace.re by
        rw [show (20 : ℂ) * 20 = (400 : ℂ) by norm_num]; simp [Complex.mul_re],
      show ((2 : ℂ) * ((((1 + c)⁻¹ : ℝ) : ℂ) * 2) * (ceIVP₁ * R).trace).re =
          (4 / (1 + c)) * (ceIVP₁ * R).trace.re by
        rw [htr1_real,
          show (2 : ℂ) * ((((1 + c)⁻¹ : ℝ) : ℂ) * 2) = ((4 * (1 + c)⁻¹ : ℝ) : ℂ) by
            push_cast; ring,
          ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, div_eq_mul_inv]]
  have h4le : 4 / (1 + c) ≤ 400 :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have htr_sum : (ceIVP₀ * R).trace.re + (ceIVP₁ * R).trace.re = R.trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum, Matrix.one_mul]
  have hrad' : 80000 ≤ radarSinr ceIVUlaChannel v' R := by simpa [ceIVUlaChannel] using hrad
  rw [htr] at hrad'
  have hprod : (4 / (1 + c)) * (ceIVP₁ * R).trace.re ≤ 400 * (ceIVP₁ * R).trace.re :=
    mul_le_mul_of_nonneg_right h4le htr1_nn
  linarith

private lemma ceIV_hasSimplePosEigenvalues :
    HasSimplePosEigenvalues (ceIVUlaChannel.targetMatrixᴴ * ceIVUlaChannel.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ceIVUlaChannel.targetMatrix) := by
  refine hasSimplePosEigenvalues_of_charpoly_fin2 _ (by norm_num : (400 : ℂ) ≠ 4) ?_
  have hmat : ceIVUlaChannel.targetMatrixᴴ * ceIVUlaChannel.targetMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (202 : ℂ) else 198 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ceIV_A_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        map_ofNat] <;> norm_num
  rw [hmat, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
    ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, map_ofNat]
  ring

private lemma ceIV_nonOrthogonal (v' : Fin 2 → ℂ) (hv' : isUnitModulus v') :
    NonOrthogonalToPosEigenvectors ceIVUlaChannel v' := by
  rw [nonOrthogonalToPosEigenvectors_iff]; intro k e he ⟨π, _, hAe⟩
  obtain rfl := Fin.eq_zero k
  have hmat : ceIVUlaChannel.targetMatrixᴴ * ceIVUlaChannel.targetMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (202 : ℂ) else 198 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ceIV_A_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        map_ofNat] <;> norm_num
  have hAe0 : (202 : ℂ) * e 0 + 198 * e 1 = (π : ℂ) * e 0 := by
    simpa [hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAe 0
  have hAe1 : (198 : ℂ) * e 0 + 202 * e 1 = (π : ℂ) * e 1 := by
    simpa [hmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAe 1
  let s : ℂ := star (v' 0) + 2 * star (v' 1)
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hnorm : ‖(2 * star (v' 1) : ℂ)‖ ≤ ‖s‖ + ‖(-star (v' 0) : ℂ)‖ := by
      calc ‖(2 * star (v' 1) : ℂ)‖ = ‖s + (-star (v' 0))‖ := by simp [s]
        _ ≤ ‖s‖ + ‖(-star (v' 0) : ℂ)‖ := norm_add_le _ _
    rw [hs0, norm_zero, zero_add, norm_neg, norm_mul, norm_star, norm_star,
      isUnitModulus_iff.mp hv' 0, isUnitModulus_iff.mp hv' 1, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hnorm
    norm_num at hnorm
  have hch0 : effUserChannel ceIVUlaChannel v' 0 0 = 3 + s := by
    simp only [effUserChannel_apply, ceIVUlaChannel, IrsRadcomChannels.ofULA_directUserChannel,
      IrsRadcomChannels.ofULA_irsUserChannel, IrsRadcomChannels.ofULA_bsIrsTxChannel, ceIVHd,
      ceIVHr, ceIVGt, Fin.sum_univ_two, s]
    norm_num
  have hch1 : effUserChannel ceIVUlaChannel v' 0 1 = 3 - s := by
    simp only [effUserChannel_apply, ceIVUlaChannel, IrsRadcomChannels.ofULA_directUserChannel,
      IrsRadcomChannels.ofULA_irsUserChannel, IrsRadcomChannels.ofULA_bsIrsTxChannel, ceIVHd,
      ceIVHr, ceIVGt, Fin.sum_univ_two, s]
    norm_num; ring
  have hdiff : ((4 : ℂ) - (π : ℂ)) * (e 0 - e 1) = 0 := by linear_combination hAe0 - hAe1
  have hsum : ((400 : ℂ) - (π : ℂ)) * (e 0 + e 1) = 0 := by linear_combination hAe0 + hAe1
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, hch0, hch1]
  rcases mul_eq_zero.mp hdiff with hpi | heq
  · have h400 : (400 : ℂ) - (π : ℂ) ≠ 0 := by
      intro h0; have : (4 : ℂ) = 400 := by linear_combination hpi - h0
      norm_num at this
    have hesum : e 0 + e 1 = 0 := (mul_eq_zero.mp hsum).resolve_left h400
    have he1 : e 1 = -e 0 := by linear_combination hesum
    have he0 : e 0 ≠ 0 := fun h0 ↦ he (PiLp.ext fun i ↦ by fin_cases i <;> simp [h0, he1])
    have hval : e.ofLp 0 * starRingEnd ℂ (3 + s) + e.ofLp 1 * starRingEnd ℂ (3 - s) =
        2 * starRingEnd ℂ s * e.ofLp 0 := by
      rw [show e.ofLp 1 = -e.ofLp 0 from he1]; simp only [map_add, map_sub, map_ofNat]; ring
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (star_ne_zero.mpr hs_ne)) he0
  · have he1 : e 1 = e 0 := by linear_combination -heq
    have he0 : e 0 ≠ 0 := fun h0 ↦ he (PiLp.ext fun i ↦ by fin_cases i <;> simp [h0, he1])
    have hval : e.ofLp 0 * starRingEnd ℂ (3 + s) + e.ofLp 1 * starRingEnd ℂ (3 - s) =
        6 * e.ofLp 0 := by
      rw [show e.ofLp 1 = e.ofLp 0 from he1]; simp only [map_add, map_sub, map_ofNat]; ring
    rw [hval]
    exact mul_ne_zero (by norm_num) he0

/-- Explicit `K = 1, L = 2, M = 2, Nt = 2, Nr = 2` `IrsRadcomChannels.ofULA` counterexample with
nonzero `directUserChannel`, `irsUserChannel`, `G_r`, `G_t`, `B(v') ≠ 0` for all unit-modulus
`v'`, simple positive eigenvalues of `Aᴴ A`, and non-orthogonal user channels where a jointly
optimal tuple `(v, wc, wr)` of `IsCaseIINoCrossCorrFeasible` has nonzero dedicated radar
beamformer `wr 0 ≠ 0` (`ISACV4.tex:636-641`). -/
theorem caseII_theorem3_uniqueness_counterexample :
    ∃ (K L M Nt Nr : ℕ) (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
      (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)),
      ch.IsWellPosed ∧
      (∀ k : Fin K, ch.directUserChannel k ≠ 0) ∧
      (∀ k : Fin K, ch.irsUserChannel k ≠ 0) ∧
      ch.irsBsRxChannel ≠ 0 ∧ ch.bsIrsTxChannel ≠ 0 ∧
      (∀ v' : Fin M → ℂ, isUnitModulus v' → irsInterferenceMatrix ch v' ≠ 0) ∧
      HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
        (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix) ∧
      (∀ v' : Fin M → ℂ, isUnitModulus v' → NonOrthogonalToPosEigenvectors ch v') ∧
      IsCaseIINoCrossCorrFeasible ch v wc wr ∧
      (∀ v' wc' wr', IsCaseIINoCrossCorrFeasible ch v' wc' wr' →
        totalTxPower wc wr ≤ totalTxPower wc' wr') ∧
      ∃ i : Fin Nt, wr i ≠ 0 := by
  let v : Fin 2 → ℂ := fun _ ↦ 1
  let wc : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (8 : ℂ))
  let wr : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    fun j ↦ if j = 0 then WithLp.toLp 2 (fun _ : Fin 2 ↦ (6 : ℂ)) else 0
  have hv : isUnitModulus v := isUnitModulus_iff.mpr fun _ ↦ by simp [v]
  have hcov : txCovariance wc wr = (100 : ℂ) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [txCovariance_def, wc, wr, outerVec_apply, Fin.sum_univ_two] <;> norm_num
  have hpow : totalTxPower wc wr = 200 := by
    rw [totalTxPower_eq_trace_txCovariance, hcov]; simp [Matrix.trace]; norm_num
  have hfeas : IsCaseIINoCrossCorrFeasible ceIVUlaChannel v wc wr := by
    rw [isCaseIINoCrossCorrFeasible_iff]; refine ⟨hv, fun k ↦ ?_, ceIV_radar_ge_of_cov hcov⟩
    obtain rfl := Fin.eq_zero k
    have heff : (effUserChannel ceIVUlaChannel v 0).ofLp =
        fun i : Fin 2 ↦ if i = 0 then (6 : ℂ) else 0 := funext ceIV_eff_unit
    rw [commSinr_def, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, zero_add, Fin.sum_univ_two,
      show inner ℂ (effUserChannel ceIVUlaChannel v 0) (wc 0) = 48 by
        rw [PiLp.inner_apply, heff]
        simp only [Fin.isValue, RCLike.inner_apply, Fin.sum_univ_two, ↓reduceIte, one_ne_zero,
          map_zero, mul_zero, add_zero, map_ofNat]
        norm_num,
      show inner ℂ (effUserChannel ceIVUlaChannel v 0) (wr 0) = 36 by
        rw [PiLp.inner_apply, heff]
        simp only [wr, Fin.isValue, RCLike.inner_apply, Fin.sum_univ_two, ↓reduceIte,
          one_ne_zero, map_zero, mul_zero, add_zero, map_ofNat]
        norm_num,
      show inner ℂ (effUserChannel ceIVUlaChannel v 0) (wr 1) = 0 by simp [wr]]
    norm_num [ceIVUlaChannel]
  rcases ceIV_fields_ne_zero with ⟨hd, hr, hGr, hGt⟩
  refine ⟨1, 2, 2, 2, 2, ceIVUlaChannel, v, wc, wr, ceIV_isWellPosed, hd, hr, hGr, hGt,
    ceIV_B_ne_zero, ceIV_hasSimplePosEigenvalues, ceIV_nonOrthogonal, hfeas,
    fun v' wc' wr' hfeas' ↦ ?_, ⟨0, fun h0 ↦ ?_⟩⟩
  · have h' := isCaseIINoCrossCorrFeasible_iff.mp hfeas'
    rw [hpow, totalTxPower_eq_trace_txCovariance]
    exact ceIV_trace_lower_bound (txCovariance_posSemidef wc' wr') h'.2.2
  · have h00 := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0; simp [wr] at h00

/-- Explicit `K = 1, L = 2, M = 2, Nt = 2, Nr = 2` `IrsRadcomChannels.ofULA` counterexample
showing non-uniqueness of `Z = 0` in `(P3)`: `ch` has nonzero `directUserChannel`,
`irsUserChannel`, `G_t`, `G_r`, `B(v') ≠ 0` for every unit-modulus `v'`, simple positive
eigenvalues of `Aᴴ A`, and non-orthogonal user channels, yet admits a globally optimal tuple
`(v, W, Z)` of `IsCaseIISDRFeasible` satisfying `Z ≠ 0` (`ISACV4.tex:642`). -/
theorem caseII_theorem4_uniqueness_counterexample :
    ∃ (K L M Nt Nr : ℕ) (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
      (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ),
      ch.IsWellPosed ∧
      (∀ k : Fin K, ch.directUserChannel k ≠ 0) ∧
      (∀ k : Fin K, ch.irsUserChannel k ≠ 0) ∧
      ch.irsBsRxChannel ≠ 0 ∧ ch.bsIrsTxChannel ≠ 0 ∧
      (∀ v' : Fin M → ℂ, isUnitModulus v' → irsInterferenceMatrix ch v' ≠ 0) ∧
      HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
        (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix) ∧
      (∀ v' : Fin M → ℂ, isUnitModulus v' → NonOrthogonalToPosEigenvectors ch v') ∧
      IsCaseIISDRFeasible ch v W Z ∧
      (∀ v' W' Z', IsCaseIISDRFeasible ch v' W' Z' →
        caseIISDRObjective W Z ≤ caseIISDRObjective W' Z') ∧
      Z ≠ 0 := by
  let v : Fin 2 → ℂ := fun _ ↦ 1
  let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ outerVec (WithLp.toLp 2 (fun _ : Fin 2 ↦ (8 : ℂ)))
  let Z : Matrix (Fin 2) (Fin 2) ℂ := outerVec (WithLp.toLp 2 (fun _ : Fin 2 ↦ (6 : ℂ)))
  have hv : isUnitModulus v := isUnitModulus_iff.mpr fun _ ↦ by simp [v]
  have hcov : sdrCovariance W Z = (100 : ℂ) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sdrCovariance_def, W, Z, outerVec_apply] <;> norm_num
  have hobj : caseIISDRObjective W Z = 200 := by
    rw [caseIISDRObjective_eq_trace, hcov]; simp [Matrix.trace]; norm_num
  have hfeas : IsCaseIISDRFeasible ceIVUlaChannel v W Z := by
    rw [isCaseIISDRFeasible_iff]
    refine ⟨fun _ ↦ outerVec_posSemidef _, outerVec_posSemidef _, hv, fun k ↦ ?_, ?_, ?_⟩
    · obtain rfl := Fin.eq_zero k
      rw [show (effUserChannel ceIVUlaChannel v 0).ofLp = fun i : Fin 2 ↦
          if i = 0 then (6 : ℂ) else 0 from funext ceIV_eff_unit, hcov]
      simp [ceIVUlaChannel, W, outerVec_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    · exact ceIV_radar_ge_of_cov hcov
    · exact ceIV_crossCorr_le_of_cov hcov
  rcases ceIV_fields_ne_zero with ⟨hd, hr, hGr, hGt⟩
  refine ⟨1, 2, 2, 2, 2, ceIVUlaChannel, v, W, Z, ceIV_isWellPosed, hd, hr, hGr, hGt,
    ceIV_B_ne_zero, ceIV_hasSimplePosEigenvalues, ceIV_nonOrthogonal, hfeas,
    fun v' W' Z' hfeas' ↦ ?_, fun h0 ↦ ?_⟩
  · rcases isCaseIISDRFeasible_iff.mp hfeas' with ⟨hW', hZ', _, _, hrad', _⟩
    rw [hobj, caseIISDRObjective_eq_trace]
    exact ceIV_trace_lower_bound (sdrCovariance_posSemidef hW' hZ') hrad'
  · have h00 := congrFun (congrFun h0 0) 0; simp [Z, outerVec_apply] at h00

end Papers.arxiv_2203_14532

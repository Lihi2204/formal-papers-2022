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

public import Papers.arxiv_2203_14532.CaseISDR
public import Papers.arxiv_2203_14532.SystemModel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Exact Case II Radar SINR Zero-Radar Infeasibility Counterexample

Constructs an explicit `K = 2, L = 3, M = 3, Nt = 3, Nr = 3` `IrsRadcomChannels.ofULA`
instance with all physical channel vectors/matrices nonzero, simple positive eigenvalues of
`Aᴴ A`, non-orthogonal effective user channels, and `1 ≤ ∑ k, r_{k,th} / (1 + r_{k,th})`
showing that `IsCaseIINoCrossCorrFeasible` is feasible with nonzero radar beamformers `wr₀ ≠ 0`,
yet infeasible for every zero-radar choice `wr = 0` (`ISACV4.tex:636-641`).
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

private lemma mul_vecMulVec_self_mul_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (w : Fin n → ℂ) :
    M * Matrix.vecMulVec w (star w) * Mᴴ = Matrix.vecMulVec (M *ᵥ w) (star (M *ᵥ w)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

private noncomputable def ceIII_omega : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))

private lemma ceIII_omega_pow_three : ceIII_omega ^ 3 = 1 := by
  rw [ceIII_omega, ← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]

private lemma ceIII_omega_pow_four : ceIII_omega ^ 4 = ceIII_omega := by
  calc ceIII_omega ^ 4 = ceIII_omega ^ 3 * ceIII_omega := by ring
    _ = 1 * ceIII_omega := by rw [ceIII_omega_pow_three]
    _ = ceIII_omega := one_mul _

private lemma ceIII_omega_pow_five : ceIII_omega ^ 5 = ceIII_omega ^ 2 := by
  calc ceIII_omega ^ 5 = ceIII_omega ^ 3 * ceIII_omega ^ 2 := by ring
    _ = 1 * ceIII_omega ^ 2 := by rw [ceIII_omega_pow_three]
    _ = ceIII_omega ^ 2 := one_mul _

private lemma ceIII_omega_pow_six : ceIII_omega ^ 6 = 1 := by
  calc ceIII_omega ^ 6 = (ceIII_omega ^ 3) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [ceIII_omega_pow_three]
    _ = 1 := one_pow _

private lemma ceIII_omega_pow_eight : ceIII_omega ^ 8 = ceIII_omega ^ 2 := by
  calc ceIII_omega ^ 8 = ceIII_omega ^ 6 * ceIII_omega ^ 2 := by ring
    _ = 1 * ceIII_omega ^ 2 := by rw [ceIII_omega_pow_six]
    _ = ceIII_omega ^ 2 := one_mul _

private lemma ceIII_omega_pow_ten : ceIII_omega ^ 10 = ceIII_omega := by
  calc ceIII_omega ^ 10 = ceIII_omega ^ 6 * ceIII_omega ^ 4 := by ring
    _ = 1 * ceIII_omega := by rw [ceIII_omega_pow_six, ceIII_omega_pow_four]
    _ = ceIII_omega := one_mul _

private lemma ceIII_omega_pow_twelve : ceIII_omega ^ 12 = 1 := by
  calc ceIII_omega ^ 12 = (ceIII_omega ^ 6) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [ceIII_omega_pow_six]
    _ = 1 := one_pow _

private lemma ceIII_omega_ne_one : ceIII_omega ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [ceIII_omega, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three] at hre
  norm_num at hre

private lemma ceIII_omega_sum : 1 + ceIII_omega + ceIII_omega ^ 2 = 0 := by
  have hfac : (ceIII_omega - 1) * (1 + ceIII_omega + ceIII_omega ^ 2) = ceIII_omega ^ 3 - 1 := by
    ring
  rw [ceIII_omega_pow_three, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ceIII_omega_ne_one)

private lemma ceIII_star_omega : star ceIII_omega = ceIII_omega ^ 2 := by
  have hmul : ceIII_omega * star ceIII_omega = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ceIII_omega,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _)
    (hmul.trans (by
      calc (1 : ℂ) = ceIII_omega ^ 3 := ceIII_omega_pow_three.symm
        _ = ceIII_omega * ceIII_omega ^ 2 := by ring))

private noncomputable def ceIIITheta : Fin 3 → ℝ := fun l : Fin 3 ↦
  if l = 0 then 0 else if l = 1 then Real.arcsin (2 / 3) else -Real.arcsin (2 / 3)

private noncomputable def ceIIISteer (l : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  ulaSteeringVec 3 (1 / 2) 1 (ceIIITheta l)

private lemma ceIIISteer_0 (i : Fin 3) : (ceIIISteer 0).ofLp i = 1 := by
  simp [ceIIISteer, ulaSteeringVec_apply, ceIIITheta]

private lemma ceIIISteer_1 (i : Fin 3) : (ceIIISteer 1).ofLp i = ceIII_omega ^ (i : ℕ) := by
  rw [ceIIISteer, ulaSteeringVec_apply, ceIIITheta]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte,
    Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)]
  rw [ceIII_omega, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma ceIIISteer_2 (i : Fin 3) :
    (ceIIISteer 2).ofLp i = star (ceIII_omega ^ (i : ℕ)) := by
  rw [ceIIISteer, ulaSteeringVec_apply, ceIIITheta]
  simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ↓reduceIte, Real.sin_neg,
    Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)]
  rw [ceIII_omega, ← Complex.exp_nat_mul, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_natCast, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

private lemma ceIIISteer_dot (l m : Fin 3) :
    star (ceIIISteer l).ofLp ⬝ᵥ (ceIIISteer m).ofLp = if l = m then (3 : ℂ) else 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  fin_cases l <;> fin_cases m <;>
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceEq, Pi.star_apply, ceIIISteer_0, ceIIISteer_1, ceIIISteer_2, star_one,
      star_pow, ceIII_star_omega, ↓reduceIte] <;>
    ring_nf <;>
    (try simp only [ceIII_omega_pow_three, ceIII_omega_pow_four, ceIII_omega_pow_five,
      ceIII_omega_pow_six, ceIII_omega_pow_eight, ceIII_omega_pow_ten, ceIII_omega_pow_twelve]) <;>
    first | (norm_num; done) | linear_combination ceIII_omega_sum

private noncomputable def ceIIIP (l : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 3 : ℝ) • outerVec (ceIIISteer l)

private lemma ceIIIP_posSemidef (l : Fin 3) : (ceIIIP l).PosSemidef :=
  (outerVec_posSemidef _).smul (by norm_num)

private lemma ceIIIP_mul (l m : Fin 3) :
    ceIIIP l * ceIIIP m = if l = m then ceIIIP l else 0 := by
  ext i j
  have hmul : (ceIIIP l * ceIIIP m) i j = ((1 / 3 : ℂ) * (1 / 3 : ℂ)) *
      (((ceIIISteer l).ofLp i * star ((ceIIISteer m).ofLp j)) *
        (star (ceIIISteer l).ofLp ⬝ᵥ (ceIIISteer m).ofLp)) := by
    simp only [ceIIIP, Matrix.mul_apply, Matrix.smul_apply, outerVec_apply,
      Complex.real_smul, dotProduct, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
  rw [hmul, ceIIISteer_dot l m]
  split_ifs with h
  · subst h; simp only [ceIIIP, Matrix.smul_apply, outerVec_apply, Complex.real_smul]
    push_cast; ring
  · simp

private lemma ceIIIP_trace (l : Fin 3) : (ceIIIP l).trace = 1 := by
  have hre : (outerVec (ceIIISteer l)).trace.re = 3 := by
    rw [outerVec_trace_re, ceIIISteer, norm_sq_ulaSteeringVec]
    norm_num
  have him : (outerVec (ceIIISteer l)).trace.im = 0 := by
    rw [Matrix.trace, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.diag_apply, outerVec_apply, RCLike.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_im]
  have htr : (outerVec (ceIIISteer l)).trace = 3 := Complex.ext hre him
  rw [ceIIIP, Matrix.trace_smul, Complex.real_smul, htr]
  norm_num

private lemma ceIIIP_sum : ceIIIP 0 + ceIIIP 1 + ceIIIP 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.one_apply, ceIIIP, Matrix.smul_apply, outerVec_apply,
      Complex.real_smul, ceIIISteer_0, ceIIISteer_1, ceIIISteer_2, star_one, star_pow,
      ceIII_star_omega, Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.reduceEq, ↓reduceIte] <;>
    push_cast <;>
    ring_nf <;>
    (try simp only [ceIII_omega_pow_three, ceIII_omega_pow_four, ceIII_omega_pow_five,
      ceIII_omega_pow_six, ceIII_omega_pow_eight, ceIII_omega_pow_ten, ceIII_omega_pow_twelve]) <;>
    first | (norm_num; done) | linear_combination (1 / 3 : ℂ) * ceIII_omega_sum

private noncomputable def ceIIIHd : Fin 2 → EuclideanSpace ℂ (Fin 3) :=
  fun k ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ if i.val = k.val then (1 : ℂ) else 0)

private noncomputable def ceIIIHr : Fin 2 → EuclideanSpace ℂ (Fin 3) :=
  fun k ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ if i.val = k.val then (1 : ℂ) else 0)

private def ceIIIBeta : Fin 3 → ℂ :=
  fun l : Fin 3 ↦ if l = 0 then (3 : ℂ) else if l = 1 then 2 else 1

private noncomputable def ceIIIGr : Matrix (Fin 3) (Fin 3) ℂ :=
  (100 : ℂ) • targetResponseMatrix ceIIIBeta ceIIISteer ceIIISteer

private noncomputable def ceIIInfeasChannel : IrsRadcomChannels 2 3 3 3 3 :=
  IrsRadcomChannels.ofULA ceIIIHd ceIIIHr 1 ceIIIGr ceIIIBeta ceIIITheta
    (1 / 2) 1 1 (fun _ ↦ 1) (1 / 4000) 0

private lemma ceIIInfeas_Gr_eq :
    ceIIIGr = (100 : ℂ) • ceIIInfeasChannel.targetMatrix := by
  rw [ceIIIGr, ceIIInfeasChannel, IrsRadcomChannels.ofULA_targetMatrix]
  rfl

private lemma ceIIInfeas_A_eq :
    ceIIInfeasChannel.targetMatrix =
      (9 : ℂ) • ceIIIP 0 + (6 : ℂ) • ceIIIP 1 + (3 : ℂ) • ceIIIP 2 := by
  rw [ceIIInfeasChannel, IrsRadcomChannels.ofULA_targetMatrix, targetResponseMatrix_def,
    Fin.sum_univ_three]
  ext i j
  simp only [ceIIIBeta, ceIIIP, ceIIISteer, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, outerVec_apply, Complex.real_smul, Pi.star_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  push_cast; ring

private lemma ceIIInfeas_A_herm :
    ceIIInfeasChannel.targetMatrixᴴ = ceIIInfeasChannel.targetMatrix := by
  rw [ceIIInfeas_A_eq]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_ofNat,
    (ceIIIP_posSemidef 0).isHermitian.eq, (ceIIIP_posSemidef 1).isHermitian.eq,
    (ceIIIP_posSemidef 2).isHermitian.eq]

private lemma ceIIInfeas_AA_eq :
    ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix =
      (81 : ℂ) • ceIIIP 0 + (36 : ℂ) • ceIIIP 1 + (9 : ℂ) • ceIIIP 2 := by
  rw [ceIIInfeas_A_herm, ceIIInfeas_A_eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ceIIIP_mul,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_zero, add_zero, zero_add, smul_smul]
  norm_num

private lemma ceIIInfeas_eigenvector_mem {e : EuclideanSpace ℂ (Fin 3)} (he : e ≠ 0) {π : ℝ}
    (hAe : (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix) *ᵥ e.ofLp =
      (π : ℂ) • e.ofLp) :
    (π = 81 ∧ ceIIIP 0 *ᵥ e.ofLp = e.ofLp) ∨
      (π = 36 ∧ ceIIIP 1 *ᵥ e.ofLp = e.ofLp) ∨
      (π = 9 ∧ ceIIIP 2 *ᵥ e.ofLp = e.ofLp) := by
  have hsum_e : ceIIIP 0 *ᵥ e.ofLp + ceIIIP 1 *ᵥ e.ofLp + ceIIIP 2 *ᵥ e.ofLp = e.ofLp := by
    rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, ceIIIP_sum, Matrix.one_mulVec]
  have hproj (l : Fin 3) (c : ℝ)
      (hl : ceIIIP l * (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix) =
        (c : ℂ) • ceIIIP l) :
      ((c - π : ℝ) : ℂ) • (ceIIIP l *ᵥ e.ofLp) = 0 := by
    have hmul := congrArg (ceIIIP l *ᵥ ·) hAe
    rw [Matrix.mulVec_mulVec, hl, Matrix.smul_mulVec, Matrix.mulVec_smul] at hmul
    rw [Complex.ofReal_sub, sub_smul, hmul, sub_self]
  have h0eq : ceIIIP 0 * (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix) =
      ((81 : ℝ) : ℂ) • ceIIIP 0 := by
    rw [ceIIInfeas_AA_eq]
    simp only [Matrix.mul_add, Matrix.mul_smul, ceIIIP_mul, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, smul_zero, add_zero]; norm_num
  have h1eq : ceIIIP 1 * (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix) =
      ((36 : ℝ) : ℂ) • ceIIIP 1 := by
    rw [ceIIInfeas_AA_eq]
    simp only [Matrix.mul_add, Matrix.mul_smul, ceIIIP_mul, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, smul_zero, zero_add, add_zero]; norm_num
  have h2eq : ceIIIP 2 * (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix) =
      ((9 : ℝ) : ℂ) • ceIIIP 2 := by
    rw [ceIIInfeas_AA_eq]
    simp only [Matrix.mul_add, Matrix.mul_smul, ceIIIP_mul, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, smul_zero, zero_add]; norm_num
  have hp0 := hproj 0 81 h0eq
  have hp1 := hproj 1 36 h1eq
  have hp2 := hproj 2 9 h2eq
  by_cases h0 : ceIIIP 0 *ᵥ e.ofLp = 0
  · by_cases h1 : ceIIIP 1 *ᵥ e.ofLp = 0
    · have h2 : ceIIIP 2 *ᵥ e.ofLp ≠ 0 := fun h20 ↦ by
        rw [h0, h1, h20, add_zero, add_zero] at hsum_e
        exact he (PiLp.ext fun i ↦ congrFun hsum_e.symm i)
      have hpi : π = 9 := by
        have hz := (smul_eq_zero.mp hp2).resolve_right h2
        linarith [Complex.ofReal_eq_zero.mp hz]
      rw [h0, h1, zero_add, zero_add] at hsum_e
      exact Or.inr (Or.inr ⟨hpi, hsum_e⟩)
    · have hpi : π = 36 := by
        have hz := (smul_eq_zero.mp hp1).resolve_right h1
        linarith [Complex.ofReal_eq_zero.mp hz]
      have h2 : ceIIIP 2 *ᵥ e.ofLp = 0 := (smul_eq_zero.mp hp2).resolve_left
        (Complex.ofReal_ne_zero.mpr (by linarith))
      rw [h0, h2, zero_add, add_zero] at hsum_e
      exact Or.inr (Or.inl ⟨hpi, hsum_e⟩)
  · have hpi : π = 81 := by
      have hz := (smul_eq_zero.mp hp0).resolve_right h0
      linarith [Complex.ofReal_eq_zero.mp hz]
    have h1 : ceIIIP 1 *ᵥ e.ofLp = 0 := (smul_eq_zero.mp hp1).resolve_left
      (Complex.ofReal_ne_zero.mpr (by linarith))
    have h2 : ceIIIP 2 *ᵥ e.ofLp = 0 := (smul_eq_zero.mp hp2).resolve_left
      (Complex.ofReal_ne_zero.mpr (by linarith))
    rw [h1, h2, add_zero, add_zero] at hsum_e
    exact Or.inl ⟨hpi, hsum_e⟩

private lemma ceIIInfeas_eigenvector_collinear {l : Fin 3} {e : EuclideanSpace ℂ (Fin 3)}
    (he : e ≠ 0) (hl : ceIIIP l *ᵥ e.ofLp = e.ofLp) :
    ∃ c : ℂ, c ≠ 0 ∧ e = c • ceIIISteer l := by
  let c : ℂ := (1 / 3 : ℂ) * (star (ceIIISteer l).ofLp ⬝ᵥ e.ofLp)
  have heq : e = c • ceIIISteer l := PiLp.ext fun i ↦ by
    rw [← congrFun hl i]
    simp only [ceIIIP, Matrix.mulVec, dotProduct, Matrix.smul_apply, outerVec_apply,
      Complex.real_smul, Pi.star_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul, c]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  refine ⟨c, fun hc0 ↦ he ?_, heq⟩
  rw [heq, hc0, zero_smul]

private lemma ceIIInfeas_hasSimplePosEigenvalues :
    HasSimplePosEigenvalues (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ceIIInfeasChannel.targetMatrix) := by
  rw [hasSimplePosEigenvalues_iff]
  let hAA := Matrix.isHermitian_conjTranspose_mul_self ceIIInfeasChannel.targetMatrix
  let b := hAA.eigenvectorBasis
  intro i j _ hij
  by_contra hne
  have hbi_ne : b i ≠ 0 := fun h0 ↦ by
    have hn := b.norm_eq_one i; rw [h0, norm_zero] at hn; norm_num at hn
  have hbj_ne : b j ≠ 0 := fun h0 ↦ by
    have hn := b.norm_eq_one j; rw [h0, norm_zero] at hn; norm_num at hn
  have hAi : (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix) *ᵥ
      (b i).ofLp = (hAA.eigenvalues i : ℂ) • (b i).ofLp := by
    ext r; simpa [Complex.real_smul, b] using congrFun (hAA.mulVec_eigenvectorBasis i) r
  have hAj : (ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix) *ᵥ
      (b j).ofLp = (hAA.eigenvalues j : ℂ) • (b j).ofLp := by
    ext r; simpa [Complex.real_smul, b] using congrFun (hAA.mulVec_eigenvectorBasis j) r
  have horth : inner ℂ (b i) (b j) = 0 := b.inner_eq_zero hne
  have same_col {l : Fin 3} (hli : ceIIIP l *ᵥ (b i).ofLp = (b i).ofLp)
      (hlj : ceIIIP l *ᵥ (b j).ofLp = (b j).ofLp) : False := by
    obtain ⟨ci, hci, hbi⟩ := ceIIInfeas_eigenvector_collinear hbi_ne hli
    obtain ⟨cj, hcj, hbj⟩ := ceIIInfeas_eigenvector_collinear hbj_ne hlj
    rw [hbi, hbj, inner_smul_left, inner_smul_right,
      show inner ℂ (ceIIISteer l) (ceIIISteer l) = 3 by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ceIIISteer_dot]
        simp] at horth
    exact mul_ne_zero (star_ne_zero.mpr hci) (mul_ne_zero hcj (by norm_num)) horth
  rcases ceIIInfeas_eigenvector_mem hbi_ne hAi with ⟨hi, hli⟩ | ⟨hi, hli⟩ | ⟨hi, hli⟩ <;>
    rcases ceIIInfeas_eigenvector_mem hbj_ne hAj with ⟨hj, hlj⟩ | ⟨hj, hlj⟩ | ⟨hj, hlj⟩ <;>
    first | exact same_col hli hlj | linarith

private lemma ceIIInfeas_eff_unit {v : Fin 3 → ℂ} (hv : v = fun _ ↦ 1) (k : Fin 2) (n : Fin 3) :
    effUserChannel ceIIInfeasChannel v k n = if n.val = k.val then (2 : ℂ) else 0 := by
  fin_cases k <;> fin_cases n <;>
    simp [effUserChannel_apply, ceIIInfeasChannel, ceIIIHd, ceIIIHr, hv, Matrix.one_apply,
      Fin.sum_univ_three] <;>
    norm_num

private lemma ceIIInfeas_nonOrthogonal (v : Fin 3 → ℂ) (hv : v = fun _ ↦ 1) :
    NonOrthogonalToPosEigenvectors ceIIInfeasChannel v := by
  rw [nonOrthogonalToPosEigenvectors_iff]
  intro k e he ⟨π, _, hAe⟩
  have hcol : ∃ l : Fin 3, ∃ c : ℂ, c ≠ 0 ∧ e = c • ceIIISteer l := by
    rcases ceIIInfeas_eigenvector_mem he hAe with ⟨_, hl⟩ | ⟨_, hl⟩ | ⟨_, hl⟩
    · exact ⟨0, ceIIInfeas_eigenvector_collinear he hl⟩
    · exact ⟨1, ceIIInfeas_eigenvector_collinear he hl⟩
    · exact ⟨2, ceIIInfeas_eigenvector_collinear he hl⟩
  obtain ⟨l, c, hc, rfl⟩ := hcol
  have ha_ne (r : Fin 3) : (ceIIISteer l).ofLp r ≠ 0 := by
    rw [ceIIISteer, ulaSteeringVec_apply]
    exact Complex.exp_ne_zero _
  subst hv
  have heff : effUserChannel ceIIInfeasChannel (fun _ ↦ 1) k =
      WithLp.toLp 2 (fun n : Fin 3 ↦ if n.val = k.val then (2 : ℂ) else 0) :=
    PiLp.ext fun n ↦ ceIIInfeas_eff_unit rfl k n
  rw [heff, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases k
  · simp [RCLike.inner_apply, hc, ha_ne 0]
  · simp [RCLike.inner_apply, hc, ha_ne 1]

private lemma ceIIInfeas_radarSinr_lt (wc : Fin 2 → EuclideanSpace ℂ (Fin 3)) :
    radarSinr ceIIInfeasChannel (fun _ ↦ 1) (txCovariance wc 0) < 1 / 5000 := by
  let v : Fin 3 → ℂ := fun _ ↦ 1
  let A := ceIIInfeasChannel.targetMatrix
  let Z : Matrix (Fin 3) (Fin 3) ℂ := A * txCovariance wc 0 * Aᴴ
  have hB : irsInterferenceMatrix ceIIInfeasChannel v = (100 : ℂ) • A := by
    have hirs : irsMatrix v = 1 := by ext i j; simp [irsMatrix_apply, v, Matrix.one_apply]
    rw [irsInterferenceMatrix_def, ceIIInfeasChannel, IrsRadcomChannels.ofULA_irsBsRxChannel,
      IrsRadcomChannels.ofULA_bsIrsTxChannel, hirs, Matrix.mul_one, Matrix.mul_one]
    exact ceIIInfeas_Gr_eq
  have hZ_sum : Z = outerVec (WithLp.toLp 2 (A *ᵥ (wc 0).ofLp)) +
      outerVec (WithLp.toLp 2 (A *ᵥ (wc 1).ofLp)) := by
    have hcov : txCovariance wc 0 = outerVec (wc 0) + outerVec (wc 1) := by
      simp [txCovariance_def, Fin.sum_univ_two]
    rw [show Z = A * (outerVec (wc 0) + outerVec (wc 1)) * Aᴴ from by rw [← hcov],
      Matrix.mul_add, Matrix.add_mul, outerVec_def, outerVec_def,
      mul_vecMulVec_self_mul_conjTranspose, mul_vecMulVec_self_mul_conjTranspose]
    simp [outerVec_def]
  have hZ_psd : Z.PosSemidef := by
    rw [hZ_sum]; exact (outerVec_posSemidef _).add (outerVec_posSemidef _)
  have hZ_rank : Z.rank ≤ 2 := by
    rw [hZ_sum]
    exact (Matrix.rank_add_le _ _).trans
      (Nat.add_le_add (rank_outerVec_le _) (rank_outerVec_le _))
  have hH := hZ_psd.isHermitian
  have hzero_eig : ∃ i₀ : Fin 3, hH.eigenvalues i₀ = 0 := by
    by_contra hall
    push Not at hall
    have hcard : Fintype.card {i : Fin 3 // hH.eigenvalues i ≠ 0} = 3 := by
      simpa using Fintype.card_congr (Equiv.subtypeUnivEquiv hall)
    rw [hH.rank_eq_card_non_zero_eigs, hcard] at hZ_rank
    omega
  obtain ⟨i₀, hi₀⟩ := hzero_eig
  let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUHU : Uᴴ * U = 1 := by
    simpa [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hZspec : Z = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hden_pos (i : Fin 3) : 0 < 10000 * hH.eigenvalues i + 1 := by
    have := hZ_psd.eigenvalues_nonneg i; positivity
  let Dinv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal fun i : Fin 3 ↦ (((10000 * hH.eigenvalues i + 1 : ℝ)⁻¹ : ℝ) : ℂ)
  have hBZ : irsInterferenceMatrix ceIIInfeasChannel v * txCovariance wc 0 *
      (irsInterferenceMatrix ceIIInfeasChannel v)ᴴ = (10000 : ℂ) • Z := by
    rw [hB, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, show star (100 : ℂ) * 100 = 10000 by norm_num]
  have hQinv : ((10000 : ℂ) • Z + (1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹ =
      U * Dinv * Uᴴ := by
    apply Matrix.inv_eq_right_inv
    have hdiag_lhs : (10000 : ℂ) • Z + (1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        U * Matrix.diagonal (fun i : Fin 3 ↦ ((10000 * hH.eigenvalues i + 1 : ℝ) : ℂ)) *
          Uᴴ := by
      calc (10000 : ℂ) • Z + (1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
          = U * ((10000 : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ +
              U * (1 : Matrix (Fin 3) (Fin 3) ℂ) * Uᴴ := by
            conv_lhs => rw [hZspec]
            rw [one_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_one, hUU]
        _ = U * ((10000 : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) +
              (1 : Matrix (Fin 3) (Fin 3) ℂ)) * Uᴴ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = U * Matrix.diagonal
              (fun i : Fin 3 ↦ ((10000 * hH.eigenvalues i + 1 : ℝ) : ℂ)) * Uᴴ := by
            refine congrArg (fun M ↦ U * M * Uᴴ) ?_
            rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
            congr 1; ext i; simp
    have hprod : Matrix.diagonal (fun i : Fin 3 ↦ ((10000 * hH.eigenvalues i + 1 : ℝ) : ℂ)) *
        Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact_mod_cast mul_inv_cancel₀ (hden_pos i).ne'
    calc ((10000 : ℂ) • Z + (1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (U * Dinv * Uᴴ)
        = U * (Matrix.diagonal (fun i : Fin 3 ↦ ((10000 * hH.eigenvalues i + 1 : ℝ) : ℂ)) *
            ((Uᴴ * U) * Dinv)) * Uᴴ := by
          rw [hdiag_lhs]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i : Fin 3 ↦ ((10000 * hH.eigenvalues i + 1 : ℝ) : ℂ)) *
            Dinv) * Uᴴ := by
          rw [hUHU, Matrix.one_mul]
      _ = 1 := by rw [hprod, Matrix.mul_one, hUU]
  have hradar : radarSinr ceIIInfeasChannel v (txCovariance wc 0) =
      ∑ i : Fin 3, hH.eigenvalues i / (10000 * hH.eigenvalues i + 1) := by
    have hnoise : (ceIIInfeasChannel.noiseVar : ℂ) = 1 := by simp [ceIIInfeasChannel]
    rw [radarSinr_def, hnoise, hBZ, hQinv]
    change (Z * (U * Dinv * Uᴴ)).trace.re = _
    calc (Z * (U * Dinv * Uᴴ)).trace.re
        = ((U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) *
            (U * Dinv * Uᴴ)).trace.re := by conv_lhs => rw [hZspec]
      _ = (U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            ((Uᴴ * U) * Dinv)) * Uᴴ).trace.re := by simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Dinv) * Uᴴ).trace.re := by
          rw [hUHU, Matrix.one_mul]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Dinv).trace.re := by
          rw [Matrix.trace_mul_cycle, hUHU, Matrix.one_mul]
      _ = ∑ i : Fin 3, hH.eigenvalues i / (10000 * hH.eigenvalues i + 1) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [Dinv]
          rw [← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
  rw [hradar, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, zero_div, zero_add]
  have hne_er : (Finset.univ.erase i₀).Nonempty := by
    have hcard : (Finset.univ.erase i₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact Finset.card_pos.mp (by omega)
  have hterm (i : Fin 3) : hH.eigenvalues i / (10000 * hH.eigenvalues i + 1) < 1 / 10000 := by
    rw [div_lt_div_iff₀ (hden_pos i) (by norm_num)]
    linarith [hZ_psd.eigenvalues_nonneg i]
  have hlt := Finset.sum_lt_sum_of_nonempty hne_er fun i _ ↦ hterm i
  refine hlt.trans_eq ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Explicit `K = 2, L = 3, M = 3, Nt = 3, Nr = 3` `IrsRadcomChannels.ofULA` counterexample to
zero-radar feasibility under nonzero IRS self-interference: all physical channel matrices/vectors
(`directUserChannel`, `irsUserChannel`, `G_t`, `G_r`, `B(v')` for every unit-modulus `v'`) are
nonzero, `Aᴴ A` has simple positive eigenvalues, user channels are non-orthogonal to every
eigenvector of `Aᴴ A`, `1 ≤ ∑ k, r_{k,th} / (1 + r_{k,th})`, `(wc₀, wr₀)` is feasible for
`IsCaseIINoCrossCorrFeasible`, yet every `(wc, 0)` violates radar SINR (`ISACV4.tex:636-641`). -/
theorem caseII_theorem3_exact_infeasible_counterexample :
    ∃ (K L M Nt Nr : ℕ) (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
      (wc₀ : Fin K → EuclideanSpace ℂ (Fin Nt)) (wr₀ : Fin Nt → EuclideanSpace ℂ (Fin Nt)),
      ch.IsWellPosed ∧
      (∀ k : Fin K, ch.directUserChannel k ≠ 0) ∧
      (∀ k : Fin K, ch.irsUserChannel k ≠ 0) ∧
      ch.irsBsRxChannel ≠ 0 ∧ ch.bsIrsTxChannel ≠ 0 ∧
      isUnitModulus v ∧
      (∀ v' : Fin M → ℂ, isUnitModulus v' → irsInterferenceMatrix ch v' ≠ 0) ∧
      HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
        (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix) ∧
      NonOrthogonalToPosEigenvectors ch v ∧
      (1 ≤ ∑ k : Fin K, ch.commSinrMin k / (1 + ch.commSinrMin k)) ∧
      IsCaseIINoCrossCorrFeasible ch v wc₀ wr₀ ∧ 1 / 5000 < ch.radarSinrMin ∧
      ∀ wc : Fin K → EuclideanSpace ℂ (Fin Nt),
        radarSinr ch v (txCovariance wc 0) < 1 / 5000 ∧
          ¬ IsCaseIINoCrossCorrFeasible ch v wc 0 := by
  let v : Fin 3 → ℂ := fun _ ↦ 1
  let wc₀ : Fin 2 → EuclideanSpace ℂ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ if i.val = k.val then (1 : ℂ) else 0)
  let wr₀ : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
    fun j ↦ if j = 0 then WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then (1 : ℂ) else 0) else 0
  have hwp : ceIIInfeasChannel.IsWellPosed := by
    rw [IrsRadcomChannels.isWellPosed_iff, ceIIInfeasChannel]
    simp only [IrsRadcomChannels.ofULA_noiseVar, IrsRadcomChannels.ofULA_commSinrMin,
      IrsRadcomChannels.ofULA_radarSinrMin, IrsRadcomChannels.ofULA_crossCorrBound]
    refine ⟨by norm_num, fun _ ↦ by norm_num, by norm_num, le_rfl⟩
  have hd : ∀ k : Fin 2, ceIIInfeasChannel.directUserChannel k ≠ 0 := fun k h0 ↦ by
    have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u ⟨k.val, k.isLt.trans (by decide)⟩) h0
    rw [ceIIInfeasChannel, IrsRadcomChannels.ofULA_directUserChannel] at h
    simp [ceIIIHd] at h
  have hr : ∀ k : Fin 2, ceIIInfeasChannel.irsUserChannel k ≠ 0 := fun k h0 ↦ by
    have h := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u ⟨k.val, k.isLt.trans (by decide)⟩) h0
    rw [ceIIInfeasChannel, IrsRadcomChannels.ofULA_irsUserChannel] at h
    simp [ceIIIHr] at h
  have hGt : ceIIInfeasChannel.bsIrsTxChannel ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0
    rw [ceIIInfeasChannel, IrsRadcomChannels.ofULA_bsIrsTxChannel] at h
    simp at h
  have hAne : ceIIInfeasChannel.targetMatrix ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun M ↦ (ceIIIP 0 * M).trace) h0
    rw [Matrix.mul_zero, Matrix.trace_zero, ceIIInfeas_A_eq] at h
    simp only [Matrix.mul_add, Matrix.mul_smul, ceIIIP_mul, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, smul_zero, add_zero, Matrix.trace_smul, smul_eq_mul, ceIIIP_trace,
      mul_one] at h
    norm_num at h
  have hGr : ceIIInfeasChannel.irsBsRxChannel ≠ 0 := fun h0 ↦ by
    rw [ceIIInfeasChannel, IrsRadcomChannels.ofULA_irsBsRxChannel, ceIIInfeas_Gr_eq] at h0
    exact hAne (smul_eq_zero.mp h0 |>.resolve_left (by norm_num))
  have hBne : ∀ v' : Fin 3 → ℂ, isUnitModulus v' →
      irsInterferenceMatrix ceIIInfeasChannel v' ≠ 0 := fun v' hv' h0 ↦ by
    have hmul : irsInterferenceMatrix ceIIInfeasChannel v' *
        Matrix.diagonal (star v') = (100 : ℂ) • ceIIInfeasChannel.targetMatrix := by
      rw [irsInterferenceMatrix_def, ceIIInfeasChannel, IrsRadcomChannels.ofULA_irsBsRxChannel,
        IrsRadcomChannels.ofULA_bsIrsTxChannel, Matrix.mul_one, Matrix.mul_assoc, irsMatrix_def]
      have hid : Matrix.diagonal (fun m ↦ v' m) * Matrix.diagonal (star v') = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext m
        rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          isUnitModulus_iff.mp hv' m, one_pow, Complex.ofReal_one]
      rw [hid, Matrix.mul_one]
      exact ceIIInfeas_Gr_eq
    rw [h0, Matrix.zero_mul] at hmul
    exact hAne ((smul_eq_zero.mp hmul.symm).resolve_left (by norm_num))
  have hv : isUnitModulus v := isUnitModulus_iff.mpr fun _ ↦ by simp [v]
  have hsum : 1 ≤ ∑ k : Fin 2,
      ceIIInfeasChannel.commSinrMin k / (1 + ceIIInfeasChannel.commSinrMin k) := by
    rw [ceIIInfeasChannel, IrsRadcomChannels.ofULA_commSinrMin, Fin.sum_univ_two]; norm_num
  have hfeas : IsCaseIINoCrossCorrFeasible ceIIInfeasChannel v wc₀ wr₀ := by
    rw [isCaseIINoCrossCorrFeasible_iff]; refine ⟨hv, fun k ↦ ?_, ?_⟩
    · have heff (k : Fin 2) : effUserChannel ceIIInfeasChannel v k =
          WithLp.toLp 2 (fun n : Fin 3 ↦ if n.val = k.val then (2 : ℂ) else 0) :=
        PiLp.ext fun n ↦ ceIIInfeas_eff_unit rfl k n
      rw [commSinr_def, heff]
      fin_cases k <;>
        simp [ceIIInfeasChannel, wc₀, wr₀, PiLp.inner_apply, RCLike.inner_apply,
          Fin.sum_univ_two, Fin.sum_univ_three, Finset.sum_erase_eq_sub]
    · have hcov : txCovariance wc₀ wr₀ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [txCovariance_def, wc₀, wr₀, outerVec_apply, Fin.sum_univ_three, Fin.sum_univ_two]
      have hB : irsInterferenceMatrix ceIIInfeasChannel v =
          (100 : ℂ) • ceIIInfeasChannel.targetMatrix := by
        rw [irsInterferenceMatrix_def, ceIIInfeasChannel, IrsRadcomChannels.ofULA_irsBsRxChannel,
          IrsRadcomChannels.ofULA_bsIrsTxChannel,
          show irsMatrix v = 1 from by ext i j; simp [irsMatrix_apply, v, Matrix.one_apply],
          Matrix.mul_one, Matrix.mul_one]
        exact ceIIInfeas_Gr_eq
      let Qinv : Matrix (Fin 3) (Fin 3) ℂ :=
        (((810001 : ℝ)⁻¹ : ℝ) : ℂ) • ceIIIP 0 +
          (((360001 : ℝ)⁻¹ : ℝ) : ℂ) • ceIIIP 1 +
          (((90001 : ℝ)⁻¹ : ℝ) : ℂ) • ceIIIP 2
      have hQinv : (irsInterferenceMatrix ceIIInfeasChannel v * 1 *
          (irsInterferenceMatrix ceIIInfeasChannel v)ᴴ +
          (ceIIInfeasChannel.noiseVar : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹ = Qinv := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.mul_one, hB, Matrix.smul_mul, Matrix.conjTranspose_smul,
          Matrix.mul_smul, smul_smul,
          show (100 : ℂ) * star (100 : ℂ) = 10000 by norm_num,
          show ceIIInfeasChannel.targetMatrix * ceIIInfeasChannel.targetMatrixᴴ =
            ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix by
            rw [ceIIInfeas_A_herm], ceIIInfeas_AA_eq,
          show ceIIInfeasChannel.noiseVar = 1 from by simp [ceIIInfeasChannel],
          Complex.ofReal_one, one_smul, ← ceIIIP_sum]
        have hLHS : (10000 : ℂ) •
            ((81 : ℂ) • ceIIIP 0 + (36 : ℂ) • ceIIIP 1 + (9 : ℂ) • ceIIIP 2) +
            (ceIIIP 0 + ceIIIP 1 + ceIIIP 2) =
            (810001 : ℂ) • ceIIIP 0 + (360001 : ℂ) • ceIIIP 1 + (90001 : ℂ) • ceIIIP 2 := by
          ext i j; simp; ring
        rw [hLHS]
        simp only [Qinv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          ceIIIP_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_zero, add_zero, zero_add,
          smul_smul]
        rw [show (((810001 : ℝ)⁻¹ : ℝ) : ℂ) * (810001 : ℂ) = 1 by push_cast; norm_num,
          show (((360001 : ℝ)⁻¹ : ℝ) : ℂ) * (360001 : ℂ) = 1 by push_cast; norm_num,
          show (((90001 : ℝ)⁻¹ : ℝ) : ℂ) * (90001 : ℂ) = 1 by push_cast; norm_num,
          one_smul, one_smul, one_smul, ceIIIP_sum]
      rw [radarSinr_def, hcov, Matrix.mul_one, hQinv,
        show ceIIInfeasChannel.targetMatrix * ceIIInfeasChannel.targetMatrixᴴ =
          ceIIInfeasChannel.targetMatrixᴴ * ceIIInfeasChannel.targetMatrix by
          rw [ceIIInfeas_A_herm], ceIIInfeas_AA_eq]
      simp only [Qinv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        ceIIIP_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_zero, add_zero, zero_add,
        smul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, ceIIIP_trace, mul_one,
        Complex.add_re]
      simp only [ceIIInfeasChannel, IrsRadcomChannels.ofULA_radarSinrMin]
      norm_num
  refine ⟨2, 3, 3, 3, 3, ceIIInfeasChannel, v, wc₀, wr₀, hwp, hd, hr, hGr, hGt, hv, hBne,
    ceIIInfeas_hasSimplePosEigenvalues, ceIIInfeas_nonOrthogonal v rfl, hsum, hfeas,
    by simp [ceIIInfeasChannel]; norm_num, fun wc ↦ ⟨ceIIInfeas_radarSinr_lt wc, fun hbad ↦ ?_⟩⟩
  have hmin : (1 / 4000 : ℝ) ≤ radarSinr ceIIInfeasChannel v (txCovariance wc 0) := by
    simpa [ceIIInfeasChannel] using (isCaseIINoCrossCorrFeasible_iff.mp hbad).2.2
  linarith [ceIIInfeas_radarSinr_lt wc]

end Papers.arxiv_2203_14532

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Papers.arxiv_2205_04080.ControlConcepts

/-!
# Photon-Gaussian Steady-State Invariance and Multi-Photon Mode-Product Transfer
Formalizes Subsection 7.2 photon-Gaussian steady-state invariance and Subsection 7.3 multi-photon
mode-product transfer of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1`, under standard Lean axioms.
## Source correspondence
- Subsection 7.2 (`\label{def:F}`, `class_F`, `\label{thm:main}`, `eq:SS`, lines 2699–2733):
  `IsFreqDoubledUp`, `isFreqDoubledUp_transferMatrix`, `IsGaussianFieldCov`,
  `IsPhotonGaussianState`, `IsPhotonGaussianState.steadyState_output`,
  `exists_active_photonGaussian_steadyState`.
- Subsection 7.3 (`eq:psi_update`, `eq:F_1`, `eq:W`, `eq:VW_j`, `\label{thm:passive_multi_channel}`,
  `eq:psi_out`, lines 2739–2808): `channelPulseTensor`, `multiWayImpulseConv`,
  `angFourierTensor_multiWayImpulseConv_eq_seqModeProd`, `add_angFourierMat_causalImpulseMinus`,
  `IsMultiPhotonState`, `IsMultiPhotonState.passive_steadyState_output`,
  `exists_passive_multiPhoton_steadyState`.
## Formalization notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2205_04080
open Complex Filter MeasureTheory Matrix Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
variable {ι κ μ : Type*}
local notation "bosTF" => fun P ↦ transferMatrix (sysA P) (sysB P) (sysC P) (sysD P)
local notation "pasTF" => fun P ↦
  passiveTransferMatrix (BosonicSLH.Ωminus P) (BosonicSLH.Cminus P) (BosonicSLH.S P)
private lemma passiveA_unfold [Fintype κ] (Ω : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) :
    passiveA Ω C = -Complex.I • Ω - (1 / 2 : ℂ) • (Cᴴ * C) := rfl
private lemma passiveB_unfold [Fintype κ] (C : Matrix κ ι ℂ) (S) : passiveB C S = -Cᴴ * S := rfl
private lemma passiveC_unfold (C : Matrix κ ι ℂ) : passiveC C = C := rfl
private lemma passiveD_unfold (S : Matrix κ κ ℂ) : passiveD S = S := rfl
private lemma passiveTransferMatrix_unfold [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ω : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) (s : ℂ) : passiveTransferMatrix Ω C S s
    = S - C * (s • 1 + Complex.I • Ω + (1 / 2 : ℂ) • (Cᴴ * C))⁻¹ * Cᴴ * S := rfl
private lemma inner_self_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
private lemma star_mul_self_eq_inner (z : ℂ) : star z * z = ⟪z, z⟫_ℂ := by
  rw [inner_self_ofReal_norm_sq, Complex.star_def, Complex.conj_mul']; push_cast; rfl
private lemma map_ofReal_inj {m n} {M N : Matrix m n ℝ} (h : M.map ofReal = N.map ofReal) : M = N :=
  Matrix.ext fun i j ↦ Complex.ofReal_injective (congr_fun (congr_fun h i) j)
private lemma exists_unit_lp {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    [Measure.IsOpenPosMeasure ν] : ∃ ψ : Lp ℂ 2 ν, ‖ψ‖ = 1 :=
  by let B := Metric.ball (0 : E) 1; have hpos := Metric.measure_ball_pos ν (0 : E) zero_lt_one
     have hlt : ν B < ∞ := (ProperSpace.isCompact_closedBall (x := (0 : E))
       (r := 1)).measure_lt_top |> lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
     let g : Lp ℂ 2 ν := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hlt.ne (1 : ℂ)
     have hg : ‖g‖ ≠ 0 := by
       rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
       exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne) _).ne'
     exact ⟨(‖g‖ : ℂ)⁻¹ • g, by
       rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hg]⟩
private lemma integrable_cexp_neg_I_mul {α : Type*} [MeasurableSpace α] {μ_a : Measure α}
    (r : α → ℝ) {f : α → ℂ} (hr : Measurable r) (hf : Integrable f μ_a) :
    Integrable (fun x ↦ cexp (-Complex.I * (r x : ℂ)) * f x) μ_a :=
  hf.mono ((Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp hr))).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Complex.norm_exp, show (-Complex.I * (r x : ℂ)).re = 0 by simp, Real.exp_zero,
        one_mul])
/-- Stationary vacuum covariance density $R_{\mathrm{vac}}(\omega) = \mathrm{diag}(I_\kappa, 0)$. -/
def vacuumFieldCov (κ : Type*) [DecidableEq κ] (_ : ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  fromBlocks 1 0 0 0
/-! ### Subsection 7.2: Photon-Gaussian State Class $\mathcal{F}$ and Steady-State Invariance -/
section FreqAndGaussianCov
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
private lemma quadA_unfold (P : BosonicSLH ι κ μ) : quadA P = quadratureUnitary ι * sysA P *
  (quadratureUnitary ι)ᴴ := rfl
private lemma impulseResponseMinus_unfold (P : BosonicSLH ι κ μ) (t : ℝ) : impulseResponseMinus P t
  = (-sysC P * NormedSpace.exp ((t : ℂ) • sysA P) * flatAdjoint (sysC P)).toBlocks₁₁ * P.S := rfl
private lemma isUnit_sub_sysA_re_nonneg (P : BosonicSLH ι κ μ) (hH :
  P.toQuadratureSLH.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) : IsUnit (s • (1 : Matrix (ι ⊕ ι) (ι ⊕
  ι) ℂ) - sysA P) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet; obtain ⟨z, hz, hMz⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet; let v : ι ⊕ ι → ℂ := quadratureUnitary ι *ᵥ z; have
    hAz : sysA P *ᵥ z = s • z := (sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec] using
    hMz)).symm
  have hv : v ≠ 0 := fun h0 ↦ hz <| by
    simpa [v, mulVec_mulVec] using congrArg (fun x ↦ (quadratureUnitary ι)ᴴ *ᵥ x) h0
  have hAv : (realSysA P.toQuadratureSLH).map (algebraMap ℝ ℂ) *ᵥ v = s • v := by
    rw [show (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal from rfl,
      map_ofReal_realSysA_toQuadratureSLH, quadA_unfold]; calc (quadratureUnitary ι * sysA P *
      (quadratureUnitary ι)ᴴ) *ᵥ (quadratureUnitary ι *ᵥ z)
      _ = quadratureUnitary ι *ᵥ (sysA P *ᵥ (((quadratureUnitary ι)ᴴ * quadratureUnitary ι) *ᵥ z))
        := by simp [mulVec_mulVec, Matrix.mul_assoc]
      _ = s • v := by rw [conjTranspose_mul_quadratureUnitary, one_mulVec, hAz, mulVec_smul]
  linarith [(Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hH s v hv hAv]
private lemma isUnit_sub_passiveA_re_nonneg (P : BosonicSLH ι κ μ) (hP : P.IsPassive) (hH :
  P.toQuadratureSLH.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) : IsUnit (s • (1 : Matrix ι ι ℂ) -
  passiveA P.Ωminus P.Cminus) := by
  have hsys := (isUnit_iff_isUnit_det _).mp (isUnit_sub_sysA_re_nonneg P hH hs); have hblk : s • (1
    : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - sysA P = fromBlocks (s • 1 - passiveA P.Ωminus P.Cminus) 0 0 (s •
    1 - conjMat (passiveA P.Ωminus P.Cminus)) := by
    rw [sysA_eq_doubledUp_passiveA P hP, doubledUp_def, conjMat_zero]; ext (i | i) (j | j) <;> simp
      [Matrix.one_apply]
  rw [hblk, det_fromBlocks_zero₂₁] at hsys; exact (isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_left hsys)
/-- Frequency-domain doubled-up symmetry $\Sigma_\iota F(s^\ast)^\# \Sigma_\kappa = F(s)$. -/
def IsFreqDoubledUp (F : ℂ → Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) : Prop := ∀ s : ℂ, swapDiag ι * conjMat (F
  (star s)) * swapDiag κ = F s
@[simp, grind =] theorem isFreqDoubledUp_iff {F : ℂ → Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} : IsFreqDoubledUp F
  ↔ ∀ s : ℂ, swapDiag ι * conjMat (F (star s)) * swapDiag κ = F s := Iff.rfl
theorem IsDoubledUp.isFreqDoubledUp_const {M : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} (hM : IsDoubledUp M) :
  IsFreqDoubledUp (fun _ ↦ M) := fun _ ↦ (isDoubledUp_iff_swapDiag_conjMat M).mp hM
theorem IsFreqDoubledUp.add {F G : ℂ → Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} (hF : IsFreqDoubledUp F) (hG :
  IsFreqDoubledUp G) : IsFreqDoubledUp (fun s ↦ F s + G s) := fun s ↦ by
  rw [conjMat_add, Matrix.mul_add, Matrix.add_mul, hF s, hG s]
theorem IsFreqDoubledUp.mul {F : ℂ → Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ} {G : ℂ → Matrix (κ ⊕ κ) (μ ⊕ μ) ℂ}
  (hF : IsFreqDoubledUp F) (hG : IsFreqDoubledUp G) : IsFreqDoubledUp (fun s ↦ F s * G s) :=
  fun s ↦ by dsimp only; rw [← hF s, ← hG s, conjMat_mul]; simp only [Matrix.mul_assoc]
             rw [← Matrix.mul_assoc (swapDiag κ), swapDiag_mul_self, Matrix.one_mul]
private lemma swapDiag_conjMat_nonsing_inv (N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : swapDiag ι * conjMat N⁻¹
  * swapDiag ι = (swapDiag ι * conjMat N * swapDiag ι)⁻¹ := by
  by_cases hN : IsUnit N.det
  · refine (inv_eq_right_inv ?_).symm
    calc (swapDiag ι * conjMat N * swapDiag ι) * (swapDiag ι * conjMat N⁻¹ * swapDiag ι)
      _ = swapDiag ι * (conjMat N * (swapDiag ι * swapDiag ι) * conjMat N⁻¹) * swapDiag ι := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [swapDiag_mul_self, Matrix.mul_one, ← conjMat_mul, mul_nonsing_inv N hN,
          conjMat_one, Matrix.mul_one, swapDiag_mul_self]
  · have hd : (swapDiag ι * conjMat N * swapDiag ι).det = star N.det := by
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, swapDiag_mul_self, det_one, one_mul,
        conjMat_def]; exact (RingHom.map_det (starRingEnd ℂ) N).symm
    have hnot : ¬IsUnit (swapDiag ι * conjMat N * swapDiag ι).det := by rwa [hd, isUnit_star]
    simp [nonsing_inv_apply_not_isUnit N hN, nonsing_inv_apply_not_isUnit _ hnot]
/-- Every bosonic SLH transfer matrix $\Xi_G[s]$ satisfies `IsFreqDoubledUp`. -/
theorem isFreqDoubledUp_transferMatrix (P : BosonicSLH ι κ μ) : IsFreqDoubledUp (bosTF P) := by
  have hinv : IsFreqDoubledUp fun s ↦ (s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - sysA P)⁻¹ := fun s ↦ by
    rw [swapDiag_conjMat_nonsing_inv]; congr 1; rw [conjMat_sub, conjMat_smul, star_star,
      conjMat_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      swapDiag_mul_self, (isDoubledUp_iff_swapDiag_conjMat (sysA P)).mp (isDoubledUp_sysA P)]
  exact (((isDoubledUp_sysC P).isFreqDoubledUp_const.mul hinv).mul (isDoubledUp_sysB
    P).isFreqDoubledUp_const).add (isDoubledUp_sysD P).isFreqDoubledUp_const
/-- Frequency-domain bosonic Gaussian field covariance density $R(\omega)$. -/
def IsGaussianFieldCov (R : ℝ → Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) : Prop := (∀ ω : ℝ, (R ω).PosSemidef) ∧ ∀
  ω : ℝ, R ω - swapDiag κ * (R (-ω))ᵀ * swapDiag κ = jDiag κ
/-- The vacuum field covariance satisfies `IsGaussianFieldCov`. -/
theorem isGaussianFieldCov_vacuumFieldCov : IsGaussianFieldCov (vacuumFieldCov κ) := by
  refine ⟨fun ω ↦ ?_, fun _ ↦ ?_⟩
  · have hsq : (vacuumFieldCov κ 0)ᴴ * vacuumFieldCov κ 0 = vacuumFieldCov κ ω := by
      simp [vacuumFieldCov, fromBlocks_conjTranspose, fromBlocks_multiply]
    exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self _
  · change vacuumFieldCov κ 0 - swapDiag κ * (vacuumFieldCov κ 0)ᵀ * swapDiag κ = jDiag κ
    rw [show swapDiag κ * (vacuumFieldCov κ 0)ᵀ * swapDiag κ = fromBlocks 0 0 0 1 by
      simp [vacuumFieldCov, swapDiag_def, fromBlocks_transpose, fromBlocks_multiply]]
    ext (i | i) (j | j) <;> simp [vacuumFieldCov, jDiag_def]
/-- Steady-state covariance transformation preserves `IsGaussianFieldCov`. -/
theorem IsGaussianFieldCov.steadyState_output {R : ℝ → Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ} (hR :
  IsGaussianFieldCov R) (P : BosonicSLH ι κ μ) (hH : P.toQuadratureSLH.IsHurwitzStable) :
  IsGaussianFieldCov (fun ω ↦ bosTF P (Complex.I * (ω : ℂ)) * R ω * (bosTF P (Complex.I * (ω :
  ℂ)))ᴴ) := by
  let T := fun ω : ℝ ↦ bosTF P (Complex.I * (ω : ℂ))
  refine ⟨fun ω ↦ (hR.1 ω).mul_mul_conjTranspose_same (T ω), fun ω ↦ ?_⟩
  have hT : swapDiag κ * conjMat (T (-ω)) * swapDiag κ = T ω := by
    simpa [T] using isFreqDoubledUp_transferMatrix P (Complex.I * (ω : ℂ))
  have hconj : swapDiag κ * (T (-ω) * R (-ω) * (T (-ω))ᴴ)ᵀ * swapDiag κ = T ω * (swapDiag κ * (R
    (-ω))ᵀ * swapDiag κ) * (T ω)ᴴ := by
    rw [transpose_mul, transpose_mul, ← conjMat_eq_transpose_conjTranspose, ← conjTranspose_conjMat,
      ← conjTranspose_conjMat, ← Matrix.mul_assoc, ← hT]
    simp only [conjTranspose_mul, swapDiag_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (swapDiag κ) (swapDiag κ), swapDiag_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (swapDiag κ) (swapDiag κ), swapDiag_mul_self, Matrix.one_mul]
  have hflat := (transferMatrix_imagAxis_flat_unitary (sysA P) (sysB P) (sysC P) (sysD P)
    P.isPhysicallyRealizable.1 (sysB_def P) (flatAdjoint_mul_sysD P) ω (isUnit_sub_sysA_re_nonneg P
    hH (by simp))).2
  rw [hconj, ← Matrix.sub_mul, ← Matrix.mul_sub, hR.2 ω]; simpa [T, flatAdjoint_def,
    Matrix.mul_assoc] using congrArg (· * jDiag κ) hflat
end FreqAndGaussianCov
section PhotonGaussianDefs
variable {m : ℕ}
local notation "Mat2m" => Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ
/-- Strict Boolean slot order of $(X_m^\ast \cdots X_1^\ast)(X_1 \cdots X_m)$ on `Fin m ⊕ Fin m`. -/
def wickLtBool : Fin m ⊕ Fin m → Fin m ⊕ Fin m → Bool
  | Sum.inl j₁, Sum.inl j₂ => decide (j₂ < j₁) | Sum.inl _, Sum.inr _ => true
  | Sum.inr _, Sum.inl _ => false | Sum.inr k₁, Sum.inr k₂ => decide (k₁ < k₂)
/-- Predicate for fixed-point-free involutions (Wick pairings) on `Fin m ⊕ Fin m`. -/
def IsWickPairing (σ : Equiv.Perm (Fin m ⊕ Fin m)) : Prop := ∀ p, σ (σ p) = p ∧ σ p ≠ p
instance instDecidablePredIsWickPairing : DecidablePred (IsWickPairing (m := m)) := fun _ ↦
  Fintype.decidableForallFintype
/-- Two-point Gaussian contraction factor of slot pair `(p, q)` from correlation matrix `C`. -/
def wickContraction (C : Mat2m) : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ℂ
  | Sum.inl j, Sum.inr k => C (Sum.inl j) (Sum.inl k)
  | Sum.inl j, Sum.inl k => -C (Sum.inl j) (Sum.inr k)
  | Sum.inr j, Sum.inr k => -C (Sum.inr j) (Sum.inl k)
  | Sum.inr j, Sum.inl k => C (Sum.inr j) (Sum.inr k)
/-- Bosonic Gaussian Wick pairing expansion of $\mathrm{Tr}[\rho_{\xi, R}]$ from `C`. -/
def wickSum (C : Mat2m) : ℂ := ∑ σ ∈ Finset.univ.filter IsWickPairing, ∏ p ∈ Finset.univ.filter (fun
  p ↦ wickLtBool p (σ p) = true), wickContraction C p (σ p)
private lemma wickLtBool_total {p q : Fin m ⊕ Fin m} (hpq : p ≠ q) : wickLtBool p q = true ∨
  wickLtBool q p = true := by
  rcases p with j₁ | k₁ <;> rcases q with j₂ | k₂
  · exact (lt_or_gt_of_ne (fun h ↦ hpq (congrArg Sum.inl h))).elim (Or.inr ∘ decide_eq_true) (Or.inl
    ∘ decide_eq_true)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (lt_or_gt_of_ne (fun h ↦ hpq (congrArg Sum.inr h))).elim (Or.inl ∘ decide_eq_true) (Or.inr
    ∘ decide_eq_true)
/-- On the vacuum correlation matrix `fromBlocks 1 0 0 0`, `wickSum` evaluates to `1`. -/
theorem wickSum_vacuum (m : ℕ) : wickSum (fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 0) = 1 := by
  let C₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := fromBlocks 1 0 0 0; let σ₀ : Equiv.Perm (Fin
    m ⊕ Fin m) := Equiv.sumComm (Fin m) (Fin m); rw [wickSum, Finset.sum_eq_single σ₀]
  · refine Finset.prod_eq_one fun p hp ↦ ?_; rw [Finset.mem_filter] at hp; rcases p with j | j <;>
      simp [σ₀, wickContraction, wickLtBool] at hp ⊢
  · intro σ hσ hne; by_contra hprod; have hpair : IsWickPairing σ := (Finset.mem_filter.mp hσ).2
    have hz {p : Fin m ⊕ Fin m} (hp : wickLtBool p (σ p) = true) (hc : wickContraction C₀ p (σ p) =
    0) : False := hprod (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hc)
    have hinl : ∀ j : Fin m, σ (Sum.inl j) = Sum.inr j := fun j ↦ by
      rcases hq : σ (Sum.inl j) with k | k
      · rcases wickLtBool_total (hq ▸ (hpair (Sum.inl j)).2.symm) with hlt | hlt
        · exact False.elim (hz (by rwa [hq]) (by rw [hq]; simp [wickContraction, C₀]))
        · have hσk : σ (Sum.inl k) = Sum.inl j := by rw [← hq, (hpair (Sum.inl j)).1]
          exact False.elim (hz (by rwa [hσk]) (by rw [hσk]; simp [wickContraction, C₀]))
      · exact congrArg Sum.inr (by_contra fun hjk ↦ hz (by rw [hq]; rfl) (by rw [hq]; simp
        [wickContraction, C₀, Matrix.one_apply_ne (Ne.symm hjk)]))
    exact hne (Equiv.ext fun p ↦
      p.casesOn hinl fun j ↦ (congrArg σ (hinl j).symm).trans (hpair (Sum.inl j)).1)
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p ↦ by rcases p
    with j | j <;> simp [σ₀]⟩))
/-- Frequency-domain correlation integrand $\xi[\imath(2\pi\nu)]^\dagger J_m R(2\pi\nu) J_m \xi$. -/
noncomputable def photonGaussianIntegrand (ξ : ℂ → Mat2m) (R : ℝ → Mat2m) (ν : ℝ) : Mat2m := (ξ
  (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)))ᴴ * jDiag (Fin m) * R (2 * Real.pi * ν) * jDiag (Fin m)
  * ξ (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ))
/-- Integrated two-point field-pulse correlation matrix of $(\xi, R)$. -/
noncomputable def photonGaussianCorrMat (ξ : ℂ → Mat2m) (R : ℝ → Mat2m) : Mat2m := Matrix.of fun p q
  ↦ ∫ ν : ℝ, photonGaussianIntegrand ξ R ν p q
/-- Trace functional $\mathrm{Tr}[\rho_{\xi, R}]$ evaluated via Gaussian Wick contractions. -/
noncomputable def photonGaussianTrace (ξ : ℂ → Mat2m) (R : ℝ → Mat2m) : ℂ := wickSum
  (photonGaussianCorrMat ξ R)
/-- Membership predicate $(\xi, R) \in \mathcal{F}$ for photon-Gaussian field states. -/
def IsPhotonGaussianState (ξ : ℂ → Mat2m) (R : ℝ → Mat2m) : Prop := IsFreqDoubledUp ξ ∧
  IsGaussianFieldCov R ∧ (∀ p q, Integrable (fun ν : ℝ ↦ photonGaussianIntegrand ξ R ν p q) volume)
  ∧ photonGaussianTrace ξ R = 1
/-- Frequency-domain doubled-up pulse matrix $\Delta(\mathrm{diag}(\hat{f}), 0)$. -/
noncomputable def passivePulseFreqMat (f : Fin m → Lp ℂ 2 (volume : Measure ℝ)) (s : ℂ) : Mat2m :=
  fromBlocks (diagonal fun k ↦ (Lp.fourierTransformₗᵢ ℝ ℂ (f k)) (s.im / (2 * Real.pi))) 0 0
  (diagonal fun k ↦ star ((Lp.fourierTransformₗᵢ ℝ ℂ (f k)) (-(s.im / (2 * Real.pi)))))
/-- `passivePulseFreqMat f` satisfies frequency-domain doubled-up symmetry on $\mathbb{C}$. -/
theorem isFreqDoubledUp_passivePulseFreqMat (f : Fin m → Lp ℂ 2 (volume : Measure ℝ)) :
  IsFreqDoubledUp (passivePulseFreqMat f) := fun s ↦ by
  have him : (star s).im / (2 * Real.pi) = -(s.im / (2 * Real.pi)) := by
    rw [Complex.star_def, Complex.conj_im, neg_div]
  simp only [passivePulseFreqMat, swapDiag_def, him, neg_neg, conjMat_fromBlocks, conjMat_zero,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add,
    add_zero]; refine congr_arg₂ (fun A B ↦ fromBlocks A 0 0 B) ?_ ?_ <;> (ext i j; by_cases hij : i
    = j <;> simp [hij])
/-- Multi-channel single-photon product states over the vacuum belong to $\mathcal{F}$. -/
theorem photonGaussianTrace_passivePulseFreqMat_vacuum (f : Fin m → Lp ℂ 2 (volume : Measure ℝ)) (hf
  : ∀ k : Fin m, ‖f k‖ = 1) : IsPhotonGaussianState (passivePulseFreqMat f) (vacuumFieldCov (Fin m))
  := by
  let φ : Fin m → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ Lp.fourierTransformₗᵢ ℝ ℂ (f k)
  have hint_eq : ∀ ν : ℝ, photonGaussianIntegrand (passivePulseFreqMat f) (vacuumFieldCov (Fin m)) ν
    = fromBlocks (diagonal fun k ↦ ⟪(φ k) ν, (φ k) ν⟫_ℂ) 0 0 0 := fun ν ↦ by
      have hν : (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)).im / (2 * Real.pi) = ν := by
        simp [mul_div_cancel_left₀ ν Real.two_pi_pos.ne']
      simp only [photonGaussianIntegrand, passivePulseFreqMat, vacuumFieldCov, jDiag_def, hν,
        fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, diagonal_conjTranspose,
        diagonal_mul_diagonal]; congr 1; ext j k; by_cases hjk : j = k
      · subst hjk; simp only [diagonal_apply_eq, Pi.star_apply]; exact star_mul_self_eq_inner _
      · simp [hjk]
  refine ⟨isFreqDoubledUp_passivePulseFreqMat f, isGaussianFieldCov_vacuumFieldCov, fun p q ↦ ?_,
    ?_⟩
  · simp_rw [hint_eq]; match p, q with
    | Sum.inl j, Sum.inl k =>
      by_cases hjk : j = k
      · subst hjk; simp only [fromBlocks_apply₁₁, diagonal_apply_eq]
        exact L2.integrable_inner (𝕜 := ℂ) (φ j) (φ j)
      · simp [diagonal, hjk]
    | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ | Sum.inr _, Sum.inr _ => simp
  · have hcorr : photonGaussianCorrMat (passivePulseFreqMat f) (vacuumFieldCov (Fin m)) =
        fromBlocks 1 0 0 0 := by
      ext p q; match p, q with
      | Sum.inl j, Sum.inl k =>
        simp only [photonGaussianCorrMat, of_apply, hint_eq, fromBlocks_apply₁₁]; by_cases hjk : j =
          k
        · subst hjk; simp only [diagonal_apply_eq, Matrix.one_apply_eq]
          rw [← L2.inner_def, LinearIsometryEquiv.inner_map_map, inner_self_ofReal_norm_sq, hf j]
          simp
        · simp [diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
      | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ | Sum.inr _, Sum.inr _ =>
        simp [photonGaussianCorrMat, hint_eq]
    rw [photonGaussianTrace, hcorr, wickSum_vacuum]
/-- Pointwise Bogoliubov invariance of `photonGaussianIntegrand` on the imaginary axis. -/
theorem photonGaussianIntegrand_steadyState_eq [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq
  μ] (P : BosonicSLH ι (Fin m) μ) (hH : P.toQuadratureSLH.IsHurwitzStable) (ξ : ℂ → Mat2m) (R : ℝ →
  Mat2m) (ν : ℝ) : photonGaussianIntegrand (fun s ↦ bosTF P s * ξ s) (fun ω ↦ bosTF P (Complex.I *
  (ω : ℂ)) * R ω * (bosTF P (Complex.I * (ω : ℂ)))ᴴ) ν = photonGaussianIntegrand ξ R ν := by
  let ω : ℝ := 2 * Real.pi * ν; let T := bosTF P (Complex.I * (ω : ℂ)); have hflatL :=
    (transferMatrix_imagAxis_flat_unitary (sysA P) (sysB P) (sysC P) (sysD P)
    P.isPhysicallyRealizable.1 (sysB_def P) (flatAdjoint_mul_sysD P) ω (isUnit_sub_sysA_re_nonneg P
    hH (by simp))).1
  have hJT : Tᴴ * jDiag (Fin m) * T = jDiag (Fin m) := by
    simpa [T, flatAdjoint_def, ← Matrix.mul_assoc] using congrArg (jDiag (Fin m) * ·) hflatL
  have h1 : (T * ξ (Complex.I * (ω : ℂ)))ᴴ * jDiag (Fin m) * (T * R ω * Tᴴ) * jDiag (Fin m) * (T * ξ
    (Complex.I * (ω : ℂ))) = (ξ (Complex.I * (ω : ℂ)))ᴴ * (Tᴴ * jDiag (Fin m) * T) * R ω * (Tᴴ *
    jDiag (Fin m) * T) * ξ (Complex.I * (ω : ℂ)) := by simp only [conjTranspose_mul, mul_assoc]
  dsimp only [photonGaussianIntegrand]; exact (h1.trans (by rw [hJT])).trans (by simp [ω,
    Matrix.mul_assoc])
/-- Steady-state invariance of the photon-Gaussian state class $\mathcal{F}$. -/
theorem IsPhotonGaussianState.steadyState_output [Fintype ι] [DecidableEq ι] [Fintype μ]
  [DecidableEq μ] {ξ : ℂ → Mat2m} {R : ℝ → Mat2m} (hξR : IsPhotonGaussianState ξ R) (P : BosonicSLH
  ι (Fin m) μ) (hH : P.toQuadratureSLH.IsHurwitzStable) : IsPhotonGaussianState (fun s ↦ bosTF P s *
  ξ s) (fun ω ↦ bosTF P (Complex.I * (ω : ℂ)) * R ω * (bosTF P (Complex.I * (ω : ℂ)))ᴴ) := by
  rcases hξR with ⟨hξ, hR, hint, htr⟩; have heq := photonGaussianIntegrand_steadyState_eq P hH ξ R
  refine ⟨(isFreqDoubledUp_transferMatrix P).mul hξ, hR.steadyState_output P hH, fun p q ↦ (hint p
    q).congr (Eventually.of_forall fun ν ↦ (congr_fun (congr_fun (heq ν) p) q).symm), ?_⟩
  have hcorr : photonGaussianCorrMat (fun s ↦ bosTF P s * ξ s) (fun ω ↦ bosTF P (Complex.I * (ω :
    ℂ)) * R ω * (bosTF P (Complex.I * (ω : ℂ)))ᴴ) = photonGaussianCorrMat ξ R := by
    ext p q; simp only [photonGaussianCorrMat, of_apply, heq]
  rw [photonGaussianTrace, hcorr, ← photonGaussianTrace, htr]
end PhotonGaussianDefs
local notation "Mat21" => Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ
/-- Concrete Hurwitz-stable active optical parametric amplifier witness in $\mathcal{F}$. -/
theorem exists_active_photonGaussian_steadyState : ∃ (P : BosonicSLH (Fin 1) (Fin 1) (Fin 1)) (ξ_in
  : ℂ → Mat21) (R_in : ℝ → Mat21), ¬P.IsPassive ∧ P.toQuadratureSLH.IsHurwitzStable ∧
  IsPhotonGaussianState ξ_in R_in ∧ IsPhotonGaussianState (fun s ↦ bosTF P s * ξ_in s) (fun ω ↦
  bosTF P (Complex.I * (ω : ℂ)) * R_in ω * (bosTF P (Complex.I * (ω : ℂ)))ᴴ) ∧ bosTF P 0 * R_in 0 *
  (bosTF P 0)ᴴ ≠ vacuumFieldCov (Fin 1) 0 := by
  let Ωp : Matrix (Fin 1) (Fin 1) ℂ := (Complex.I / 4) • 1; let P : BosonicSLH (Fin 1) (Fin 1) (Fin
    1) := ⟨0, Ωp, 1, 0, 1, 0, isHermitian_zero, by ext i j; fin_cases i; fin_cases j; simp [Ωp], by
    simp, by simp⟩
  have hact : ¬P.IsPassive := fun hp ↦ by simpa [P, Ωp] using congr_fun (congr_fun hp.2 0) 0
  let A₀ : Mat21 := Matrix.of fun p q ↦ if p = q then -(1 / 2 : ℂ) else 1 / 4
  have ⟨hC1, hD1⟩ : sysC P = 1 ∧ sysD P = 1 := ⟨by simp [sysC_def, P], by simp [sysD_def, P]⟩
  have hsysA : sysA P = A₀ := by
    rw [sysA_def, hC1, flatAdjoint_one, Matrix.mul_one, omegaMat_def]; ext (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;> simp [A₀, P, Ωp, jDiag_def, doubledUp_def, Matrix.mul_apply,
      Fintype.sum_sum_type, Complex.ext_iff, neg_div]
  have hH : P.toQuadratureSLH.IsHurwitzStable := by
    rw [QuadratureSLH.isHurwitzStable_iff, Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro lam v hv hAv
    rw [show (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal from rfl,
      map_ofReal_realSysA_toQuadratureSLH] at hAv
    let w : Fin 1 ⊕ Fin 1 → ℂ := (quadratureUnitary (Fin 1))ᴴ *ᵥ v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by
      simpa [w, mulVec_mulVec] using congrArg (fun x ↦ quadratureUnitary (Fin 1) *ᵥ x) hw0
    have hAw : A₀ *ᵥ w = lam • w := by
      have h1 := congrArg ((quadratureUnitary (Fin 1))ᴴ *ᵥ ·) hAv; rw [← hsysA]; simpa
        [quadA_unfold, w, mulVec_mulVec, Matrix.mul_assoc, mulVec_smul] using h1
    have heq0 := congrFun hAw (Sum.inl 0)
    have heq1 := congrFun hAw (Sum.inr 0)
    simp only [A₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, of_apply, Pi.smul_apply, smul_eq_mul,
      reduceCtorEq, ↓reduceIte] at heq0 heq1
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hw_ne
    have hch : (lam + 1 / 4) * (lam + 3 / 4) * w p = 0 := by
      rcases p with i | i <;> rw [Subsingleton.elim i 0]
      · linear_combination -(lam + 1 / 2) * heq0 - (1 / 4) * heq1
      · linear_combination -(1 / 4) * heq0 - (lam + 1 / 2) * heq1
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hch).resolve_right hp) with h | h <;> rw
      [eq_neg_of_add_eq_zero_left h] <;> norm_num
  obtain ⟨f₀, hf₀⟩ := exists_unit_lp (volume : Measure ℝ)
  let hin := photonGaussianTrace_passivePulseFreqMat_vacuum (fun _ : Fin 1 ↦ f₀) (fun _ ↦ hf₀)
  refine ⟨P, _, _, hact, hH, hin, hin.steadyState_output P hH, fun hvac ↦ ?_⟩
  let Minv : Mat21 := Matrix.of fun p q ↦ if p = q then 8 / 3 else 4 / 3
  have hMinv : ((0 : ℂ) • (1 : Mat21) - sysA P)⁻¹ = Minv := by
    rw [zero_smul, zero_sub, hsysA]; refine inv_eq_right_inv ?_
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A₀, Minv, Matrix.mul_apply,
      Fintype.sum_sum_type] <;> norm_num
  have hTF0 : bosTF P 0 = 1 - Minv := by
    dsimp only; rw [transferMatrix_def, show sysB P = -1 by simp [sysB_def, hC1, hD1], hC1, hD1,
      hMinv]; simp [sub_eq_add_neg, add_comm]
  have hentry := congr_fun (congr_fun hvac (Sum.inr 0)) (Sum.inr 0)
  rw [hTF0] at hentry
  simp only [vacuumFieldCov, Minv, Matrix.mul_apply, Matrix.sub_apply, conjTranspose_apply,
    Matrix.one_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, reduceCtorEq, ↓reduceIte] at hentry
  norm_num at hentry
/-! ### Subsection 7.3: Multi-Photon Class $\mathcal{F}_1$ and Mode-Product Wave-Packet Transfer -/
section CausalImpulseAndResolvent
open scoped Matrix.Norms.L2Operator
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
local notation "Mat2ι" => Matrix (ι ⊕ ι) (ι ⊕ ι)
/-- Causal annihilation-mode impulse kernel $g_{G^-}(t)\mathbf{1}_{[0,\infty)}(t)$. -/
noncomputable def causalImpulseMinus (P : BosonicSLH ι κ μ) (t : ℝ) : Matrix κ κ ℂ := if 0 ≤ t then
  impulseResponseMinus P t else 0
/-- Fourier–Laplace matrix transform $\int_{-\infty}^\infty e^{-\imath\omega t} g(t)\,dt$. -/
noncomputable def angFourierMat (g : ℝ → Matrix κ κ ℂ) (ω : ℝ) : Matrix κ κ ℂ := Matrix.of fun j k ↦
  ∫ t : ℝ, cexp (-Complex.I * (ω : ℂ) * (t : ℂ)) * g t j k
/-- For a passive quantum linear system, `impulseResponseMinus P t = -C_- e^{A t} C_-^\dagger S`. -/
theorem impulseResponseMinus_eq_of_isPassive (P : BosonicSLH ι κ μ) (hP : P.IsPassive) (t : ℝ) :
  impulseResponseMinus P t = -P.Cminus * NormedSpace.exp ((t : ℂ) • passiveA P.Ωminus P.Cminus) *
  P.Cminusᴴ * P.S := by
  have hexp : NormedSpace.exp ((t : ℂ) • sysA P) = doubledUp (NormedSpace.exp ((t : ℂ) • passiveA
    P.Ωminus P.Cminus)) 0 := by
    rw [sysA_eq_doubledUp_passiveA P hP, real_smul_doubledUp, smul_zero, doubledUp_def,
      conjMat_zero, Matrix.exp_fromBlocks_diagonal, ← conjMat_exp]; simp [doubledUp_def]
  rw [impulseResponseMinus_unfold, sysC_def, hP.1, hexp, Matrix.neg_mul, Matrix.neg_mul,
    flatAdjoint_doubledUp, transpose_zero, neg_zero, doubledUp_mul, doubledUp_mul]; simp
    [doubledUp_def, fromBlocks_neg, Matrix.mul_assoc]
private lemma integrableOn_exp_passiveA_entry (P : BosonicSLH ι κ μ) (hP : P.IsPassive) (hH :
  P.toQuadratureSLH.IsHurwitzStable) (a b : ι) : IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ)
  • passiveA P.Ωminus P.Cminus) a b) (Set.Ioi (0 : ℝ)) volume ∧ Tendsto (fun t : ℝ ↦ NormedSpace.exp
  ((t : ℂ) • passiveA P.Ωminus P.Cminus) a b) atTop (𝓝 0) := by
  let _ : NormedAlgebra ℚ (Mat2ι ℂ) := .restrictScalars ℚ ℝ _; let _ : NormedAlgebra ℚ (Mat2ι ℝ) :=
    .restrictScalars ℚ ℝ _; let Uu : (Mat2ι ℂ)ˣ := ⟨quadratureUnitary ι, (quadratureUnitary ι)ᴴ,
    quadratureUnitary_mul_conjTranspose, conjTranspose_mul_quadratureUnitary⟩; let Φ : Mat2ι ℝ →
    Mat2ι ℂ := fun M ↦ (quadratureUnitary ι)ᴴ * M.map (algebraMap ℝ ℂ) * quadratureUnitary ι
  have hexp_eq : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • passiveA P.Ωminus P.Cminus) a b = Φ
    (NormedSpace.exp (t • realSysA P.toQuadratureSLH)) (Sum.inl a) (Sum.inl b) := fun t ↦ by
    have hblk : NormedSpace.exp ((t : ℂ) • sysA P) (Sum.inl a) (Sum.inl b) = NormedSpace.exp ((t :
      ℂ) • passiveA P.Ωminus P.Cminus) a b := by
      rw [sysA_eq_doubledUp_passiveA P hP, real_smul_doubledUp, smul_zero, doubledUp_def,
        conjMat_zero, Matrix.exp_fromBlocks_diagonal]; rfl
    have hmap : (t • realSysA P.toQuadratureSLH).map (algebraMap ℝ ℂ) = (t : ℂ) • quadA P := by
      change (t • realSysA P.toQuadratureSLH).map Complex.ofReal = (t : ℂ) • quadA P; rw [←
        map_ofReal_realSysA_toQuadratureSLH]; ext i j; simp only [Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have h1 : (t : ℂ) • sysA P = ((Uu⁻¹ : (Mat2ι ℂ)ˣ) : Mat2ι ℂ) * ((t • realSysA
      P.toQuadratureSLH).map (algebraMap ℝ ℂ)) * (Uu : Mat2ι ℂ) := by
      rw [hmap]; change _ = (quadratureUnitary ι)ᴴ * ((t : ℂ) • quadA P) * quadratureUnitary ι; simp
        [quadA_unfold, Matrix.mul_assoc]
    rw [← hblk, h1, Matrix.exp_units_conj', ← Matrix.exp_map_ofReal]; rfl
  obtain ⟨K, α, _, hα, hdecay⟩ := hH.exists_l2_opNorm_exp_smul_le; have hreal : ∀ p q : ι ⊕ ι,
    IntegrableOn (fun t : ℝ ↦ ((NormedSpace.exp (t • realSysA P.toQuadratureSLH)).map (algebraMap ℝ
    ℂ)) p q) (Set.Ioi 0) volume := fun p q ↦ by
    have hcexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • realSysA P.toQuadratureSLH) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hc : Continuous fun t : ℝ ↦ ((NormedSpace.exp (t • realSysA P.toQuadratureSLH)).map
      (algebraMap ℝ ℂ)) p q := Complex.continuous_ofReal.comp ((continuous_apply q).comp
      ((continuous_apply p).comp hcexp))
    refine ((integrableOn_exp_mul_Ioi (a := -α) (by linarith) 0).const_mul K).mono'
      hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; change ‖Complex.ofReal
      (NormedSpace.exp (t • realSysA P.toQuadratureSLH) p q)‖ ≤ _; rw [Complex.norm_real]; exact
      (Matrix.norm_apply_le_l2_opNorm _ p q).trans (hdecay t ht.le)
  have hcΦ : Continuous fun M : Mat2ι ℝ ↦ Φ M (Sum.inl a) (Sum.inl b) := (continuous_apply (Sum.inl
    b)).comp ((continuous_apply (Sum.inl a)).comp ((continuous_const.matrix_mul (continuous_pi fun i
    ↦ continuous_pi fun j ↦ Complex.continuous_ofReal.comp ((continuous_apply j).comp
    (continuous_apply i)))).matrix_mul continuous_const))
  simp_rw [hexp_eq]; refine ⟨?_, ?_⟩
  · dsimp only [Φ]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [IntegrableOn]
    exact MeasureTheory.integrable_finsetSum _ fun q _ ↦
      MeasureTheory.integrable_finsetSum _ fun p _ ↦ ((hreal p q).const_mul _).mul_const _
  · simpa [Function.comp_def, Φ] using (hcΦ.tendsto 0).comp hH.tendsto_exp_smul_atTop_zero
/-- Entrywise integrability on $\mathbb{R}$ of the causal passive impulse response kernel. -/
theorem integrable_causalImpulseMinus_entry (P : BosonicSLH ι κ μ) (hP : P.IsPassive) (hH :
  P.toQuadratureSLH.IsHurwitzStable) (j k : κ) : Integrable (fun t : ℝ ↦ causalImpulseMinus P t j k)
  volume := by
  have heq : (fun t : ℝ ↦ causalImpulseMinus P t j k) = (Set.Ici (0 : ℝ)).indicator (fun t ↦
    impulseResponseMinus P t j k) := by
    ext t; by_cases ht : 0 ≤ t <;> simp [causalImpulseMinus, ht]
  have hpt : ∀ t : ℝ, impulseResponseMinus P t j k = ∑ b : ι, ∑ a : ι, -P.Cminus j a *
    NormedSpace.exp ((t : ℂ) • passiveA P.Ωminus P.Cminus) a b * (P.Cminusᴴ * P.S) b k := fun t ↦ by
      rw [impulseResponseMinus_eq_of_isPassive P hP, Matrix.mul_assoc (-P.Cminus * _) P.Cminusᴴ
        P.S]; simp only [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
  rw [heq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi,
    IntegrableOn]; simp_rw [hpt]; exact MeasureTheory.integrable_finsetSum _ fun b _ ↦
    MeasureTheory.integrable_finsetSum _ fun a _ ↦ ((integrableOn_exp_passiveA_entry P hP hH a
    b).1.const_mul (-P.Cminus j a)).mul_const ((P.Cminusᴴ * P.S) b k)
/-- Fourier–Laplace resolvent identity $S + \hat{g}_{G^-}(\omega) = \Xi_{G^-}[\imath\omega]$. -/
theorem add_angFourierMat_causalImpulseMinus (P : BosonicSLH ι κ μ) (hP : P.IsPassive) (hH :
  P.toQuadratureSLH.IsHurwitzStable) (ω : ℝ) : P.S + angFourierMat (causalImpulseMinus P) ω = pasTF
  P (Complex.I * (ω : ℂ)) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _; let A_p := passiveA P.Ωminus
    P.Cminus; let s : ℂ := Complex.I * (ω : ℂ); let F : ℝ → Matrix ι ι ℂ := fun t ↦ cexp (-s * (t :
    ℂ)) • NormedSpace.exp (t • A_p)
  have hu := (isUnit_iff_isUnit_det _).mp (isUnit_sub_passiveA_re_nonneg P hP hH (s := s) (by simp
    [s]))
  have hnorm_cexp : ∀ t : ℝ, ‖cexp (-s * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp, show (-s * (t : ℂ)).re = 0 by simp [s], Real.exp_zero]
  have hF_lim : Tendsto F atTop (𝓝 0) := tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦
    squeeze_zero_norm (fun t ↦ by simp only [F, Matrix.smul_apply, smul_eq_mul, Complex.coe_smul,
      norm_mul, hnorm_cexp t, one_mul, Function.comp_apply, A_p, le_rfl])
      (tendsto_norm_zero.comp (integrableOn_exp_passiveA_entry P hP hH a b).2)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (-(s • 1 - A_p) * F t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ cexp (-s * (r : ℂ))) (cexp (-s * (t : ℂ)) * (-s)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)).cexp
    refine (hd1.smul (hasDerivAt_exp_smul_const' A_p t)).congr_deriv ?_
    rw [neg_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]; ext a b; simp [F,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hang : angFourierMat (causalImpulseMinus P) ω = -P.Cminus * (s • 1 - A_p)⁻¹ * P.Cminusᴴ * P.S
    := by
    ext j k; simp only [angFourierMat, of_apply]; let φ_lin : Matrix ι ι ℂ →ₗ[ℝ] ℂ := {
      toFun := fun X ↦ (P.Cminus * (s • 1 - A_p)⁻¹ * X * (P.Cminusᴴ * P.S)) j k,
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul],
      map_smul' := fun r X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    let Φ : Matrix ι ι ℂ →L[ℝ] ℂ := φ_lin.toContinuousLinearMap; have hΦ_apply : ∀ X, Φ X =
      (P.Cminus * (s • 1 - A_p)⁻¹ * X * (P.Cminusᴴ * P.S)) j k := fun _ ↦ rfl
    have hΦd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun r ↦ Φ (F r)) (cexp (-s * (t : ℂ)) *
      impulseResponseMinus P t j k) t := fun t _ ↦ by
      have hmat : P.Cminus * (s • 1 - A_p)⁻¹ * (-(s • 1 - A_p) * F t) * (P.Cminusᴴ * P.S) = cexp (-s
        * (t : ℂ)) • impulseResponseMinus P t := by
        rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc P.Cminus, ← Matrix.mul_assoc (s • 1 -
          A_p)⁻¹, nonsing_inv_mul _ hu, Matrix.one_mul, impulseResponseMinus_eq_of_isPassive P hP t,
          Complex.coe_smul]; simp [F, A_p, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
      refine (Φ.hasFDerivAt.comp_hasDerivAt t (hF_deriv t)).congr_deriv ?_
      simpa [hΦ_apply] using congr_fun (congr_fun hmat j) k
    have hind : (fun t : ℝ ↦ cexp (-Complex.I * (ω : ℂ) * (t : ℂ)) * causalImpulseMinus P t j k) =
      (Set.Ici (0 : ℝ)).indicator (fun t ↦ cexp (-s * (t : ℂ)) * impulseResponseMinus P t j k) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [causalImpulseMinus, ht, s]
    have hint_all : Integrable ((Set.Ici (0 : ℝ)).indicator (fun t ↦ cexp (-s * (t : ℂ)) *
      impulseResponseMinus P t j k)) volume := (integrable_cexp_neg_I_mul (fun t : ℝ ↦ ω * t)
      (measurable_const.mul measurable_id) (integrable_causalImpulseMinus_entry P hP hH j k)).congr
      (Eventually.of_forall fun t ↦ by
          dsimp only; rw [← congrFun hind t, show (-Complex.I * ((ω * t : ℝ) : ℂ)) = -Complex.I * (ω
            : ℂ) * (t : ℂ) by push_cast; ring])
    have hΦ_lim : Tendsto (fun r ↦ Φ (F r)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Φ.continuous.tendsto 0).comp hF_lim
    rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' hΦd ((integrableOn_Ici_iff_integrableOn_Ioi).mp
      ((integrable_indicator_iff measurableSet_Ici).mp hint_all)) hΦ_lim, zero_sub, hΦ_apply]
    simp [F, Matrix.mul_assoc]
  dsimp only; rw [hang, passiveTransferMatrix_eq_transfer, passiveC_unfold, passiveB_unfold,
    passiveD_unfold]; simp only [A_p, s, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
end CausalImpulseAndResolvent
/-- Channel-injected $\ell$-way $m$-dimensional wave-packet tensor supported on `k = const j`. -/
def channelPulseTensor {d m : ℕ} (j : Fin m) (ψ : (Fin d → ℝ) → ℂ) (t : Fin d → ℝ) (k : Fin d → Fin
  m) : ℂ := if ∀ i : Fin d, k i = j then ψ t else 0
/-- Multi-way matrix–tensor impulse-response convolution across all $d$ temporal coordinates. -/
noncomputable def multiWayImpulseConv {d m : ℕ} (g : ℝ → Matrix (Fin m) (Fin m) ℂ) (V : (Fin d → ℝ)
  → (Fin d → Fin m) → ℂ) (t : Fin d → ℝ) (r : Fin d → Fin m) : ℂ := ∑ k : Fin d → Fin m, ∫ τ : Fin d
  → ℝ, (∏ a : Fin d, g (t a - τ a) (r a) (k a)) * V τ k
/-- Multi-dimensional angular Fourier transform of a $d$-way $m$-dimensional wave-packet tensor. -/
noncomputable def angFourierTensor {d m : ℕ} (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ) (ω : Fin d → ℝ)
  (r : Fin d → Fin m) : ℂ := ∫ t : Fin d → ℝ, cexp (-Complex.I * ∑ a : Fin d, (ω a : ℂ) * (t a : ℂ))
  * V t r
/-- Multi-dimensional Fourier transform converts `multiWayImpulseConv` into `Matrix.seqModeProd`. -/
theorem angFourierTensor_multiWayImpulseConv_eq_seqModeProd {d m : ℕ} (g : ℝ → Matrix (Fin m) (Fin
  m) ℂ) (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ) (hg : ∀ r k : Fin m, Integrable (fun u : ℝ ↦ g u r
  k) volume) (hV : ∀ k : Fin d → Fin m, Integrable (fun τ : Fin d → ℝ ↦ V τ k) volume) (ω : Fin d →
  ℝ) : angFourierTensor (multiWayImpulseConv g V) ω = Matrix.castDimTensor
  (Matrix.seqModeProdDim_self (fun _ ↦ m) (fun _ ↦ m)) (Matrix.seqModeProd (fun a : Fin d ↦
  angFourierMat g (ω a)) (angFourierTensor V ω) d le_rfl) := by
  rw [Matrix.seqModeProd_eq_multilinearContract]; ext r; rw [Matrix.multilinearContract_apply,
    angFourierTensor]
  let shear : ((Fin d → ℝ) × (Fin d → ℝ)) ≃ᵐ ((Fin d → ℝ) × (Fin d → ℝ)) :=
    { toFun := fun p ↦ (p.1 - p.2, p.2)
      invFun := fun p ↦ (p.1 + p.2, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      measurable_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd |>.measurable
      measurable_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd |>.measurable }
  have hmp : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
    let hs := Measure.measurePreserving_swap (μ := (volume : Measure (Fin d → ℝ))) (ν := (volume :
      Measure (Fin d → ℝ))); simpa [shear, Function.comp_def, sub_eq_add_neg] using (hs.comp
      (MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure (Fin d → ℝ)))
      (continuous_snd.add continuous_fst.neg).measurable (Eventually.of_forall fun w ↦
      map_add_right_eq_self volume (-w)))).comp hs
  let Fu (k : Fin d → Fin m) (u : Fin d → ℝ) : ℂ := ∏ a : Fin d, cexp (-Complex.I * (ω a : ℂ) * (u a
    : ℂ)) * g (u a) (r a) (k a); let Fτ (k : Fin d → Fin m) (τ : Fin d → ℝ) : ℂ := cexp (-Complex.I
    * ∑ a : Fin d, (ω a : ℂ) * (τ a : ℂ)) * V τ k; have hFu_int : ∀ k, Integrable (Fu k) volume :=
    fun k ↦ by
    dsimp only [Fu]; rw [MeasureTheory.volume_pi]; refine Integrable.fintype_prod (f := fun (a : Fin
      d) (x : ℝ) ↦ cexp (-Complex.I * (ω a : ℂ) * (x : ℂ)) * g x (r a) (k a)) (μ := fun _ : Fin d ↦
      (volume : Measure ℝ)) fun a ↦ (integrable_cexp_neg_I_mul (fun x : ℝ ↦ ω a * x)
      (measurable_const.mul measurable_id) (hg (r a) (k a))).congr (Eventually.of_forall fun x ↦ by
            dsimp only; rw [show (-Complex.I * ((ω a * x : ℝ) : ℂ)) = -Complex.I * (ω a : ℂ) * (x :
              ℂ) by push_cast; ring])
  have hFτ_int : ∀ k, Integrable (Fτ k) volume := fun k ↦ (integrable_cexp_neg_I_mul (fun τ : Fin d
    → ℝ ↦ ∑ a : Fin d, ω a * τ a) (Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul
    (measurable_pi_apply a)) (hV k)).congr (Eventually.of_forall fun τ ↦ by push_cast; rfl)
  let H (k : Fin d → Fin m) (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℂ := cexp (-Complex.I * ∑ a : Fin d,
    (ω a : ℂ) * (p.1 a : ℂ)) * ((∏ a : Fin d, g (p.1 a - p.2 a) (r a) (k a)) * V p.2 k); have hH_eq
    : ∀ k p, H k p = Fu k (shear p).1 * Fτ k (shear p).2 := fun k p ↦ by
    simp only [H, Fu, Fτ, shear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Pi.sub_apply,
      Finset.prod_mul_distrib, ← Complex.exp_sum]; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr
      2; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a
      _ ↦ by ring
  have hH_int : ∀ k, Integrable (H k) (volume.prod volume) := fun k ↦
    (hmp.integrable_comp_of_integrable ((hFu_int k).mul_prod (hFτ_int k))).congr
    (Eventually.of_forall fun p ↦ (hH_eq k p).symm)
  simp_rw [show ∀ t : Fin d → ℝ, cexp (-Complex.I * ∑ a : Fin d, (ω a : ℂ) * (t a : ℂ)) *
    multiWayImpulseConv g V t r = ∑ k : Fin d → Fin m, ∫ τ : Fin d → ℝ, H k (t, τ) from (fun _ ↦ by
    dsimp only [multiWayImpulseConv]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl
      fun _ _ ↦ (integral_const_mul _ _).symm)]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hH_int k).integral_prod_left]; refine
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_prod _ (hH_int k), show H k = fun z ↦ (fun q ↦ Fu k q.1 * Fτ k q.2) (shear z) from
    funext (hH_eq k), hmp.integral_comp shear.measurableEmbedding (fun q ↦ Fu k q.1 * Fτ k q.2),
    integral_prod_mul]; dsimp only [Fu]; rw [integral_fintype_prod_volume_eq_prod (fun (a : Fin d)
    (x : ℝ) ↦ cexp (-Complex.I * (ω a : ℂ) * (x : ℂ)) * g x (r a) (k a))]; rfl
private lemma norm_le_one_of_unitary_left {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {M : Matrix Θ Θ ℂ}
  (hM : Mᴴ * M = 1) (i j : Θ) : ‖M i j‖ ≤ 1 := by
  have hre := congrArg Complex.re (show (Mᴴ * M) j j = 1 by rw [hM]; simp)
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  have hterm (k : Θ) : (star (M k j) * M k j).re = ‖M k j‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  simp_rw [hterm] at hre; exact (sq_le_one_iff₀ (norm_nonneg _)).mp <| hre ▸ Finset.single_le_sum
    (fun k _ ↦ sq_nonneg ‖M k j‖) (Finset.mem_univ i)
/-- Kronecker-product matrix on `(Fin d → Fin m)` representing `Matrix.multilinearContract U`. -/
def kronModeMatrix {d m : ℕ} (U : Fin d → Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin d → Fin m) (Fin d
  → Fin m) ℂ := Matrix.of fun r k ↦ ∏ a : Fin d, U a (r a) (k a)
theorem kronModeMatrix_mulVec {d m} (U : Fin d → Matrix (Fin m) (Fin m) ℂ) (G : (Fin d → Fin m) → ℂ)
  : kronModeMatrix U *ᵥ G = Matrix.multilinearContract U G := by
  ext r; simp [kronModeMatrix, Matrix.mulVec, dotProduct, Matrix.multilinearContract_apply]
theorem conjTranspose_mul_kronModeMatrix {d m : ℕ} {U : Fin d → Matrix (Fin m) (Fin m) ℂ} (hL : ∀ a
  : Fin d, (U a)ᴴ * U a = 1) : (kronModeMatrix U)ᴴ * kronModeMatrix U = 1 := by
  ext k₁ k₂; have hsum : ((kronModeMatrix U)ᴴ * kronModeMatrix U) k₁ k₂ = ∑ r : Fin d → Fin m,
    Matrix.outerProd (fun a r_a ↦ (U a)ᴴ (k₁ a) r_a * U a r_a (k₂ a)) r := by
    simp only [kronModeMatrix, Matrix.mul_apply, conjTranspose_apply, of_apply, star_prod,
      Matrix.outerProd_apply, ← Finset.prod_mul_distrib]
  rw [hsum, Matrix.sum_outerProd, show (∏ a : Fin d, ∑ r_a : Fin m, (U a)ᴴ (k₁ a) r_a * U a r_a (k₂
    a)) = ∏ a : Fin d, (1 : Matrix (Fin m) (Fin m) ℂ) (k₁ a) (k₂ a) from Finset.prod_congr rfl fun a
    _ ↦ by change ((U a)ᴴ * U a) _ _ = _; rw [hL a]]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
    have hz : (1 : Matrix (Fin m) (Fin m) ℂ) (k₁ a) (k₂ a) = 0 := Matrix.one_apply_ne ha
    rw [Finset.prod_eq_zero (Finset.mem_univ a) hz, Matrix.one_apply_ne hk]
theorem mul_conjTranspose_kronModeMatrix {d m : ℕ} {U : Fin d → Matrix (Fin m) (Fin m) ℂ} (hL : ∀ a
  : Fin d, (U a)ᴴ * U a = 1) : kronModeMatrix U * (kronModeMatrix U)ᴴ = 1 := mul_eq_one_comm.mp
  (conjTranspose_mul_kronModeMatrix hL)
section TensorPiLp
variable {α Θ : Type*} [MeasurableSpace α] {μ_m : Measure α} [Fintype Θ] [DecidableEq Θ]
local notation "ΘLp" => PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)
theorem memLp_tensorMatMul (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j) (hL : ∀
  x, (U x)ᴴ * U x = 1) (ξ : ΘLp) (i : Θ) : MemLp (fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x) 2 μ_m := by
  rw [show (fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x) = ∑ j : Θ, fun x ↦ U x i j * ξ.ofLp j x by
    ext x; simp]
  exact Finset.sum_induction (fun j x ↦ U x i j * ξ.ofLp j x) (fun f ↦ MemLp f 2 μ_m) (fun _ _ hf hg
    ↦ hf.add hg) MemLp.zero fun j _ ↦ (Lp.memLp (ξ.ofLp j)).of_le_mul (c := 1) ((hU i
    j).aestronglyMeasurable.mul (Lp.memLp (ξ.ofLp j)).aestronglyMeasurable) (Eventually.of_forall
    fun x ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (norm_le_one_of_unitary_left (hL x)
    i j) (norm_nonneg _)))
/-- Pointwise tensor-index matrix action on `PiLp 2`. -/
noncomputable def tensorMatrixMulPiLp (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i
  j) (hL : ∀ x, (U x)ᴴ * U x = 1) (ξ : ΘLp) : ΘLp := WithLp.toLp 2 fun i ↦ (memLp_tensorMatMul U hU
  hL ξ i).toLp fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x
theorem coeFn_tensorMatrixMulPiLp (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
  (hL : ∀ x, (U x)ᴴ * U x = 1) (ξ : ΘLp) (i : Θ) : (tensorMatrixMulPiLp U hU hL ξ).ofLp i =ᵐ[μ_m]
  fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x := (memLp_tensorMatMul U hU hL ξ i).coeFn_toLp
theorem tensorMatrixMulPiLp_comp (U V : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
  (hV : ∀ i j, Measurable fun x ↦ V x i j) (hLU : ∀ x, (U x)ᴴ * U x = 1) (hLV : ∀ x, (V x)ᴴ * V x =
  1) (hId : ∀ x, U x * V x = 1) (ξ : ΘLp) : tensorMatrixMulPiLp U hU hLU (tensorMatrixMulPiLp V hV
  hLV ξ) = ξ := by
  ext i; filter_upwards [coeFn_tensorMatrixMulPiLp U hU hLU (tensorMatrixMulPiLp V hV hLV ξ) i,
    eventually_all.mpr fun l : Θ ↦ coeFn_tensorMatrixMulPiLp V hV hLV ξ l] with x h1 h2; rw [h1];
    change (U x *ᵥ fun l ↦ (tensorMatrixMulPiLp V hV hLV ξ).ofLp l x) i = _
  rw [show (fun l ↦ (tensorMatrixMulPiLp V hV hLV ξ).ofLp l x) = V x *ᵥ fun j ↦ ξ.ofLp j x from
    funext h2, mulVec_mulVec, hId x, one_mulVec]
/-- Unitary `LinearIsometryEquiv` on tensor `PiLp 2` spaces. -/
noncomputable def tensorUnitaryPiLpEquiv (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x
  i j) (hL : ∀ x, (U x)ᴴ * U x = 1) (hR : ∀ x, U x * (U x)ᴴ = 1) : ΘLp ≃ₗᵢ[ℂ] ΘLp where
  toFun := tensorMatrixMulPiLp U hU hL
  invFun := tensorMatrixMulPiLp (fun x ↦ (U x)ᴴ) (fun i j ↦ continuous_star.measurable.comp (hU j
    i)) (fun x ↦ by simpa using hR x)
  map_add' ξ η := by
    let F := tensorMatrixMulPiLp (μ_m := μ_m) U hU hL; ext i; filter_upwards
      [coeFn_tensorMatrixMulPiLp U hU hL (ξ + η) i, Lp.coeFn_add ((F ξ).ofLp i) ((F η).ofLp i),
      coeFn_tensorMatrixMulPiLp U hU hL ξ i, coeFn_tensorMatrixMulPiLp U hU hL η i,
      eventually_all.mpr fun j : Θ ↦ Lp.coeFn_add (ξ.ofLp j) (η.ofLp j)] with x h1 h2 h3 h4 h5; simp
      only [WithLp.ofLp_add, Pi.add_apply] at h1 ⊢; rw [h1, h2, Pi.add_apply, h3, h4, ←
      Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h5 j, Pi.add_apply,
      mul_add]
  map_smul' c ξ := by
    let F := tensorMatrixMulPiLp (μ_m := μ_m) U hU hL; ext i; filter_upwards
      [coeFn_tensorMatrixMulPiLp U hU hL (c • ξ) i, Lp.coeFn_smul c ((F ξ).ofLp i),
      coeFn_tensorMatrixMulPiLp U hU hL ξ i, eventually_all.mpr fun j : Θ ↦ Lp.coeFn_smul c (ξ.ofLp
      j)] with x h1 h2 h3 h4; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply] at h1 ⊢;
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.mul_sum]; exact Finset.sum_congr rfl fun j
      _ ↦ by rw [h4 j, Pi.smul_apply, smul_eq_mul]; ring
  left_inv := tensorMatrixMulPiLp_comp (fun x ↦ (U x)ᴴ) U (fun i j ↦ continuous_star.measurable.comp
    (hU j i)) hU (fun x ↦ by simpa using hR x) hL hL
  right_inv := tensorMatrixMulPiLp_comp U (fun x ↦ (U x)ᴴ) hU (fun i j ↦
    continuous_star.measurable.comp (hU j i)) hL (fun x ↦ by simpa using hR x) hR
  norm_map' ξ := by
    let F := tensorMatrixMulPiLp (μ_m := μ_m) U hU hL; refine (sq_eq_sq₀ (norm_nonneg _)
      (norm_nonneg _)).mp ?_
    have h : ⟪F ξ, F ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
      simp only [PiLp.inner_apply, L2.inner_def]; rw [← MeasureTheory.integral_finsetSum Finset.univ
        fun i _ ↦ L2.integrable_inner _ _, ← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        L2.integrable_inner _ _]; refine integral_congr_ae ?_
      have h_ae := eventually_all.mpr fun i : Θ ↦ coeFn_tensorMatrixMulPiLp U hU hL ξ i
      filter_upwards [h_ae] with x hx; simp only [← star_mul_self_eq_inner, F, hx]; let v : Θ → ℂ :=
        fun j ↦ ξ.ofLp j x; change star (U x *ᵥ v) ⬝ᵥ (U x *ᵥ v) = star v ⬝ᵥ v; rw [star_mulVec, ←
        dotProduct_mulVec, mulVec_mulVec, hL x, one_mulVec]
    rw [inner_self_ofReal_norm_sq, inner_self_ofReal_norm_sq] at h; exact Complex.ofReal_injective h
end TensorPiLp
/-- Hilbert space $L^2(\mathbb{R}^d, \mathbb{C}^{m^d})$ of $d$-way $m$-channel pulse tensors. -/
abbrev MultiPhotonSector (d m : ℕ) : Type := PiLp 2 fun _ : Fin d → Fin m ↦ MeasureTheory.Lp ℂ 2
  (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
/-- Embeds a scalar $d$-photon pulse `ψ` into channel `j` at multi-index `fun _ ↦ j`. -/
noncomputable def channelPulseSector {d m : ℕ} (j : Fin m) (ψ : Lp ℂ 2 (volume : Measure
  (EuclideanSpace ℝ (Fin d)))) : MultiPhotonSector d m := PiLp.single 2 (fun _ : Fin d ↦ j) ψ
@[simp, grind =] theorem norm_channelPulseSector {d m : ℕ} (j : Fin m) (ψ : Lp ℂ 2 (volume : Measure
  (EuclideanSpace ℝ (Fin d)))) : ‖channelPulseSector j ψ‖ = ‖ψ‖ := by simp [channelPulseSector,
  PiLp.norm_single]
/-- Multi-dimensional Plancherel Fourier unitary on `MultiPhotonSector d m`. -/
noncomputable def multiPhotonFourierUnitary (d m : ℕ) : MultiPhotonSector d m ≃ₗᵢ[ℂ]
  MultiPhotonSector d m := LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin d → Fin m ↦
  MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
section PassiveMultiPhoton
variable [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
/-- Kronecker-product passive transfer matrix $\bigotimes_{a=1}^d \Xi_{G^-}[\imath(2\pi\nu_a)]$. -/
noncomputable def kronPassiveTransfer {d m : ℕ} (P : BosonicSLH ι (Fin m) μ) (ν : EuclideanSpace ℝ
  (Fin d)) : Matrix (Fin d → Fin m) (Fin d → Fin m) ℂ := kronModeMatrix fun a ↦ pasTF P (Complex.I *
  ((2 * Real.pi * ν.ofLp a : ℝ) : ℂ))
theorem measurable_kronPassiveTransfer {d m : ℕ} (P : BosonicSLH ι (Fin m) μ) (r k : Fin d → Fin m)
  : Measurable fun ν ↦ kronPassiveTransfer P ν r k := by
  simp only [kronPassiveTransfer, kronModeMatrix, of_apply]; refine Finset.measurable_prod _ fun a _
    ↦ ?_
  have hs : Continuous fun ν : EuclideanSpace ℝ (Fin d) ↦ Complex.I * ((2 * Real.pi * ν.ofLp a : ℝ)
    : ℂ) := continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
    (PiLp.continuous_apply 2 _ a)))
  let M : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ := fun ν ↦ (Complex.I * ((2 * Real.pi * ν.ofLp a :
    ℝ) : ℂ)) • 1 + Complex.I • P.Ωminus + (1 / 2 : ℂ) • (P.Cminusᴴ * P.Cminus)
  have hMc : Continuous M := continuous_pi fun p ↦ continuous_pi fun q ↦ by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact ((hs.mul
      continuous_const).add continuous_const).add continuous_const
  have hinv : ∀ p q : ι, Measurable fun ν ↦ (M ν)⁻¹ p q := fun p q ↦ by
    simp_rw [show ∀ ν, (M ν)⁻¹ p q = Ring.inverse (M ν).det * (M ν).adjugate p q from fun ν ↦ by
      rw [Matrix.inv_def]; rfl, Ring.inverse_eq_inv']
    exact hMc.matrix_det.measurable.inv.mul (((continuous_apply q).comp ((continuous_apply p).comp
      hMc.matrix_adjugate)).measurable)
  simp only [passiveTransferMatrix_unfold, Matrix.sub_apply, Matrix.mul_apply]; exact
    measurable_const.sub (Finset.measurable_sum _ fun _ _ ↦ (Finset.measurable_sum _ fun q _ ↦
    (Finset.measurable_sum _ fun p _ ↦ measurable_const.mul (hinv p q)).mul measurable_const).mul
    measurable_const)
theorem unitary_kronPassiveTransfer {d m : ℕ} (P : BosonicSLH ι (Fin m) μ) (hP : P.IsPassive) (hH :
  P.toQuadratureSLH.IsHurwitzStable) (ν : EuclideanSpace ℝ (Fin d)) : (kronPassiveTransfer P ν)ᴴ *
  kronPassiveTransfer P ν = 1 ∧ kronPassiveTransfer P ν * (kronPassiveTransfer P ν)ᴴ = 1 := by
  have h1 : ∀ a : Fin d, (pasTF P (Complex.I * ((2 * Real.pi * ν.ofLp a : ℝ) : ℂ)))ᴴ * pasTF P
    (Complex.I * ((2 * Real.pi * ν.ofLp a : ℝ) : ℂ)) = 1 := fun a ↦
    passiveTransferMatrix_imagAxis_unitary P.Ωminus P.Cminus P.S P.hΩminus P.hS_mul (2 * Real.pi *
    ν.ofLp a) (isUnit_sub_passiveA_re_nonneg P hP hH (by simp))
  exact ⟨conjTranspose_mul_kronModeMatrix h1, mul_conjTranspose_kronModeMatrix h1⟩
/-- Frequency-domain $d$-photon unitary scattering on `MultiPhotonSector d m`. -/
noncomputable def passiveMultiPhotonFreqScatter (d : ℕ) {m : ℕ} (P : BosonicSLH ι (Fin m) μ) (hP :
  P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable) : MultiPhotonSector d m ≃ₗᵢ[ℂ]
  MultiPhotonSector d m := tensorUnitaryPiLpEquiv (kronPassiveTransfer P)
  (measurable_kronPassiveTransfer P) (fun ν ↦ (unitary_kronPassiveTransfer P hP hH ν).1) (fun ν ↦
  (unitary_kronPassiveTransfer P hP hH ν).2)
/-- Time-domain $d$-photon steady-state passive scattering unitary on `MultiPhotonSector d m`. -/
noncomputable def passiveMultiPhotonScatter (d : ℕ) {m : ℕ} (P : BosonicSLH ι (Fin m) μ) (hP :
  P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable) : MultiPhotonSector d m ≃ₗᵢ[ℂ]
  MultiPhotonSector d m := ((multiPhotonFourierUnitary d m).trans (passiveMultiPhotonFreqScatter d P
  hP hH)).trans (multiPhotonFourierUnitary d m).symm
/-- Multi-channel multi-photon wave-packet state predicate $\Psi \in \mathcal{F}_1$. -/
def IsMultiPhotonState {m : ℕ} (ℓ : Fin m → ℕ) (Ψ : (j : Fin m) → MultiPhotonSector (ℓ j) m) : Prop
  := ∏ j : Fin m, ‖Ψ j‖ ^ 2 = 1
/-- Channel-injected pulses with $\prod_j \|\psi_j\|^2 = 1$ belong to $\mathcal{F}_1$. -/
theorem isMultiPhotonState_channelPulseSector {m : ℕ} (ℓ : Fin m → ℕ) (ψ : (j : Fin m) → Lp ℂ 2
  (volume : Measure (EuclideanSpace ℝ (Fin (ℓ j))))) (hψ : ∏ j : Fin m, ‖ψ j‖ ^ 2 = 1) :
  IsMultiPhotonState ℓ (fun j ↦ channelPulseSector j (ψ j)) := by
  simpa [IsMultiPhotonState] using hψ
/-- Steady-state multi-photon invariance and sequential mode-product wave-packet transfer. -/
theorem IsMultiPhotonState.passive_steadyState_output {m : ℕ} {ℓ : Fin m → ℕ} {Ψ_in : (j : Fin m) →
  MultiPhotonSector (ℓ j) m} (hΨ : IsMultiPhotonState ℓ Ψ_in) (P : BosonicSLH ι (Fin m) μ) (hP :
  P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable) : IsMultiPhotonState ℓ (fun j ↦
  passiveMultiPhotonScatter (ℓ j) P hP hH (Ψ_in j)) ∧ (∀ j : Fin m, ‖passiveMultiPhotonScatter (ℓ j)
  P hP hH (Ψ_in j)‖ = ‖Ψ_in j‖) ∧ ∀ (j : Fin m) (r : Fin (ℓ j) → Fin m), (multiPhotonFourierUnitary
  (ℓ j) m (passiveMultiPhotonScatter (ℓ j) P hP hH (Ψ_in j))).ofLp r =ᵐ[volume] fun ν :
  EuclideanSpace ℝ (Fin (ℓ j)) ↦ Matrix.castDimTensor (Matrix.seqModeProdDim_self (fun _ ↦ m) (fun _
  ↦ m)) (Matrix.seqModeProd (fun a : Fin (ℓ j) ↦ pasTF P (Complex.I * ((2 * Real.pi * ν.ofLp a : ℝ)
  : ℂ))) (fun k ↦ (multiPhotonFourierUnitary (ℓ j) m (Ψ_in j)).ofLp k ν) (ℓ j) le_rfl) r := by
  refine ⟨by simpa [IsMultiPhotonState, LinearIsometryEquiv.norm_map] using hΨ, fun j ↦
    LinearIsometryEquiv.norm_map _ _, fun j r ↦ ?_⟩
  rw [show multiPhotonFourierUnitary (ℓ j) m (passiveMultiPhotonScatter (ℓ j) P hP hH (Ψ_in j)) =
    passiveMultiPhotonFreqScatter (ℓ j) P hP hH (multiPhotonFourierUnitary (ℓ j) m (Ψ_in j)) by
      simp [passiveMultiPhotonScatter]]
  filter_upwards [coeFn_tensorMatrixMulPiLp _ (measurable_kronPassiveTransfer P) (fun ν ↦
    (unitary_kronPassiveTransfer P hP hH ν).1) (multiPhotonFourierUnitary (ℓ j) m (Ψ_in j)) r] with
    ν hν; dsimp only [passiveMultiPhotonFreqScatter, tensorUnitaryPiLpEquiv,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; rw [hν,
    Matrix.seqModeProd_eq_multilinearContract, Matrix.multilinearContract_apply]; rfl
end PassiveMultiPhoton
/-- Concrete two-channel multi-photon beamsplitter witness on `Fin 2` in $\mathcal{F}_1$. -/
theorem exists_passive_multiPhoton_steadyState : ∃ (P : BosonicSLH (Fin 2) (Fin 2) (Fin 1)) (hP :
  P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable) (ℓ : Fin 2 → ℕ) (Ψ_in : (j : Fin 2) →
  MultiPhotonSector (ℓ j) 2), ℓ 0 = 2 ∧ ℓ 1 = 1 ∧ IsMultiPhotonState ℓ Ψ_in ∧ IsMultiPhotonState ℓ
  (fun j ↦ passiveMultiPhotonScatter (ℓ j) P hP hH (Ψ_in j)) := by
  let S_sw : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hS_mul : S_sw * S_swᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S_sw, Matrix.mul_apply, Fin.sum_univ_two]
  let P : BosonicSLH (Fin 2) (Fin 2) (Fin 1) := ⟨0, 0, 1, 0, S_sw, 0, isHermitian_zero,
    transpose_zero, hS_mul, mul_eq_one_comm.mp hS_mul⟩; have hP : P.IsPassive := ⟨rfl, rfl⟩
  have hA_real : realSysA P.toQuadratureSLH = -(1 / 2 : ℝ) • 1 := by
    apply map_ofReal_inj; rw [map_ofReal_realSysA_toQuadratureSLH, quadA_unfold,
      sysA_eq_doubledUp_passiveA P hP, show doubledUp (passiveA P.Ωminus P.Cminus) 0 = -(1 / 2 : ℂ)
      • 1 by ext (i | i) (j | j) <;> by_cases h : i = j <;>
          simp [passiveA_unfold, P, doubledUp_def, h]]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      quadratureUnitary_mul_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hH : P.toQuadratureSLH.IsHurwitzStable := by
    rw [QuadratureSLH.isHurwitzStable_iff, hA_real, Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro lam v hv hAv; obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
    have hm : ((-(1 / 2 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).map
        (algebraMap ℝ ℂ)) = -(1 / 2 : ℂ) • 1 := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hm, smul_mulVec, one_mulVec] at hAv; rw [show lam = -(1 / 2 : ℂ) from mul_right_cancel₀ hp
      (congrFun hAv p).symm]; norm_num
  let ℓ : Fin 2 → ℕ := ![2, 1]
  choose ψ hψ using fun d ↦ exists_unit_lp (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hin := isMultiPhotonState_channelPulseSector ℓ (fun j ↦ ψ (ℓ j)) (by simp [hψ])
  exact ⟨P, hP, hH, ℓ, _, rfl, rfl, hin, (hin.passive_steadyState_output P hP hH).1⟩
end Papers.arxiv_2205_04080

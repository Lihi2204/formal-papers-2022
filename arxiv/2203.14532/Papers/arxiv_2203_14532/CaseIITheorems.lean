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

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Case II Rank-One Reconstruction and Zero-Radar Equivalence

Formalizes Appendix C rank-one reconstruction and spectral recovery
(`ISACV4.tex:626-630,900-926`), the zero-interference repair of Theorem 3 (`ISACV4.tex:636-641`),
and Appendix D `(P3)` vs `(P3)-new` equivalence (`ISACV4.tex:642-650,927-940`) for Hua et al.
(`arXiv:2203.14532v1`).
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Private Spectral and Matrix Helpers -/

private lemma exists_sum_outerVec_eq_of_posSemidef {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z.PosSemidef) :
    ∃ wr : Fin n → EuclideanSpace ℂ (Fin n), ∑ i : Fin n, outerVec (wr i) = Z := by
  let hH := hZ.isHermitian
  refine ⟨fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) • hH.eigenvectorBasis i, ?_⟩
  ext p q; rw [Matrix.sum_apply, hH.apply_eq_sum_eigenvalues p q]; symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrr : RCLike.ofReal (hH.eigenvalues i) =
      (Real.sqrt (hH.eigenvalues i) : ℂ) * (Real.sqrt (hH.eigenvalues i) : ℂ) := by
    simp only [← Complex.ofReal_mul, Real.mul_self_sqrt (hZ.eigenvalues_nonneg i),
      RCLike.ofReal_eq_complex_ofReal]
  rw [outerVec_apply, hrr]; simp only [PiLp.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.IsHermitian.eigenvectorUnitary_apply]; ring

private lemma dotProduct_mulVec_real_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (x : Fin n → ℂ) : star x ⬝ᵥ A *ᵥ x = ((star x ⬝ᵥ A *ᵥ x).re : ℂ) :=
  Complex.ext rfl (by
    simpa [Complex.ofReal_im] using (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).2)

section
variable {K L M Nt Nr : ℕ}

/-! ### Exact Rank-One Reconstruction -/

/-- Reconstructed rank-one communication beamformer
$\hat{\mathbf{w}}_{c,k} = (\mathbf{h}_k^H \bar{\mathbf{W}}_{c,k} \mathbf{h}_k)^{-1/2}
\bar{\mathbf{W}}_{c,k} \mathbf{h}_k$ (`\eqref{appendix3_1}`, `ISACV4.tex:903`). -/
noncomputable def reconstructedCommVec (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) : EuclideanSpace ℂ (Fin Nt) :=
  let hk := (effUserChannel ch v k).ofLp
  WithLp.toLp 2 (((Real.sqrt (star hk ⬝ᵥ Wbar k *ᵥ hk).re)⁻¹ : ℂ) • (Wbar k *ᵥ hk))

lemma reconstructedCommVec_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) :
    reconstructedCommVec ch v Wbar k = WithLp.toLp 2 (((Real.sqrt (star
        (effUserChannel ch v k).ofLp ⬝ᵥ Wbar k *ᵥ (effUserChannel ch v k).ofLp).re)⁻¹ : ℂ) •
      (Wbar k *ᵥ (effUserChannel ch v k).ofLp)) := by rfl

@[simp, grind =] lemma reconstructedCommVec_apply (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (i : Fin Nt) :
    reconstructedCommVec ch v Wbar k i = ((Real.sqrt (star (effUserChannel ch v k).ofLp ⬝ᵥ
        Wbar k *ᵥ (effUserChannel ch v k).ofLp).re)⁻¹ : ℂ) *
      (Wbar k *ᵥ (effUserChannel ch v k).ofLp) i := by rfl

/-- Reconstructed rank-one communication covariance matrix
$\hat{\mathbf{W}}_{c,k} = \hat{\mathbf{w}}_{c,k} \hat{\mathbf{w}}_{c,k}^H$
(`\eqref{appendix3_1}`, `ISACV4.tex:903`). -/
noncomputable def reconstructedCommMat (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) :
    Matrix (Fin Nt) (Fin Nt) ℂ := outerVec (reconstructedCommVec ch v Wbar k)

lemma reconstructedCommMat_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) :
    reconstructedCommMat ch v Wbar k = outerVec (reconstructedCommVec ch v Wbar k) := by rfl

/-- Reconstructed radar covariance matrix $\hat{\mathbf{Z}}_r = \sum_k \bar{\mathbf{W}}_{c,k}
+ \bar{\mathbf{Z}}_r - \sum_k \hat{\mathbf{W}}_{c,k}$
(`\eqref{appendix3_2}`, `ISACV4.tex:904`). -/
noncomputable def reconstructedRadarMat (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Zbar : Matrix (Fin Nt) (Fin Nt) ℂ) :
    Matrix (Fin Nt) (Fin Nt) ℂ :=
  sdrCovariance Wbar Zbar - ∑ k : Fin K, reconstructedCommMat ch v Wbar k

lemma reconstructedRadarMat_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Zbar : Matrix (Fin Nt) (Fin Nt) ℂ) :
    reconstructedRadarMat ch v Wbar Zbar =
      sdrCovariance Wbar Zbar - ∑ k : Fin K, reconstructedCommMat ch v Wbar k := by rfl

/-- Strict positivity of $\mathbf{h}_k^H \bar{\mathbf{W}}_{c,k} \mathbf{h}_k$ for any PSD
matrices satisfying `\eqref{P3_const1}` under well-posed channel parameters. -/
theorem pos_quad_effUserChannel_of_feasible (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Zbar : Matrix (Fin Nt) (Fin Nt) ℂ} (hW : ∀ i : Fin K, (Wbar i).PosSemidef)
    (hZ : Zbar.PosSemidef) {k : Fin K}
    (hcomm : (star (effUserChannel ch v k).ofLp ⬝ᵥ
        sdrCovariance Wbar Zbar *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
      (1 / ch.commSinrMin k + 1) * (star (effUserChannel ch v k).ofLp ⬝ᵥ
        Wbar k *ᵥ (effUserChannel ch v k).ofLp).re) :
    0 < (star (effUserChannel ch v k).ofLp ⬝ᵥ Wbar k *ᵥ (effUserChannel ch v k).ofLp).re := by
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨hσ, hcomm_min, _, _⟩
  have hR : 0 ≤ (star (effUserChannel ch v k).ofLp ⬝ᵥ
      sdrCovariance Wbar Zbar *ᵥ (effUserChannel ch v k).ofLp).re :=
    (sdrCovariance_posSemidef hW hZ).re_dotProduct_nonneg _
  have hcoeff : 0 < 1 / ch.commSinrMin k + 1 := by have := hcomm_min k; positivity
  exact pos_of_mul_pos_right (by linarith) hcoeff.le

private lemma reconstructedCommMat_quadForm_any (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {k : Fin K}
    (hWk : (Wbar k).PosSemidef) (φ : Fin Nt → ℂ) :
    (star φ ⬝ᵥ reconstructedCommMat ch v Wbar k *ᵥ φ).re =
      ‖star φ ⬝ᵥ Wbar k *ᵥ (effUserChannel ch v k).ofLp‖ ^ 2 /
        (star (effUserChannel ch v k).ofLp ⬝ᵥ Wbar k *ᵥ (effUserChannel ch v k).ofLp).re := by
  let h := effUserChannel ch v k; let d : ℝ := (star h.ofLp ⬝ᵥ Wbar k *ᵥ h.ofLp).re
  have hd_nn : 0 ≤ d := hWk.re_dotProduct_nonneg h.ofLp
  have hinner : inner ℂ (WithLp.toLp 2 φ) (reconstructedCommVec ch v Wbar k) =
      ((Real.sqrt d)⁻¹ : ℂ) * (star φ ⬝ᵥ Wbar k *ᵥ h.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, reconstructedCommVec_def]
    simp only [smul_dotProduct, smul_eq_mul, d, h]
    rw [dotProduct_comm (Wbar k *ᵥ (effUserChannel ch v k).ofLp) _]
  rw [reconstructedCommMat_def, show φ = (WithLp.toLp 2 φ).ofLp from rfl, outerVec_quadForm_re,
    hinner, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg d), inv_pow, Real.sq_sqrt hd_nn, div_eq_inv_mul]

/-- Exact quadratic-form preservation
$\mathbf{h}_k^H \hat{\mathbf{W}}_{c,k} \mathbf{h}_k =
\mathbf{h}_k^H \bar{\mathbf{W}}_{c,k} \mathbf{h}_k$ (`\eqref{appendix3_5}`, `ISACV4.tex:923`). -/
theorem reconstructed_quadForm_eq (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {k : Fin K} (hWk : (Wbar k).PosSemidef) :
    (star (effUserChannel ch v k).ofLp ⬝ᵥ
        reconstructedCommMat ch v Wbar k *ᵥ (effUserChannel ch v k).ofLp).re =
      (star (effUserChannel ch v k).ofLp ⬝ᵥ Wbar k *ᵥ (effUserChannel ch v k).ofLp).re := by
  let h := effUserChannel ch v k; let d : ℝ := (star h.ofLp ⬝ᵥ Wbar k *ᵥ h.ofLp).re
  have hd_nn : 0 ≤ d := hWk.re_dotProduct_nonneg h.ofLp
  rw [reconstructedCommMat_quadForm_any ch v hWk h.ofLp,
    dotProduct_mulVec_real_of_posSemidef hWk h.ofLp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hd_nn]
  change d ^ 2 / d = d; rcases eq_or_lt_of_le hd_nn with hd0 | hdpos
  · simp [← hd0]
  · field_simp

/-- Rank-one property of `reconstructedCommMat` whenever
$\mathbf{h}_k^H \bar{\mathbf{W}}_{c,k} \mathbf{h}_k > 0$ (`ISACV4.tex:908`). -/
theorem reconstructedCommMat_rank_one (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {k : Fin K} (hWk : (Wbar k).PosSemidef)
    (hd : 0 < (star (effUserChannel ch v k).ofLp ⬝ᵥ
      Wbar k *ᵥ (effUserChannel ch v k).ofLp).re) :
    (reconstructedCommMat ch v Wbar k).rank = 1 := by
  rw [reconstructedCommMat_def]; refine rank_outerVec_eq_one fun hzero ↦ ?_
  have hq := reconstructed_quadForm_eq ch v hWk (k := k)
  rw [reconstructedCommMat_def, hzero, outerVec_zero, Matrix.zero_mulVec, dotProduct_zero,
    Complex.zero_re] at hq; linarith

/-- Positive semidefinite ordering $\bar{\mathbf{W}}_{c,k} - \hat{\mathbf{W}}_{c,k} \succeq 0$
(`\eqref{appendix3_4}`, `ISACV4.tex:910-912`). -/
theorem reconstructedCommMat_le (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {k : Fin K} (hWk : (Wbar k).PosSemidef) :
    (Wbar k - reconstructedCommMat ch v Wbar k).PosSemidef := by
  have hHerm : (Wbar k - reconstructedCommMat ch v Wbar k).IsHermitian :=
    hWk.isHermitian.sub (outerVec_isHermitian _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun φ ↦ ?_
  rw [← Complex.re_nonneg_iff_nonneg (hHerm.star_dotProduct_mulVec_comm φ φ)]
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg,
    reconstructedCommMat_quadForm_any ch v hWk φ]
  let h := effUserChannel ch v k; let d : ℝ := (star h.ofLp ⬝ᵥ Wbar k *ᵥ h.ofLp).re
  have hd_nn : 0 ≤ d := hWk.re_dotProduct_nonneg h.ofLp
  rcases eq_or_lt_of_le hd_nn with hd0 | hdpos
  · rw [show (star h.ofLp ⬝ᵥ Wbar k *ᵥ h.ofLp).re = 0 from hd0.symm, div_zero]
    exact hWk.re_dotProduct_nonneg φ
  · let z : ℂ := star φ ⬝ᵥ Wbar k *ᵥ h.ofLp
    let u : Fin Nt → ℂ := (d : ℂ) • φ - (star z) • h.ofLp
    have hnn : 0 ≤ (star u ⬝ᵥ Wbar k *ᵥ u).re := hWk.re_dotProduct_nonneg u
    have hexpC : star u ⬝ᵥ Wbar k *ᵥ u =
        (d : ℂ) ^ 2 * (star φ ⬝ᵥ Wbar k *ᵥ φ) - (d : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star u = (d : ℂ) • star φ - z • star h.ofLp by ext i; simp [u, RCLike.star_def],
        show Wbar k *ᵥ u = (d : ℂ) • (Wbar k *ᵥ φ) - (star z) • (Wbar k *ᵥ h.ofLp) by
          simp [u, Matrix.mulVec_sub, Matrix.mulVec_smul]]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [(hWk.isHermitian.star_dotProduct_mulVec_comm φ h.ofLp).symm,
        dotProduct_mulVec_real_of_posSemidef hWk h.ofLp,
        show star φ ⬝ᵥ Wbar k *ᵥ h.ofLp = z from rfl]
      linear_combination -(d : ℂ) *
        (by rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow] :
          z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ))
    rw [show (star u ⬝ᵥ Wbar k *ᵥ u).re = d ^ 2 * (star φ ⬝ᵥ Wbar k *ᵥ φ).re - d * ‖z‖ ^ 2 by
      rw [hexpC]; simp [sq]] at hnn
    have := nonneg_of_mul_nonneg_right (by linarith :
      0 ≤ d * (d * (star φ ⬝ᵥ Wbar k *ᵥ φ).re - ‖z‖ ^ 2)) hdpos
    rw [div_le_iff₀ hdpos]; linarith

/-- Positive semidefiniteness of the reconstructed radar covariance matrix
$\hat{\mathbf{Z}}_r \succeq 0$ (`ISACV4.tex:912`). -/
theorem reconstructedRadarMat_posSemidef (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Zbar : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hW : ∀ k : Fin K, (Wbar k).PosSemidef) (hZ : Zbar.PosSemidef) :
    (reconstructedRadarMat ch v Wbar Zbar).PosSemidef := by
  rw [show reconstructedRadarMat ch v Wbar Zbar =
      (∑ k : Fin K, (Wbar k - reconstructedCommMat ch v Wbar k)) + Zbar by
    rw [reconstructedRadarMat_def, sdrCovariance_def, Finset.sum_sub_distrib]; abel]
  exact (Matrix.posSemidef_sum Finset.univ fun k _ ↦ reconstructedCommMat_le ch v (hW k)).add hZ

/-- Exact preservation of the total transmit covariance matrix under reconstruction
(`\eqref{appendix3_3}`, `ISACV4.tex:916-917`). -/
theorem reconstructed_sdrCovariance_eq (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Zbar : Matrix (Fin Nt) (Fin Nt) ℂ) :
    sdrCovariance (reconstructedCommMat ch v Wbar) (reconstructedRadarMat ch v Wbar Zbar) =
      sdrCovariance Wbar Zbar := by
  rw [sdrCovariance_def, reconstructedRadarMat_def, add_sub_cancel]

/-- Exact preservation of the SDR transmit power objective under reconstruction
(`ISACV4.tex:919`). -/
theorem reconstructed_objective_eq (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Zbar : Matrix (Fin Nt) (Fin Nt) ℂ) :
    caseIISDRObjective (reconstructedCommMat ch v Wbar)
        (reconstructedRadarMat ch v Wbar Zbar) = caseIISDRObjective Wbar Zbar := by
  rw [caseIISDRObjective_eq_trace, reconstructed_sdrCovariance_eq, ← caseIISDRObjective_eq_trace]

private lemma reconstructed_spectral_recovery (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Zbar : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hW : ∀ k : Fin K, (Wbar k).PosSemidef) (hZ : Zbar.PosSemidef) :
    ∃ wr : Fin Nt → EuclideanSpace ℂ (Fin Nt),
      txCovariance (reconstructedCommVec ch v Wbar) wr = sdrCovariance Wbar Zbar ∧
      totalTxPower (reconstructedCommVec ch v Wbar) wr = caseIISDRObjective Wbar Zbar := by
  obtain ⟨wr, hwr⟩ :=
    exists_sum_outerVec_eq_of_posSemidef (reconstructedRadarMat_posSemidef ch v hW hZ)
  have htx : txCovariance (reconstructedCommVec ch v Wbar) wr = sdrCovariance Wbar Zbar := by
    rw [txCovariance_def, hwr, ← sdrCovariance_def]; exact reconstructed_sdrCovariance_eq _ _ _ _
  exact ⟨wr, htx, by rw [totalTxPower_eq_trace_txCovariance, htx, ← caseIISDRObjective_eq_trace]⟩

/-- Exact rank-one reconstruction and spectral recovery for `(P3)` and `(P1)`: any feasible
solution `(\bar W, \bar Z)` of `IsCaseIISDRFeasible` yields a rank-one feasible SDR solution
`(\hat W, \hat Z)` and feasible beamformers `(wc, wr)` for `(P1)` with identical power
(`ISACV4.tex:626-630,900-926`). -/
theorem caseII_theorem2_reconstruction (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Zbar : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsCaseIISDRFeasible ch v Wbar Zbar) :
    IsCaseIISDRFeasible ch v (reconstructedCommMat ch v Wbar)
        (reconstructedRadarMat ch v Wbar Zbar) ∧
      (∀ k : Fin K, (reconstructedCommMat ch v Wbar k).rank = 1) ∧
      caseIISDRObjective (reconstructedCommMat ch v Wbar)
          (reconstructedRadarMat ch v Wbar Zbar) = caseIISDRObjective Wbar Zbar ∧
      ∃ (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)),
        IsCaseIIFeasible ch v wc wr ∧ totalTxPower wc wr = caseIISDRObjective Wbar Zbar := by
  rcases isCaseIISDRFeasible_iff.mp hfeas with ⟨hW, hZ, hv, hcomm, hrad, hcc⟩
  have hcov := reconstructed_sdrCovariance_eq ch v Wbar Zbar
  have hsdr : IsCaseIISDRFeasible ch v (reconstructedCommMat ch v Wbar)
      (reconstructedRadarMat ch v Wbar Zbar) :=
    isCaseIISDRFeasible_iff.mpr ⟨fun _ ↦ outerVec_posSemidef _,
      reconstructedRadarMat_posSemidef ch v hW hZ, hv,
      fun k ↦ by rw [hcov, reconstructed_quadForm_eq ch v (hW k)]; exact hcomm k,
      hcov ▸ hrad, hcov ▸ hcc⟩
  obtain ⟨wr, htx, hpow⟩ := reconstructed_spectral_recovery ch v hW hZ
  refine ⟨hsdr, fun k ↦ reconstructedCommMat_rank_one ch v (hW k)
      (pos_quad_effUserChannel_of_feasible ch hwp hW hZ (hcomm k)),
    reconstructed_objective_eq ch v Wbar Zbar, reconstructedCommVec ch v Wbar, wr,
    isCaseIIFeasible_iff.mpr ⟨hv, fun k ↦ ?_, htx ▸ hrad, htx ▸ hcc⟩, hpow⟩
  rw [commSinr_ge_iff_outerVec ch hwp v _ wr k, htx, ← reconstructedCommMat_def,
    reconstructed_quadForm_eq ch v (hW k)]; exact hcomm k

/-- Exact rank-one reconstruction and spectral covariance factorization for the trace-relaxed
and unit-disk-relaxed SDR problem `IsCaseIISDRTraceRelaxedFeasible`
(`ISACV4.tex:523-530,900-926`). -/
theorem caseII_theorem2_trace_relaxed_reconstruction (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {Wbar : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Zbar : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsCaseIISDRTraceRelaxedFeasible ch v Wbar Zbar) :
    IsCaseIISDRTraceRelaxedFeasible ch v (reconstructedCommMat ch v Wbar)
        (reconstructedRadarMat ch v Wbar Zbar) ∧
      (∀ k : Fin K, (reconstructedCommMat ch v Wbar k).rank = 1) ∧
      caseIISDRObjective (reconstructedCommMat ch v Wbar)
          (reconstructedRadarMat ch v Wbar Zbar) = caseIISDRObjective Wbar Zbar ∧
      ∃ (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)),
        (∀ k : Fin K, outerVec (wc k) = reconstructedCommMat ch v Wbar k) ∧
        txCovariance wc wr = sdrCovariance Wbar Zbar ∧
        totalTxPower wc wr = caseIISDRObjective Wbar Zbar := by
  rcases isCaseIISDRTraceRelaxedFeasible_iff.mp hfeas with ⟨hW, hZ, hv, hcomm, hrad, hcc⟩
  have hcov := reconstructed_sdrCovariance_eq ch v Wbar Zbar
  have hsdr : IsCaseIISDRTraceRelaxedFeasible ch v (reconstructedCommMat ch v Wbar)
      (reconstructedRadarMat ch v Wbar Zbar) :=
    isCaseIISDRTraceRelaxedFeasible_iff.mpr ⟨fun _ ↦ outerVec_posSemidef _,
      reconstructedRadarMat_posSemidef ch v hW hZ, hv,
      fun k ↦ by rw [hcov, reconstructed_quadForm_eq ch v (hW k)]; exact hcomm k,
      hcov ▸ hrad, hcov ▸ hcc⟩
  obtain ⟨wr, htx, hpow⟩ := reconstructed_spectral_recovery ch v hW hZ
  exact ⟨hsdr, fun k ↦ reconstructedCommMat_rank_one ch v (hW k)
      (pos_quad_effUserChannel_of_feasible ch hwp hW hZ (hcomm k)),
    reconstructed_objective_eq ch v Wbar Zbar, reconstructedCommVec ch v Wbar, wr,
    fun _ ↦ rfl, htx, hpow⟩

/-- Reconstructed unit-modulus IRS phase shifts $v_m^{\mathrm{opt}} = v_m / |v_m|$ from
Algorithm 2 Step 6 (`ISACV4.tex:612`), totalized to `1` when `v_m = 0`. -/
noncomputable def normalizedIrsPhase (v : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ if v m = 0 then 1 else v m / (‖v m‖ : ℂ)

lemma normalizedIrsPhase_def (v : Fin M → ℂ) :
    normalizedIrsPhase v = fun m ↦ if v m = 0 then 1 else v m / (‖v m‖ : ℂ) := by rfl

@[simp, grind =] lemma normalizedIrsPhase_apply (v : Fin M → ℂ) (m : Fin M) :
    normalizedIrsPhase v m = if v m = 0 then 1 else v m / (‖v m‖ : ℂ) := by rfl

lemma normalizedIrsPhase_of_ne_zero {v : Fin M → ℂ} {m : Fin M} (hm : v m ≠ 0) :
    normalizedIrsPhase v m = v m / (‖v m‖ : ℂ) := by
  simp [hm]

/-- `normalizedIrsPhase v` satisfies the unit-modulus IRS constraint `isUnitModulus` for any
complex vector `v` (`ISACV4.tex:612`). -/
theorem isUnitModulus_normalizedIrsPhase (v : Fin M → ℂ) :
    isUnitModulus (normalizedIrsPhase v) := by
  rw [isUnitModulus_iff]; intro m; rw [normalizedIrsPhase_apply]; split_ifs with hm
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hm)]

/-! ### Zero-Interference Case of `(P1)` without Cross-Correlation -/

/-- When IRS self-interference vanishes (`irsInterferenceMatrix ch v = 0`) and `0 < ch.noiseVar`,
Case II feasibility without cross-correlation coincides with Case I feasibility. -/
theorem isCaseIINoCrossCorrFeasible_iff_isCaseIFeasible_of_zero
    (ch : IrsRadcomChannels K L M Nt Nr) {v : Fin M → ℂ} (hB : irsInterferenceMatrix ch v = 0)
    (hσ : 0 < ch.noiseVar) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIINoCrossCorrFeasible ch v wc wr ↔ IsCaseIFeasible ch v wc wr := by
  rw [isCaseIINoCrossCorrFeasible_iff, isCaseIFeasible_iff,
    radarSinr_eq_radarSinrNoIntf_of_zero ch v _ hB hσ.ne', radarSinrNoIntf_ge_iff ch hσ]

/-- Valid zero-interference repair of the no-cross-correlation claim: when IRS
self-interference vanishes (`irsInterferenceMatrix ch v = 0`), every feasible fixed-`v`
instance admits an optimal solution with zero dedicated radar beamformers `wr = 0`. -/
theorem caseII_theorem3_zero_interference_existence [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    (hB : irsInterferenceMatrix ch v = 0)
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v)
    (hfeas : ∃ wc₀ wr₀, IsCaseIINoCrossCorrFeasible ch v wc₀ wr₀) :
    ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt), IsCaseIINoCrossCorrFeasible ch v wc 0 ∧
      ∀ wc' wr', IsCaseIINoCrossCorrFeasible ch v wc' wr' →
        totalTxPower wc 0 ≤ totalTxPower wc' wr' := by
  have hσ := (IrsRadcomChannels.isWellPosed_iff.mp hwp).1; obtain ⟨wc₀, wr₀, h0⟩ := hfeas
  obtain ⟨wc, hwc_nr, hopt⟩ := caseI_theorem1_existence ch hwp hsimple hnonorth
    ⟨wc₀, wr₀, (isCaseIINoCrossCorrFeasible_iff_isCaseIFeasible_of_zero ch hB hσ _ _).mp h0⟩
  exact ⟨wc, (isCaseIINoCrossCorrFeasible_iff_isCaseIFeasible_of_zero ch hB hσ _ _).mpr
    (isCaseIFeasibleNoRadar_iff.mp hwc_nr), fun wc' wr' h' ↦
      hopt wc' wr' ((isCaseIINoCrossCorrFeasible_iff_isCaseIFeasible_of_zero ch hB hσ _ _).mp h')⟩

/-- Valid zero-interference uniqueness repair: under `irsInterferenceMatrix ch v = 0` and
`1 ≤ ∑ k, r_{k,th} / (1 + r_{k,th})`, every fixed-`v` optimal tuple of
`IsCaseIINoCrossCorrFeasible` satisfies `wr = 0`. -/
theorem caseII_theorem3_zero_interference_unique [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    (hB : irsInterferenceMatrix ch v = 0)
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v)
    (hsum : 1 ≤ ∑ k : Fin K, ch.commSinrMin k / (1 + ch.commSinrMin k))
    (hopt : IsCaseIINoCrossCorrFeasible ch v wc wr ∧
      ∀ wc' wr', IsCaseIINoCrossCorrFeasible ch v wc' wr' →
        totalTxPower wc wr ≤ totalTxPower wc' wr') :
    ∀ i : Fin Nt, wr i = 0 := by
  have hσ := (IrsRadcomChannels.isWellPosed_iff.mp hwp).1
  exact caseI_theorem1_unique ch hwp (wc := wc) hsimple hnonorth hsum
    ⟨(isCaseIINoCrossCorrFeasible_iff_isCaseIFeasible_of_zero ch hB hσ _ _).mp hopt.1,
      fun wc' wr' h' ↦ hopt.2 wc' wr'
        ((isCaseIINoCrossCorrFeasible_iff_isCaseIFeasible_of_zero ch hB hσ _ _).mpr h')⟩

/-! ### Zero-Radar Case II SDR Equivalence -/

/-- Feasibility predicate for the zero-radar Case II SDR problem `(P3)-new` obtained by
setting $\mathbf{Z}_r = \mathbf{0}$ (`ISACV4.tex:645-650,928`). -/
def IsCaseIISDRNoRadarFeasible (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  IsCaseIISDRFeasible ch v W 0

lemma isCaseIISDRNoRadarFeasible_def (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsCaseIISDRNoRadarFeasible ch v W = IsCaseIISDRFeasible ch v W 0 := by rfl

@[simp, grind =] lemma isCaseIISDRNoRadarFeasible_iff {ch : IrsRadcomChannels K L M Nt Nr}
    {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsCaseIISDRNoRadarFeasible ch v W ↔ IsCaseIISDRFeasible ch v W 0 := by rfl

/-- Feasibility predicate for the zero-radar trace-relaxed Case II SDR problem
(`ISACV4.tex:523-530,928`). -/
def IsCaseIISDRTraceRelaxedNoRadarFeasible (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  IsCaseIISDRTraceRelaxedFeasible ch v W 0

lemma isCaseIISDRTraceRelaxedNoRadarFeasible_def (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsCaseIISDRTraceRelaxedNoRadarFeasible ch v W =
      IsCaseIISDRTraceRelaxedFeasible ch v W 0 := by rfl

@[simp, grind =] lemma isCaseIISDRTraceRelaxedNoRadarFeasible_iff
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsCaseIISDRTraceRelaxedNoRadarFeasible ch v W ↔
      IsCaseIISDRTraceRelaxedFeasible ch v W 0 := by rfl

private lemma theorem4_cov_comm (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} (hZ : Z.PosSemidef) (α : Fin K → ℝ)
    (hα0 : ∀ k : Fin K, 0 ≤ α k) (hα1 : ∑ k, α k = 1) :
    let What := fun k : Fin K ↦ W k + α k • Z
    sdrCovariance What 0 = sdrCovariance W Z ∧
      ∀ k : Fin K, ((star (effUserChannel ch v k).ofLp ⬝ᵥ
          sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
        (1 / ch.commSinrMin k + 1) * (star (effUserChannel ch v k).ofLp ⬝ᵥ
          W k *ᵥ (effUserChannel ch v k).ofLp).re) →
        (star (effUserChannel ch v k).ofLp ⬝ᵥ
            sdrCovariance What 0 *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
          (1 / ch.commSinrMin k + 1) * (star (effUserChannel ch v k).ofLp ⬝ᵥ
            What k *ᵥ (effUserChannel ch v k).ofLp).re := by
  have hcov : sdrCovariance (fun k ↦ W k + α k • Z) 0 = sdrCovariance W Z := by
    rw [sdrCovariance_def, sdrCovariance_def, add_zero, Finset.sum_add_distrib, ← Finset.sum_smul,
      hα1, one_smul]
  refine ⟨hcov, fun k hk ↦ ?_⟩; rw [hcov]
  have hZquad : 0 ≤ (star (effUserChannel ch v k).ofLp ⬝ᵥ
      (α k • Z) *ᵥ (effUserChannel ch v k).ofLp).re :=
    (hZ.smul (hα0 k)).re_dotProduct_nonneg _
  have hcoeff : 0 ≤ 1 / ch.commSinrMin k + 1 := by
    have := (IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k; positivity
  rw [show (star (effUserChannel ch v k).ofLp ⬝ᵥ (W k + α k • Z) *ᵥ
      (effUserChannel ch v k).ofLp).re = (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ
        (effUserChannel ch v k).ofLp).re + (star (effUserChannel ch v k).ofLp ⬝ᵥ (α k • Z) *ᵥ
        (effUserChannel ch v k).ofLp).re by simp [Matrix.add_mulVec, dotProduct_add,
      Complex.add_re], mul_add]; linarith [mul_nonneg hcoeff hZquad]

private lemma theorem4_equiv_of_lift [NeZero K]
    (P : (Fin M → ℂ) → (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) →
      Matrix (Fin Nt) (Fin Nt) ℂ → Prop)
    (hlift : ∀ v W Z (α : Fin K → ℝ), (∀ k, 0 ≤ α k) → ∑ k, α k = 1 →
      P v W Z → P v (fun k ↦ W k + α k • Z) 0 ∧
        caseIISDRObjective (fun k ↦ W k + α k • Z) 0 = caseIISDRObjective W Z) :
    (∀ v : Fin M → ℂ, {r : ℝ | ∃ W Z, P v W Z ∧ r = caseIISDRObjective W Z} =
        {r : ℝ | ∃ W, P v W 0 ∧ r = caseIISDRObjective W 0}) ∧
      {r : ℝ | ∃ v W Z, P v W Z ∧ r = caseIISDRObjective W Z} =
        {r : ℝ | ∃ v W, P v W 0 ∧ r = caseIISDRObjective W 0} := by
  let α : Fin K → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ by dsimp [α]; split_ifs <;> norm_num
  have hα1 : ∑ k, α k = 1 := by simp [α, Finset.sum_ite_eq']
  refine ⟨fun v ↦ ?_, ?_⟩ <;> ext r <;> constructor
  · rintro ⟨W, Z, h, rfl⟩; obtain ⟨h0, hobj⟩ := hlift v W Z α hα0 hα1 h; exact ⟨_, h0, hobj.symm⟩
  · rintro ⟨W, h0, rfl⟩; exact ⟨W, 0, h0, rfl⟩
  · rintro ⟨v, W, Z, h, rfl⟩
    obtain ⟨h0, hobj⟩ := hlift v W Z α hα0 hα1 h; exact ⟨v, _, h0, hobj.symm⟩
  · rintro ⟨v, W, h0, rfl⟩; exact ⟨v, W, 0, h0, rfl⟩

/-- Lifting a feasible solution `(W, Z)` of `(P3)` to `(W_hat, 0)` with
$\hat{\mathbf{W}}_{c,k} = \mathbf{W}_{c,k} + \alpha_k \mathbf{Z}_r$ for any convex weights
$\alpha_k \ge 0$, $\sum_k \alpha_k = 1$, preserving covariance, feasibility, and objective
(`ISACV4.tex:934-939`). -/
theorem caseII_theorem4_lift (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hfeas : IsCaseIISDRFeasible ch v W Z) (α : Fin K → ℝ)
    (hα0 : ∀ k : Fin K, 0 ≤ α k) (hα1 : ∑ k : Fin K, α k = 1) :
    let What := fun k : Fin K ↦ W k + α k • Z
    IsCaseIISDRNoRadarFeasible ch v What ∧ sdrCovariance What 0 = sdrCovariance W Z ∧
      caseIISDRObjective What 0 = caseIISDRObjective W Z := by
  rcases isCaseIISDRFeasible_iff.mp hfeas with ⟨hW, hZ, hv, hcomm, hrad, hcc⟩
  obtain ⟨hcov, hstep⟩ := theorem4_cov_comm ch hwp hZ α hα0 hα1
  refine ⟨isCaseIISDRNoRadarFeasible_iff.mpr (isCaseIISDRFeasible_iff.mpr
      ⟨fun k ↦ (hW k).add (hZ.smul (hα0 k)), Matrix.PosSemidef.zero, hv,
        fun k ↦ hstep k (hcomm k), hcov ▸ hrad, hcov ▸ hcc⟩),
    hcov, by rw [caseIISDRObjective_eq_trace, hcov, ← caseIISDRObjective_eq_trace]⟩

/-- Equivalence between `(P3)` and its zero-radar restriction `(P3)-new`: convex-weight
lifting preserves feasibility and objective, and both problems share identical fixed-`v` and
joint feasible objective value sets and infima (`ISACV4.tex:645-650,927-940`). -/
theorem caseII_theorem4_equivalence [NeZero K] (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) :
    (∀ (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
      (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (α : Fin K → ℝ),
      (∀ k : Fin K, 0 ≤ α k) → ∑ k : Fin K, α k = 1 → IsCaseIISDRFeasible ch v W Z →
      let What := fun k : Fin K ↦ W k + α k • Z
      IsCaseIISDRNoRadarFeasible ch v What ∧ sdrCovariance What 0 = sdrCovariance W Z ∧
        caseIISDRObjective What 0 = caseIISDRObjective W Z) ∧
    (∀ (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ),
      IsCaseIISDRNoRadarFeasible ch v W → IsCaseIISDRFeasible ch v W 0) ∧
    (∀ v : Fin M → ℂ,
      {r : ℝ | ∃ W Z, IsCaseIISDRFeasible ch v W Z ∧ r = caseIISDRObjective W Z} =
        {r : ℝ | ∃ W, IsCaseIISDRNoRadarFeasible ch v W ∧ r = caseIISDRObjective W 0}) ∧
    {r : ℝ | ∃ v W Z, IsCaseIISDRFeasible ch v W Z ∧ r = caseIISDRObjective W Z} =
      {r : ℝ | ∃ v W, IsCaseIISDRNoRadarFeasible ch v W ∧ r = caseIISDRObjective W 0} ∧
    sInf {r : ℝ | ∃ v W Z, IsCaseIISDRFeasible ch v W Z ∧ r = caseIISDRObjective W Z} =
      sInf {r : ℝ | ∃ v W, IsCaseIISDRNoRadarFeasible ch v W ∧
        r = caseIISDRObjective W 0} := by
  obtain ⟨hset_v, hset_all⟩ := theorem4_equiv_of_lift (IsCaseIISDRFeasible ch)
    fun v W Z α h0 h1 h ↦ let r := caseII_theorem4_lift ch hwp h α h0 h1; ⟨r.1, r.2.2⟩
  exact ⟨fun v W Z α h0 h1 h ↦ caseII_theorem4_lift ch hwp h α h0 h1,
    fun v W h ↦ isCaseIISDRNoRadarFeasible_iff.mp h, hset_v, hset_all, congrArg sInf hset_all⟩

/-- Convex-weight zero-radar lifting for trace-relaxed Case II SDR feasibility
(`ISACV4.tex:523-530,934-939`). -/
theorem caseII_theorem4_trace_relaxed_lift (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsCaseIISDRTraceRelaxedFeasible ch v W Z)
    (α : Fin K → ℝ) (hα0 : ∀ k : Fin K, 0 ≤ α k) (hα1 : ∑ k : Fin K, α k = 1) :
    let What := fun k : Fin K ↦ W k + α k • Z
    IsCaseIISDRTraceRelaxedNoRadarFeasible ch v What ∧
      sdrCovariance What 0 = sdrCovariance W Z ∧
      caseIISDRObjective What 0 = caseIISDRObjective W Z := by
  rcases isCaseIISDRTraceRelaxedFeasible_iff.mp hfeas with ⟨hW, hZ, hv, hcomm, hrad, hcc⟩
  obtain ⟨hcov, hstep⟩ := theorem4_cov_comm ch hwp hZ α hα0 hα1
  refine ⟨isCaseIISDRTraceRelaxedNoRadarFeasible_iff.mpr
      (isCaseIISDRTraceRelaxedFeasible_iff.mpr
        ⟨fun k ↦ (hW k).add (hZ.smul (hα0 k)), Matrix.PosSemidef.zero, hv,
          fun k ↦ hstep k (hcomm k), hcov ▸ hrad, hcov ▸ hcc⟩),
    hcov, by rw [caseIISDRObjective_eq_trace, hcov, ← caseIISDRObjective_eq_trace]⟩

/-- Equivalence between trace-relaxed `(P3)` and its zero-radar restriction
(`ISACV4.tex:523-530,927-940`). -/
theorem caseII_theorem4_trace_relaxed_equivalence [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) :
    (∀ (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
      (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (α : Fin K → ℝ),
      (∀ k : Fin K, 0 ≤ α k) → ∑ k : Fin K, α k = 1 →
      IsCaseIISDRTraceRelaxedFeasible ch v W Z →
      let What := fun k : Fin K ↦ W k + α k • Z
      IsCaseIISDRTraceRelaxedNoRadarFeasible ch v What ∧
        sdrCovariance What 0 = sdrCovariance W Z ∧
        caseIISDRObjective What 0 = caseIISDRObjective W Z) ∧
    (∀ (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ),
      IsCaseIISDRTraceRelaxedNoRadarFeasible ch v W →
      IsCaseIISDRTraceRelaxedFeasible ch v W 0) ∧
    (∀ v : Fin M → ℂ,
      {r : ℝ | ∃ W Z, IsCaseIISDRTraceRelaxedFeasible ch v W Z ∧
          r = caseIISDRObjective W Z} =
        {r : ℝ | ∃ W, IsCaseIISDRTraceRelaxedNoRadarFeasible ch v W ∧
          r = caseIISDRObjective W 0}) ∧
    {r : ℝ | ∃ v W Z, IsCaseIISDRTraceRelaxedFeasible ch v W Z ∧
        r = caseIISDRObjective W Z} =
      {r : ℝ | ∃ v W, IsCaseIISDRTraceRelaxedNoRadarFeasible ch v W ∧
        r = caseIISDRObjective W 0} ∧
    sInf {r : ℝ | ∃ v W Z, IsCaseIISDRTraceRelaxedFeasible ch v W Z ∧
        r = caseIISDRObjective W Z} =
      sInf {r : ℝ | ∃ v W, IsCaseIISDRTraceRelaxedNoRadarFeasible ch v W ∧
        r = caseIISDRObjective W 0} := by
  obtain ⟨hset_v, hset_all⟩ := theorem4_equiv_of_lift (IsCaseIISDRTraceRelaxedFeasible ch)
    fun v W Z α h0 h1 h ↦
      let r := caseII_theorem4_trace_relaxed_lift ch hwp h α h0 h1; ⟨r.1, r.2.2⟩
  exact ⟨fun v W Z α h0 h1 h ↦ caseII_theorem4_trace_relaxed_lift ch hwp h α h0 h1,
    fun v W h ↦ isCaseIISDRTraceRelaxedNoRadarFeasible_iff.mp h, hset_v, hset_all,
    congrArg sInf hset_all⟩

end

end Papers.arxiv_2203_14532

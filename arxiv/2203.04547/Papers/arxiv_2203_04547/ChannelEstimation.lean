module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04547.Defs
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Channel Model, Uplink Pilot Transmission, and LMMSE Channel Estimation

Formalization of `JUAM.tex` Section II.B--C (Eqs. (1)--(6) and Remark 1):

* Unicast channels `c_u` and multicast channels `t_{m,k}` with block-diagonal covariance
  matrices `diag(β_u) ⊗ I_L` and `diag(η_{m,k}) ⊗ I_L` (Eqs. (1)--(2)).
* Uplink received pilot matrix `Y` (Eq. (3)), matched-filter correlation with orthonormal
  pilot vectors, and joint independence of the projected AWGN columns.
* LMMSE estimators `\hat{c}_u` (Eq. (4)), `\hat{t}_{m,k}` (Eq. (5)), and
  `\hat{t}_m` (Eq. (6)), plus the Remark 1 linear-combination identity.

## Main declarations

* `Papers.arxiv_2203_04547.unicastChannel`, `Papers.arxiv_2203_04547.multicastChannel`,
  `Papers.arxiv_2203_04547.multicastGroupChannel`: channel vectors and group sum.
* `Papers.arxiv_2203_04547.hasLaw_unicastChannel`,
  `Papers.arxiv_2203_04547.hasLaw_multicastChannel`: exact channel Gaussian laws.
* `Papers.arxiv_2203_04547.uplinkReceivedPilotSignal`,
  `Papers.arxiv_2203_04547.unicastMatchedPilot`,
  `Papers.arxiv_2203_04547.multicastMatchedPilot`,
  `Papers.arxiv_2203_04547.hasLaw_projectedNoise_cols`: Eq. (3) uplink pilot matrix, matched
  filter outputs, and joint projected AWGN law.
* `Papers.arxiv_2203_04547.unicastChannelHat`,
  `Papers.arxiv_2203_04547.multicastUserChannelHat`,
  `Papers.arxiv_2203_04547.multicastGroupChannelHat`: LMMSE estimators Eqs. (4)--(6).
* `Papers.arxiv_2203_04547.multicastGroupChannelHat_eq_sum`: Remark 1 identity.

## Source correspondence

* `JUAM.tex` Section II.B--C (Eqs. (1)--(6) and Remark 1 at lines 527--543).
* Notation notes: `JUAM.tex:456` writes `f_u` for `c_u` before Eq. (4), and `JUAM.tex:524`
  writes `q_{ul,m,k}` for `q_{ul,m,j}` in the denominator of `\mu_{n,m}`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. Channel Vectors (Eqs. (1)--(2)) and Basic `HasLaw` Properties -/

/-- Unicast channel vector `c_u = β_u^{1/2} h_u ∈ ℂ^{NL}` (`JUAM.tex` Eq. (1)). -/
@[expose] noncomputable def unicastChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (u : Fin U) (ω : UplinkSampleSpace N L U M K tau) :
    Fin (N * L) → ℂ :=
  antennaSqrt N L (fun n ↦ beta n u) *ᵥ fastFadingUnicast u ω

lemma unicastChannel_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (u : Fin U) (ω : UplinkSampleSpace N L U M K tau) :
    unicastChannel beta u ω =
      antennaSqrt N L (fun n ↦ beta n u) *ᵥ fastFadingUnicast u ω := rfl

/-- Multicast channel vector `t_{m,k} = η_{m,k}^{1/2} h_{m,k} ∈ ℂ^{NL}`
(`JUAM.tex` Eq. (2)). -/
@[expose] noncomputable def multicastChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  antennaSqrt N L (fun n ↦ eta m k n) *ᵥ fastFadingMulticast m k ω

lemma multicastChannel_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastChannel eta m k ω =
      antennaSqrt N L (fun n ↦ eta m k n) *ᵥ fastFadingMulticast m k ω := rfl

/-- Effective aggregate channel `t_m = ∑_{j=1}^{K_m} √(τ q_{ul,m,j}) t_{m,j}` of multicast
group `m` (`JUAM.tex:503-505`). -/
@[expose] noncomputable def multicastGroupChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (m : Fin M) (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  ∑ j : Fin (K m), (Real.sqrt ((tau : ℝ) * qUl m j) : ℂ) • multicastChannel eta m j ω

private lemma measurable_mulVec_const {d ι : Type*} [Fintype ι] (A : Matrix d ι ℂ) :
    Measurable fun z : ι → ℂ ↦ A *ᵥ z := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

@[fun_prop]
theorem measurable_unicastChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (u : Fin U) :
    Measurable (unicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta u) :=
  (measurable_mulVec_const _).comp (measurable_fastFadingUnicast u)

@[fun_prop]
theorem measurable_multicastChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (m : Fin M) (k : Fin (K m)) :
    Measurable (multicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      eta m k) :=
  (measurable_mulVec_const _).comp (measurable_fastFadingMulticast m k)

@[fun_prop]
theorem measurable_multicastGroupChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (m : Fin M) :
    Measurable (multicastGroupChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      eta qUl m) := by
  unfold multicastGroupChannel
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_multicastChannel eta m j))

private lemma hasLaw_fst_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] :
    HasLaw (Prod.fst : Ω₁ × Ω₂ → Ω₁) μ₁ (μ₁.prod μ₂) :=
  ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩

private lemma hasLaw_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₂] [IsProbabilityMeasure μ₁] :
    HasLaw (Prod.snd : Ω₁ × Ω₂ → Ω₂) μ₂ (μ₁.prod μ₂) :=
  ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩

theorem hasLaw_fastFadingUnicast {N L U M tau : ℕ} {K : Fin M → ℕ} (sigmaUlSq : ℝ)
    (u : Fin U) :
    HasLaw (fastFadingUnicast (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau) u)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hfst : HasLaw (Prod.fst : UplinkSampleSpace N L U M K tau → _)
      (Measure.pi fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    hasLaw_fst_prod _ _
  have hev : HasLaw (Function.eval u : (Fin U → Fin (N * L) → ℂ) → Fin (N * L) → ℂ)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (Measure.pi fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1) :=
    ⟨(measurable_pi_apply u).aemeasurable,
      (measurePreserving_eval
        (fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1) u).map_eq⟩
  exact hev.comp hfst

theorem hasLaw_fastFadingMulticast {N L U M tau : ℕ} {K : Fin M → ℕ} (sigmaUlSq : ℝ)
    (m : Fin M) (k : Fin (K m)) :
    HasLaw (fastFadingMulticast (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau) m k)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hsnd : HasLaw
      (fun ω : UplinkSampleSpace N L U M K tau ↦ ω.2.1)
      (Measure.pi fun _ : (m : Fin M) × Fin (K m) ↦
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    (hasLaw_fst_prod _ _).comp (hasLaw_snd_prod _ _)
  have hev : HasLaw
      (Function.eval (⟨m, k⟩ : (m : Fin M) × Fin (K m)))
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (Measure.pi fun _ : (m : Fin M) × Fin (K m) ↦
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1) :=
    ⟨(measurable_pi_apply _).aemeasurable,
      (measurePreserving_eval
        (fun _ : (m : Fin M) × Fin (K m) ↦
          properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
        (⟨m, k⟩ : (m : Fin M) × Fin (K m))).map_eq⟩
  exact hev.comp hsnd

theorem hasLaw_uplinkNoiseMatrix {N L U M tau : ℕ} {K : Fin M → ℕ} (sigmaUlSq : ℝ) :
    HasLaw (uplinkNoiseMatrix (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau))
      (complexGaussianMatrix (N * L) tau 0 ((sigmaUlSq : ℂ) • 1))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
  (hasLaw_snd_prod _ _).comp (hasLaw_snd_prod _ _)

theorem hasLaw_unicastChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} (hβ : ∀ n u, 0 ≤ beta n u) (sigmaUlSq : ℝ) (u : Fin U) :
    HasLaw (unicastChannel (K := K) (tau := tau) beta u)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) (antennaCov N L (fun n ↦ beta n u)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have haff := (hasLaw_fastFadingUnicast (K := K) (tau := tau)
    sigmaUlSq u).affine_properComplexGaussianMeasure
    Matrix.PosDef.one.posSemidef (antennaSqrt N L (fun n ↦ beta n u)) 0
  rw [Matrix.mul_one, antennaSqrt_conjTranspose, antennaSqrt_mul_self N L (fun n ↦ hβ n u),
    Matrix.mulVec_zero, add_zero] at haff
  refine ⟨(measurable_unicastChannel beta u).aemeasurable, ?_⟩
  rw [← haff.map_eq]
  congr 1; funext ω
  simp [unicastChannel]

theorem hasLaw_multicastChannel {N L U M tau : ℕ} {K : Fin M → ℕ}
    {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ} (hη : ∀ m k n, 0 ≤ eta m k n)
    (sigmaUlSq : ℝ) (m : Fin M) (k : Fin (K m)) :
    HasLaw (multicastChannel (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau) eta m k)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) (antennaCov N L (fun n ↦ eta m k n)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have haff := (hasLaw_fastFadingMulticast (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    sigmaUlSq m k).affine_properComplexGaussianMeasure
    Matrix.PosDef.one.posSemidef (antennaSqrt N L (fun n ↦ eta m k n)) 0
  rw [Matrix.mul_one, antennaSqrt_conjTranspose, antennaSqrt_mul_self N L (fun n ↦ hη m k n),
    Matrix.mulVec_zero, add_zero] at haff
  refine ⟨(measurable_multicastChannel eta m k).aemeasurable, ?_⟩
  rw [← haff.map_eq]
  congr 1; funext ω
  simp [multicastChannel]

/-! ### 2. Uplink Pilot Transmission and Projected Noise Law (Eq. (3)) -/

/-- Unicast pilot vector `\phi_{pu,u} ∈ ℂ^τ` extracted from column `u` of pilot matrix `Φ`. -/
@[expose] def pilotUnicast {U M tau : ℕ} (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (u : Fin U) : Fin tau → ℂ :=
  fun t ↦ Phi t (Fin.castAdd M u)

/-- Multicast group pilot vector `\phi_{pm,m} ∈ ℂ^τ` extracted from column `U + m` of `Φ`. -/
@[expose] def pilotMulticast {U M tau : ℕ} (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) : Fin tau → ℂ :=
  fun t ↦ Phi t (Fin.natAdd U m)

private lemma star_pilotUnicast_dotProduct_pilotUnicast {U M tau : ℕ}
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u u' : Fin U) :
    star (pilotUnicast Phi u) ⬝ᵥ pilotUnicast Phi u' = if u = u' then 1 else 0 := by
  have h := congrFun (congrFun hPhi (Fin.castAdd M u)) (Fin.castAdd M u')
  simpa [pilotUnicast, Matrix.mul_apply, dotProduct, Matrix.one_apply, Fin.castAdd_inj] using h

private lemma star_pilotMulticast_dotProduct_pilotUnicast {U M tau : ℕ}
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (m : Fin M) (u : Fin U) :
    star (pilotMulticast Phi m) ⬝ᵥ pilotUnicast Phi u = 0 := by
  have h := congrFun (congrFun hPhi (Fin.natAdd U m)) (Fin.castAdd M u)
  have hne : Fin.natAdd U m ≠ Fin.castAdd M u := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  simpa [pilotMulticast, pilotUnicast, Matrix.mul_apply, dotProduct, Matrix.one_apply, hne] using h

private lemma star_pilotUnicast_dotProduct_pilotMulticast {U M tau : ℕ}
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U) (m : Fin M) :
    star (pilotUnicast Phi u) ⬝ᵥ pilotMulticast Phi m = 0 := by
  have h := congrFun (congrFun hPhi (Fin.castAdd M u)) (Fin.natAdd U m)
  have hne : Fin.castAdd M u ≠ Fin.natAdd U m := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  simpa [pilotUnicast, pilotMulticast, Matrix.mul_apply, dotProduct, Matrix.one_apply, hne] using h

private lemma star_pilotMulticast_dotProduct_pilotMulticast {U M tau : ℕ}
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (m m' : Fin M) :
    star (pilotMulticast Phi m) ⬝ᵥ pilotMulticast Phi m' = if m = m' then 1 else 0 := by
  have h := congrFun (congrFun hPhi (Fin.natAdd U m)) (Fin.natAdd U m')
  simpa [pilotMulticast, Matrix.mul_apply, dotProduct, Matrix.one_apply, Fin.natAdd_inj] using h

/-- Uplink received pilot matrix `Y ∈ ℂ^{NL × τ}` (`JUAM.tex` Eq. (3)). -/
@[expose] noncomputable def uplinkReceivedPilotSignal {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (ω : UplinkSampleSpace N L U M K tau) : Matrix (Fin (N * L)) (Fin tau) ℂ :=
  (∑ u : Fin U, (Real.sqrt ((tau : ℝ) * pUl u) : ℂ) •
      Matrix.vecMulVec (unicastChannel beta u ω) (star (pilotUnicast Phi u))) +
    (∑ m : Fin M, ∑ k : Fin (K m), (Real.sqrt ((tau : ℝ) * qUl m k) : ℂ) •
      Matrix.vecMulVec (multicastChannel eta m k ω) (star (pilotMulticast Phi m))) +
    uplinkNoiseMatrix ω

/-- Projected uplink noise vector `n_u = N φ_{pu,u}` for unicast user `u`. -/
@[expose] def projectedNoiseUnicast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  uplinkNoiseMatrix ω *ᵥ pilotUnicast Phi u

/-- Projected uplink noise vector `n_m = N φ_{pm,m}` for multicast group `m`. -/
@[expose] def projectedNoiseMulticast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  uplinkNoiseMatrix ω *ᵥ pilotMulticast Phi m

/-- Matched-filter received signal `y_{pu,u} = Y φ_{pu,u}` for unicast user `u`. -/
@[expose] noncomputable def unicastMatchedPilot {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  (Real.sqrt ((tau : ℝ) * pUl u) : ℂ) • unicastChannel beta u ω +
    projectedNoiseUnicast Phi u ω

/-- Matched-filter received signal `y_{pm,m} = Y φ_{pm,m}` for multicast group `m`. -/
@[expose] noncomputable def multicastMatchedPilot {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  (∑ j : Fin (K m), (Real.sqrt ((tau : ℝ) * qUl m j) : ℂ) • multicastChannel eta m j ω) +
    projectedNoiseMulticast Phi m ω

theorem uplinkReceivedPilotSignal_mulVec_pilotUnicast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    uplinkReceivedPilotSignal beta eta pUl qUl Phi ω *ᵥ pilotUnicast Phi u =
      unicastMatchedPilot beta pUl Phi u ω := by
  ext i
  simp only [uplinkReceivedPilotSignal, unicastMatchedPilot, projectedNoiseUnicast,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u
    (fun u' _ hu' ↦ by
      rw [star_pilotUnicast_dotProduct_pilotUnicast hPhi u' u]
      simp [hu'])
    (fun hu ↦ False.elim (hu (Finset.mem_univ u)))]
  rw [Finset.sum_eq_zero (fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [star_pilotMulticast_dotProduct_pilotUnicast hPhi m u]
    simp)]
  simp [star_pilotUnicast_dotProduct_pilotUnicast hPhi u u]

theorem uplinkReceivedPilotSignal_mulVec_pilotMulticast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    uplinkReceivedPilotSignal beta eta pUl qUl Phi ω *ᵥ pilotMulticast Phi m =
      multicastMatchedPilot eta qUl Phi m ω := by
  ext i
  simp only [uplinkReceivedPilotSignal, multicastMatchedPilot, projectedNoiseMulticast,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero (fun u _ ↦ by
    rw [star_pilotUnicast_dotProduct_pilotMulticast hPhi u m]
    simp)]
  rw [Finset.sum_eq_single m
    (fun m' _ hm' ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [star_pilotMulticast_dotProduct_pilotMulticast hPhi m' m]
      simp [hm'])
    (fun hm ↦ False.elim (hm (Finset.mem_univ m)))]
  simp [star_pilotMulticast_dotProduct_pilotMulticast hPhi m m]

private lemma measurable_cols {d K : ℕ} :
    Measurable (fun X : Matrix (Fin d) (Fin K) ℂ ↦ fun c : Fin K ↦ fun r : Fin d ↦ X r c) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply

private lemma map_cols_stdComplexGaussianMatrix (d K : ℕ) :
    (stdComplexGaussianMatrix d K).map
        (fun X : Matrix (Fin d) (Fin K) ℂ ↦ fun c : Fin K ↦ fun r : Fin d ↦ X r c) =
      Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin d → ℂ) 1 := by
  induction K with
  | zero =>
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    have hempty : (Set.univ.pi s : Set (Fin 0 → Fin d → ℂ)) = Set.univ := by
      ext f; simp
    rw [hempty, Finset.univ_eq_empty, Finset.prod_empty, measure_univ]
  | succ q ih =>
    let split : Matrix (Fin d) (Fin (q + 1)) ℂ →
        Matrix (Fin d) (Fin q) ℂ × (Fin d → ℂ) :=
      fun X ↦ (Matrix.of fun r (j : Fin q) ↦ X r j.castSucc, fun r ↦ X r (Fin.last q))
    let g : Matrix (Fin d) (Fin q) ℂ × (Fin d → ℂ) → Fin (q + 1) → Fin d → ℂ :=
      fun p c ↦ Fin.lastCases p.2 (fun j r ↦ p.1 r j) c
    let cols : Matrix (Fin d) (Fin q) ℂ → Fin q → Fin d → ℂ := fun X c r ↦ X r c
    have hg_meas : Measurable g := by
      refine Measurable.of_eval fun c ↦ Measurable.of_eval fun r ↦ ?_
      rcases Fin.eq_castSucc_or_eq_last c with ⟨j, rfl⟩ | rfl
      · simp only [g, Fin.lastCases_castSucc]
        exact (Matrix.measurable_apply (i := r) (j := j)).comp measurable_fst
      · simp only [g, Fin.lastCases_last]
        exact (measurable_pi_apply r).comp measurable_snd
    have hsplit_meas : Measurable split :=
      (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk
        (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
    have hcomp :
        (fun X : Matrix (Fin d) (Fin (q + 1)) ℂ ↦ fun c : Fin (q + 1) ↦ fun r : Fin d ↦ X r c) =
          g ∘ split := by
      funext X c r
      rcases Fin.eq_castSucc_or_eq_last c with ⟨j, rfl⟩ | rfl <;> simp [g, split]
    rw [hcomp, ← Measure.map_map hg_meas hsplit_meas, map_splitLastCol_stdComplexGaussianMatrix]
    let toPi : (Fin q → Fin d → ℂ) × (Fin d → ℂ) → Fin (q + 1) → Fin d → ℂ :=
      fun p ↦ Fin.lastCases p.2 p.1
    have htoPi_meas : Measurable toPi := by
      refine Measurable.of_eval fun c ↦ Measurable.of_eval fun r ↦ ?_
      rcases Fin.eq_castSucc_or_eq_last c with ⟨j, rfl⟩ | rfl
      · simp only [toPi, Fin.lastCases_castSucc]
        exact (measurable_pi_apply r).comp ((measurable_pi_apply j).comp measurable_fst)
      · simp only [toPi, Fin.lastCases_last]
        exact (measurable_pi_apply r).comp measurable_snd
    have hg_eq : g = toPi ∘ Prod.map cols id := by
      funext ⟨X, z⟩ c r
      rcases Fin.eq_castSucc_or_eq_last c with ⟨j, rfl⟩ | rfl <;> rfl
    have hcols_meas : Measurable cols := measurable_cols
    rw [hg_eq]
    change Measure.map (toPi ∘ Prod.map cols id) _ = _
    rw [← Measure.map_map htoPi_meas (hcols_meas.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hcols_meas measurable_id, Measure.map_id, ih]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : toPi ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j : Fin q ↦ s j.castSucc) ×ˢ s (Fin.last q) := by
      ext ⟨f, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        toPi]
      constructor
      · intro h
        exact ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last q)⟩
      · intro ⟨hf, hz⟩ c
        rcases Fin.eq_castSucc_or_eq_last c with ⟨j, rfl⟩ | rfl
        · simpa using hf j
        · simpa using hz
    rw [Measure.map_apply htoPi_meas (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
      Fin.prod_univ_castSucc, mul_comm]

private lemma map_smul_properComplexGaussianMeasure_one {d : ℕ} {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) 1).map
        (fun z : Fin d → ℂ ↦ (Real.sqrt σsq : ℂ) • z) =
      properComplexGaussianMeasure (0 : Fin d → ℂ) ((σsq : ℂ) • 1) := by
  let S : Matrix (Fin d) (Fin d) ℂ := (Real.sqrt σsq : ℂ) • 1
  have hS_mul : S * 1 * Sᴴ = (σsq : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.mul_one]
    simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hσ]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
    Matrix.PosDef.one.posSemidef S 0
  have hfun : (fun z : Fin d → ℂ ↦ S *ᵥ z + 0) = fun z ↦ (Real.sqrt σsq : ℂ) • z := by
    funext z
    simp [S, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hfun, Matrix.mulVec_zero, add_zero, hS_mul] at haff
  exact haff

theorem hasLaw_projectedNoise_matrix {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) :
    HasLaw (fun ω : UplinkSampleSpace N L U M K tau ↦ uplinkNoiseMatrix ω * Phi)
      (complexGaussianMatrix (N * L) (U + M) 0 ((sigmaUlSq : ℂ) • 1))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hN := hasLaw_uplinkNoiseMatrix (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    sigmaUlSq
  have hpsd : ((sigmaUlSq : ℂ) • (1 : Matrix (Fin tau) (Fin tau) ℂ)).PosSemidef := by
    have heq : (sigmaUlSq : ℂ) • (1 : Matrix (Fin tau) (Fin tau) ℂ) =
        sigmaUlSq • (1 : Matrix (Fin tau) (Fin tau) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul hσ
  have hmeas : Measurable (fun X : Matrix (Fin (N * L)) (Fin tau) ℂ ↦ X * Phi) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun t _ ↦ Matrix.measurable_apply.mul_const _
  refine ⟨(hmeas.comp measurable_uplinkNoiseMatrix).aemeasurable, ?_⟩
  change Measure.map ((fun X : Matrix (Fin (N * L)) (Fin tau) ℂ ↦ X * Phi) ∘ uplinkNoiseMatrix)
    (uplinkMeasure N L U M tau K sigmaUlSq) = _
  rw [← Measure.map_map hmeas measurable_uplinkNoiseMatrix, hN.map_eq,
    map_mul_right_complexGaussianMatrix (N * L) tau (U + M) 0 hpsd Phi,
    Matrix.zero_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPhi]

theorem hasLaw_projectedNoise_cols {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) :
    HasLaw (fun ω : UplinkSampleSpace N L U M K tau ↦
        fun j : Fin (U + M) ↦ fun i : Fin (N * L) ↦ (uplinkNoiseMatrix ω * Phi) i j)
      (Measure.pi fun _ : Fin (U + M) ↦
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((sigmaUlSq : ℂ) • 1))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hmat := hasLaw_projectedNoise_matrix (N := N) (L := L) (U := U) (M := M) (tau := tau)
    (K := K) hσ hPhi
  have hmat_meas : Measurable (fun ω : UplinkSampleSpace N L U M K tau ↦
      uplinkNoiseMatrix ω * Phi) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      (Matrix.measurable_apply.comp measurable_uplinkNoiseMatrix).mul_const _
  refine ⟨(measurable_cols.comp hmat_meas).aemeasurable, ?_⟩
  change Measure.map ((fun X : Matrix (Fin (N * L)) (Fin (U + M)) ℂ ↦ fun c r ↦ X r c) ∘
    (fun ω ↦ uplinkNoiseMatrix ω * Phi)) (uplinkMeasure N L U M tau K sigmaUlSq) = _
  rw [← Measure.map_map measurable_cols hmat_meas, hmat.map_eq]
  have hscale :
      (stdComplexGaussianMatrix (N * L) (U + M)).map
          (fun Z : Matrix (Fin (N * L)) (Fin (U + M)) ℂ ↦
            Z * ((Real.sqrt sigmaUlSq : ℂ) • (1 : Matrix (Fin (U + M)) (Fin (U + M)) ℂ))) =
        complexGaussianMatrix (N * L) (U + M) 0 ((sigmaUlSq : ℂ) • 1) := by
    rw [stdComplexGaussianMatrix_def,
      map_mul_right_complexGaussianMatrix (N * L) (U + M) (U + M) 0
        Matrix.PosDef.one.posSemidef _]
    have hcov : ((Real.sqrt sigmaUlSq : ℂ) • (1 : Matrix (Fin (U + M)) (Fin (U + M)) ℂ))ᴴ *
        1 * ((Real.sqrt sigmaUlSq : ℂ) • 1) = (sigmaUlSq : ℂ) • 1 := by
      rw [Matrix.mul_one]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hσ]
    rw [Matrix.zero_mul, hcov]
  have hscale_meas : Measurable (fun Z : Matrix (Fin (N * L)) (Fin (U + M)) ℂ ↦
      Z * ((Real.sqrt sigmaUlSq : ℂ) • (1 : Matrix (Fin (U + M)) (Fin (U + M)) ℂ))) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun t _ ↦ Matrix.measurable_apply.mul_const _
  rw [← hscale, Measure.map_map measurable_cols hscale_meas]
  have hcomm :
      ((fun X : Matrix (Fin (N * L)) (Fin (U + M)) ℂ ↦ fun c r ↦ X r c) ∘
          fun Z ↦ Z * ((Real.sqrt sigmaUlSq : ℂ) • (1 : Matrix (Fin (U + M)) (Fin (U + M)) ℂ))) =
        (fun f : Fin (U + M) → Fin (N * L) → ℂ ↦ fun c ↦ (Real.sqrt sigmaUlSq : ℂ) • f c) ∘
          (fun Z : Matrix (Fin (N * L)) (Fin (U + M)) ℂ ↦ fun c r ↦ Z r c) := by
    funext Z c r
    simp [Matrix.mul_smul, Matrix.mul_one]
  have hsmul_meas : Measurable
      (fun f : Fin (U + M) → Fin (N * L) → ℂ ↦ fun c ↦ (Real.sqrt sigmaUlSq : ℂ) • f c) :=
    Measurable.of_eval fun c ↦ (measurable_pi_apply c).const_smul (Real.sqrt sigmaUlSq : ℂ)
  rw [hcomm]
  change Measure.map ((fun f : Fin (U + M) → Fin (N * L) → ℂ ↦
      fun c ↦ (Real.sqrt sigmaUlSq : ℂ) • f c) ∘
    (fun Z : Matrix (Fin (N * L)) (Fin (U + M)) ℂ ↦ fun c r ↦ Z r c))
    (stdComplexGaussianMatrix (N * L) (U + M)) = _
  rw [← Measure.map_map hsmul_meas measurable_cols, map_cols_stdComplexGaussianMatrix,
    Measure.pi_map_pi (f := fun _ z ↦ (Real.sqrt sigmaUlSq : ℂ) • z)
      fun _ ↦ (measurable_id.const_smul (Real.sqrt sigmaUlSq : ℂ)).aemeasurable]
  congr 1; funext _
  exact map_smul_properComplexGaussianMeasure_one hσ

/-! ### 3. LMMSE Channel Estimators (Eqs. (4)--(6) and Remark 1) -/

/-- Unicast LMMSE channel estimate `\hat{c}_u` (`JUAM.tex` Eq. (4)). -/
@[expose] noncomputable def unicastChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  fun i ↦
    (((Real.sqrt ((tau : ℝ) * pUl u) * beta (rauOf N L i) u /
        ((tau : ℝ) * pUl u * beta (rauOf N L i) u + sigmaUlSq)) : ℝ) : ℂ) *
      unicastMatchedPilot beta pUl Phi u ω i

/-- Multicast per-user LMMSE channel estimate `\hat{t}_{m,k}`
(`JUAM.tex` Eq. (5)). -/
@[expose] noncomputable def multicastUserChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  fun i ↦
    (((Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) /
        (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i))) : ℝ) : ℂ) *
      multicastMatchedPilot eta qUl Phi m ω i

/-- Multicast aggregate group LMMSE estimate `\hat{t}_m`
(`JUAM.tex` Eq. (6)). -/
@[expose] noncomputable def multicastGroupChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  fun i ↦
    (kappaCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq : ℂ) *
      multicastMatchedPilot eta qUl Phi m ω i

lemma multicastGroupChannel_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (m : Fin M) (ω : UplinkSampleSpace N L U M K tau) :
    multicastGroupChannel eta qUl m ω =
      ∑ j : Fin (K m), (Real.sqrt ((tau : ℝ) * qUl m j) : ℂ) • multicastChannel eta m j ω := rfl

lemma projectedNoiseUnicast_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    projectedNoiseUnicast Phi u ω = uplinkNoiseMatrix ω *ᵥ pilotUnicast Phi u := rfl

lemma projectedNoiseMulticast_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    projectedNoiseMulticast Phi m ω = uplinkNoiseMatrix ω *ᵥ pilotMulticast Phi m := rfl

lemma unicastMatchedPilot_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastMatchedPilot beta pUl Phi u ω =
      (Real.sqrt ((tau : ℝ) * pUl u) : ℂ) • unicastChannel beta u ω +
        projectedNoiseUnicast Phi u ω := rfl

lemma multicastMatchedPilot_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastMatchedPilot eta qUl Phi m ω =
      (∑ j : Fin (K m), (Real.sqrt ((tau : ℝ) * qUl m j) : ℂ) • multicastChannel eta m j ω) +
        projectedNoiseMulticast Phi m ω := rfl

lemma unicastChannelHat_apply {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) (i : Fin (N * L)) :
    unicastChannelHat beta pUl sigmaUlSq Phi u ω i =
      (((Real.sqrt ((tau : ℝ) * pUl u) * beta (rauOf N L i) u /
          ((tau : ℝ) * pUl u * beta (rauOf N L i) u + sigmaUlSq)) : ℝ) : ℂ) *
        unicastMatchedPilot beta pUl Phi u ω i := rfl

lemma multicastUserChannelHat_apply {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) (i : Fin (N * L)) :
    multicastUserChannelHat eta qUl sigmaUlSq Phi m k ω i =
      (((Real.sqrt ((tau : ℝ) * qUl m k) * eta m k (rauOf N L i) /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i))) : ℝ) : ℂ) *
        multicastMatchedPilot eta qUl Phi m ω i := rfl

lemma multicastGroupChannelHat_apply {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) (i : Fin (N * L)) :
    multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i =
      (kappaCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq : ℂ) *
        multicastMatchedPilot eta qUl Phi m ω i := rfl

/-- **Remark 1 (`JUAM.tex:527-543`)**: the co-pilot aggregate group estimate `\hat{t}_m` equals the
weighted linear combination `∑_{j=1}^{K_m} √(τ q_{ul,m,j}) \hat{t}_{m,j}` of individual multicast
user LMMSE estimates. -/
theorem multicastGroupChannelHat_eq_sum {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (hq : ∀ k, 0 ≤ qUl m k) (ω : UplinkSampleSpace N L U M K tau) :
    multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω =
      ∑ j : Fin (K m), (Real.sqrt ((tau : ℝ) * qUl m j) : ℂ) •
        multicastUserChannelHat eta qUl sigmaUlSq Phi m j ω := by
  ext i
  simp only [multicastGroupChannelHat, multicastUserChannelHat, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, kappaCoeff_def]
  simp_rw [← mul_assoc, ← Complex.ofReal_mul]
  rw [← Finset.sum_mul]
  congr 1
  have hreal :
      (∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)) /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)) =
        ∑ j : Fin (K m),
          Real.sqrt ((tau : ℝ) * qUl m j) *
            (Real.sqrt ((tau : ℝ) * qUl m j) * eta m j (rauOf N L i) /
              (sigmaUlSq + ∑ r : Fin (K m), (tau : ℝ) * qUl m r * eta m r (rauOf N L i))) := by
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnonneg : 0 ≤ (tau : ℝ) * qUl m j := mul_nonneg (Nat.cast_nonneg _) (hq j)
    rw [← mul_assoc, Real.mul_self_sqrt hnonneg]
  have hcast :
      (((∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)) /
          (sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j (rauOf N L i)) : ℝ) : ℂ) =
        ∑ j : Fin (K m),
          ((Real.sqrt ((tau : ℝ) * qUl m j) *
            (Real.sqrt ((tau : ℝ) * qUl m j) * eta m j (rauOf N L i) /
              (sigmaUlSq +
                ∑ r : Fin (K m), (tau : ℝ) * qUl m r * eta m r (rauOf N L i))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, hreal]
  exact hcast

@[fun_prop]
theorem measurable_projectedNoiseUnicast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (projectedNoiseUnicast (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      Phi u) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [projectedNoiseUnicast, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (Matrix.measurable_apply.comp measurable_uplinkNoiseMatrix).mul_const _

@[fun_prop]
theorem measurable_projectedNoiseMulticast {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (projectedNoiseMulticast (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      Phi m) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [projectedNoiseMulticast, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (Matrix.measurable_apply.comp measurable_uplinkNoiseMatrix).mul_const _

@[fun_prop]
theorem measurable_unicastMatchedPilot {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (unicastMatchedPilot (L := L) (K := K) beta pUl Phi u) :=
  ((measurable_unicastChannel beta u).const_smul
    (Real.sqrt ((tau : ℝ) * pUl u) : ℂ)).add (measurable_projectedNoiseUnicast Phi u)

@[fun_prop]
theorem measurable_multicastMatchedPilot {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (multicastMatchedPilot (L := L) (K := K) eta qUl Phi m) := by
  unfold multicastMatchedPilot
  refine Measurable.add ?_ (measurable_projectedNoiseMulticast Phi m)
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_multicastChannel eta m j))

@[fun_prop]
theorem measurable_unicastChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (unicastChannelHat (L := L) (K := K) beta pUl sigmaUlSq Phi u) :=
  Measurable.of_eval fun i ↦
    measurable_const.mul ((measurable_pi_apply i).comp
      (measurable_unicastMatchedPilot (L := L) beta pUl Phi u))

@[fun_prop]
theorem measurable_multicastUserChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m)) :
    Measurable (multicastUserChannelHat (L := L) (K := K) eta qUl sigmaUlSq Phi m k) :=
  Measurable.of_eval fun i ↦
    measurable_const.mul ((measurable_pi_apply i).comp
      (measurable_multicastMatchedPilot (L := L) eta qUl Phi m))

@[fun_prop]
theorem measurable_multicastGroupChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (multicastGroupChannelHat (L := L) (K := K) eta qUl sigmaUlSq Phi m) :=
  Measurable.of_eval fun i ↦
    measurable_const.mul ((measurable_pi_apply i).comp
      (measurable_multicastMatchedPilot (L := L) eta qUl Phi m))

end Papers.arxiv_2203_04547

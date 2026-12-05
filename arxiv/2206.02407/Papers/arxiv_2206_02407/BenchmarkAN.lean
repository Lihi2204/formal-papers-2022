module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhisheng Yin, Nan Cheng, Tom H. Luan,
   Yilong Hui, Wei Wang, "Green Interference Based Symbiotic Security in Integrated
   Satellite-terrestrial Communications", arXiv:2206.02407 (v1),
   https://arxiv.org/abs/2206.02407. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2206_02407.SystemModel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Benchmark Joint Satellite Beamforming and Base-Station Power Allocation

This module formalizes the benchmark transmission scheme in which each terrestrial base station
splits its transmit power $P_B$ between maximum-ratio transmission (MRT) toward its terrestrial
user with power-allocation factor $\ell_k \in [0, 1]$ and artificial noise (AN) in the joint null
space of the legitimate terrestrial and satellite-user channels with factor $1 - \ell_k$, while
the multi-beam satellite jointly optimizes its beamforming vectors. All declarations and proofs
rely solely on standard Lean axioms.

## Main declarations

- `anCovMat`, `SatTerrSystem.mrtBeamformer`, `SatTerrSystem.matFMRT`,
  `SatTerrSystem.IsNullSpaceAN`, `SatTerrSystem.anLeakageEve`: Rank-one AN covariance matrix
  $\mathbf{\Lambda}_k$, normalized MRT beamformer $\mathbf{f}_k^{\mathrm{mrt}}$ and covariance
  $\mathbf{F}_k^{\mathrm{mrt}}$, null-space orthogonality predicate, and eavesdropper AN power
  term $\mathbf{A}_k$.
- `SatTerrSystem.sinrSU_an_vec`, `SatTerrSystem.sinrTU_an_vec`, `SatTerrSystem.sinrSE_an_vec`,
  `SatTerrSystem.sinrTE_an_vec`, `SatTerrSystem.one_add_sinrSU_an_vec_eq`,
  `SatTerrSystem.one_add_sinrTU_an_vec_eq`, `SatTerrSystem.one_add_sinrSE_an_vec_eq`,
  `SatTerrSystem.one_add_sinrTE_an_vec_eq`: Vector-form SINRs, trace numerators/denominators, and
  rank-one vector-to-trace identities alongside null-space AN cancellation at legitimate users.
- `SatTerrSystem.secrecyRateSU_an_trace`, `SatTerrSystem.secrecyRateTU_an_trace`,
  `SatTerrSystem.FeasibleP4`, `SatTerrSystem.objP4`: Trace-form and vector-form secrecy rates and
  non-convex benchmark optimization problem $\mathcal{P}4$.
- `ExpVarsAN`, `TaylorPointAN`, `objP5`, `SatTerrSystem.FeasibleP5`,
  `SatTerrSystem.feasibleP5_sound_trace`, `SatTerrSystem.feasibleP5_rankOne_feasibleP4`,
  `convexOn_neg_objP5`, `SatTerrSystem.convex_feasibleP5`,
  `SatTerrSystem.sca_step_feasibleP5_and_monotone`: Exponential variable substitution,
  first-order Taylor inner-approximation SDP $\mathcal{P}5$, conservative soundness and rank-one
  projection to $\mathcal{P}4$, convexity of $\mathcal{P}5$, and successive convex approximation
  (SCA) monotonicity.

## Source correspondence

- `zsyin_Sub1.tex` (`arXiv:2206.02407v1`), Section V: vector SINRs
  and MRT/null-space AN definitions (eqs. (39)–(43), labeled `(39)`, `(40)`, `(41)`, `(42)`,
  `(43)` in compiled output), secrecy rates (eqs. (44)–(45)), primal benchmark problem
  $\mathcal{P}4$ (eqs. (47a)–(47d)), exponential substitutions and convex subproblem
  $\mathcal{P}5$ (eqs. (48)–(55k)), and Algorithm 2.
-/

@[expose] public section

namespace Papers.arxiv_2206_02407

open scoped BigOperators Matrix ComplexOrder

private lemma exp_taylor_le_exp (x xTilde : ℝ) :
    Real.exp xTilde * (x - xTilde + 1) ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x - xTilde)
  have hexp : Real.exp x = Real.exp xTilde * Real.exp (x - xTilde) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos xTilde).le

private lemma posSemidef_real_smul {n : Type*}
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  have hcast : c • A = (c : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  rw [hcast]
  exact hA.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

/-! ### MRT Beamformer and Null-Space Artificial Noise -/

/-- Rank-one artificial-noise covariance $\mathbf{\Lambda}_k = \mathbf{z}_k\mathbf{z}_k^\dag$
associated with a projected artificial-noise vector $\mathbf{z}_k \in \mathbb{C}^M$. -/
def anCovMat {M : ℕ} (anVec : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  channelMat anVec

/-- Definitional unfolding of `anCovMat`. -/
lemma anCovMat_def {M : ℕ} (anVec : Fin M → ℂ) :
    anCovMat anVec = channelMat anVec := rfl

/-- Every artificial-noise outer-product covariance matrix is positive semidefinite. -/
lemma anCovMat_posSemidef {M : ℕ} (anVec : Fin M → ℂ) :
    (anCovMat anVec).PosSemidef :=
  channelMat_posSemidef anVec

namespace SatTerrSystem

variable {N M : ℕ} (sys : SatTerrSystem N M)

/-- Maximum-ratio transmission (MRT) beamforming vector
$\mathbf{f}_k^{\mathrm{mrt}} = \mathbf{g}_{tu,k} / \lVert \mathbf{g}_{tu,k} \rVert_2$ at base
station $k$ toward $\mathrm{TU}_k$. -/
noncomputable def mrtBeamformer (k : Fin N) : Fin M → ℂ :=
  (1 / (vecNorm (sys.gTU k) : ℂ)) • sys.gTU k

/-- Definitional unfolding of `mrtBeamformer`. -/
lemma mrtBeamformer_def (k : Fin N) :
    sys.mrtBeamformer k = (1 / (vecNorm (sys.gTU k) : ℂ)) • sys.gTU k := rfl

/-- Rank-one MRT beamforming covariance matrix
$\mathbf{F}_k^{\mathrm{mrt}} = \mathbf{f}_k^{\mathrm{mrt}}(\mathbf{f}_k^{\mathrm{mrt}})^\dag$. -/
noncomputable def matFMRT (k : Fin N) : Matrix (Fin M) (Fin M) ℂ :=
  channelMat (sys.mrtBeamformer k)

/-- Definitional unfolding of `matFMRT`. -/
lemma matFMRT_def (k : Fin N) :
    sys.matFMRT k = channelMat (sys.mrtBeamformer k) := rfl

/-- When the terrestrial user channel $\mathbf{g}_{tu,k}$ is nonzero, the MRT beamformer has unit
Euclidean norm. -/
theorem vecNorm_mrtBeamformer_eq_one {k : Fin N} (hg : sys.gTU k ≠ 0) :
    vecNorm (sys.mrtBeamformer k) = 1 := by
  have hnorm_ne : vecNorm (sys.gTU k) ≠ 0 :=
    (vecNorm_eq_zero_iff (sys.gTU k)).not.mpr hg
  have hsq : ∑ i, Complex.normSq (sys.mrtBeamformer k i) = 1 := by
    simp only [mrtBeamformer_def, Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, map_one,
      Complex.normSq_ofReal]
    rw [← Finset.mul_sum, ← vecNorm_sq]
    have hpow : vecNorm (sys.gTU k) * vecNorm (sys.gTU k) = vecNorm (sys.gTU k) ^ 2 := by ring
    rw [hpow, one_div_mul_cancel (pow_ne_zero 2 hnorm_ne)]
  rw [vecNorm_def, hsq, Real.sqrt_one]

/-- The MRT covariance matrix $\mathbf{F}_k^{\mathrm{mrt}}$ is positive semidefinite. -/
theorem matFMRT_posSemidef (k : Fin N) : (sys.matFMRT k).PosSemidef :=
  channelMat_posSemidef (sys.mrtBeamformer k)

/-- Effective MRT channel power gain $\mathrm{Re}\,\mathrm{Tr}(\mathbf{G}_{tu,k}
\mathbf{F}_k^{\mathrm{mrt}}) = \lVert \mathbf{g}_{tu,k} \rVert_2^2$. -/
theorem traceRe_matGTU_matFMRT (k : Fin N) :
    traceRe (sys.matGTU k) (sys.matFMRT k) = vecNorm (sys.gTU k) ^ 2 := by
  rw [matGTU_def, matFMRT_def, traceRe_channelMat, mrtBeamformer_def, dotProduct_smul,
    smul_eq_mul]
  by_cases hg : sys.gTU k = 0
  · simp [hg]
  · have hnorm_ne : vecNorm (sys.gTU k) ≠ 0 :=
      (vecNorm_eq_zero_iff (sys.gTU k)).not.mpr hg
    have hdot : star (sys.gTU k) ⬝ᵥ sys.gTU k = ((vecNorm (sys.gTU k) ^ 2 : ℝ) : ℂ) := by
      rw [vecNorm_sq, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hdot]
    have hsimp : (1 / (vecNorm (sys.gTU k) : ℂ)) * ((vecNorm (sys.gTU k) ^ 2 : ℝ) : ℂ) =
        (vecNorm (sys.gTU k) : ℂ) := by
      have hc : (vecNorm (sys.gTU k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
      push_cast
      field_simp [hc]
    rw [hsimp, Complex.normSq_ofReal]
    ring

/-- Predicate asserting that an artificial-noise vector lies in the joint null space of the
legitimate channels $\mathbf{g}_{tu,k}$ and $\mathbf{g}_{su,k}$. -/
def IsNullSpaceAN (k : Fin N) (anVec : Fin M → ℂ) : Prop :=
  star (sys.gTU k) ⬝ᵥ anVec = 0 ∧ star (sys.gSU k) ⬝ᵥ anVec = 0

/-- Definitional unfolding of `IsNullSpaceAN`. -/
lemma isNullSpaceAN_def (k : Fin N) (anVec : Fin M → ℂ) :
    sys.IsNullSpaceAN k anVec ↔
      star (sys.gTU k) ⬝ᵥ anVec = 0 ∧ star (sys.gSU k) ⬝ᵥ anVec = 0 := Iff.rfl

/-- Artificial-noise interference power $\mathbf{A}_k = (1 - \ell_k) P_B
\mathrm{Re}\,\mathrm{Tr}(\mathbf{G}_{e,k}\mathbf{\Lambda}_k)$ received at the eavesdropper in
beam $k$. -/
def anLeakageEve (ell : Fin N → ℝ) (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (1 - ell k) * sys.pBS * traceRe (sys.matGE k) (anCov k)

/-- Definitional unfolding of `anLeakageEve`. -/
lemma anLeakageEve_def (ell : Fin N → ℝ) (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.anLeakageEve ell anCov k =
      (1 - ell k) * sys.pBS * traceRe (sys.matGE k) (anCov k) := rfl

/-- Eavesdropper artificial-noise interference power is nonnegative whenever $\ell_k \le 1$,
$P_B \ge 0$, and $\mathbf{\Lambda}_k \succeq 0$. -/
theorem anLeakageEve_nonneg {ell : Fin N → ℝ} {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {k : Fin N} (hell : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) (hCov : (anCov k).PosSemidef) :
    0 ≤ sys.anLeakageEve ell anCov k := by
  rw [anLeakageEve_def]
  exact mul_nonneg (mul_nonneg (by linarith) hpBS)
    (traceRe_nonneg (sys.matGE_posSemidef k) hCov)

/-- Null-space artificial noise produces zero interference trace at terrestrial user
$\mathrm{TU}_k$. -/
theorem traceRe_matGTU_anCovMat_eq_zero {k : Fin N} {anVec : Fin M → ℂ}
    (hnull : sys.IsNullSpaceAN k anVec) :
    traceRe (sys.matGTU k) (anCovMat anVec) = 0 := by
  rw [matGTU_def, anCovMat_def, traceRe_channelMat, hnull.1, Complex.normSq_zero]

/-- Null-space artificial noise produces zero interference trace at satellite user
$\mathrm{SU}_k$. -/
theorem traceRe_matGSU_anCovMat_eq_zero {k : Fin N} {anVec : Fin M → ℂ}
    (hnull : sys.IsNullSpaceAN k anVec) :
    traceRe (sys.matGSU k) (anCovMat anVec) = 0 := by
  rw [matGSU_def, anCovMat_def, traceRe_channelMat, hnull.2, Complex.normSq_zero]

/-- Combined base-station transmit covariance matrix
$\ell_k P_B \mathbf{F}_k^{\mathrm{mrt}} + (1 - \ell_k) P_B \mathbf{\Lambda}_k$ under MRT
beamforming and artificial-noise power splitting. -/
noncomputable def bsCovAN (ell : Fin N → ℝ) (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (k : Fin N) : Matrix (Fin M) (Fin M) ℂ :=
  (ell k * sys.pBS) • sys.matFMRT k + ((1 - ell k) * sys.pBS) • anCov k

/-- Definitional unfolding of `bsCovAN`. -/
lemma bsCovAN_def (ell : Fin N → ℝ) (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.bsCovAN ell anCov k =
      (ell k * sys.pBS) • sys.matFMRT k + ((1 - ell k) * sys.pBS) • anCov k := rfl

/-! ### Vector-Form SINRs, Trace Numerators/Denominators, and Secrecy Rates -/

/-- Received SINR $\gamma_{su,k}$ of satellite user $\mathrm{SU}_k$ under MRT base-station
beamforming and null-space artificial noise with unit normalized noise power. -/
noncomputable def sinrSU_an_vec (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ) (k : Fin N) : ℝ :=
  Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) /
    ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i)) +
      ell k * sys.pBS * Complex.normSq (star (sys.gSU k) ⬝ᵥ sys.mrtBeamformer k) + 1)

/-- Received SINR $\gamma_{tu,k}$ of terrestrial user $\mathrm{TU}_k$ under MRT base-station
beamforming and null-space artificial noise with unit normalized noise power. -/
noncomputable def sinrTU_an_vec (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ) (k : Fin N) : ℝ :=
  (ell k * sys.pBS * Complex.normSq (star (sys.gTU k) ⬝ᵥ sys.mrtBeamformer k)) /
    ((∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i)) + 1)

/-- Eavesdropper SINR $\gamma_{se,k}$ when wiretapping $\mathrm{SU}_k$ under MRT base-station
beamforming and artificial noise with unit normalized noise power. -/
noncomputable def sinrSE_an_vec (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  Complex.normSq (star (sys.hE k) ⬝ᵥ w k) /
    ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
      ell k * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ sys.mrtBeamformer k) +
      (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) + 1)

/-- Eavesdropper SINR $\gamma_{te,k}$ when wiretapping $\mathrm{TU}_k$ under MRT base-station
beamforming and artificial noise with unit normalized noise power. -/
noncomputable def sinrTE_an_vec (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  (ell k * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ sys.mrtBeamformer k)) /
    ((∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
      (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) + 1)

/-- Definitional unfolding of `sinrSU_an_vec`. -/
lemma sinrSU_an_vec_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ) (k : Fin N) :
    sys.sinrSU_an_vec w ell k =
      Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) /
        ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i)) +
          ell k * sys.pBS * Complex.normSq (star (sys.gSU k) ⬝ᵥ sys.mrtBeamformer k) + 1) := rfl

/-- Definitional unfolding of `sinrTU_an_vec`. -/
lemma sinrTU_an_vec_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ) (k : Fin N) :
    sys.sinrTU_an_vec w ell k =
      (ell k * sys.pBS * Complex.normSq (star (sys.gTU k) ⬝ᵥ sys.mrtBeamformer k)) /
        ((∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i)) + 1) := rfl

/-- Definitional unfolding of `sinrSE_an_vec`. -/
lemma sinrSE_an_vec_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.sinrSE_an_vec w ell anVec k =
      Complex.normSq (star (sys.hE k) ⬝ᵥ w k) /
        ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
          ell k * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ sys.mrtBeamformer k) +
          (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) + 1) := rfl

/-- Definitional unfolding of `sinrTE_an_vec`. -/
lemma sinrTE_an_vec_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.sinrTE_an_vec w ell anVec k =
      (ell k * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ sys.mrtBeamformer k)) /
        ((∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
          (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) + 1) := rfl

/-- Nonnegativity of $\gamma_{su,k}$ when $\ell_k \ge 0$ and $P_B \ge 0$. -/
lemma sinrSU_an_vec_nonneg (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ} {k : Fin N}
    (hell0 : 0 ≤ ell k) (hpBS : 0 ≤ sys.pBS) :
    0 ≤ sys.sinrSU_an_vec w ell k := by
  rw [sinrSU_an_vec_def]
  refine div_nonneg (Complex.normSq_nonneg _) ?_
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ ell k * sys.pBS * Complex.normSq (star (sys.gSU k) ⬝ᵥ sys.mrtBeamformer k) :=
    mul_nonneg (mul_nonneg hell0 hpBS) (Complex.normSq_nonneg _)
  linarith

/-- Nonnegativity of $\gamma_{tu,k}$ when $\ell_k \ge 0$ and $P_B \ge 0$. -/
lemma sinrTU_an_vec_nonneg (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ} {k : Fin N}
    (hell0 : 0 ≤ ell k) (hpBS : 0 ≤ sys.pBS) :
    0 ≤ sys.sinrTU_an_vec w ell k := by
  rw [sinrTU_an_vec_def]
  refine div_nonneg (mul_nonneg (mul_nonneg hell0 hpBS) (Complex.normSq_nonneg _)) ?_
  have h1 : 0 ≤ ∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

/-- Nonnegativity of $\gamma_{se,k}$ when $\ell_k \in [0, 1]$ and $P_B \ge 0$. -/
lemma sinrSE_an_vec_nonneg (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ}
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N}
    (hell0 : 0 ≤ ell k) (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) :
    0 ≤ sys.sinrSE_an_vec w ell anVec k := by
  rw [sinrSE_an_vec_def]
  refine div_nonneg (Complex.normSq_nonneg _) ?_
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ ell k * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ sys.mrtBeamformer k) :=
    mul_nonneg (mul_nonneg hell0 hpBS) (Complex.normSq_nonneg _)
  have h3 : 0 ≤ (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) :=
    mul_nonneg (mul_nonneg (by linarith) hpBS) (Complex.normSq_nonneg _)
  linarith

/-- Nonnegativity of $\gamma_{te,k}$ when $\ell_k \in [0, 1]$ and $P_B \ge 0$. -/
lemma sinrTE_an_vec_nonneg (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ}
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N}
    (hell0 : 0 ≤ ell k) (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) :
    0 ≤ sys.sinrTE_an_vec w ell anVec k := by
  rw [sinrTE_an_vec_def]
  refine div_nonneg (mul_nonneg (mul_nonneg hell0 hpBS) (Complex.normSq_nonneg _)) ?_
  have h1 : 0 ≤ ∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) :=
    mul_nonneg (mul_nonneg (by linarith) hpBS) (Complex.normSq_nonneg _)
  linarith


/-- Trace-form signal-plus-interference-plus-noise numerator for $\mathrm{SU}_k$ in the benchmark
MRT-AN scheme. -/
noncomputable def suNumTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (k : Fin N) : ℝ :=
  (∑ i, traceRe (sys.matHSU i) (W i)) +
    ell k * sys.pBS * traceRe (sys.matGSU k) (sys.matFMRT k) + 1

/-- Trace-form interference-plus-noise denominator for $\mathrm{SU}_k$ in the benchmark MRT-AN
scheme. -/
noncomputable def suDenTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (k : Fin N) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i)) +
    ell k * sys.pBS * traceRe (sys.matGSU k) (sys.matFMRT k) + 1

/-- Trace-form signal-plus-interference-plus-noise numerator for the eavesdropper wiretapping
$\mathrm{SU}_k$ in the benchmark MRT-AN scheme. -/
noncomputable def seNumTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (∑ i, traceRe (sys.matHE i) (W i)) +
    ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) +
    sys.anLeakageEve ell anCov k + 1

/-- Trace-form interference-plus-noise denominator for the eavesdropper wiretapping
$\mathrm{SU}_k$ in the benchmark MRT-AN scheme. -/
noncomputable def seDenTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i)) +
    ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) +
    sys.anLeakageEve ell anCov k + 1

/-- Trace-form signal-plus-interference-plus-noise numerator for $\mathrm{TU}_k$ in the benchmark
MRT-AN scheme. -/
noncomputable def tuNumTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (k : Fin N) : ℝ :=
  ell k * sys.pBS * traceRe (sys.matGTU k) (sys.matFMRT k) +
    (∑ i, traceRe (sys.matHTU i) (W i)) + 1

/-- Trace-form interference-plus-noise denominator for $\mathrm{TU}_k$ in the benchmark MRT-AN
scheme. -/
def tuDenTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ i, traceRe (sys.matHTU i) (W i)) + 1

/-- Trace-form signal-plus-interference-plus-noise numerator for the eavesdropper wiretapping
$\mathrm{TU}_k$ in the benchmark MRT-AN scheme. -/
noncomputable def teNumTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) +
    (∑ i, traceRe (sys.matHE i) (W i)) +
    sys.anLeakageEve ell anCov k + 1

/-- Trace-form interference-plus-noise denominator for the eavesdropper wiretapping
$\mathrm{TU}_k$ in the benchmark MRT-AN scheme. -/
def teDenTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (∑ i, traceRe (sys.matHE i) (W i)) + sys.anLeakageEve ell anCov k + 1

/-- Definitional unfolding of `suNumTraceAN`. -/
lemma suNumTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ) (k : Fin N) :
    sys.suNumTraceAN W ell k =
      (∑ i, traceRe (sys.matHSU i) (W i)) +
        ell k * sys.pBS * traceRe (sys.matGSU k) (sys.matFMRT k) + 1 := rfl

/-- Definitional unfolding of `suDenTraceAN`. -/
lemma suDenTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ) (k : Fin N) :
    sys.suDenTraceAN W ell k =
      (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i)) +
        ell k * sys.pBS * traceRe (sys.matGSU k) (sys.matFMRT k) + 1 := rfl

/-- Definitional unfolding of `seNumTraceAN`. -/
lemma seNumTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.seNumTraceAN W ell anCov k =
      (∑ i, traceRe (sys.matHE i) (W i)) +
        ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) +
        sys.anLeakageEve ell anCov k + 1 := rfl

/-- Definitional unfolding of `seDenTraceAN`. -/
lemma seDenTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.seDenTraceAN W ell anCov k =
      (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i)) +
        ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) +
        sys.anLeakageEve ell anCov k + 1 := rfl

/-- Definitional unfolding of `tuNumTraceAN`. -/
lemma tuNumTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ) (k : Fin N) :
    sys.tuNumTraceAN W ell k =
      ell k * sys.pBS * traceRe (sys.matGTU k) (sys.matFMRT k) +
        (∑ i, traceRe (sys.matHTU i) (W i)) + 1 := rfl

/-- Definitional unfolding of `tuDenTraceAN`. -/
lemma tuDenTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) :
    sys.tuDenTraceAN W = (∑ i, traceRe (sys.matHTU i) (W i)) + 1 := rfl

/-- Definitional unfolding of `teNumTraceAN`. -/
lemma teNumTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.teNumTraceAN W ell anCov k =
      ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) +
        (∑ i, traceRe (sys.matHE i) (W i)) +
        sys.anLeakageEve ell anCov k + 1 := rfl

/-- Definitional unfolding of `teDenTraceAN`. -/
lemma teDenTraceAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.teDenTraceAN W ell anCov k =
      (∑ i, traceRe (sys.matHE i) (W i)) + sys.anLeakageEve ell anCov k + 1 := rfl

/-- The eavesdropper signal-plus-interference-plus-noise numerators when wiretapping
$\mathrm{SU}_k$ and $\mathrm{TU}_k$ coincide. -/
lemma teNumTraceAN_eq_seNumTraceAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.teNumTraceAN W ell anCov k = sys.seNumTraceAN W ell anCov k := by
  rw [teNumTraceAN_def, seNumTraceAN_def]
  ring

/-- Null-space AN cancellation shows that evaluating the general $\mathrm{SU}_k$ numerator at the
combined base-station covariance `bsCovAN` recovers `suNumTraceAN`. -/
theorem suNumTrace_bsCovAN_eq (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N} (hnull : sys.IsNullSpaceAN k (anVec k)) :
    sys.suNumTrace W (sys.bsCovAN ell (fun j ↦ anCovMat (anVec j))) k =
      sys.suNumTraceAN W ell k := by
  rw [suNumTrace_def, suNumTraceAN_def, bsCovAN_def, traceRe_add_right, traceRe_smul_right,
    traceRe_smul_right, sys.traceRe_matGSU_anCovMat_eq_zero hnull]
  ring

/-- Null-space AN cancellation shows that evaluating the general $\mathrm{SU}_k$ denominator at
the combined base-station covariance `bsCovAN` recovers `suDenTraceAN`. -/
theorem suDenTrace_bsCovAN_eq (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N} (hnull : sys.IsNullSpaceAN k (anVec k)) :
    sys.suDenTrace W (sys.bsCovAN ell (fun j ↦ anCovMat (anVec j))) k =
      sys.suDenTraceAN W ell k := by
  rw [suDenTrace_def, suDenTraceAN_def, bsCovAN_def, traceRe_add_right, traceRe_smul_right,
    traceRe_smul_right, sys.traceRe_matGSU_anCovMat_eq_zero hnull]
  ring

/-- Null-space AN cancellation shows that evaluating the general $\mathrm{TU}_k$ numerator at the
combined base-station covariance `bsCovAN` recovers `tuNumTraceAN`. -/
theorem tuNumTrace_bsCovAN_eq (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N} (hnull : sys.IsNullSpaceAN k (anVec k)) :
    sys.tuNumTrace W (sys.bsCovAN ell (fun j ↦ anCovMat (anVec j))) k =
      sys.tuNumTraceAN W ell k := by
  rw [tuNumTrace_def, tuNumTraceAN_def, bsCovAN_def, traceRe_add_right, traceRe_smul_right,
    traceRe_smul_right, sys.traceRe_matGTU_anCovMat_eq_zero hnull]
  ring

section PositivityAN

variable {W : Fin N → Matrix (Fin N) (Fin N) ℂ} {ell : Fin N → ℝ}
  {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ}

/-- Under positive semidefinite satellite covariances, $\ell_k \ge 0$, and $P_B \ge 0$, the
$\mathrm{SU}_k$ denominator is at least $1$. -/
lemma suDenTraceAN_ge_one (hW : ∀ i, (W i).PosSemidef) {k : Fin N}
    (hell0 : 0 ≤ ell k) (hpBS : 0 ≤ sys.pBS) :
    1 ≤ sys.suDenTraceAN W ell k := by
  rw [suDenTraceAN_def]
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHSU_posSemidef i) (hW i)
  have h2 : 0 ≤ ell k * sys.pBS * traceRe (sys.matGSU k) (sys.matFMRT k) :=
    mul_nonneg (mul_nonneg hell0 hpBS)
      (traceRe_nonneg (sys.matGSU_posSemidef k) (sys.matFMRT_posSemidef k))
  linarith

/-- Under positive semidefinite satellite covariances, the $\mathrm{SU}_k$ numerator is at least
its denominator. -/
lemma suNumTraceAN_ge_suDenTraceAN (hW : ∀ i, (W i).PosSemidef) (k : Fin N) :
    sys.suDenTraceAN W ell k ≤ sys.suNumTraceAN W ell k := by
  rw [suNumTraceAN_def, suDenTraceAN_def]
  have hsplit : ∑ i, traceRe (sys.matHSU i) (W i) =
      traceRe (sys.matHSU k) (W k) +
        ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have h0 : 0 ≤ traceRe (sys.matHSU k) (W k) :=
    traceRe_nonneg (sys.matHSU_posSemidef k) (hW k)
  linarith

/-- Under positive semidefinite covariances, $\ell_k \in [0, 1]$, and $P_B \ge 0$, the
eavesdropper-on-$\mathrm{SU}_k$ denominator is at least $1$. -/
lemma seDenTraceAN_ge_one (hW : ∀ i, (W i).PosSemidef) {k : Fin N}
    (hell0 : 0 ≤ ell k) (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS)
    (hCov : (anCov k).PosSemidef) :
    1 ≤ sys.seDenTraceAN W ell anCov k := by
  rw [seDenTraceAN_def]
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHE_posSemidef i) (hW i)
  have h2 : 0 ≤ ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) :=
    mul_nonneg (mul_nonneg hell0 hpBS)
      (traceRe_nonneg (sys.matGE_posSemidef k) (sys.matFMRT_posSemidef k))
  have h3 : 0 ≤ sys.anLeakageEve ell anCov k :=
    sys.anLeakageEve_nonneg hell1 hpBS hCov
  linarith

/-- Under positive semidefinite satellite covariances, the eavesdropper-on-$\mathrm{SU}_k$
numerator is at least its denominator. -/
lemma seNumTraceAN_ge_seDenTraceAN (hW : ∀ i, (W i).PosSemidef) (k : Fin N) :
    sys.seDenTraceAN W ell anCov k ≤ sys.seNumTraceAN W ell anCov k := by
  rw [seNumTraceAN_def, seDenTraceAN_def]
  have hsplit : ∑ i, traceRe (sys.matHE i) (W i) =
      traceRe (sys.matHE k) (W k) +
        ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have h0 : 0 ≤ traceRe (sys.matHE k) (W k) :=
    traceRe_nonneg (sys.matHE_posSemidef k) (hW k)
  linarith

/-- Under positive semidefinite satellite covariances, the $\mathrm{TU}_k$ denominator is at
least $1$. -/
lemma tuDenTraceAN_ge_one (hW : ∀ i, (W i).PosSemidef) :
    1 ≤ sys.tuDenTraceAN W := by
  rw [tuDenTraceAN_def]
  have h1 : 0 ≤ ∑ i, traceRe (sys.matHTU i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHTU_posSemidef i) (hW i)
  linarith

/-- Under $\ell_k \ge 0$ and $P_B \ge 0$, the $\mathrm{TU}_k$ numerator is at least its
denominator. -/
lemma tuNumTraceAN_ge_tuDenTraceAN {k : Fin N} (hell0 : 0 ≤ ell k) (hpBS : 0 ≤ sys.pBS) :
    sys.tuDenTraceAN W ≤ sys.tuNumTraceAN W ell k := by
  rw [tuNumTraceAN_def, tuDenTraceAN_def]
  have h0 : 0 ≤ ell k * sys.pBS * traceRe (sys.matGTU k) (sys.matFMRT k) :=
    mul_nonneg (mul_nonneg hell0 hpBS)
      (traceRe_nonneg (sys.matGTU_posSemidef k) (sys.matFMRT_posSemidef k))
  linarith

/-- Under positive semidefinite covariances, $\ell_k \le 1$, and $P_B \ge 0$, the
eavesdropper-on-$\mathrm{TU}_k$ denominator is at least $1$. -/
lemma teDenTraceAN_ge_one (hW : ∀ i, (W i).PosSemidef) {k : Fin N}
    (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) (hCov : (anCov k).PosSemidef) :
    1 ≤ sys.teDenTraceAN W ell anCov k := by
  rw [teDenTraceAN_def]
  have h1 : 0 ≤ ∑ i, traceRe (sys.matHE i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHE_posSemidef i) (hW i)
  have h2 : 0 ≤ sys.anLeakageEve ell anCov k :=
    sys.anLeakageEve_nonneg hell1 hpBS hCov
  linarith

/-- Under $\ell_k \ge 0$ and $P_B \ge 0$, the eavesdropper-on-$\mathrm{TU}_k$ numerator is at
least its denominator. -/
lemma teNumTraceAN_ge_teDenTraceAN {k : Fin N} (hell0 : 0 ≤ ell k) (hpBS : 0 ≤ sys.pBS) :
    sys.teDenTraceAN W ell anCov k ≤ sys.teNumTraceAN W ell anCov k := by
  rw [teNumTraceAN_def, teDenTraceAN_def]
  have h0 : 0 ≤ ell k * sys.pBS * traceRe (sys.matGE k) (sys.matFMRT k) :=
    mul_nonneg (mul_nonneg hell0 hpBS)
      (traceRe_nonneg (sys.matGE_posSemidef k) (sys.matFMRT_posSemidef k))
  linarith

end PositivityAN

/-! #### Rank-One Vector-to-Trace Identities -/

/-- Rank-one identity expressing $1 + \gamma_{su,k}$ as a ratio of trace forms in the benchmark
MRT-AN scheme. -/
theorem one_add_sinrSU_an_vec_eq (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ} {k : Fin N}
    (hell0 : 0 ≤ ell k) (hpBS : 0 ≤ sys.pBS) :
    1 + sys.sinrSU_an_vec w ell k =
      sys.suNumTraceAN (fun i ↦ channelMat (w i)) ell k /
        sys.suDenTraceAN (fun i ↦ channelMat (w i)) ell k := by
  have hden_pos : 0 < sys.suDenTraceAN (fun i ↦ channelMat (w i)) ell k :=
    lt_of_lt_of_le zero_lt_one
      (sys.suDenTraceAN_ge_one (fun i ↦ channelMat_posSemidef (w i)) hell0 hpBS)
  have hden_eq :
      (∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i)) +
        ell k * sys.pBS * Complex.normSq (star (sys.gSU k) ⬝ᵥ sys.mrtBeamformer k) + 1 =
      sys.suDenTraceAN (fun i ↦ channelMat (w i)) ell k := by
    simp only [suDenTraceAN_def, matHSU_def, matGSU_def, matFMRT_def, traceRe_channelMat]
  have hnum_eq :
      Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) +
        sys.suDenTraceAN (fun i ↦ channelMat (w i)) ell k =
      sys.suNumTraceAN (fun i ↦ channelMat (w i)) ell k := by
    simp only [suNumTraceAN_def, suDenTraceAN_def, matHSU_def, matGSU_def, matFMRT_def,
      traceRe_channelMat]
    have hsplit : ∑ i, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i) =
        Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) +
          ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    linarith
  rw [sinrSU_an_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

/-- Rank-one identity expressing $1 + \gamma_{tu,k}$ as a ratio of trace forms in the benchmark
MRT-AN scheme. -/
theorem one_add_sinrTU_an_vec_eq (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ) (k : Fin N) :
    1 + sys.sinrTU_an_vec w ell k =
      sys.tuNumTraceAN (fun i ↦ channelMat (w i)) ell k /
        sys.tuDenTraceAN (fun i ↦ channelMat (w i)) := by
  have hden_pos : 0 < sys.tuDenTraceAN (fun i ↦ channelMat (w i)) :=
    lt_of_lt_of_le zero_lt_one (sys.tuDenTraceAN_ge_one (fun i ↦ channelMat_posSemidef (w i)))
  have hden_eq : (∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i)) + 1 =
      sys.tuDenTraceAN (fun i ↦ channelMat (w i)) := by
    simp only [tuDenTraceAN_def, matHTU_def, traceRe_channelMat]
  have hnum_eq :
      ell k * sys.pBS * Complex.normSq (star (sys.gTU k) ⬝ᵥ sys.mrtBeamformer k) +
        sys.tuDenTraceAN (fun i ↦ channelMat (w i)) =
      sys.tuNumTraceAN (fun i ↦ channelMat (w i)) ell k := by
    simp only [tuNumTraceAN_def, tuDenTraceAN_def, matHTU_def, matGTU_def, matFMRT_def,
      traceRe_channelMat]
    ring
  rw [sinrTU_an_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

/-- Rank-one identity expressing $1 + \gamma_{se,k}$ as a ratio of trace forms in the benchmark
MRT-AN scheme. -/
theorem one_add_sinrSE_an_vec_eq (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ}
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N}
    (hell0 : 0 ≤ ell k) (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) :
    1 + sys.sinrSE_an_vec w ell anVec k =
      sys.seNumTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k /
        sys.seDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k := by
  have hden_pos :
      0 < sys.seDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k :=
    lt_of_lt_of_le zero_lt_one
      (sys.seDenTraceAN_ge_one (fun i ↦ channelMat_posSemidef (w i)) hell0 hell1 hpBS
        (anCovMat_posSemidef (anVec k)))
  have hden_eq :
      (∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
        ell k * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ sys.mrtBeamformer k) +
        (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) + 1 =
      sys.seDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k := by
    simp only [seDenTraceAN_def, anLeakageEve_def, matHE_def, matGE_def, matFMRT_def,
      anCovMat_def, traceRe_channelMat]
  have hnum_eq :
      Complex.normSq (star (sys.hE k) ⬝ᵥ w k) +
        sys.seDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k =
      sys.seNumTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k := by
    simp only [seNumTraceAN_def, seDenTraceAN_def, anLeakageEve_def, matHE_def, matGE_def,
      matFMRT_def, anCovMat_def, traceRe_channelMat]
    have hsplit : ∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) =
        Complex.normSq (star (sys.hE k) ⬝ᵥ w k) +
          ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    linarith
  rw [sinrSE_an_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

/-- Rank-one identity expressing $1 + \gamma_{te,k}$ as a ratio of trace forms in the benchmark
MRT-AN scheme. -/
theorem one_add_sinrTE_an_vec_eq (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ}
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N}
    (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) :
    1 + sys.sinrTE_an_vec w ell anVec k =
      sys.teNumTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k /
        sys.teDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k := by
  have hden_pos :
      0 < sys.teDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k :=
    lt_of_lt_of_le zero_lt_one
      (sys.teDenTraceAN_ge_one (fun i ↦ channelMat_posSemidef (w i)) hell1 hpBS
        (anCovMat_posSemidef (anVec k)))
  have hden_eq :
      (∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
        (1 - ell k) * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ anVec k) + 1 =
      sys.teDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k := by
    simp only [teDenTraceAN_def, anLeakageEve_def, matHE_def, matGE_def, anCovMat_def,
      traceRe_channelMat]
  have hnum_eq :
      ell k * sys.pBS * Complex.normSq (star (sys.gE k) ⬝ᵥ sys.mrtBeamformer k) +
        sys.teDenTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k =
      sys.teNumTraceAN (fun i ↦ channelMat (w i)) ell (fun j ↦ anCovMat (anVec j)) k := by
    simp only [teNumTraceAN_def, teDenTraceAN_def, anLeakageEve_def, matHE_def, matGE_def,
      matFMRT_def, anCovMat_def, traceRe_channelMat]
    ring
  rw [sinrTE_an_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

/-! #### Benchmark Secrecy Rates and Primal Problem P4 -/

/-- Trace-form secrecy rate $R_s^{su,k}$ of satellite user $\mathrm{SU}_k$ in the benchmark
MRT-AN scheme. -/
noncomputable def secrecyRateSU_an_trace (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  Real.logb 2 (sys.suNumTraceAN W ell k / sys.suDenTraceAN W ell k) -
    Real.logb 2 (sys.seNumTraceAN W ell anCov k / sys.seDenTraceAN W ell anCov k)

/-- Trace-form secrecy rate $R_s^{tu,k}$ of terrestrial user $\mathrm{TU}_k$ in the benchmark
MRT-AN scheme. -/
noncomputable def secrecyRateTU_an_trace (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  Real.logb 2 (sys.tuNumTraceAN W ell k / sys.tuDenTraceAN W) -
    Real.logb 2 (sys.teNumTraceAN W ell anCov k / sys.teDenTraceAN W ell anCov k)

/-- Sum secrecy rate $\sum_{k=1}^N R_s^{su,k}$ in trace form for the benchmark MRT-AN scheme. -/
noncomputable def sumSecrecyRateSU_an_trace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (ell : Fin N → ℝ) (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ k, sys.secrecyRateSU_an_trace W ell anCov k

/-- Vector-form secrecy rate $R_s^{su,k}$ of satellite user $\mathrm{SU}_k$ in the benchmark
MRT-AN scheme. -/
noncomputable def secrecyRateSU_an_vec (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  Real.logb 2 (1 + sys.sinrSU_an_vec w ell k) -
    Real.logb 2 (1 + sys.sinrSE_an_vec w ell anVec k)

/-- Vector-form secrecy rate $R_s^{tu,k}$ of terrestrial user $\mathrm{TU}_k$ in the benchmark
MRT-AN scheme. -/
noncomputable def secrecyRateTU_an_vec (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  Real.logb 2 (1 + sys.sinrTU_an_vec w ell k) -
    Real.logb 2 (1 + sys.sinrTE_an_vec w ell anVec k)

/-- Definitional unfolding of `secrecyRateSU_an_trace`. -/
lemma secrecyRateSU_an_trace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.secrecyRateSU_an_trace W ell anCov k =
      Real.logb 2 (sys.suNumTraceAN W ell k / sys.suDenTraceAN W ell k) -
        Real.logb 2 (sys.seNumTraceAN W ell anCov k / sys.seDenTraceAN W ell anCov k) := rfl

/-- Definitional unfolding of `secrecyRateTU_an_trace`. -/
lemma secrecyRateTU_an_trace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.secrecyRateTU_an_trace W ell anCov k =
      Real.logb 2 (sys.tuNumTraceAN W ell k / sys.tuDenTraceAN W) -
        Real.logb 2 (sys.teNumTraceAN W ell anCov k / sys.teDenTraceAN W ell anCov k) := rfl

/-- Definitional unfolding of `sumSecrecyRateSU_an_trace`. -/
lemma sumSecrecyRateSU_an_trace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    sys.sumSecrecyRateSU_an_trace W ell anCov =
      ∑ k, sys.secrecyRateSU_an_trace W ell anCov k := rfl

/-- Definitional unfolding of `secrecyRateSU_an_vec`. -/
lemma secrecyRateSU_an_vec_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.secrecyRateSU_an_vec w ell anVec k =
      Real.logb 2 (1 + sys.sinrSU_an_vec w ell k) -
        Real.logb 2 (1 + sys.sinrSE_an_vec w ell anVec k) := rfl

/-- Definitional unfolding of `secrecyRateTU_an_vec`. -/
lemma secrecyRateTU_an_vec_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.secrecyRateTU_an_vec w ell anVec k =
      Real.logb 2 (1 + sys.sinrTU_an_vec w ell k) -
        Real.logb 2 (1 + sys.sinrTE_an_vec w ell anVec k) := rfl

/-- For rank-one covariances with $\ell_k \in [0, 1]$ and $P_B \ge 0$, the vector and trace forms
of the $\mathrm{SU}_k$ secrecy rate agree. -/
theorem secrecyRateSU_an_vec_eq_trace (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ}
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N}
    (hell0 : 0 ≤ ell k) (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) :
    sys.secrecyRateSU_an_vec w ell anVec k =
      sys.secrecyRateSU_an_trace (fun i ↦ channelMat (w i)) ell
        (fun j ↦ anCovMat (anVec j)) k := by
  rw [secrecyRateSU_an_vec_def, secrecyRateSU_an_trace_def,
    sys.one_add_sinrSU_an_vec_eq w hell0 hpBS,
    sys.one_add_sinrSE_an_vec_eq w anVec hell0 hell1 hpBS]

/-- For rank-one covariances with $\ell_k \le 1$ and $P_B \ge 0$, the vector and trace forms of
the $\mathrm{TU}_k$ secrecy rate agree. -/
theorem secrecyRateTU_an_vec_eq_trace (w : Fin N → (Fin N → ℂ)) {ell : Fin N → ℝ}
    (anVec : Fin N → (Fin M → ℂ)) {k : Fin N}
    (hell1 : ell k ≤ 1) (hpBS : 0 ≤ sys.pBS) :
    sys.secrecyRateTU_an_vec w ell anVec k =
      sys.secrecyRateTU_an_trace (fun i ↦ channelMat (w i)) ell
        (fun j ↦ anCovMat (anVec j)) k := by
  rw [secrecyRateTU_an_vec_def, secrecyRateTU_an_trace_def,
    sys.one_add_sinrTU_an_vec_eq w ell k,
    sys.one_add_sinrTE_an_vec_eq w anVec hell1 hpBS]

/-- Feasibility predicate for the primal benchmark problem $\mathcal{P}4$ jointly optimizing
satellite beamformers $\mathbf{w}_k$ and base-station power-allocation factors $\ell_k \in [0,1]$
under terrestrial secrecy thresholds and total satellite power budget. -/
def FeasibleP4 (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) : Prop :=
  (∀ k, sys.qTU k ≤ sys.secrecyRateTU_an_vec w ell anVec k) ∧
    (∑ k, vecNorm (w k) ^ 2 ≤ sys.pSat) ∧
    (∀ k, 0 ≤ ell k ∧ ell k ≤ 1)

/-- Definitional unfolding of `FeasibleP4`. -/
lemma feasibleP4_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) :
    sys.FeasibleP4 w ell anVec ↔
      (∀ k, sys.qTU k ≤ sys.secrecyRateTU_an_vec w ell anVec k) ∧
        (∑ k, vecNorm (w k) ^ 2 ≤ sys.pSat) ∧
        (∀ k, 0 ≤ ell k ∧ ell k ≤ 1) := Iff.rfl

/-- Objective functional $\sum_{k=1}^N R_s^{su,k}$ of the primal benchmark problem
$\mathcal{P}4$. -/
noncomputable def objP4 (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) : ℝ :=
  ∑ k, sys.secrecyRateSU_an_vec w ell anVec k

/-- Definitional unfolding of `objP4`. -/
lemma objP4_def (w : Fin N → (Fin N → ℂ)) (ell : Fin N → ℝ)
    (anVec : Fin N → (Fin M → ℂ)) :
    sys.objP4 w ell anVec = ∑ k, sys.secrecyRateSU_an_vec w ell anVec k := rfl

end SatTerrSystem

/-! ### Exponential Variables and Convex Subproblem P5 -/

/-- Auxiliary exponential variables $(s'_k, \mu'_k, q'_k, v'_k, \tau'_k, \eta'_k, \alpha'_k)$ for
the successive convex approximation reformulation $\mathcal{P}5$ of the benchmark problem. -/
@[ext]
structure ExpVarsAN (N : ℕ) where
  /-- Lower-bound exponent $s'_k$ for the $\mathrm{SU}_k$ numerator. -/
  s' : Fin N → ℝ
  /-- Linearized upper-bound variable $\mu'_k$ for the $\mathrm{SU}_k$ denominator. -/
  μ' : Fin N → ℝ
  /-- Linearized upper-bound variable $q'_k$ for the eavesdropper total received power. -/
  q' : Fin N → ℝ
  /-- Lower-bound exponent $v'_k$ for the eavesdropper-on-$\mathrm{SU}_k$ denominator. -/
  v' : Fin N → ℝ
  /-- Lower-bound exponent $\tau'_k$ for the $\mathrm{TU}_k$ numerator. -/
  tau' : Fin N → ℝ
  /-- Linearized upper-bound variable $\eta'_k$ for the $\mathrm{TU}_k$ denominator. -/
  η' : Fin N → ℝ
  /-- Lower-bound exponent $\alpha'_k$ for the eavesdropper-on-$\mathrm{TU}_k$ denominator. -/
  alpha' : Fin N → ℝ

namespace ExpVarsAN

variable {N : ℕ}

instance instZero : Zero (ExpVarsAN N) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

instance instAdd : Add (ExpVarsAN N) :=
  ⟨fun x y ↦ ⟨x.s' + y.s', x.μ' + y.μ', x.q' + y.q', x.v' + y.v',
    x.tau' + y.tau', x.η' + y.η', x.alpha' + y.alpha'⟩⟩

instance instNeg : Neg (ExpVarsAN N) :=
  ⟨fun x ↦ ⟨-x.s', -x.μ', -x.q', -x.v', -x.tau', -x.η', -x.alpha'⟩⟩

instance instSub : Sub (ExpVarsAN N) :=
  ⟨fun x y ↦ ⟨x.s' - y.s', x.μ' - y.μ', x.q' - y.q', x.v' - y.v',
    x.tau' - y.tau', x.η' - y.η', x.alpha' - y.alpha'⟩⟩

instance instSMulNat : SMul ℕ (ExpVarsAN N) :=
  ⟨fun n x ↦ ⟨n • x.s', n • x.μ', n • x.q', n • x.v',
    n • x.tau', n • x.η', n • x.alpha'⟩⟩

instance instSMulInt : SMul ℤ (ExpVarsAN N) :=
  ⟨fun n x ↦ ⟨n • x.s', n • x.μ', n • x.q', n • x.v',
    n • x.tau', n • x.η', n • x.alpha'⟩⟩

instance instSMulReal : SMul ℝ (ExpVarsAN N) :=
  ⟨fun c x ↦ ⟨c • x.s', c • x.μ', c • x.q', c • x.v',
    c • x.tau', c • x.η', c • x.alpha'⟩⟩

@[simp] private lemma add_s' (x y : ExpVarsAN N) : (x + y).s' = x.s' + y.s' := rfl
@[simp] private lemma add_μ' (x y : ExpVarsAN N) : (x + y).μ' = x.μ' + y.μ' := rfl
@[simp] private lemma add_q' (x y : ExpVarsAN N) : (x + y).q' = x.q' + y.q' := rfl
@[simp] private lemma add_v' (x y : ExpVarsAN N) : (x + y).v' = x.v' + y.v' := rfl
@[simp] private lemma add_tau' (x y : ExpVarsAN N) : (x + y).tau' = x.tau' + y.tau' := rfl
@[simp] private lemma add_η' (x y : ExpVarsAN N) : (x + y).η' = x.η' + y.η' := rfl
@[simp] private lemma add_alpha' (x y : ExpVarsAN N) :
    (x + y).alpha' = x.alpha' + y.alpha' := rfl

@[simp] private lemma smul_s' (c : ℝ) (x : ExpVarsAN N) : (c • x).s' = c • x.s' := rfl
@[simp] private lemma smul_μ' (c : ℝ) (x : ExpVarsAN N) : (c • x).μ' = c • x.μ' := rfl
@[simp] private lemma smul_q' (c : ℝ) (x : ExpVarsAN N) : (c • x).q' = c • x.q' := rfl
@[simp] private lemma smul_v' (c : ℝ) (x : ExpVarsAN N) : (c • x).v' = c • x.v' := rfl
@[simp] private lemma smul_tau' (c : ℝ) (x : ExpVarsAN N) : (c • x).tau' = c • x.tau' := rfl
@[simp] private lemma smul_η' (c : ℝ) (x : ExpVarsAN N) : (c • x).η' = c • x.η' := rfl
@[simp] private lemma smul_alpha' (c : ℝ) (x : ExpVarsAN N) :
    (c • x).alpha' = c • x.alpha' := rfl

instance instAddCommGroup : AddCommGroup (ExpVarsAN N) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance instModuleReal : Module ℝ (ExpVarsAN N) where
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul c d a := by ext <;> exact mul_smul c d _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c a b := by ext <;> exact smul_add c _ _
  add_smul c d a := by ext <;> exact add_smul c d _
  zero_smul a := by ext <;> exact zero_smul ℝ _

end ExpVarsAN

/-- First-order Taylor expansion point $(\tilde{\mu}'_k, \tilde{q}'_k, \tilde{\eta}'_k)$ for
the benchmark successive convex approximation subproblem $\mathcal{P}5$. -/
@[ext]
structure TaylorPointAN (N : ℕ) where
  /-- Linearization point $\tilde{\mu}'_k$ for $e^{\mu'_k}$. -/
  μTilde' : Fin N → ℝ
  /-- Linearization point $\tilde{q}'_k$ for $e^{q'_k}$. -/
  qTilde' : Fin N → ℝ
  /-- Linearization point $\tilde{\eta}'_k$ for $e^{\eta'_k}$. -/
  ηTilde' : Fin N → ℝ

/-- Linear objective functional $\sum_{k=1}^N (s'_k - \mu'_k - q'_k + v'_k)$ of the convex
subproblem $\mathcal{P}5$ (measuring sum secrecy rate in nats). -/
def objP5 {N : ℕ} (vars : ExpVarsAN N) : ℝ :=
  ∑ k, (vars.s' k - vars.μ' k - vars.q' k + vars.v' k)

/-- Definitional unfolding of `objP5`. -/
lemma objP5_def {N : ℕ} (vars : ExpVarsAN N) :
    objP5 vars = ∑ k, (vars.s' k - vars.μ' k - vars.q' k + vars.v' k) := rfl

/-- The negated objective `-objP5` of subproblem $\mathcal{P}5$ is convex on the space of
exponential auxiliary variables (equivalently, `objP5` is concave and linear). -/
theorem convexOn_neg_objP5 (N : ℕ) :
    ConvexOn ℝ Set.univ (fun vars : ExpVarsAN N ↦ -objP5 vars) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [objP5_def, ExpVarsAN.add_s', ExpVarsAN.add_μ', ExpVarsAN.add_q', ExpVarsAN.add_v',
    ExpVarsAN.smul_s', ExpVarsAN.smul_μ', ExpVarsAN.smul_q', ExpVarsAN.smul_v', Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hlin :
      (∑ k, (a * x.s' k + b * y.s' k - (a * x.μ' k + b * y.μ' k) -
          (a * x.q' k + b * y.q' k) + (a * x.v' k + b * y.v' k))) =
        a * (∑ k, (x.s' k - x.μ' k - x.q' k + x.v' k)) +
          b * (∑ k, (y.s' k - y.μ' k - y.q' k + y.v' k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

namespace SatTerrSystem

variable {N M : ℕ} (sys : SatTerrSystem N M)

/-- Exact logarithmic assignment $(s'_k, \mu'_k, q'_k, v'_k, \tau'_k, \eta'_k, \alpha'_k)$
associated with a pair $(W, \ell)$ and AN covariance family `anCov`. -/
noncomputable def exactExpVarsAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) : ExpVarsAN N where
  s' k := Real.log (sys.suNumTraceAN W ell k)
  μ' k := Real.log (sys.suDenTraceAN W ell k)
  q' k := Real.log (sys.seNumTraceAN W ell anCov k)
  v' k := Real.log (sys.seDenTraceAN W ell anCov k)
  tau' k := Real.log (sys.tuNumTraceAN W ell k)
  η' _ := Real.log (sys.tuDenTraceAN W)
  alpha' k := Real.log (sys.teDenTraceAN W ell anCov k)

/-- Definitional unfolding of `exactExpVarsAN`. -/
lemma exactExpVarsAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    sys.exactExpVarsAN W ell anCov =
      { s' := fun k ↦ Real.log (sys.suNumTraceAN W ell k)
        μ' := fun k ↦ Real.log (sys.suDenTraceAN W ell k)
        q' := fun k ↦ Real.log (sys.seNumTraceAN W ell anCov k)
        v' := fun k ↦ Real.log (sys.seDenTraceAN W ell anCov k)
        tau' := fun k ↦ Real.log (sys.tuNumTraceAN W ell k)
        η' := fun _ ↦ Real.log (sys.tuDenTraceAN W)
        alpha' := fun k ↦ Real.log (sys.teDenTraceAN W ell anCov k) } := rfl

/-- Exact SCA Taylor expansion operating point $(\tilde{\mu}'_k, \tilde{q}'_k, \tilde{\eta}'_k)$
induced by $(W, \ell)$ and AN covariance family `anCov`. -/
noncomputable def exactTaylorPointAN (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) : TaylorPointAN N where
  μTilde' k := Real.log (sys.suDenTraceAN W ell k)
  qTilde' k := Real.log (sys.seNumTraceAN W ell anCov k)
  ηTilde' _ := Real.log (sys.tuDenTraceAN W)

/-- Definitional unfolding of `exactTaylorPointAN`. -/
lemma exactTaylorPointAN_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    sys.exactTaylorPointAN W ell anCov =
      { μTilde' := fun k ↦ Real.log (sys.suDenTraceAN W ell k)
        qTilde' := fun k ↦ Real.log (sys.seNumTraceAN W ell anCov k)
        ηTilde' := fun _ ↦ Real.log (sys.tuDenTraceAN W) } := rfl

/-- Feasibility predicate for the convex SDR-SCA subproblem $\mathcal{P}5$ around `tp` with
fixed AN covariances `anCov`. -/
def FeasibleP5 (tp : TaylorPointAN N) (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ) (vars : ExpVarsAN N) : Prop :=
  (∀ i, (W i).PosSemidef) ∧
    (∑ k, (W k).trace.re ≤ sys.pSat) ∧
    (∀ k, 0 ≤ ell k ∧ ell k ≤ 1) ∧
    (∀ k, vars.η' k + vars.q' k - vars.tau' k - vars.alpha' k ≤
      -sys.qTU k / Real.logb 2 (Real.exp 1)) ∧
    (∀ k, Real.exp (vars.s' k) ≤ sys.suNumTraceAN W ell k) ∧
    (∀ k, sys.suDenTraceAN W ell k ≤
      Real.exp (tp.μTilde' k) * (vars.μ' k - tp.μTilde' k + 1)) ∧
    (∀ k, sys.seNumTraceAN W ell anCov k ≤
      Real.exp (tp.qTilde' k) * (vars.q' k - tp.qTilde' k + 1)) ∧
    (∀ k, Real.exp (vars.v' k) ≤ sys.seDenTraceAN W ell anCov k) ∧
    (∀ k, Real.exp (vars.tau' k) ≤ sys.tuNumTraceAN W ell k) ∧
    (∀ k, sys.tuDenTraceAN W ≤
      Real.exp (tp.ηTilde' k) * (vars.η' k - tp.ηTilde' k + 1)) ∧
    (∀ k, Real.exp (vars.alpha' k) ≤ sys.teDenTraceAN W ell anCov k)

/-- Definitional unfolding of `FeasibleP5`. -/
lemma feasibleP5_def (tp : TaylorPointAN N) (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (ell : Fin N → ℝ) (vars : ExpVarsAN N) :
    sys.FeasibleP5 tp anCov W ell vars ↔
      (∀ i, (W i).PosSemidef) ∧
        (∑ k, (W k).trace.re ≤ sys.pSat) ∧
        (∀ k, 0 ≤ ell k ∧ ell k ≤ 1) ∧
        (∀ k, vars.η' k + vars.q' k - vars.tau' k - vars.alpha' k ≤
          -sys.qTU k / Real.logb 2 (Real.exp 1)) ∧
        (∀ k, Real.exp (vars.s' k) ≤ sys.suNumTraceAN W ell k) ∧
        (∀ k, sys.suDenTraceAN W ell k ≤
          Real.exp (tp.μTilde' k) * (vars.μ' k - tp.μTilde' k + 1)) ∧
        (∀ k, sys.seNumTraceAN W ell anCov k ≤
          Real.exp (tp.qTilde' k) * (vars.q' k - tp.qTilde' k + 1)) ∧
        (∀ k, Real.exp (vars.v' k) ≤ sys.seDenTraceAN W ell anCov k) ∧
        (∀ k, Real.exp (vars.tau' k) ≤ sys.tuNumTraceAN W ell k) ∧
        (∀ k, sys.tuDenTraceAN W ≤
          Real.exp (tp.ηTilde' k) * (vars.η' k - tp.ηTilde' k + 1)) ∧
        (∀ k, Real.exp (vars.alpha' k) ≤ sys.teDenTraceAN W ell anCov k) := Iff.rfl

/-- Conservative inner-approximation theorem for $\mathcal{P}5$: every feasible point of
`FeasibleP5` (when $P_B \ge 0$) satisfies the trace-form terrestrial secrecy constraints and
yields `objP5 vars ≤ Real.log 2 * sys.sumSecrecyRateSU_an_trace W ell anCov` on the benchmark
sum secrecy rate. -/
theorem feasibleP5_sound_trace {tp : TaylorPointAN N}
    {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ} {ell : Fin N → ℝ} {vars : ExpVarsAN N}
    (hpBS : 0 ≤ sys.pBS) (hfeas : sys.FeasibleP5 tp anCov W ell vars) :
    objP5 vars ≤ Real.log 2 * sys.sumSecrecyRateSU_an_trace W ell anCov ∧
      ∀ k, sys.qTU k ≤ sys.secrecyRateTU_an_trace W ell anCov k := by
  rcases hfeas with ⟨hW, -, hell, htu_lin, hs, hμ, hq, hv, htau, hη, halpha⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hlogbe : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  constructor
  · rw [objP5_def, sumSecrecyRateSU_an_trace_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsuDen_pos : 0 < sys.suDenTraceAN W ell k :=
      lt_of_lt_of_le zero_lt_one (sys.suDenTraceAN_ge_one hW (hell k).1 hpBS)
    have hsuNum_pos : 0 < sys.suNumTraceAN W ell k :=
      lt_of_lt_of_le (Real.exp_pos _) (hs k)
    have hseDen_pos : 0 < sys.seDenTraceAN W ell anCov k :=
      lt_of_lt_of_le (Real.exp_pos _) (hv k)
    have hseNum_pos : 0 < sys.seNumTraceAN W ell anCov k :=
      lt_of_lt_of_le hseDen_pos (sys.seNumTraceAN_ge_seDenTraceAN hW k)
    have hs_le : vars.s' k ≤ Real.log (sys.suNumTraceAN W ell k) :=
      (Real.le_log_iff_exp_le hsuNum_pos).mpr (hs k)
    have hμ_ge : Real.log (sys.suDenTraceAN W ell k) ≤ vars.μ' k :=
      (Real.log_le_iff_le_exp hsuDen_pos).mpr
        ((hμ k).trans (exp_taylor_le_exp (vars.μ' k) (tp.μTilde' k)))
    have hq_ge : Real.log (sys.seNumTraceAN W ell anCov k) ≤ vars.q' k :=
      (Real.log_le_iff_le_exp hseNum_pos).mpr
        ((hq k).trans (exp_taylor_le_exp (vars.q' k) (tp.qTilde' k)))
    have hv_le : vars.v' k ≤ Real.log (sys.seDenTraceAN W ell anCov k) :=
      (Real.le_log_iff_exp_le hseDen_pos).mpr (hv k)
    have hrate :
        Real.log 2 * sys.secrecyRateSU_an_trace W ell anCov k =
          Real.log (sys.suNumTraceAN W ell k) - Real.log (sys.suDenTraceAN W ell k) -
            Real.log (sys.seNumTraceAN W ell anCov k) +
            Real.log (sys.seDenTraceAN W ell anCov k) := by
      rw [secrecyRateSU_an_trace_def, Real.logb, Real.logb,
        Real.log_div hsuNum_pos.ne' hsuDen_pos.ne',
        Real.log_div hseNum_pos.ne' hseDen_pos.ne']
      field_simp [hlog2_ne]
      ring
    linarith
  · intro k
    have htuDen_pos : 0 < sys.tuDenTraceAN W :=
      lt_of_lt_of_le zero_lt_one (sys.tuDenTraceAN_ge_one hW)
    have htuNum_pos : 0 < sys.tuNumTraceAN W ell k :=
      lt_of_lt_of_le (Real.exp_pos _) (htau k)
    have hteDen_pos : 0 < sys.teDenTraceAN W ell anCov k :=
      lt_of_lt_of_le (Real.exp_pos _) (halpha k)
    have hteNum_pos : 0 < sys.teNumTraceAN W ell anCov k :=
      lt_of_lt_of_le hteDen_pos (sys.teNumTraceAN_ge_teDenTraceAN (hell k).1 hpBS)
    have htau_le : vars.tau' k ≤ Real.log (sys.tuNumTraceAN W ell k) :=
      (Real.le_log_iff_exp_le htuNum_pos).mpr (htau k)
    have hη_ge : Real.log (sys.tuDenTraceAN W) ≤ vars.η' k :=
      (Real.log_le_iff_le_exp htuDen_pos).mpr
        ((hη k).trans (exp_taylor_le_exp (vars.η' k) (tp.ηTilde' k)))
    have hq_ge : Real.log (sys.teNumTraceAN W ell anCov k) ≤ vars.q' k := by
      rw [sys.teNumTraceAN_eq_seNumTraceAN W ell anCov k]
      exact (Real.log_le_iff_le_exp (by
          rw [← sys.teNumTraceAN_eq_seNumTraceAN]; exact hteNum_pos)).mpr
        ((hq k).trans (exp_taylor_le_exp (vars.q' k) (tp.qTilde' k)))
    have halpha_le : vars.alpha' k ≤ Real.log (sys.teDenTraceAN W ell anCov k) :=
      (Real.le_log_iff_exp_le hteDen_pos).mpr (halpha k)
    have hlin_k := htu_lin k
    rw [hlogbe, div_inv_eq_mul] at hlin_k
    have hlog_ineq :
        Real.log 2 * sys.qTU k ≤
          Real.log (sys.tuNumTraceAN W ell k) - Real.log (sys.tuDenTraceAN W) -
            (Real.log (sys.teNumTraceAN W ell anCov k) -
              Real.log (sys.teDenTraceAN W ell anCov k)) := by
      linarith
    have hrate :
        Real.log 2 * sys.secrecyRateTU_an_trace W ell anCov k =
          Real.log (sys.tuNumTraceAN W ell k) - Real.log (sys.tuDenTraceAN W) -
            (Real.log (sys.teNumTraceAN W ell anCov k) -
              Real.log (sys.teDenTraceAN W ell anCov k)) := by
      rw [secrecyRateTU_an_trace_def, Real.logb, Real.logb,
        Real.log_div htuNum_pos.ne' htuDen_pos.ne',
        Real.log_div hteNum_pos.ne' hteDen_pos.ne']
      field_simp [hlog2_ne]
    rw [← hrate] at hlog_ineq
    exact le_of_mul_le_mul_left hlog_ineq hlog2_pos

/-- Rank-one projection theorem from $\mathcal{P}5$ to $\mathcal{P}4$: any rank-one satellite
beamforming assignment $\mathbf{W}_i = \mathbf{w}_i\mathbf{w}_i^\dag$ feasible for $\mathcal{P}5$
with $\mathbf{\Lambda}_k = (\mathbf{O}_k\mathbf{v}_k)(\mathbf{O}_k\mathbf{v}_k)^\dag$ and
$P_B \ge 0$ yields a feasible solution $(\mathbf{w}, \ell)$ of $\mathcal{P}4$ whose primal
sum-secrecy objective satisfies `objP5 vars ≤ Real.log 2 * sys.objP4 w ell anVec`. -/
theorem feasibleP5_rankOne_feasibleP4 {tp : TaylorPointAN N}
    {w : Fin N → (Fin N → ℂ)} {ell : Fin N → ℝ} {anVec : Fin N → (Fin M → ℂ)}
    {vars : ExpVarsAN N} (hpBS : 0 ≤ sys.pBS)
    (hfeas : sys.FeasibleP5 tp (fun k ↦ anCovMat (anVec k))
      (fun i ↦ channelMat (w i)) ell vars) :
    sys.FeasibleP4 w ell anVec ∧ objP5 vars ≤ Real.log 2 * sys.objP4 w ell anVec := by
  obtain ⟨hobj, htu⟩ := sys.feasibleP5_sound_trace hpBS hfeas
  rcases hfeas with ⟨-, hpSat, hell, -⟩
  have hsu_eq :
      sys.objP4 w ell anVec =
        sys.sumSecrecyRateSU_an_trace (fun i ↦ channelMat (w i)) ell
          (fun j ↦ anCovMat (anVec j)) := by
    rw [objP4_def, sumSecrecyRateSU_an_trace_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sys.secrecyRateSU_an_vec_eq_trace w anVec (hell k).1 (hell k).2 hpBS
  refine ⟨⟨fun k ↦ ?_, ?_, hell⟩, hsu_eq ▸ hobj⟩
  · rw [sys.secrecyRateTU_an_vec_eq_trace w anVec (hell k).2 hpBS]
    exact htu k
  · simpa only [traceRe_channelMat_self] using hpSat

/-- Successive convex approximation update theorem: updating the Taylor operating point to
`sys.exactTaylorPointAN W ell anCov` and the auxiliary variables to
`sys.exactExpVarsAN W ell anCov` preserves feasibility for $\mathcal{P}5$ and monotonically
improves the objective `objP5`. -/
theorem sca_step_feasibleP5_and_monotone {tp : TaylorPointAN N}
    {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ} {ell : Fin N → ℝ} {vars : ExpVarsAN N}
    (hpBS : 0 ≤ sys.pBS) (hfeas : sys.FeasibleP5 tp anCov W ell vars) :
    sys.FeasibleP5 (sys.exactTaylorPointAN W ell anCov) anCov W ell
        (sys.exactExpVarsAN W ell anCov) ∧
      objP5 vars ≤ objP5 (sys.exactExpVarsAN W ell anCov) := by
  obtain ⟨hobj_bound, htu_rate⟩ := sys.feasibleP5_sound_trace hpBS hfeas
  rcases hfeas with ⟨hW, hpSat, hell, -, hs, -, -, hv, htau, -, halpha⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hsuDen_pos : ∀ k, 0 < sys.suDenTraceAN W ell k := fun k ↦
    lt_of_lt_of_le zero_lt_one (sys.suDenTraceAN_ge_one hW (hell k).1 hpBS)
  have hsuNum_pos : ∀ k, 0 < sys.suNumTraceAN W ell k := fun k ↦
    lt_of_lt_of_le (Real.exp_pos _) (hs k)
  have hseDen_pos : ∀ k, 0 < sys.seDenTraceAN W ell anCov k := fun k ↦
    lt_of_lt_of_le (Real.exp_pos _) (hv k)
  have hseNum_pos : ∀ k, 0 < sys.seNumTraceAN W ell anCov k := fun k ↦
    lt_of_lt_of_le (hseDen_pos k) (sys.seNumTraceAN_ge_seDenTraceAN hW k)
  have htuDen_pos : 0 < sys.tuDenTraceAN W :=
    lt_of_lt_of_le zero_lt_one (sys.tuDenTraceAN_ge_one hW)
  have htuNum_pos : ∀ k, 0 < sys.tuNumTraceAN W ell k := fun k ↦
    lt_of_lt_of_le (Real.exp_pos _) (htau k)
  have hteDen_pos : ∀ k, 0 < sys.teDenTraceAN W ell anCov k := fun k ↦
    lt_of_lt_of_le (Real.exp_pos _) (halpha k)
  have hexact_obj :
      objP5 (sys.exactExpVarsAN W ell anCov) =
        Real.log 2 * sys.sumSecrecyRateSU_an_trace W ell anCov := by
    rw [objP5_def, sumSecrecyRateSU_an_trace_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [exactExpVarsAN_def, secrecyRateSU_an_trace_def, Real.logb,
      Real.log_div (hsuNum_pos k).ne' (hsuDen_pos k).ne',
      Real.log_div (hseNum_pos k).ne' (hseDen_pos k).ne']
    field_simp [hlog2_ne]
    ring
  refine ⟨⟨hW, hpSat, hell, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hexact_obj ▸ hobj_bound⟩
  · intro k
    have hk := mul_le_mul_of_nonneg_left (htu_rate k) hlog2_pos.le
    have hteNum_pos : 0 < sys.teNumTraceAN W ell anCov k := by
      rw [sys.teNumTraceAN_eq_seNumTraceAN]
      exact hseNum_pos k
    have hlogbe : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
      rw [Real.logb, Real.log_exp, one_div]
    rw [hlogbe, div_inv_eq_mul]
    simp only [exactExpVarsAN_def]
    rw [← sys.teNumTraceAN_eq_seNumTraceAN W ell anCov k]
    have hrate :
        Real.log 2 * sys.secrecyRateTU_an_trace W ell anCov k =
          Real.log (sys.tuNumTraceAN W ell k) - Real.log (sys.tuDenTraceAN W) -
            (Real.log (sys.teNumTraceAN W ell anCov k) -
              Real.log (sys.teDenTraceAN W ell anCov k)) := by
      rw [secrecyRateTU_an_trace_def, Real.logb, Real.logb,
        Real.log_div (htuNum_pos k).ne' htuDen_pos.ne',
        Real.log_div hteNum_pos.ne' (hteDen_pos k).ne']
      field_simp [hlog2_ne]
    linarith
  · intro k
    simp only [exactExpVarsAN_def, Real.exp_log (hsuNum_pos k), le_refl]
  · intro k
    simp only [exactExpVarsAN_def, exactTaylorPointAN_def, sub_self, zero_add, mul_one,
      Real.exp_log (hsuDen_pos k), le_refl]
  · intro k
    simp only [exactExpVarsAN_def, exactTaylorPointAN_def, sub_self, zero_add, mul_one,
      Real.exp_log (hseNum_pos k), le_refl]
  · intro k
    simp only [exactExpVarsAN_def, Real.exp_log (hseDen_pos k), le_refl]
  · intro k
    simp only [exactExpVarsAN_def, Real.exp_log (htuNum_pos k), le_refl]
  · intro k
    simp only [exactExpVarsAN_def, exactTaylorPointAN_def, sub_self, zero_add, mul_one,
      Real.exp_log htuDen_pos, le_refl]
  · intro k
    simp only [exactExpVarsAN_def, Real.exp_log (hteDen_pos k), le_refl]

private lemma suNumTraceAN_combo {W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {ell₁ ell₂ : Fin N → ℝ} {a b : ℝ} (hab : a + b = 1) (k : Fin N) :
    sys.suNumTraceAN (a • W₁ + b • W₂) (a • ell₁ + b • ell₂) k =
      a * sys.suNumTraceAN W₁ ell₁ k + b * sys.suNumTraceAN W₂ ell₂ k := by
  simp only [suNumTraceAN_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma suDenTraceAN_combo {W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {ell₁ ell₂ : Fin N → ℝ} {a b : ℝ} (hab : a + b = 1) (k : Fin N) :
    sys.suDenTraceAN (a • W₁ + b • W₂) (a • ell₁ + b • ell₂) k =
      a * sys.suDenTraceAN W₁ ell₁ k + b * sys.suDenTraceAN W₂ ell₂ k := by
  simp only [suDenTraceAN_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma anLeakageEve_combo {ell₁ ell₂ : Fin N → ℝ}
    {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ} {a b : ℝ} (hab : a + b = 1) (k : Fin N) :
    sys.anLeakageEve (a • ell₁ + b • ell₂) anCov k =
      a * sys.anLeakageEve ell₁ anCov k + b * sys.anLeakageEve ell₂ anCov k := by
  simp only [anLeakageEve_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (sys.pBS * traceRe (sys.matGE k) (anCov k)) * hab.symm

private lemma seNumTraceAN_combo {W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {ell₁ ell₂ : Fin N → ℝ} {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {a b : ℝ} (hab : a + b = 1) (k : Fin N) :
    sys.seNumTraceAN (a • W₁ + b • W₂) (a • ell₁ + b • ell₂) anCov k =
      a * sys.seNumTraceAN W₁ ell₁ anCov k + b * sys.seNumTraceAN W₂ ell₂ anCov k := by
  simp only [seNumTraceAN_def, sys.anLeakageEve_combo hab k, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, traceRe_add_right, traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma seDenTraceAN_combo {W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {ell₁ ell₂ : Fin N → ℝ} {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {a b : ℝ} (hab : a + b = 1) (k : Fin N) :
    sys.seDenTraceAN (a • W₁ + b • W₂) (a • ell₁ + b • ell₂) anCov k =
      a * sys.seDenTraceAN W₁ ell₁ anCov k + b * sys.seDenTraceAN W₂ ell₂ anCov k := by
  simp only [seDenTraceAN_def, sys.anLeakageEve_combo hab k, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, traceRe_add_right, traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma tuNumTraceAN_combo {W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {ell₁ ell₂ : Fin N → ℝ} {a b : ℝ} (hab : a + b = 1) (k : Fin N) :
    sys.tuNumTraceAN (a • W₁ + b • W₂) (a • ell₁ + b • ell₂) k =
      a * sys.tuNumTraceAN W₁ ell₁ k + b * sys.tuNumTraceAN W₂ ell₂ k := by
  simp only [tuNumTraceAN_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma tuDenTraceAN_combo {W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {a b : ℝ} (hab : a + b = 1) :
    sys.tuDenTraceAN (a • W₁ + b • W₂) =
      a * sys.tuDenTraceAN W₁ + b * sys.tuDenTraceAN W₂ := by
  simp only [tuDenTraceAN_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma teDenTraceAN_combo {W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {ell₁ ell₂ : Fin N → ℝ} {anCov : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {a b : ℝ} (hab : a + b = 1) (k : Fin N) :
    sys.teDenTraceAN (a • W₁ + b • W₂) (a • ell₁ + b • ell₂) anCov k =
      a * sys.teDenTraceAN W₁ ell₁ anCov k + b * sys.teDenTraceAN W₂ ell₂ anCov k := by
  simp only [teDenTraceAN_def, sys.anLeakageEve_combo hab k, Pi.add_apply, Pi.smul_apply,
    traceRe_add_right, traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

/-- The feasible set of the SDR-SCA benchmark subproblem $\mathcal{P}5$ is convex jointly in the
satellite covariance matrices, base-station power-allocation vector, and exponential auxiliary
variables. -/
theorem convex_feasibleP5 (tp : TaylorPointAN N)
    (anCov : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    Convex ℝ {x : (Fin N → Matrix (Fin N) (Fin N) ℂ) × (Fin N → ℝ) × ExpVarsAN N |
      sys.FeasibleP5 tp anCov x.1 x.2.1 x.2.2} := by
  intro ⟨W₁, ell₁, v₁⟩ hx₁ ⟨W₂, ell₂, v₂⟩ hx₂ a b ha hb hab
  rcases hx₁ with ⟨hW₁, hpSat₁, hell₁, htu₁, hs₁, hμ₁, hq₁, hv₁, htau₁, hη₁, halpha₁⟩
  rcases hx₂ with ⟨hW₂, hpSat₂, hell₂, htu₂, hs₂, hμ₂, hq₂, hv₂, htau₂, hη₂, halpha₂⟩
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Pi.add_apply, Pi.smul_apply] using
      (posSemidef_real_smul (hW₁ i) ha).add (posSemidef_real_smul (hW₂ i) hb)
  · have htr : ∑ k, ((a • W₁ + b • W₂) k).trace.re =
        a * (∑ k, (W₁ k).trace.re) + b * (∑ k, (W₂ k).trace.re) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.trace_add, Matrix.trace_smul]
    calc
      ∑ k, ((a • W₁ + b • W₂) k).trace.re
        = a * (∑ k, (W₁ k).trace.re) + b * (∑ k, (W₂ k).trace.re) := htr
      _ ≤ a * sys.pSat + b * sys.pSat := add_le_add (mul_le_mul_of_nonneg_left hpSat₁ ha)
            (mul_le_mul_of_nonneg_left hpSat₂ hb)
      _ = sys.pSat := by linear_combination sys.pSat * hab
  · intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hell₁ k).1) (mul_nonneg hb (hell₂ k).1),
      calc
        a * ell₁ k + b * ell₂ k ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hell₁ k).2 ha)
            (mul_le_mul_of_nonneg_left (hell₂ k).2 hb)
        _ = 1 := by linear_combination hab⟩
  · intro k
    simp only [ExpVarsAN.add_η', ExpVarsAN.add_q', ExpVarsAN.add_tau', ExpVarsAN.add_alpha',
      ExpVarsAN.smul_η', ExpVarsAN.smul_q', ExpVarsAN.smul_tau', ExpVarsAN.smul_alpha',
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (htu₁ k) ha
    have h₂ := mul_le_mul_of_nonneg_left (htu₂ k) hb
    have hsum : a * (-sys.qTU k / Real.logb 2 (Real.exp 1)) +
        b * (-sys.qTU k / Real.logb 2 (Real.exp 1)) =
        -sys.qTU k / Real.logb 2 (Real.exp 1) := by
      linear_combination (-sys.qTU k / Real.logb 2 (Real.exp 1)) * hab
    linarith
  · intro k
    rw [sys.suNumTraceAN_combo hab k]
    calc
      Real.exp ((a • v₁ + b • v₂).s' k)
        = Real.exp (a * v₁.s' k + b * v₂.s' k) := rfl
      _ ≤ a * Real.exp (v₁.s' k) + b * Real.exp (v₂.s' k) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      _ ≤ a * sys.suNumTraceAN W₁ ell₁ k + b * sys.suNumTraceAN W₂ ell₂ k :=
          add_le_add (mul_le_mul_of_nonneg_left (hs₁ k) ha)
            (mul_le_mul_of_nonneg_left (hs₂ k) hb)
  · intro k
    rw [sys.suDenTraceAN_combo hab k]
    simp only [ExpVarsAN.add_μ', ExpVarsAN.smul_μ', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hμ₁ k) ha
    have h₂ := mul_le_mul_of_nonneg_left (hμ₂ k) hb
    have hrhs :
        a * (Real.exp (tp.μTilde' k) * (v₁.μ' k - tp.μTilde' k + 1)) +
          b * (Real.exp (tp.μTilde' k) * (v₂.μ' k - tp.μTilde' k + 1)) =
        Real.exp (tp.μTilde' k) * (a * v₁.μ' k + b * v₂.μ' k - tp.μTilde' k + 1) := by
      linear_combination Real.exp (tp.μTilde' k) * (1 - tp.μTilde' k) * hab
    linarith
  · intro k
    rw [sys.seNumTraceAN_combo hab k]
    simp only [ExpVarsAN.add_q', ExpVarsAN.smul_q', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hq₁ k) ha
    have h₂ := mul_le_mul_of_nonneg_left (hq₂ k) hb
    have hrhs :
        a * (Real.exp (tp.qTilde' k) * (v₁.q' k - tp.qTilde' k + 1)) +
          b * (Real.exp (tp.qTilde' k) * (v₂.q' k - tp.qTilde' k + 1)) =
        Real.exp (tp.qTilde' k) * (a * v₁.q' k + b * v₂.q' k - tp.qTilde' k + 1) := by
      linear_combination Real.exp (tp.qTilde' k) * (1 - tp.qTilde' k) * hab
    linarith
  · intro k
    rw [sys.seDenTraceAN_combo hab k]
    calc
      Real.exp ((a • v₁ + b • v₂).v' k)
        = Real.exp (a * v₁.v' k + b * v₂.v' k) := rfl
      _ ≤ a * Real.exp (v₁.v' k) + b * Real.exp (v₂.v' k) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      _ ≤ a * sys.seDenTraceAN W₁ ell₁ anCov k + b * sys.seDenTraceAN W₂ ell₂ anCov k :=
          add_le_add (mul_le_mul_of_nonneg_left (hv₁ k) ha)
            (mul_le_mul_of_nonneg_left (hv₂ k) hb)
  · intro k
    rw [sys.tuNumTraceAN_combo hab k]
    calc
      Real.exp ((a • v₁ + b • v₂).tau' k)
        = Real.exp (a * v₁.tau' k + b * v₂.tau' k) := rfl
      _ ≤ a * Real.exp (v₁.tau' k) + b * Real.exp (v₂.tau' k) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      _ ≤ a * sys.tuNumTraceAN W₁ ell₁ k + b * sys.tuNumTraceAN W₂ ell₂ k :=
          add_le_add (mul_le_mul_of_nonneg_left (htau₁ k) ha)
            (mul_le_mul_of_nonneg_left (htau₂ k) hb)
  · intro k
    rw [sys.tuDenTraceAN_combo hab]
    simp only [ExpVarsAN.add_η', ExpVarsAN.smul_η', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hη₁ k) ha
    have h₂ := mul_le_mul_of_nonneg_left (hη₂ k) hb
    have hrhs :
        a * (Real.exp (tp.ηTilde' k) * (v₁.η' k - tp.ηTilde' k + 1)) +
          b * (Real.exp (tp.ηTilde' k) * (v₂.η' k - tp.ηTilde' k + 1)) =
        Real.exp (tp.ηTilde' k) * (a * v₁.η' k + b * v₂.η' k - tp.ηTilde' k + 1) := by
      linear_combination Real.exp (tp.ηTilde' k) * (1 - tp.ηTilde' k) * hab
    linarith
  · intro k
    rw [sys.teDenTraceAN_combo hab k]
    calc
      Real.exp ((a • v₁ + b • v₂).alpha' k)
        = Real.exp (a * v₁.alpha' k + b * v₂.alpha' k) := rfl
      _ ≤ a * Real.exp (v₁.alpha' k) + b * Real.exp (v₂.alpha' k) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      _ ≤ a * sys.teDenTraceAN W₁ ell₁ anCov k + b * sys.teDenTraceAN W₂ ell₂ anCov k :=
          add_le_add (mul_le_mul_of_nonneg_left (halpha₁ k) ha)
            (mul_le_mul_of_nonneg_left (halpha₂ k) hb)

end SatTerrSystem

end Papers.arxiv_2206_02407

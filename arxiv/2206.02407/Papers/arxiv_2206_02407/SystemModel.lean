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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integrated Satellite-Terrestrial System Model and Secrecy Problem P1

This module formalizes the physical channel models, rank-one outer-product channel and
beamforming covariance matrices, signal-to-interference-plus-noise ratios (SINRs), secrecy
rates, and non-convex sum-secrecy-rate maximization problem $\mathcal{P}1$ for integrated
satellite-terrestrial downlink communications.

## Main declarations

- `fspl`, `terrestrialPathLoss`, `csiPerturbation_bound`: Free-space path loss, terrestrial
  path loss, and norm-bounded eavesdropper channel estimation error inequality.
- `channelMat`, `traceRe`, `traceRe_channelMat`, `traceRe_nonneg`: Rank-one Hermitian positive
  semidefinite outer-product matrices $\mathbf{h}\mathbf{h}^\dag$ and the quadratic-trace
  identity $\lvert \mathbf{h}^\dag \mathbf{w} \rvert^2 =
  \mathrm{Re}\,\mathrm{Tr}((\mathbf{h}\mathbf{h}^\dag)(\mathbf{w}\mathbf{w}^\dag))$.
- `SatTerrSystem`: Parameter record holding the satellite and terrestrial channel vectors,
  terrestrial secrecy thresholds $Q_{tu,k}$, and power budgets $P_S, P_B$.
- `sinrSU_vec`, `sinrTU_vec`, `sinrSE_vec`, `sinrTE_vec`: Vector-form SINRs for satellite
  users, terrestrial users, and the eavesdropper under normalized unit noise power.
- `secrecyRateSU_posPart`, `secrecyRateTU_posPart`, `secrecyRateSU_trace`,
  `secrecyRateTU_trace`, `sumSecrecyRateSU_trace_eq_logb_prod`: Secrecy rates and the
  logarithmic product identity for the satellite sum secrecy rate.
- `FeasibleP1`, `objP1`: Feasibility predicate and objective functional for problem $\mathcal{P}1$.

## Source correspondence

- `zsyin_Sub1.tex` (`arXiv:2206.02407v1`), Section III-A
  (eqs. (1)–(3) and CSI error bound), Section III-B (eqs. (7)–(15) and problem $\mathcal{P}1$ in
  eqs. (16a)–(16d)).
-/

@[expose] public section

namespace Papers.arxiv_2206_02407

open scoped BigOperators Matrix ComplexOrder

/-! ### Physical Channel Models and CSI Error Bound (Section III-A) -/

/-- Free-space path loss $C_L = (\lambda / (4\pi))^2 / (d^2 + h^2)$ for a satellite at altitude
$h$, beam-center offset $d$, and carrier wavelength $\lambda$. -/
noncomputable def fspl (wavelength beamDist satHeight : ℝ) : ℝ :=
  (wavelength / (4 * Real.pi)) ^ 2 / (beamDist ^ 2 + satHeight ^ 2)

lemma fspl_def (wavelength beamDist satHeight : ℝ) :
    fspl wavelength beamDist satHeight =
      (wavelength / (4 * Real.pi)) ^ 2 / (beamDist ^ 2 + satHeight ^ 2) := rfl

lemma fspl_pos {wavelength beamDist satHeight : ℝ}
    (hw : wavelength ≠ 0) (hh : 0 < satHeight) :
    0 < fspl wavelength beamDist satHeight := by
  rw [fspl_def]
  refine div_pos (sq_pos_of_ne_zero ?_) (by positivity)
  exact div_ne_zero hw (mul_ne_zero four_ne_zero Real.pi_ne_zero)

/-- Terrestrial large-scale path loss $\alpha = C_0 r^{-4}$ at distance $r$ with reference gain
$C_0$ at $1\,\mathrm{m}$. -/
noncomputable def terrestrialPathLoss (refGain dist : ℝ) : ℝ :=
  refGain * dist ^ (-4 : ℝ)

lemma terrestrialPathLoss_def (refGain dist : ℝ) :
    terrestrialPathLoss refGain dist = refGain * dist ^ (-4 : ℝ) := rfl

lemma terrestrialPathLoss_pos {refGain dist : ℝ} (hc : 0 < refGain) (hr : 0 < dist) :
    0 < terrestrialPathLoss refGain dist := by
  rw [terrestrialPathLoss_def]
  exact mul_pos hc (Real.rpow_pos_of_pos hr _)

/-- Euclidean $\ell^2$ norm $\lVert x \rVert_2 = \sqrt{\sum_i \lVert x_i \rVert^2}$ on
`n → ℂ`. -/
noncomputable def vecNorm {n : Type*} [Fintype n] (x : n → ℂ) : ℝ :=
  Real.sqrt (∑ i, Complex.normSq (x i))

lemma vecNorm_def {n : Type*} [Fintype n] (x : n → ℂ) :
    vecNorm x = Real.sqrt (∑ i, Complex.normSq (x i)) := rfl

lemma vecNorm_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {n : Type*} [Fintype n] (x : n → ℂ) :
    vecNorm x ^ 2 = ∑ i, Complex.normSq (x i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

@[simp]
lemma vecNorm_zero {n : Type*} [Fintype n] : vecNorm (0 : n → ℂ) = 0 := by
  simp [vecNorm]

lemma vecNorm_eq_zero_iff {n : Type*} [Fintype n] (x : n → ℂ) :
    vecNorm x = 0 ↔ x = 0 := by
  rw [vecNorm, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)]
  simp [funext_iff]

lemma norm_star_dotProduct_le {n : Type*} [Fintype n] (a b : n → ℂ) :
    ‖star a ⬝ᵥ b‖ ≤ vecNorm a * vecNorm b := by
  let u : EuclideanSpace ℂ n := WithLp.toLp 2 a
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 b
  have hinner : @inner ℂ _ _ u v = star a ⬝ᵥ b := by
    simp [u, v, PiLp.inner_apply, dotProduct, mul_comm]
  have hnu : ‖u‖ = vecNorm a := by
    rw [EuclideanSpace.norm_eq, vecNorm]
    simp [u, Complex.normSq_eq_norm_sq]
  have hnv : ‖v‖ = vecNorm b := by
    rw [EuclideanSpace.norm_eq, vecNorm]
    simp [v, Complex.normSq_eq_norm_sq]
  rw [← hinner, ← hnu, ← hnv]
  exact norm_inner_le_norm u v

/-- Norm-bounded CSI perturbation bound for the wiretap channel $\mathbf{h}_e = \hat{\mathbf{h}}_e
+ \Delta\mathbf{h}_e$ with $\lVert \Delta\mathbf{h}_e \rVert_2 \le \Delta$. -/
theorem csiPerturbation_bound {n : Type*} [Fintype n]
    (hHat deltaH w : n → ℂ) {delta : ℝ} (hdelta : vecNorm deltaH ≤ delta) :
    ‖star (hHat + deltaH) ⬝ᵥ w‖ ≤ ‖star hHat ⬝ᵥ w‖ + delta * vecNorm w := by
  have hsplit : star (hHat + deltaH) ⬝ᵥ w = star hHat ⬝ᵥ w + star deltaH ⬝ᵥ w := by
    simp [star_add, add_dotProduct]
  calc
    ‖star (hHat + deltaH) ⬝ᵥ w‖
      ≤ ‖star hHat ⬝ᵥ w‖ + ‖star deltaH ⬝ᵥ w‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖star hHat ⬝ᵥ w‖ + vecNorm deltaH * vecNorm w := by
      gcongr; exact norm_star_dotProduct_le deltaH w
    _ ≤ ‖star hHat ⬝ᵥ w‖ + delta * vecNorm w := by
      gcongr; exact vecNorm_nonneg w

/-! ### Rank-One Channel/Beamforming Covariance Matrices and Trace Identities -/

/-- Outer-product Hermitian covariance matrix $\mathbf{h}\mathbf{h}^\dag$ for a complex vector
$\mathbf{h} : n \to \mathbb{C}$. -/
def channelMat {n : Type*} (h : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec h (star h)

lemma channelMat_def {n : Type*} (h : n → ℂ) :
    channelMat h = Matrix.vecMulVec h (star h) := rfl

@[simp]
lemma channelMat_apply {n : Type*} (h : n → ℂ) (i j : n) :
    channelMat h i j = h i * star (h j) := rfl

lemma channelMat_isHermitian {n : Type*} (h : n → ℂ) :
    (channelMat h).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

lemma channelMat_posSemidef {n : Type*} [Finite n] (h : n → ℂ) :
    (channelMat h).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star h

lemma channelMat_rank_le_one {n : Type*} [Fintype n] (h : n → ℂ) :
    (channelMat h).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le h (star h)

lemma channelMat_rank_eq_one {n : Type*} [Fintype n] {h : n → ℂ} (hh : h ≠ 0) :
    (channelMat h).rank = 1 := by
  apply le_antisymm (channelMat_rank_le_one h)
  rw [Nat.one_le_iff_ne_zero]
  intro hzero
  have hmul : channelMat h *ᵥ h = 0 := by
    have : LinearMap.range (channelMat h).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hzero
    have hmem : channelMat h *ᵥ h ∈ LinearMap.range (channelMat h).mulVecLin := ⟨h, rfl⟩
    rw [this, Submodule.mem_bot] at hmem
    exact hmem
  have hdot : star h ⬝ᵥ (channelMat h *ᵥ h) = 0 := by rw [hmul, dotProduct_zero]
  have hsum : ∑ i, Complex.normSq (h i) = 0 := by
    have h1 : star h ⬝ᵥ (channelMat h *ᵥ h) =
        (∑ x, star (h x) * h x) * (∑ y, star (h y) * h y) := by
      simp only [dotProduct, Matrix.mulVec, channelMat_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have hself : ∑ i, star (h i) * h i = ((∑ i, Complex.normSq (h i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hsq_c : ((∑ i, Complex.normSq (h i) : ℝ) : ℂ) *
        ((∑ i, Complex.normSq (h i) : ℝ) : ℂ) = 0 := by
      rw [← hself, ← h1]
      exact hdot
    have hsq : (∑ i, Complex.normSq (h i)) * (∑ i, Complex.normSq (h i)) = 0 := by
      exact_mod_cast hsq_c
    exact mul_self_eq_zero.mp hsq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)] at hsum
  apply hh
  ext i
  exact Complex.normSq_eq_zero.mp (hsum i (Finset.mem_univ i))

/-- Real part of the matrix trace $\mathrm{Re}\,\mathrm{Tr}(AB)$. -/
def traceRe {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : ℝ :=
  (A * B).trace.re

lemma traceRe_def {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    traceRe A B = (A * B).trace.re := rfl

lemma traceRe_comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    traceRe A B = traceRe B A := by
  rw [traceRe_def, traceRe_def, Matrix.trace_mul_comm]

lemma traceRe_add_left {n : Type*} [Fintype n] (A₁ A₂ B : Matrix n n ℂ) :
    traceRe (A₁ + A₂) B = traceRe A₁ B + traceRe A₂ B := by
  simp [traceRe_def, add_mul]

lemma traceRe_add_right {n : Type*} [Fintype n] (A B₁ B₂ : Matrix n n ℂ) :
    traceRe A (B₁ + B₂) = traceRe A B₁ + traceRe A B₂ := by
  simp [traceRe_def, mul_add]

lemma traceRe_smul_left {n : Type*} [Fintype n] (c : ℝ) (A B : Matrix n n ℂ) :
    traceRe (c • A) B = c * traceRe A B := by
  simp [traceRe_def, Matrix.smul_mul]

lemma traceRe_smul_right {n : Type*} [Fintype n] (c : ℝ) (A B : Matrix n n ℂ) :
    traceRe A (c • B) = c * traceRe A B := by
  simp [traceRe_def, Matrix.mul_smul]

lemma traceRe_channelMat_mul {n : Type*} [Fintype n] (h : n → ℂ) (B : Matrix n n ℂ) :
    traceRe (channelMat h) B = (star h ⬝ᵥ (B *ᵥ h)).re := by
  simp only [traceRe_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, channelMat_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic-trace identity
$\mathrm{Re}\,\mathrm{Tr}((\mathbf{h}\mathbf{h}^\dag)(\mathbf{w}\mathbf{w}^\dag)) =
\lvert \mathbf{h}^\dag \mathbf{w} \rvert^2$. -/
theorem traceRe_channelMat {n : Type*} [Fintype n] (h w : n → ℂ) :
    traceRe (channelMat h) (channelMat w) = Complex.normSq (star h ⬝ᵥ w) := by
  rw [traceRe_channelMat_mul]
  have hmul : star h ⬝ᵥ (channelMat w *ᵥ h) =
      (star h ⬝ᵥ w) * star (star h ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, channelMat_apply, star_sum, star_mul,
      Pi.star_apply, star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma traceRe_channelMat_self {n : Type*} [Fintype n] (h : n → ℂ) :
    (channelMat h).trace.re = vecNorm h ^ 2 := by
  rw [vecNorm_sq]
  simp only [Matrix.trace, Matrix.diag, channelMat_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- For two positive semidefinite matrices $A, B \succeq 0$,
$\mathrm{Re}\,\mathrm{Tr}(AB) \ge 0$. -/
theorem traceRe_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ traceRe A B := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  obtain ⟨X, -, -, hX⟩ :=
    Matrix.posSemidef_iff_exists_isLowerTriangular_conjTranspose_mul_self.mp
      (hA.submatrix e.symm)
  obtain ⟨Y, -, -, hY⟩ :=
    Matrix.posSemidef_iff_exists_isLowerTriangular_conjTranspose_mul_self.mp
      (hB.submatrix e.symm)
  have htr_sub : (A * B).trace =
      ((A.submatrix e.symm e.symm) * (B.submatrix e.symm e.symm)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
    refine (Equiv.sum_comp e.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Equiv.sum_comp e.symm _).symm
  have hcyc : (A * B).trace = ((Y * Xᴴ)ᴴ * (Y * Xᴴ)).trace := by
    rw [htr_sub, hX, hY, Matrix.mul_assoc, Matrix.trace_mul_comm Xᴴ]
    simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]
  rw [traceRe_def, hcyc]
  have hpsd : ((Y * Xᴴ)ᴴ * (Y * Xᴴ)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

/-! ### Integrated Satellite-Terrestrial System and SINRs (Section III-B) -/

/-- System parameters for an $N$-beam satellite network sharing spectrum with $N$ terrestrial
base stations, each equipped with $M$ transmit antennas. -/
structure SatTerrSystem (N M : ℕ) where
  /-- Satellite-to-SU channel vectors $\mathbf{h}_{su,k} \in \mathbb{C}^N$. -/
  hSU : Fin N → (Fin N → ℂ)
  /-- Satellite-to-TU channel vectors $\mathbf{h}_{tu,k} \in \mathbb{C}^N$. -/
  hTU : Fin N → (Fin N → ℂ)
  /-- Estimated satellite-to-Eve channel vectors $\hat{\mathbf{h}}_{e,k} \in \mathbb{C}^N$. -/
  hE : Fin N → (Fin N → ℂ)
  /-- BS-to-SU channel vectors $\mathbf{g}_{su,k} \in \mathbb{C}^M$. -/
  gSU : Fin N → (Fin M → ℂ)
  /-- BS-to-TU channel vectors $\mathbf{g}_{tu,k} \in \mathbb{C}^M$. -/
  gTU : Fin N → (Fin M → ℂ)
  /-- Estimated BS-to-Eve channel vectors $\hat{\mathbf{g}}_{e,k} \in \mathbb{C}^M$. -/
  gE : Fin N → (Fin M → ℂ)
  /-- Minimum secrecy rate thresholds $Q_{tu,k}$ required by terrestrial users. -/
  qTU : Fin N → ℝ
  /-- Total satellite transmit power budget $P_S$. -/
  pSat : ℝ
  /-- Per-BS transmit power budget $P_B$. -/
  pBS : ℝ

namespace SatTerrSystem

variable {N M : ℕ} (sys : SatTerrSystem N M)

/-- Rank-one satellite-to-SU channel covariance matrix $\mathbf{H}_{su,i}$. -/
def matHSU (i : Fin N) : Matrix (Fin N) (Fin N) ℂ := channelMat (sys.hSU i)

/-- Rank-one satellite-to-TU channel covariance matrix $\mathbf{H}_{tu,i}$. -/
def matHTU (i : Fin N) : Matrix (Fin N) (Fin N) ℂ := channelMat (sys.hTU i)

/-- Rank-one satellite-to-Eve channel covariance matrix $\mathbf{H}_{e,i}$. -/
def matHE (i : Fin N) : Matrix (Fin N) (Fin N) ℂ := channelMat (sys.hE i)

/-- Rank-one BS-to-SU channel covariance matrix $\mathbf{G}_{su,k}$. -/
def matGSU (k : Fin N) : Matrix (Fin M) (Fin M) ℂ := channelMat (sys.gSU k)

/-- Rank-one BS-to-TU channel covariance matrix $\mathbf{G}_{tu,k}$. -/
def matGTU (k : Fin N) : Matrix (Fin M) (Fin M) ℂ := channelMat (sys.gTU k)

/-- Rank-one BS-to-Eve channel covariance matrix $\mathbf{G}_{e,k}$. -/
def matGE (k : Fin N) : Matrix (Fin M) (Fin M) ℂ := channelMat (sys.gE k)

lemma matHSU_def (i : Fin N) : sys.matHSU i = channelMat (sys.hSU i) := rfl
lemma matHTU_def (i : Fin N) : sys.matHTU i = channelMat (sys.hTU i) := rfl
lemma matHE_def (i : Fin N) : sys.matHE i = channelMat (sys.hE i) := rfl
lemma matGSU_def (k : Fin N) : sys.matGSU k = channelMat (sys.gSU k) := rfl
lemma matGTU_def (k : Fin N) : sys.matGTU k = channelMat (sys.gTU k) := rfl
lemma matGE_def (k : Fin N) : sys.matGE k = channelMat (sys.gE k) := rfl

lemma matHSU_posSemidef (i : Fin N) : (sys.matHSU i).PosSemidef :=
  channelMat_posSemidef _

lemma matHTU_posSemidef (i : Fin N) : (sys.matHTU i).PosSemidef :=
  channelMat_posSemidef _

lemma matHE_posSemidef (i : Fin N) : (sys.matHE i).PosSemidef :=
  channelMat_posSemidef _

lemma matGSU_posSemidef (k : Fin N) : (sys.matGSU k).PosSemidef :=
  channelMat_posSemidef _

lemma matGTU_posSemidef (k : Fin N) : (sys.matGTU k).PosSemidef :=
  channelMat_posSemidef _

lemma matGE_posSemidef (k : Fin N) : (sys.matGE k).PosSemidef :=
  channelMat_posSemidef _

/-! #### Vector-Form SINRs (eqs. (7)–(10) with unit normalized noise) -/

/-- Received SINR $\gamma_{su,k}$ of $\mathrm{SU}_k$ in eq. (7). -/
noncomputable def sinrSU_vec
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) /
    ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i)) +
      Complex.normSq (star (sys.gSU k) ⬝ᵥ f k) + 1)

/-- Received SINR $\gamma_{tu,k}$ of $\mathrm{TU}_k$ in eq. (8). -/
noncomputable def sinrTU_vec
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  Complex.normSq (star (sys.gTU k) ⬝ᵥ f k) /
    ((∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i)) + 1)

/-- Eavesdropper SINR $\gamma_{se,k}$ when wiretapping $\mathrm{SU}_k$ in eq. (9). -/
noncomputable def sinrSE_vec
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  Complex.normSq (star (sys.hE k) ⬝ᵥ w k) /
    ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
      Complex.normSq (star (sys.gE k) ⬝ᵥ f k) + 1)

/-- Eavesdropper SINR $\gamma_{te,k}$ when wiretapping $\mathrm{TU}_k$ in eq. (10). -/
noncomputable def sinrTE_vec
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  Complex.normSq (star (sys.gE k) ⬝ᵥ f k) /
    ((∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) + 1)

lemma sinrSU_vec_def
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.sinrSU_vec w f k =
      Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) /
        ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i)) +
          Complex.normSq (star (sys.gSU k) ⬝ᵥ f k) + 1) := rfl

lemma sinrTU_vec_def
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.sinrTU_vec w f k =
      Complex.normSq (star (sys.gTU k) ⬝ᵥ f k) /
        ((∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i)) + 1) := rfl

lemma sinrSE_vec_def
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.sinrSE_vec w f k =
      Complex.normSq (star (sys.hE k) ⬝ᵥ w k) /
        ((∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
          Complex.normSq (star (sys.gE k) ⬝ᵥ f k) + 1) := rfl

lemma sinrTE_vec_def
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.sinrTE_vec w f k =
      Complex.normSq (star (sys.gE k) ⬝ᵥ f k) /
        ((∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) + 1) := rfl

lemma sinrSU_vec_nonneg (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    0 ≤ sys.sinrSU_vec w f k := by
  rw [sinrSU_vec_def]
  refine div_nonneg (Complex.normSq_nonneg _) ?_
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ Complex.normSq (star (sys.gSU k) ⬝ᵥ f k) := Complex.normSq_nonneg _
  linarith

lemma sinrTU_vec_nonneg (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    0 ≤ sys.sinrTU_vec w f k := by
  rw [sinrTU_vec_def]
  refine div_nonneg (Complex.normSq_nonneg _) ?_
  have h1 : 0 ≤ ∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

lemma sinrSE_vec_nonneg (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    0 ≤ sys.sinrSE_vec w f k := by
  rw [sinrSE_vec_def]
  refine div_nonneg (Complex.normSq_nonneg _) ?_
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ Complex.normSq (star (sys.gE k) ⬝ᵥ f k) := Complex.normSq_nonneg _
  linarith

lemma sinrTE_vec_nonneg (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    0 ≤ sys.sinrTE_vec w f k := by
  rw [sinrTE_vec_def]
  refine div_nonneg (Complex.normSq_nonneg _) ?_
  have h1 : 0 ≤ ∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

/-! #### Trace-Form Numerators, Denominators, and Secrecy Rates (eqs. (11)–(15)) -/

/-- Numerator of the $\mathrm{SU}_k$ signal+interference+noise term in eq. (13). -/
def suNumTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (∑ i, traceRe (sys.matHSU i) (W i)) + traceRe (sys.matGSU k) (F k) + 1

/-- Denominator (interference+noise) of $\mathrm{SU}_k$ in eq. (13). -/
def suDenTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i)) +
    traceRe (sys.matGSU k) (F k) + 1

/-- Numerator of the Eve-on-$\mathrm{SU}_k$ signal+interference+noise term in eq. (13). -/
def seNumTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (∑ i, traceRe (sys.matHE i) (W i)) + traceRe (sys.matGE k) (F k) + 1

/-- Denominator (interference+noise) of Eve-on-$\mathrm{SU}_k$ in eq. (13). -/
def seDenTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i)) +
    traceRe (sys.matGE k) (F k) + 1

/-- Numerator of the $\mathrm{TU}_k$ signal+interference+noise term in eq. (14). -/
def tuNumTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  traceRe (sys.matGTU k) (F k) + (∑ i, traceRe (sys.matHTU i) (W i)) + 1

/-- Denominator (interference+noise) of $\mathrm{TU}_k$ in eq. (14). -/
def tuDenTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ i, traceRe (sys.matHTU i) (W i)) + 1

/-- Numerator of the Eve-on-$\mathrm{TU}_k$ signal+interference+noise term in eq. (14). -/
def teNumTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  traceRe (sys.matGE k) (F k) + (∑ i, traceRe (sys.matHE i) (W i)) + 1

/-- Denominator (interference+noise) of Eve-on-$\mathrm{TU}_k$ in eq. (14). -/
def teDenTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ i, traceRe (sys.matHE i) (W i)) + 1

lemma suNumTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.suNumTrace W F k =
      (∑ i, traceRe (sys.matHSU i) (W i)) + traceRe (sys.matGSU k) (F k) + 1 := rfl

lemma suDenTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.suDenTrace W F k =
      (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i)) +
        traceRe (sys.matGSU k) (F k) + 1 := rfl

lemma seNumTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.seNumTrace W F k =
      (∑ i, traceRe (sys.matHE i) (W i)) + traceRe (sys.matGE k) (F k) + 1 := rfl

lemma seDenTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.seDenTrace W F k =
      (∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i)) +
        traceRe (sys.matGE k) (F k) + 1 := rfl

lemma tuNumTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.tuNumTrace W F k =
      traceRe (sys.matGTU k) (F k) + (∑ i, traceRe (sys.matHTU i) (W i)) + 1 := rfl

lemma tuDenTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) :
    sys.tuDenTrace W = (∑ i, traceRe (sys.matHTU i) (W i)) + 1 := rfl

lemma teNumTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.teNumTrace W F k =
      traceRe (sys.matGE k) (F k) + (∑ i, traceRe (sys.matHE i) (W i)) + 1 := rfl

lemma teDenTrace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ) :
    sys.teDenTrace W = (∑ i, traceRe (sys.matHE i) (W i)) + 1 := rfl

section Positivity

variable {W : Fin N → Matrix (Fin N) (Fin N) ℂ} {F : Fin N → Matrix (Fin M) (Fin M) ℂ}

lemma suDenTrace_ge_one (hW : ∀ i, (W i).PosSemidef) (hF : ∀ k, (F k).PosSemidef) (k : Fin N) :
    1 ≤ sys.suDenTrace W F k := by
  rw [suDenTrace_def]
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHSU_posSemidef i) (hW i)
  have h2 : 0 ≤ traceRe (sys.matGSU k) (F k) :=
    traceRe_nonneg (sys.matGSU_posSemidef k) (hF k)
  linarith

lemma suNumTrace_ge_suDenTrace (hW : ∀ i, (W i).PosSemidef) (k : Fin N) :
    sys.suDenTrace W F k ≤ sys.suNumTrace W F k := by
  rw [suNumTrace_def, suDenTrace_def]
  have hsplit : ∑ i, traceRe (sys.matHSU i) (W i) =
      traceRe (sys.matHSU k) (W k) +
        ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHSU i) (W i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have h0 : 0 ≤ traceRe (sys.matHSU k) (W k) :=
    traceRe_nonneg (sys.matHSU_posSemidef k) (hW k)
  linarith

lemma seDenTrace_ge_one (hW : ∀ i, (W i).PosSemidef) (hF : ∀ k, (F k).PosSemidef) (k : Fin N) :
    1 ≤ sys.seDenTrace W F k := by
  rw [seDenTrace_def]
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHE_posSemidef i) (hW i)
  have h2 : 0 ≤ traceRe (sys.matGE k) (F k) :=
    traceRe_nonneg (sys.matGE_posSemidef k) (hF k)
  linarith

lemma seNumTrace_ge_seDenTrace (hW : ∀ i, (W i).PosSemidef) (k : Fin N) :
    sys.seDenTrace W F k ≤ sys.seNumTrace W F k := by
  rw [seNumTrace_def, seDenTrace_def]
  have hsplit : ∑ i, traceRe (sys.matHE i) (W i) =
      traceRe (sys.matHE k) (W k) +
        ∑ i ∈ Finset.univ.erase k, traceRe (sys.matHE i) (W i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have h0 : 0 ≤ traceRe (sys.matHE k) (W k) :=
    traceRe_nonneg (sys.matHE_posSemidef k) (hW k)
  linarith

lemma tuDenTrace_ge_one (hW : ∀ i, (W i).PosSemidef) :
    1 ≤ sys.tuDenTrace W := by
  rw [tuDenTrace_def]
  have h1 : 0 ≤ ∑ i, traceRe (sys.matHTU i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHTU_posSemidef i) (hW i)
  linarith

lemma tuNumTrace_ge_tuDenTrace (hF : ∀ k, (F k).PosSemidef) (k : Fin N) :
    sys.tuDenTrace W ≤ sys.tuNumTrace W F k := by
  rw [tuNumTrace_def, tuDenTrace_def]
  have h0 : 0 ≤ traceRe (sys.matGTU k) (F k) :=
    traceRe_nonneg (sys.matGTU_posSemidef k) (hF k)
  linarith

lemma teDenTrace_ge_one (hW : ∀ i, (W i).PosSemidef) :
    1 ≤ sys.teDenTrace W := by
  rw [teDenTrace_def]
  have h1 : 0 ≤ ∑ i, traceRe (sys.matHE i) (W i) :=
    Finset.sum_nonneg fun i _ ↦ traceRe_nonneg (sys.matHE_posSemidef i) (hW i)
  linarith

lemma teNumTrace_ge_teDenTrace (hF : ∀ k, (F k).PosSemidef) (k : Fin N) :
    sys.teDenTrace W ≤ sys.teNumTrace W F k := by
  rw [teNumTrace_def, teDenTrace_def]
  have h0 : 0 ≤ traceRe (sys.matGE k) (F k) :=
    traceRe_nonneg (sys.matGE_posSemidef k) (hF k)
  linarith

end Positivity

/-! #### Rank-One Vector-to-Trace Equivalence -/

lemma one_add_sinrSU_vec_eq
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    1 + sys.sinrSU_vec w f k =
      sys.suNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k /
        sys.suDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
  have hden_pos : 0 < sys.suDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k :=
    lt_of_lt_of_le zero_lt_one
      (sys.suDenTrace_ge_one (fun i ↦ channelMat_posSemidef (w i))
        (fun j ↦ channelMat_posSemidef (f j)) k)
  have hden_eq :
      (∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i)) +
        Complex.normSq (star (sys.gSU k) ⬝ᵥ f k) + 1 =
      sys.suDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
    simp only [suDenTrace_def, matHSU_def, matGSU_def, traceRe_channelMat]
  have hnum_eq :
      Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) +
        sys.suDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k =
      sys.suNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
    simp only [suNumTrace_def, suDenTrace_def, matHSU_def, matGSU_def, traceRe_channelMat]
    have hsplit : ∑ i, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i) =
        Complex.normSq (star (sys.hSU k) ⬝ᵥ w k) +
          ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hSU i) ⬝ᵥ w i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    linarith
  rw [sinrSU_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

lemma one_add_sinrSE_vec_eq
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    1 + sys.sinrSE_vec w f k =
      sys.seNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k /
        sys.seDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
  have hden_pos : 0 < sys.seDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k :=
    lt_of_lt_of_le zero_lt_one
      (sys.seDenTrace_ge_one (fun i ↦ channelMat_posSemidef (w i))
        (fun j ↦ channelMat_posSemidef (f j)) k)
  have hden_eq :
      (∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) +
        Complex.normSq (star (sys.gE k) ⬝ᵥ f k) + 1 =
      sys.seDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
    simp only [seDenTrace_def, matHE_def, matGE_def, traceRe_channelMat]
  have hnum_eq :
      Complex.normSq (star (sys.hE k) ⬝ᵥ w k) +
        sys.seDenTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k =
      sys.seNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
    simp only [seNumTrace_def, seDenTrace_def, matHE_def, matGE_def, traceRe_channelMat]
    have hsplit : ∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) =
        Complex.normSq (star (sys.hE k) ⬝ᵥ w k) +
          ∑ i ∈ Finset.univ.erase k, Complex.normSq (star (sys.hE i) ⬝ᵥ w i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    linarith
  rw [sinrSE_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

lemma one_add_sinrTU_vec_eq
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    1 + sys.sinrTU_vec w f k =
      sys.tuNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k /
        sys.tuDenTrace (fun i ↦ channelMat (w i)) := by
  have hden_pos : 0 < sys.tuDenTrace (fun i ↦ channelMat (w i)) :=
    lt_of_lt_of_le zero_lt_one (sys.tuDenTrace_ge_one (fun i ↦ channelMat_posSemidef (w i)))
  have hden_eq : (∑ i, Complex.normSq (star (sys.hTU i) ⬝ᵥ w i)) + 1 =
      sys.tuDenTrace (fun i ↦ channelMat (w i)) := by
    simp only [tuDenTrace_def, matHTU_def, traceRe_channelMat]
  have hnum_eq :
      Complex.normSq (star (sys.gTU k) ⬝ᵥ f k) + sys.tuDenTrace (fun i ↦ channelMat (w i)) =
      sys.tuNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
    simp only [tuNumTrace_def, tuDenTrace_def, matHTU_def, matGTU_def, traceRe_channelMat]
    ring
  rw [sinrTU_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

lemma one_add_sinrTE_vec_eq
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    1 + sys.sinrTE_vec w f k =
      sys.teNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k /
        sys.teDenTrace (fun i ↦ channelMat (w i)) := by
  have hden_pos : 0 < sys.teDenTrace (fun i ↦ channelMat (w i)) :=
    lt_of_lt_of_le zero_lt_one (sys.teDenTrace_ge_one (fun i ↦ channelMat_posSemidef (w i)))
  have hden_eq : (∑ i, Complex.normSq (star (sys.hE i) ⬝ᵥ w i)) + 1 =
      sys.teDenTrace (fun i ↦ channelMat (w i)) := by
    simp only [teDenTrace_def, matHE_def, traceRe_channelMat]
  have hnum_eq :
      Complex.normSq (star (sys.gE k) ⬝ᵥ f k) + sys.teDenTrace (fun i ↦ channelMat (w i)) =
      sys.teNumTrace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k := by
    simp only [teNumTrace_def, teDenTrace_def, matHE_def, matGE_def, traceRe_channelMat]
    ring
  rw [sinrTE_vec_def, hden_eq, one_add_div hden_pos.ne', add_comm, hnum_eq]

/-! #### Secrecy Rates and Primal Problem P1 (eqs. (11)–(16d)) -/

/-- Secrecy rate $R_s^{su,k}$ with positive-part truncation $[\cdot]^+$ in eq. (11). -/
noncomputable def secrecyRateSU_posPart
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  max 0 (Real.logb 2 (1 + sys.sinrSU_vec w f k) - Real.logb 2 (1 + sys.sinrSE_vec w f k))

/-- Secrecy rate $R_s^{tu,k}$ with positive-part truncation $[\cdot]^+$ in eq. (12). -/
noncomputable def secrecyRateTU_posPart
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) : ℝ :=
  max 0 (Real.logb 2 (1 + sys.sinrTU_vec w f k) - Real.logb 2 (1 + sys.sinrTE_vec w f k))

/-- Trace-form (untruncated) secrecy rate $R_s^{su,k}$ of $\mathrm{SU}_k$ in eq. (13). -/
noncomputable def secrecyRateSU_trace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  Real.logb 2 (sys.suNumTrace W F k / sys.suDenTrace W F k) -
    Real.logb 2 (sys.seNumTrace W F k / sys.seDenTrace W F k)

/-- Trace-form (untruncated) secrecy rate $R_s^{tu,k}$ of $\mathrm{TU}_k$ in eq. (14). -/
noncomputable def secrecyRateTU_trace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) : ℝ :=
  Real.logb 2 (sys.tuNumTrace W F k / sys.tuDenTrace W) -
    Real.logb 2 (sys.teNumTrace W F k / sys.teDenTrace W)

/-- Sum secrecy rate $\sum_{k=1}^N R_s^{su,k}$ in trace form (eq. (15)). -/
noncomputable def sumSecrecyRateSU_trace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ k, sys.secrecyRateSU_trace W F k

lemma secrecyRateSU_posPart_def
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.secrecyRateSU_posPart w f k =
      max 0 (Real.logb 2 (1 + sys.sinrSU_vec w f k) -
        Real.logb 2 (1 + sys.sinrSE_vec w f k)) := rfl

lemma secrecyRateTU_posPart_def
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.secrecyRateTU_posPart w f k =
      max 0 (Real.logb 2 (1 + sys.sinrTU_vec w f k) -
        Real.logb 2 (1 + sys.sinrTE_vec w f k)) := rfl

lemma secrecyRateSU_trace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.secrecyRateSU_trace W F k =
      Real.logb 2 (sys.suNumTrace W F k / sys.suDenTrace W F k) -
        Real.logb 2 (sys.seNumTrace W F k / sys.seDenTrace W F k) := rfl

lemma secrecyRateTU_trace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.secrecyRateTU_trace W F k =
      Real.logb 2 (sys.tuNumTrace W F k / sys.tuDenTrace W) -
        Real.logb 2 (sys.teNumTrace W F k / sys.teDenTrace W) := rfl

lemma sumSecrecyRateSU_trace_def (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    sys.sumSecrecyRateSU_trace W F = ∑ k, sys.secrecyRateSU_trace W F k := rfl

lemma secrecyRateSU_trace_le_posPart
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.secrecyRateSU_trace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k ≤
      sys.secrecyRateSU_posPart w f k := by
  rw [secrecyRateSU_trace_def, secrecyRateSU_posPart_def,
    ← sys.one_add_sinrSU_vec_eq, ← sys.one_add_sinrSE_vec_eq]
  exact le_max_right _ _

lemma secrecyRateSU_trace_eq_posPart_of_le
    {w : Fin N → (Fin N → ℂ)} {f : Fin N → (Fin M → ℂ)} {k : Fin N}
    (hle : sys.sinrSE_vec w f k ≤ sys.sinrSU_vec w f k) :
    sys.secrecyRateSU_trace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k =
      sys.secrecyRateSU_posPart w f k := by
  rw [secrecyRateSU_trace_def, secrecyRateSU_posPart_def,
    ← sys.one_add_sinrSU_vec_eq, ← sys.one_add_sinrSE_vec_eq]
  symm
  rw [max_eq_right_iff, sub_nonneg]
  have hpos : 0 < 1 + sys.sinrSE_vec w f k := by linarith [sys.sinrSE_vec_nonneg w f k]
  exact (Real.logb_le_logb one_lt_two hpos (by linarith)).mpr (by linarith)

lemma secrecyRateTU_trace_le_posPart
    (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) (k : Fin N) :
    sys.secrecyRateTU_trace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k ≤
      sys.secrecyRateTU_posPart w f k := by
  rw [secrecyRateTU_trace_def, secrecyRateTU_posPart_def,
    ← sys.one_add_sinrTU_vec_eq, ← sys.one_add_sinrTE_vec_eq]
  exact le_max_right _ _

lemma secrecyRateTU_trace_eq_posPart_of_le
    {w : Fin N → (Fin N → ℂ)} {f : Fin N → (Fin M → ℂ)} {k : Fin N}
    (hle : sys.sinrTE_vec w f k ≤ sys.sinrTU_vec w f k) :
    sys.secrecyRateTU_trace (fun i ↦ channelMat (w i)) (fun j ↦ channelMat (f j)) k =
      sys.secrecyRateTU_posPart w f k := by
  rw [secrecyRateTU_trace_def, secrecyRateTU_posPart_def,
    ← sys.one_add_sinrTU_vec_eq, ← sys.one_add_sinrTE_vec_eq]
  symm
  rw [max_eq_right_iff, sub_nonneg]
  have hpos : 0 < 1 + sys.sinrTE_vec w f k := by linarith [sys.sinrTE_vec_nonneg w f k]
  exact (Real.logb_le_logb one_lt_two hpos (by linarith)).mpr (by linarith)

/-- Logarithmic product identity for the sum secrecy rate of satellite users (eq. (15)). -/
theorem sumSecrecyRateSU_trace_eq_logb_prod
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ} {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ i, (W i).PosSemidef) (hF : ∀ k, (F k).PosSemidef) :
    sys.sumSecrecyRateSU_trace W F =
      Real.logb 2 (∏ k, sys.suNumTrace W F k / sys.suDenTrace W F k) -
        Real.logb 2 (∏ k, sys.seNumTrace W F k / sys.seDenTrace W F k) := by
  rw [sumSecrecyRateSU_trace_def]
  simp_rw [secrecyRateSU_trace_def]
  rw [Finset.sum_sub_distrib]
  congr 1
  · refine (Real.logb_prod Finset.univ _ fun k _ ↦ ?_).symm
    have hden := sys.suDenTrace_ge_one hW hF k
    have hnum := sys.suNumTrace_ge_suDenTrace hW (F := F) k
    exact (div_pos (by linarith) (by linarith)).ne'
  · refine (Real.logb_prod Finset.univ _ fun k _ ↦ ?_).symm
    have hden := sys.seDenTrace_ge_one hW hF k
    have hnum := sys.seNumTrace_ge_seDenTrace hW (F := F) k
    exact (div_pos (by linarith) (by linarith)).ne'

/-- Feasibility predicate for the primal cooperative beamforming problem $\mathcal{P}1$
in eqs. (16a)–(16d). -/
def FeasibleP1 (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) : Prop :=
  (∀ k, sys.qTU k ≤ sys.secrecyRateTU_posPart w f k) ∧
    (∑ k, vecNorm (w k) ^ 2 ≤ sys.pSat) ∧
    (∀ k, vecNorm (f k) ^ 2 ≤ sys.pBS)

lemma feasibleP1_def (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) :
    sys.FeasibleP1 w f ↔
      (∀ k, sys.qTU k ≤ sys.secrecyRateTU_posPart w f k) ∧
        (∑ k, vecNorm (w k) ^ 2 ≤ sys.pSat) ∧
        (∀ k, vecNorm (f k) ^ 2 ≤ sys.pBS) := Iff.rfl

/-- Primal objective $\sum_{k=1}^N R_s^{su,k}$ of problem $\mathcal{P}1$ in eq. (16a). -/
noncomputable def objP1 (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) : ℝ :=
  ∑ k, sys.secrecyRateSU_posPart w f k

lemma objP1_def (w : Fin N → (Fin N → ℂ)) (f : Fin N → (Fin M → ℂ)) :
    sys.objP1 w f = ∑ k, sys.secrecyRateSU_posPart w f k := rfl

end SatTerrSystem

end Papers.arxiv_2206_02407

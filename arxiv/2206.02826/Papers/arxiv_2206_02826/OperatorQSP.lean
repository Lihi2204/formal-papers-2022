module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02826.Defs
public import Papers.arxiv_2206_02826.SingleQubitQSP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator-Valued Fourier Series Synthesis (Algorithm 1 & Theorem 2)

This module formalizes **Algorithm 1** (`alg:frealtime`, `main.tex:231-249`) and proves
**Theorem 2** (`fourier`, `main.tex:257-263`, proof `main.tex:528-566`) of Thais de Lima Silva,
Lucas Borges, and Leandro Aolita, *Fourier-based quantum signal processing* (`arXiv:2206.02826`).

Using a single-qubit ancilla and $q = 2d$ alternating queries to the real-time evolution oracle
$O$ and its inverse $O^\dagger$, the circuit
$$\boldsymbol{V}_{\boldsymbol{\Phi}} =
  (\bar{V}_{\boldsymbol{\xi}_q} V_{\boldsymbol{\xi}_{q-1}} \cdots
   \bar{V}_{\boldsymbol{\xi}_2} V_{\boldsymbol{\xi}_1}) W_{\text{in}}$$
block-diagonalizes across the eigenspaces of $H$ (Eq. `eq:vPhiqsp2`) with exact pairwise phase
cancellation and yields a perfect block-encoding of $\tilde{g}_q[Ht]$ (Eq. `eq:rtrealfunction`).

We also formalize:
- Error transfer to $(\varepsilon, \alpha)$-block-encodings of general operator functions $f[H]$
  (`main.tex:187`);
- The shifted-oracle construction $V_0 = \mathds{1}\otimes |0\rangle\langle 0| +
  e^{-i\Lambda} e^{-itH}\otimes |1\rangle\langle 1|$ for arbitrary eigenvalue intervals
  $[\lambda_-, \lambda_+]$ (`main.tex:564-565`).

## Main definitions

- `Papers.arxiv_2206_02826.wIn`: initial ancilla unitary $W_{\text{in}}$ (Eq. `eq:WinRT`).
- `Papers.arxiv_2206_02826.vBlock`, `vBarBlock`: basic QSP blocks $V_{\boldsymbol{\xi}_k}$ and
  $\bar{V}_{\boldsymbol{\xi}_k}$ (Eqs. `eq:vphiRT`–`eq:vphibarRT`).
- `Papers.arxiv_2206_02826.operatorQSPUnit`: circuit operator $\boldsymbol{V}_{\boldsymbol{\Phi}}$
  implemented by Algorithm 1 (`alg:frealtime`).
- `Papers.arxiv_2206_02826.shiftedRealTimeOracle`: shifted oracle $V_0$ (`main.tex:564-565`).

## Main results

- `Papers.arxiv_2206_02826.operatorQSPUnit_spectral`: spectral block-diagonalization
  Eq. `eq:vPhiqsp2`.
- `Papers.arxiv_2206_02826.operator_fourier_synthesis`: **Theorem 2** (`fourier`).
- `Papers.arxiv_2206_02826.operator_approx_blockEncoding`: $(\varepsilon, \alpha)$-block-encoding
  of $f[H]$ from a Fourier approximant (`main.tex:187`).
- `Papers.arxiv_2206_02826.shifted_eigenvalue_mapping`: affine mapping of
  $[\lambda_-, \lambda_+]$ to $[-x_0, x_0]$ (`main.tex:564-565`).
-/

public section

namespace Papers.arxiv_2206_02826

open scoped Matrix Kronecker Matrix.Norms.L2Operator

section OperatorQSPDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial ancilla unitary $W_{\text{in}} = \mathds{1} \otimes
(e^{i\frac{\zeta_0+\eta_0}{2} Z} e^{-i\varphi_0 Y} e^{i\frac{\zeta_0-\eta_0}{2} Z}
e^{-i\kappa_0 Y})$ (Eq. `eq:WinRT`, `main.tex:220`). -/
noncomputable def wIn (ξ : PulseParams) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ (zyzGate ξ.zeta ξ.eta ξ.varphi * expPauliY (-ξ.kappa))

/-- Odd-step QSP operator block $V_{\boldsymbol{\xi}_k} =
(\mathds{1} \otimes R_{zyz}(\boldsymbol{\xi}_k)) O (\mathds{1} \otimes e^{-i\kappa_k Y})$
(Eq. `eq:vphiRT`, `main.tex:208`). -/
noncomputable def vBlock (H : Matrix ι ι ℂ) (t : ℝ) (ξ : PulseParams) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ zyzGate ξ.zeta ξ.eta ξ.varphi) * realTimeOracle H t *
    ((1 : Matrix ι ι ℂ) ⊗ₖ expPauliY (-ξ.kappa))

/-- Even-step QSP operator block $\bar{V}_{\boldsymbol{\xi}_k} =
(\mathds{1} \otimes R_{zyz}(\boldsymbol{\xi}_k)) O^\dagger (\mathds{1} \otimes e^{-i\kappa_k Y})$
(Eq. `eq:vphibarRT`, `main.tex:212`). -/
noncomputable def vBarBlock (H : Matrix ι ι ℂ) (t : ℝ) (ξ : PulseParams) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ zyzGate ξ.zeta ξ.eta ξ.varphi) * (realTimeOracle H t)ᴴ *
    ((1 : Matrix ι ι ℂ) ⊗ₖ expPauliY (-ξ.kappa))

/-- **Algorithm 1** (`alg:frealtime`, `main.tex:204, 231-249`): the joint unitary operator
$$\boldsymbol{V}_{\boldsymbol{\Phi}} =
  (\bar{V}_{\boldsymbol{\xi}_{2d}} V_{\boldsymbol{\xi}_{2d-1}} \cdots
   \bar{V}_{\boldsymbol{\xi}_2} V_{\boldsymbol{\xi}_1}) W_{\text{in}}$$
using $q = 2d$ oracle queries ($d$ calls to $O$ and $d$ calls to $O^\dagger$) on one ancilla
qubit. -/
noncomputable def operatorQSPUnit (H : Matrix ι ι ℂ) (t : ℝ) :
    (d : ℕ) → (Fin (2 * d + 1) → PulseParams) → Matrix (ι × Fin 2) (ι × Fin 2) ℂ
  | 0, Φ => wIn (Φ 0)
  | d + 1, Φ =>
      vBarBlock H t (Φ (Fin.last (2 * d + 2))) *
        vBlock H t (Φ ⟨2 * d + 1, by omega⟩) *
        operatorQSPUnit H t d (fun i ↦ Φ ⟨(i : ℕ), by omega⟩)

/-- Helper: tensor product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ Matrix.unitaryGroup α ℂ) (hB : B ∈ Matrix.unitaryGroup β ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  have hstar : star (A ⊗ₖ B) = star A ⊗ₖ star B := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.star_apply]
  rw [hstar, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

/-- Helper: multiplying two eigenspace-block-diagonal operators multiplies the ancilla blocks
pointwise by orthogonality of `eigProj hH i`. -/
theorem sum_eigProj_kronecker_mul {α : Type*} [Fintype α]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A B : ι → Matrix α α ℂ) :
    (∑ i : ι, eigProj hH i ⊗ₖ A i) * (∑ j : ι, eigProj hH j ⊗ₖ B j) =
      ∑ i : ι, eigProj hH i ⊗ₖ (A i * B i) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← Matrix.mul_kronecker_mul, eigProj_mul_eigProj]
    simp only [↓reduceIte]
  · intro j _ hji
    rw [← Matrix.mul_kronecker_mul, eigProj_mul_eigProj]
    simp only [Ne.symm hji, ↓reduceIte, Matrix.zero_kronecker]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem wIn_mem_unitaryGroup (ξ : PulseParams) :
    (wIn (ι := ι) ξ) ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
  refine kronecker_mem_unitaryGroup (Submonoid.one_mem _) ?_
  exact Submonoid.mul_mem _
    (Matrix.specialUnitaryGroup_le_unitaryGroup (zyzGate_mem_specialUnitaryGroup _ _ _))
    (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliY_mem_specialUnitaryGroup _))

theorem vBlock_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ξ : PulseParams) :
    vBlock H t ξ ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
  unfold vBlock
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (realTimeOracle_mem_unitaryGroup hH t)) ?_
  · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (Matrix.specialUnitaryGroup_le_unitaryGroup (zyzGate_mem_specialUnitaryGroup _ _ _))
  · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliY_mem_specialUnitaryGroup _))

theorem vBarBlock_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ξ : PulseParams) :
    vBarBlock H t ξ ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
  unfold vBarBlock
  have hO := realTimeOracle_mem_unitaryGroup hH t
  have hOstar : (realTimeOracle H t)ᴴ ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hO
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ hOstar) ?_
  · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (Matrix.specialUnitaryGroup_le_unitaryGroup (zyzGate_mem_specialUnitaryGroup _ _ _))
  · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (Matrix.specialUnitaryGroup_le_unitaryGroup (expPauliY_mem_specialUnitaryGroup _))

/-- Unitarity of the Algorithm 1 operator $\boldsymbol{V}_{\boldsymbol{\Phi}}$. -/
theorem operatorQSPUnit_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (d : ℕ) (Φ : Fin (2 * d + 1) → PulseParams) :
    operatorQSPUnit H t d Φ ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
  induction d with
  | zero => exact wIn_mem_unitaryGroup (Φ 0)
  | succ d ih =>
    unfold operatorQSPUnit
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (vBarBlock_mem_unitaryGroup hH t _) (vBlock_mem_unitaryGroup hH t _))
      (ih _)

/-- Spectral expansion of $W_{\text{in}}$ (Eq. `eq:WinRT3`, `main.tex:545`). -/
theorem wIn_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (ξ : PulseParams) :
    wIn (ι := ι) ξ = ∑ i : ι, eigProj hH i ⊗ₖ qspGate (hH.eigenvalues i * t) 0 ξ := by
  unfold wIn
  rw [← sum_eigProj hH]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, qspGate_eq, zero_mul, expPauliZ_zero,
    Matrix.mul_one, Finset.sum_mul]

/-- Spectral expansion of $V_{\boldsymbol{\xi}}$ with its eigenvalue phase factor
(Eq. `eq:vphiRT3`, `main.tex:552-554`). -/
theorem vBlock_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (ξ : PulseParams) :
    vBlock H t ξ = ∑ i : ι,
      eigProj hH i ⊗ₖ
        (Complex.exp (-(Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ))) •
          qspGate (hH.eigenvalues i * t) (1 / 2) ξ) := by
  unfold vBlock
  rw [realTimeOracle_spectral_pauliZ hH t]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, ← Matrix.kronecker_smul]
  congr 2
  simp [qspGate_eq, div_eq_inv_mul, mul_comm, mul_left_comm]

/-- Spectral expansion of $\bar{V}_{\boldsymbol{\xi}}$ with its conjugate eigenvalue phase factor
(Eq. `eq:vphibarRT3`, `main.tex:556-558`). -/
theorem vBarBlock_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (ξ : PulseParams) :
    vBarBlock H t ξ = ∑ i : ι,
      eigProj hH i ⊗ₖ
        (Complex.exp (Complex.I * ((hH.eigenvalues i * t / 2 : ℝ) : ℂ)) •
          qspGate (hH.eigenvalues i * t) (-1 / 2) ξ) := by
  unfold vBarBlock
  rw [realTimeOracle_conjTranspose_spectral_pauliZ hH t]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, ← Matrix.kronecker_smul]
  congr 2
  simp only [qspGate_eq, show -(hH.eigenvalues i * t / 2) = -1 / 2 * (hH.eigenvalues i * t) by ring]

/-- Pairwise phase cancellation: $\bar{V}_{\boldsymbol{\xi}_2} V_{\boldsymbol{\xi}_1}$ is exact
eigenspace block-diagonal without residual global phases (`main.tex:534, 561`). -/
theorem vBarBlock_mul_vBlock_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ξ₂ ξ₁ : PulseParams) :
    vBarBlock H t ξ₂ * vBlock H t ξ₁ =
      ∑ i : ι, eigProj hH i ⊗ₖ
        (qspGate (hH.eigenvalues i * t) (-1 / 2) ξ₂ *
          qspGate (hH.eigenvalues i * t) (1 / 2) ξ₁) := by
  rw [vBarBlock_spectral hH t ξ₂, vBlock_spectral hH t ξ₁, sum_eigProj_kronecker_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_smul]

/-- **Spectral block-diagonalization** (Eq. `eq:vPhiqsp2`, `main.tex:534`):
$$\boldsymbol{V}_{\boldsymbol{\Phi}} =
  \sum_\lambda |\lambda\rangle\langle\lambda| \otimes
    \mathcal{R}(\lambda t, \boldsymbol{\omega}, \boldsymbol{\Phi})$$
where $\boldsymbol{\omega} = (0, \tfrac{1}{2}, -\tfrac{1}{2}, \dots, \tfrac{1}{2}, -\tfrac{1}{2})$
(`altFreqOp`). -/
theorem operatorQSPUnit_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (d : ℕ) (Φ : Fin (2 * d + 1) → PulseParams) :
    operatorQSPUnit H t d Φ =
      ∑ i : ι, eigProj hH i ⊗ₖ qspSeq (hH.eigenvalues i * t) (2 * d) (altFreqOp (2 * d)) Φ := by
  induction d with
  | zero =>
    change wIn (Φ 0) = ∑ i : ι, eigProj hH i ⊗ₖ qspSeq (hH.eigenvalues i * t) 0 (altFreqOp 0) Φ
    simp only [qspSeq_zero, altFreqOp_zero]
    exact wIn_spectral hH t (Φ 0)
  | succ d ih =>
    have hstep1 : operatorQSPUnit H t (d + 1) Φ =
        (vBarBlock H t (Φ (Fin.last (2 * d + 2))) *
          vBlock H t (Φ ⟨2 * d + 1, by omega⟩)) *
          operatorQSPUnit H t d (fun i ↦ Φ ⟨(i : ℕ), by omega⟩) := rfl
    rw [hstep1, vBarBlock_mul_vBlock_spectral hH t,
      ih (fun i ↦ Φ ⟨(i : ℕ), by omega⟩), sum_eigProj_kronecker_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hlast_ev : altFreqOp (2 * d + 2) (Fin.last (2 * d + 1 + 1)) = -1 / 2 := by
      simp only [altFreqOp_eq, Fin.val_last, show 2 * d + 1 + 1 ≠ 0 by omega, ↓reduceIte]
      have hodd : Odd (2 * d + 1 + 1 - 1) := ⟨d, by omega⟩
      rw [hodd.neg_one_pow]
    have hlast_od : altFreqOp (2 * d + 2) (Fin.last (2 * d + 1)).castSucc = 1 / 2 := by
      simp only [altFreqOp_eq, Fin.val_castSucc, Fin.val_last, show 2 * d + 1 ≠ 0 by omega,
        ↓reduceIte]
      have heven : Even (2 * d + 1 - 1) := ⟨d, by omega⟩
      rw [heven.neg_one_pow]
    have hfreq_eq : (fun j : Fin (2 * d + 1) ↦ altFreqOp (2 * d + 2) j.castSucc.castSucc) =
        altFreqOp (2 * d) := by
      funext j
      simp [altFreqOp_eq]
    have hΦ_eq : (fun j : Fin (2 * d + 1) ↦ Φ j.castSucc.castSucc) =
        (fun j : Fin (2 * d + 1) ↦ Φ ⟨(j : ℕ), by omega⟩) := by
      funext j; rfl
    have hΦ_odd : Φ (Fin.last (2 * d + 1)).castSucc = Φ ⟨2 * d + 1, by omega⟩ := rfl
    change (qspGate (hH.eigenvalues i * t) (-1 / 2) (Φ (Fin.last (2 * d + 2))) *
        qspGate (hH.eigenvalues i * t) (1 / 2) (Φ ⟨2 * d + 1, by omega⟩)) *
      qspSeq (hH.eigenvalues i * t) (2 * d) (altFreqOp (2 * d))
        (fun j ↦ Φ ⟨(j : ℕ), by omega⟩) =
      qspSeq (hH.eigenvalues i * t) (2 * d + 2) (altFreqOp (2 * d + 2)) Φ
    simp only [qspSeq_succ, Matrix.mul_assoc]
    rw [hlast_ev, hlast_od, hΦ_odd, hfreq_eq, hΦ_eq]

/-- Block projection identity (`main.tex:538`):
$\langle 0 | \boldsymbol{V}_{\boldsymbol{\Phi}} | 0 \rangle =
\sum_\lambda \langle 0 | \mathcal{R}(\lambda t, \boldsymbol{\omega}, \boldsymbol{\Phi}) | 0 \rangle
|\lambda\rangle\langle\lambda|$. -/
theorem blockAt_operatorQSPUnit {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (d : ℕ) (Φ : Fin (2 * d + 1) → PulseParams) :
    blockAt (operatorQSPUnit H t d Φ) 0 =
      hermitianFunc hH (fun lam ↦ qspSeq (lam * t) (2 * d) (altFreqOp (2 * d)) Φ 0 0) := by
  rw [operatorQSPUnit_spectral hH t d Φ, blockAt_sum, hermitianFunc_eq_sum_eigProj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockAt_kronecker]

/-! ### Theorem 2 (`fourier`, `main.tex:257-263`) -/

/-- **Theorem 2** (`fourier`, `main.tex:257-263`):
*Operator-valued Fourier series from real-time evolution oracles*.
Let $\tilde{g}_{2d}(x) = \sum_{m=-d}^{d} c_m e^{imx}$ satisfy $|\tilde{g}_{2d}(x)| \le 1$ for all
$x \in [-\pi, \pi]$. Then there exists a pulse sequence
$\boldsymbol{\Phi} = (\boldsymbol{\xi}_0, \dots, \boldsymbol{\xi}_{2d})$ (independent of $H$ and
$t$) such that for every Hermitian operator $H$ and evolution time $t \in \mathbb{R}$, the
Algorithm 1 operator $\boldsymbol{V}_{\boldsymbol{\Phi}}$ is a perfect block-encoding of
$\tilde{g}_{2d}[Ht]$ at ancilla state $|0\rangle$, i.e.
$$\langle 0 | \boldsymbol{V}_{\boldsymbol{\Phi}} | 0 \rangle =
  \sum_\lambda \tilde{g}_{2d}(\lambda t) |\lambda\rangle\langle\lambda|.$$ -/
theorem operator_fourier_synthesis (d : ℕ) (c : ℤ → ℂ)
    (hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries d c x‖ ≤ 1) :
    ∃ Φ : Fin (2 * d + 1) → PulseParams,
      ∀ {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ),
        IsPerfectBlockEncodingAt (operatorQSPUnit H t d Φ) 0
          (hermitianFunc hH (fun lam ↦ fourierSeries d c (lam * t))) ∧
        blockAt (operatorQSPUnit H t d Φ) 0 =
          hermitianFunc hH (fun lam ↦ fourierSeries d c (lam * t)) := by
  obtain ⟨Φ, hΦ⟩ := singleQubit_fourier_synthesis_schedule d c (altFreqOp (2 * d))
    (altFreqOp_zero (2 * d)) (altFreqOp_step (2 * d)) hbound
  refine ⟨Φ, fun {H} hH t ↦ ?_⟩
  have hblk : blockAt (operatorQSPUnit H t d Φ) 0 =
      hermitianFunc hH (fun lam ↦ fourierSeries d c (lam * t)) := by
    rw [blockAt_operatorQSPUnit hH t d Φ]
    congr 1
    ext lam
    exact hΦ (lam * t)
  refine ⟨isPerfectBlockEncodingAt_iff.mpr ⟨operatorQSPUnit_mem_unitaryGroup hH t d Φ, hblk⟩, hblk⟩

/-- $(\varepsilon, \alpha)$-block-encoding of a target operator function $f[H]$ from a normalized
Fourier approximation $\tilde{g}_{2d}$ via an intermediary function $g$ (`main.tex:185-189`). -/
theorem operator_approx_blockEncoding {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hnormH : ‖H‖ ≤ 1) {f g : ℝ → ℂ} {d : ℕ} {c : ℤ → ℂ}
    {t x₀ αSub ε₀ ε₁ ε : ℝ} (ht : t = x₀) (hx₀_nonneg : 0 ≤ x₀)
    (hα0 : 0 ≤ αSub) (hα1 : αSub ≤ 1) (hε : 0 ≤ ε) (hsum : ε₀ + ε₁ ≤ ε)
    (hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries d c x‖ ≤ 1)
    (hε₀ : ∀ x ∈ Set.Icc (-x₀) x₀, ‖g x - fourierSeries d c x‖ ≤ ε₀)
    (hε₁ : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ‖g (lam * t) - (αSub : ℂ) * f lam‖ ≤ ε₁) :
    ∃ Φ : Fin (2 * d + 1) → PulseParams,
      IsBlockEncodingAt (operatorQSPUnit H t d Φ) 0 ε αSub (hermitianFunc hH f) := by
  obtain ⟨Φ, hΦ⟩ := operator_fourier_synthesis (ι := ι) d c hbound
  obtain ⟨hperf, hblk⟩ := hΦ hH t
  refine ⟨Φ, isBlockEncodingAt_iff.mpr ⟨operatorQSPUnit_mem_unitaryGroup hH t d Φ,
    hα0, hα1, hε, ?_⟩⟩
  rw [hblk, ← hermitianFunc_smul, ← hermitianFunc_sub]
  refine l2_opNorm_hermitianFunc_le hH _ hε fun i ↦ ?_
  have hlam_abs : |hH.eigenvalues i| ≤ 1 := abs_eigenvalues_le_of_l2_opNorm_le hH hnormH i
  have hlam : hH.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hlam_abs
  have hx_abs : |hH.eigenvalues i * t| ≤ x₀ := by
    rw [abs_mul, ht, abs_of_nonneg hx₀_nonneg]
    nlinarith
  have hx : hH.eigenvalues i * t ∈ Set.Icc (-x₀) x₀ := abs_le.mp hx_abs
  have h1 := hε₁ (hH.eigenvalues i) hlam
  have h2 := hε₀ (hH.eigenvalues i * t) hx
  have htri : ‖(αSub : ℂ) * f (hH.eigenvalues i) - fourierSeries d c (hH.eigenvalues i * t)‖ ≤
      ‖(αSub : ℂ) * f (hH.eigenvalues i) - g (hH.eigenvalues i * t)‖ +
        ‖g (hH.eigenvalues i * t) - fourierSeries d c (hH.eigenvalues i * t)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev ((αSub : ℂ) * f (hH.eigenvalues i)) (g (hH.eigenvalues i * t))] at htri
  linarith

/-! ### Arbitrary eigenvalue interval $[\lambda_-, \lambda_+]$ (`main.tex:564-565`) -/

/-- Shifted real-time evolution oracle
$V_0 = \mathds{1} \otimes |0\rangle\langle 0| + e^{-i\Lambda} e^{-itH} \otimes |1\rangle\langle 1|$
mapping $\lambda \mapsto \lambda t + \Lambda$ (`main.tex:564-565`). -/
noncomputable def shiftedRealTimeOracle (H : Matrix ι ι ℂ) (t Λ : ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ proj0 +
    (Complex.exp (-(Complex.I * (Λ : ℂ))) • NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) ⊗ₖ proj1

/-- The shifted oracle $V_0$ equals `realTimeOracle (H + (Λ / t) • 1)` when $t \ne 0$, and in
general is obtained from one query to $O$ plus a single-qubit phase gate on the ancilla
(`main.tex:565`). -/
theorem shiftedRealTimeOracle_eq_phase_mul_oracle (H : Matrix ι ι ℂ) (t Λ : ℝ) :
    shiftedRealTimeOracle H t Λ =
      ((1 : Matrix ι ι ℂ) ⊗ₖ (proj0 + Complex.exp (-(Complex.I * (Λ : ℂ))) • proj1)) *
        realTimeOracle H t := by
  unfold shiftedRealTimeOracle
  rw [realTimeOracle_eq]
  rw [Matrix.kronecker_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h00 : ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) * ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) =
      (1 : Matrix ι ι ℂ) ⊗ₖ proj0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, proj0_mul_proj0]
  have h01 : ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) *
      (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ⊗ₖ proj1) = 0 := by
    rw [← Matrix.mul_kronecker_mul, proj0_mul_proj1, Matrix.kronecker_zero]
  have h10 : ((1 : Matrix ι ι ℂ) ⊗ₖ (Complex.exp (-(Complex.I * (Λ : ℂ))) • proj1)) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ proj0) = 0 := by
    rw [Matrix.kronecker_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, proj1_mul_proj0,
      Matrix.kronecker_zero, smul_zero]
  have h11 : ((1 : Matrix ι ι ℂ) ⊗ₖ (Complex.exp (-(Complex.I * (Λ : ℂ))) • proj1)) *
      (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ⊗ₖ proj1) =
      (Complex.exp (-(Complex.I * (Λ : ℂ))) • NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) ⊗ₖ
        proj1 := by
    rw [Matrix.kronecker_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      proj1_mul_proj1, Matrix.smul_kronecker]
  rw [h00, h01, h10, h11, add_zero, zero_add]

/-- Affine eigenvalue mapping (`main.tex:565`): setting $t = x_0 / \Delta\lambda$ and
$\Lambda = -x_0 \bar{\lambda} / \Delta\lambda$ with $\Delta\lambda = (\lambda_+ - \lambda_-)/2 > 0$
and $\bar{\lambda} = (\lambda_+ + \lambda_-)/2$ maps $[\lambda_-, \lambda_+]$ into $[-x_0, x_0]$.
-/
theorem shifted_eigenvalue_mapping {lamMin lamMax x₀ lam : ℝ} (hlt : lamMin < lamMax)
    (hx₀ : 0 ≤ x₀) (hlam : lam ∈ Set.Icc lamMin lamMax) :
    let dLam := (lamMax - lamMin) / 2
    let barLam := (lamMax + lamMin) / 2
    let t := x₀ / dLam
    let Λ := -x₀ * (barLam / dLam)
    lam * t + Λ ∈ Set.Icc (-x₀) x₀ := by
  dsimp only
  have hd : 0 < (lamMax - lamMin) / 2 := by linarith
  have hrew : lam * (x₀ / ((lamMax - lamMin) / 2)) +
      -x₀ * ((lamMax + lamMin) / 2 / ((lamMax - lamMin) / 2)) =
      x₀ * ((lam - (lamMax + lamMin) / 2) / ((lamMax - lamMin) / 2)) := by
    field_simp [ne_of_gt hd]; ring
  rw [hrew]
  have hlow : -1 ≤ (lam - (lamMax + lamMin) / 2) / ((lamMax - lamMin) / 2) := by
    rw [le_div_iff₀ hd]; linarith [hlam.1]
  have hhigh : (lam - (lamMax + lamMin) / 2) / ((lamMax - lamMin) / 2) ≤ 1 := by
    rw [div_le_iff₀ hd]; linarith [hlam.2]
  constructor <;> nlinarith

end OperatorQSPDefs

end Papers.arxiv_2206_02826

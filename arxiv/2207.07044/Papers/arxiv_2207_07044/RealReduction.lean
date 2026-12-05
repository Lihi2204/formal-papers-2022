module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07044.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Reduction from Complex Local Hamiltonians to Real Hamiltonians (Lemma 1)

Formalizes Lemma 1 (`lem:real`, `main.tex` L276–329) of Bravyi, Carleo, Gosset, and Liu
(`arXiv:2207.07044`): given any $n$-qubit $k$-local Hermitian Hamiltonian $H$ with unique ground
state $\psi$ satisfying $|\langle x|\psi\rangle| > 0$ for all $x \in \{0,1\}^n$ and spectral gap
$\gamma > 0$, constructs an explicit real symmetric $(n+1)$-qubit Hamiltonian $H_{\mathrm{R}}$
with unique ground state $|\psi_0\rangle = \mathrm{Re}(|\psi\rangle)|0\rangle +
\mathrm{Im}(|\psi\rangle)|1\rangle$, ground energy $\lambda_1(H)$, spectral gap at least
$\min\{1, \gamma\}$, row sparsity at most $2(1 + n^k) = O(n^k)$, and matrix elements computable
using at most one call to the amplitude ratio oracle.

## Main definitions

- `ancillaEquiv`: bijection `BitString n × Bool ≃ BitString (n + 1)` adjoining one ancilla qubit.
- `realLift0`, `realLift1`, `unliftAncilla`: real embeddings of $|\phi\rangle$ as
  $\mathrm{Re}(|\phi\rangle)|0\rangle + \mathrm{Im}(|\phi\rangle)|1\rangle$ and
  $-\mathrm{Im}(|\phi\rangle)|0\rangle + \mathrm{Re}(|\phi\rangle)|1\rangle$.
- `realDoubledHamiltonian` ($H'$), `phasePenaltyHamiltonian` ($P$),
  `realReducedHamiltonian` ($H_{\mathrm{R}} = H'' = H' + P$).

## Main results

- `lemma_reduction_to_real`: full statement of Lemma 1 (`lem:real`).
- `realReducedHamiltonian_entry_from_ratio`: explicit single-oracle-call evaluation formula for
  each matrix element of $H_{\mathrm{R}}$.
- `exists_phase_realLift0_posSupport`: existence of a global phase making $|\psi_0\rangle$
  nonzero on all $2^{n+1}$ computational basis states while preserving the marginal $\pi(x)$.
-/

public section

namespace Papers.arxiv_2207_07044

open scoped Matrix.Norms.L2Operator BigOperators Matrix

/-! ### 1. Ancilla Bijection and Real-Complex Lifting Isometry -/

/-- Canonical bijection `BitString n × Bool ≃ BitString (n + 1)` appending one ancilla qubit at
position `Fin.last n`. -/
def ancillaEquiv (n : ℕ) : BitString n × Bool ≃ BitString (n + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp
  right_inv y := Fin.snoc_init_self y

theorem ancillaEquiv_symm_fst {n : ℕ} (y : BitString (n + 1)) :
    ((ancillaEquiv n).symm y).1 = Fin.init y := by
  simp [ancillaEquiv]

theorem ancillaEquiv_symm_snd {n : ℕ} (y : BitString (n + 1)) :
    ((ancillaEquiv n).symm y).2 = y (Fin.last n) := by
  simp [ancillaEquiv]

/-- Real embedding $|\phi_0\rangle = \mathrm{Re}(|\phi\rangle)|0\rangle +
\mathrm{Im}(|\phi\rangle)|1\rangle$ (`main.tex` L296). -/
noncomputable def realLift0 {n : ℕ} (φ : Cslib.Quantum.Qubits n) :
    EuclideanSpace ℝ (BitString (n + 1)) :=
  WithLp.toLp 2 fun u : BitString (n + 1) ↦
    let p := (ancillaEquiv n).symm u
    if p.2 = false then (φ.ofLp p.1).re else (φ.ofLp p.1).im

/-- Orthogonal real embedding $|\phi_1\rangle = -\mathrm{Im}(|\phi\rangle)|0\rangle +
\mathrm{Re}(|\phi\rangle)|1\rangle$ (`main.tex` L297). -/
noncomputable def realLift1 {n : ℕ} (φ : Cslib.Quantum.Qubits n) :
    EuclideanSpace ℝ (BitString (n + 1)) :=
  WithLp.toLp 2 fun u : BitString (n + 1) ↦
    let p := (ancillaEquiv n).symm u
    if p.2 = false then -(φ.ofLp p.1).im else (φ.ofLp p.1).re

/-- Inverse real-to-complex map recovering a complex $n$-qubit vector from a real $(n+1)$-qubit
vector: $(\mathrm{unlift}\ w)_x = w_{x,0} + i w_{x,1}$. -/
noncomputable def unliftAncilla {n : ℕ} (w : EuclideanSpace ℝ (BitString (n + 1))) :
    Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x : BitString n ↦
    ⟨w.ofLp (ancillaEquiv n (x, false)), w.ofLp (ancillaEquiv n (x, true))⟩

theorem realLift0_apply_false {n : ℕ} (φ : Cslib.Quantum.Qubits n) (x : BitString n) :
    (realLift0 φ).ofLp (ancillaEquiv n (x, false)) = (φ.ofLp x).re := by
  simp [realLift0]

theorem realLift0_apply_true {n : ℕ} (φ : Cslib.Quantum.Qubits n) (x : BitString n) :
    (realLift0 φ).ofLp (ancillaEquiv n (x, true)) = (φ.ofLp x).im := by
  simp [realLift0]

theorem realLift1_apply_false {n : ℕ} (φ : Cslib.Quantum.Qubits n) (x : BitString n) :
    (realLift1 φ).ofLp (ancillaEquiv n (x, false)) = -(φ.ofLp x).im := by
  simp [realLift1]

theorem realLift1_apply_true {n : ℕ} (φ : Cslib.Quantum.Qubits n) (x : BitString n) :
    (realLift1 φ).ofLp (ancillaEquiv n (x, true)) = (φ.ofLp x).re := by
  simp [realLift1]

theorem unliftAncilla_apply {n : ℕ} (w : EuclideanSpace ℝ (BitString (n + 1))) (x : BitString n) :
    (unliftAncilla w).ofLp x =
      ⟨w.ofLp (ancillaEquiv n (x, false)), w.ofLp (ancillaEquiv n (x, true))⟩ := by
  simp [unliftAncilla]

theorem unliftAncilla_realLift0 {n : ℕ} (φ : Cslib.Quantum.Qubits n) :
    unliftAncilla (realLift0 φ) = φ := by
  ext x
  simp [unliftAncilla, realLift0]

theorem unliftAncilla_realLift1 {n : ℕ} (φ : Cslib.Quantum.Qubits n) :
    unliftAncilla (realLift1 φ) = Complex.I • φ := by
  ext x
  apply Complex.ext
  · simp [unliftAncilla, realLift1]
  · simp [unliftAncilla, realLift1]

private lemma sum_ancilla {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : BitString (n + 1) → M) :
    ∑ u : BitString (n + 1), f u =
      ∑ x : BitString n, (f (ancillaEquiv n (x, false)) + f (ancillaEquiv n (x, true))) := by
  rw [← (ancillaEquiv n).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

theorem inner_unliftAncilla_re {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (BitString (n + 1))) :
    (inner ℂ (unliftAncilla w₁) (unliftAncilla w₂)).re = inner ℝ w₁ w₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Complex.re_sum]
  rw [sum_ancilla]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Pi.star_apply, unliftAncilla_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

theorem norm_unliftAncilla {n : ℕ} (w : EuclideanSpace ℝ (BitString (n + 1))) :
    ‖unliftAncilla w‖ = ‖w‖ := by
  have hsq : ‖unliftAncilla w‖ ^ 2 = ‖w‖ ^ 2 := by
    have h1 := inner_unliftAncilla_re w w
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h1
    rw [← h1, ← map_pow, ← RCLike.re_to_complex, RCLike.ofReal_re]
  have h1 : 0 ≤ ‖unliftAncilla w‖ := norm_nonneg _
  have h2 : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith

theorem norm_realLift0 {n : ℕ} (φ : Cslib.Quantum.Qubits n) : ‖realLift0 φ‖ = ‖φ‖ := by
  rw [← norm_unliftAncilla, unliftAncilla_realLift0]

theorem norm_realLift1 {n : ℕ} (φ : Cslib.Quantum.Qubits n) : ‖realLift1 φ‖ = ‖φ‖ := by
  rw [← norm_unliftAncilla, unliftAncilla_realLift1, norm_smul, Complex.norm_I, one_mul]

theorem inner_realLift0_realLift1 {n : ℕ} (φ : Cslib.Quantum.Qubits n) :
    inner ℝ (realLift0 φ) (realLift1 φ) = 0 := by
  rw [← inner_unliftAncilla_re, unliftAncilla_realLift0, unliftAncilla_realLift1,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  have him : ((‖φ‖ : ℂ) ^ 2).im = 0 := by norm_cast
  simp [Complex.mul_re, him]

theorem inner_unliftAncilla_eq_zero_of_orth {n : ℕ} (ψ : Cslib.Quantum.Qubits n)
    {w : EuclideanSpace ℝ (BitString (n + 1))}
    (h0 : inner ℝ (realLift0 ψ) w = 0) (h1 : inner ℝ (realLift1 ψ) w = 0) :
    inner ℂ ψ (unliftAncilla w) = 0 := by
  have hre : (inner ℂ ψ (unliftAncilla w)).re = 0 := by
    rw [← unliftAncilla_realLift0 ψ, inner_unliftAncilla_re, h0]
  have him : (inner ℂ ψ (unliftAncilla w)).im = 0 := by
    have h1' : (inner ℂ (Complex.I • ψ) (unliftAncilla w)).re = 0 := by
      rw [← unliftAncilla_realLift1 ψ, inner_unliftAncilla_re, h1]
    rw [inner_smul_left] at h1'
    simp only [Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h1'
    exact h1'
  exact Complex.ext hre him

/-- Marginal probability preservation: summing `|⟨x, b | ψ₀⟩|^2` over `b ∈ Bool` recovers
`π(x) = |⟨x | ψ⟩|^2`. -/
theorem realLift0_marginal_eq {n : ℕ} (φ : Cslib.Quantum.Qubits n) (x : BitString n) :
    realGroundStateDist (realLift0 φ).ofLp (ancillaEquiv n (x, false)) +
      realGroundStateDist (realLift0 φ).ofLp (ancillaEquiv n (x, true)) =
      groundStateDist φ x := by
  rw [realGroundStateDist_apply, realGroundStateDist_apply, groundStateDist_apply,
    realLift0_apply_false, realLift0_apply_true, Complex.sq_norm, Complex.normSq_apply]
  ring

/-! ### 2. Construction of $H'$, $P$, and $H_{\mathrm{R}} = H' + P$ -/

/-- The doubled real symmetric $(n+1)$-qubit Hamiltonian
$H' = A \otimes I + (B - B^T) \otimes \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$
where $H = A + i(B - B^T)$ (`main.tex` L289–292). -/
def realDoubledHamiltonian {n : ℕ} (H : Matrix (BitString n) (BitString n) ℂ) :
    Matrix (BitString (n + 1)) (BitString (n + 1)) ℝ :=
  Matrix.of fun u v ↦
    let p := (ancillaEquiv n).symm u
    let q := (ancillaEquiv n).symm v
    if p.2 = q.2 then
      (H p.1 q.1).re
    else if p.2 = false then
      -(H p.1 q.1).im
    else
      (H p.1 q.1).im

/-- Unit-norm real vector $|v_x\rangle = -\sin(\theta_x)|0\rangle + \cos(\theta_x)|1\rangle$
orthogonal to $(\mathrm{Re}(\psi_x), \mathrm{Im}(\psi_x))$ (`main.tex` L308). -/
noncomputable def phaseOrthVec {n : ℕ} (ψ : Cslib.Quantum.Qubits n) (x : BitString n) (b : Bool) :
    ℝ :=
  if b = false then -(ψ.ofLp x).im / ‖ψ.ofLp x‖ else (ψ.ofLp x).re / ‖ψ.ofLp x‖

/-- The positive semidefinite penalty term
$P = \sum_{x \in \{0,1\}^n} |x\rangle\langle x| \otimes |v_x\rangle\langle v_x|$
(`main.tex` L308). -/
noncomputable def phasePenaltyHamiltonian {n : ℕ} (ψ : Cslib.Quantum.Qubits n) :
    Matrix (BitString (n + 1)) (BitString (n + 1)) ℝ :=
  Matrix.of fun u v ↦
    let p := (ancillaEquiv n).symm u
    let q := (ancillaEquiv n).symm v
    if p.1 = q.1 then phaseOrthVec ψ p.1 p.2 * phaseOrthVec ψ p.1 q.2 else 0

/-- The real $(n+1)$-qubit Hamiltonian $H_{\mathrm{R}} = H'' = H' + P$ of Lemma 1
(`main.tex` L308). -/
noncomputable def realReducedHamiltonian {n : ℕ}
    (H : Matrix (BitString n) (BitString n) ℂ) (ψ : Cslib.Quantum.Qubits n) :
    Matrix (BitString (n + 1)) (BitString (n + 1)) ℝ :=
  realDoubledHamiltonian H + phasePenaltyHamiltonian ψ

theorem realDoubledHamiltonian_isHermitian {n : ℕ}
    {H : Matrix (BitString n) (BitString n) ℂ} (hH : H.IsHermitian) :
    (realDoubledHamiltonian H).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, realDoubledHamiltonian, Matrix.of_apply]
  have hxy : H ((ancillaEquiv n).symm v).1 ((ancillaEquiv n).symm u).1 =
      star (H ((ancillaEquiv n).symm u).1 ((ancillaEquiv n).symm v).1) :=
    (congr_fun (congr_fun hH.eq _) _).symm
  rw [hxy]
  cases hb : ((ancillaEquiv n).symm u).2 <;> cases hc : ((ancillaEquiv n).symm v).2 <;> simp

theorem phasePenaltyHamiltonian_isHermitian {n : ℕ} (ψ : Cslib.Quantum.Qubits n) :
    (phasePenaltyHamiltonian ψ).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, phasePenaltyHamiltonian, Matrix.of_apply]
  by_cases h : ((ancillaEquiv n).symm v).1 = ((ancillaEquiv n).symm u).1
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, ite_eq_left_iff.mpr fun hn ↦ (hn h.symm).elim,
      h, mul_comm]
  · have h' : ((ancillaEquiv n).symm u).1 ≠ ((ancillaEquiv n).symm v).1 := Ne.symm h
    simp [h, h']

theorem realReducedHamiltonian_isHermitian {n : ℕ}
    {H : Matrix (BitString n) (BitString n) ℂ} (hH : H.IsHermitian)
    (ψ : Cslib.Quantum.Qubits n) :
    (realReducedHamiltonian H ψ).IsHermitian :=
  (realDoubledHamiltonian_isHermitian hH).add (phasePenaltyHamiltonian_isHermitian ψ)

/-- Action of $H'$ intertwines with $H$ under `unliftAncilla`:
`unliftAncilla (H' w) = H (unliftAncilla w)`. -/
theorem unliftAncilla_realDoubledHamiltonian {n : ℕ}
    (H : Matrix (BitString n) (BitString n) ℂ)
    (w : EuclideanSpace ℝ (BitString (n + 1))) :
    unliftAncilla ((realDoubledHamiltonian H).toEuclideanLin w) =
      H.toEuclideanLin (unliftAncilla w) := by
  ext x
  simp only [unliftAncilla_apply]
  change (⟨∑ v, realDoubledHamiltonian H (ancillaEquiv n (x, false)) v * w.ofLp v,
      ∑ v, realDoubledHamiltonian H (ancillaEquiv n (x, true)) v * w.ofLp v⟩ : ℂ) =
    ∑ y, H x y * ⟨w.ofLp (ancillaEquiv n (y, false)), w.ofLp (ancillaEquiv n (y, true))⟩
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re]
    rw [sum_ancilla]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [realDoubledHamiltonian]
    ring
  · simp only [Complex.im_sum, Complex.mul_im]
    rw [sum_ancilla]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [realDoubledHamiltonian]
    ring

theorem realDoubledHamiltonian_realLift0 {n : ℕ}
    {H : Matrix (BitString n) (BitString n) ℂ} {φ : Cslib.Quantum.Qubits n} {E : ℝ}
    (hφ : H.toEuclideanLin φ = (E : ℂ) • φ) :
    (realDoubledHamiltonian H).toEuclideanLin (realLift0 φ) = E • realLift0 φ := by
  have hunlift : unliftAncilla ((realDoubledHamiltonian H).toEuclideanLin (realLift0 φ)) =
      unliftAncilla (E • realLift0 φ) := by
    rw [unliftAncilla_realDoubledHamiltonian, unliftAncilla_realLift0, hφ]
    ext x
    apply Complex.ext <;> simp [unliftAncilla, realLift0]
  ext u
  have hx := congr_fun (congr_arg WithLp.ofLp hunlift) ((ancillaEquiv n).symm u).1
  cases hb : ((ancillaEquiv n).symm u).2
  · have hu : ancillaEquiv n (((ancillaEquiv n).symm u).1, false) = u := by
      rw [← hb]; exact Equiv.apply_symm_apply _ _
    have hre := congr_arg Complex.re hx
    simp only [unliftAncilla_apply, hu] at hre
    exact hre
  · have hu : ancillaEquiv n (((ancillaEquiv n).symm u).1, true) = u := by
      rw [← hb]; exact Equiv.apply_symm_apply _ _
    have him := congr_arg Complex.im hx
    simp only [unliftAncilla_apply, hu] at him
    exact him

theorem realDoubledHamiltonian_realLift1 {n : ℕ}
    {H : Matrix (BitString n) (BitString n) ℂ} {φ : Cslib.Quantum.Qubits n} {E : ℝ}
    (hφ : H.toEuclideanLin φ = (E : ℂ) • φ) :
    (realDoubledHamiltonian H).toEuclideanLin (realLift1 φ) = E • realLift1 φ := by
  have hunlift : unliftAncilla ((realDoubledHamiltonian H).toEuclideanLin (realLift1 φ)) =
      unliftAncilla (E • realLift1 φ) := by
    rw [unliftAncilla_realDoubledHamiltonian, unliftAncilla_realLift1, map_smul, hφ, smul_comm]
    ext x
    apply Complex.ext <;> simp [unliftAncilla, realLift1]
  ext u
  have hx := congr_fun (congr_arg WithLp.ofLp hunlift) ((ancillaEquiv n).symm u).1
  cases hb : ((ancillaEquiv n).symm u).2
  · have hu : ancillaEquiv n (((ancillaEquiv n).symm u).1, false) = u := by
      rw [← hb]; exact Equiv.apply_symm_apply _ _
    have hre := congr_arg Complex.re hx
    simp only [unliftAncilla_apply, hu] at hre
    exact hre
  · have hu : ancillaEquiv n (((ancillaEquiv n).symm u).1, true) = u := by
      rw [← hb]; exact Equiv.apply_symm_apply _ _
    have him := congr_arg Complex.im hx
    simp only [unliftAncilla_apply, hu] at him
    exact him

theorem inner_phasePenaltyHamiltonian_nonneg {n : ℕ} (ψ : Cslib.Quantum.Qubits n)
    (w : EuclideanSpace ℝ (BitString (n + 1))) :
    0 ≤ inner ℝ w ((phasePenaltyHamiltonian ψ).toEuclideanLin w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hquad : (((phasePenaltyHamiltonian ψ).toEuclideanLin w).ofLp ⬝ᵥ star w.ofLp) =
      ∑ x : BitString n,
        (phaseOrthVec ψ x false * w.ofLp (ancillaEquiv n (x, false)) +
          phaseOrthVec ψ x true * w.ofLp (ancillaEquiv n (x, true))) ^ 2 := by
    simp only [dotProduct, star_trivial]
    rw [sum_ancilla]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heval : ∀ b : Bool,
        ((phasePenaltyHamiltonian ψ).toEuclideanLin w).ofLp (ancillaEquiv n (x, b)) =
          phaseOrthVec ψ x b *
            (phaseOrthVec ψ x false * w.ofLp (ancillaEquiv n (x, false)) +
              phaseOrthVec ψ x true * w.ofLp (ancillaEquiv n (x, true))) := by
      intro b
      change ∑ v, phasePenaltyHamiltonian ψ (ancillaEquiv n (x, b)) v * w.ofLp v = _
      rw [sum_ancilla]
      rw [Finset.sum_eq_single x]
      · simp [phasePenaltyHamiltonian]
        ring
      · intro y _ hyx
        simp [phasePenaltyHamiltonian, Ne.symm hyx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    rw [heval false, heval true]
    ring
  rw [hquad]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem phasePenaltyHamiltonian_realLift0 {n : ℕ} (ψ : Cslib.Quantum.Qubits n) :
    (phasePenaltyHamiltonian ψ).toEuclideanLin (realLift0 ψ) = 0 := by
  ext u
  change ∑ v, phasePenaltyHamiltonian ψ u v * (realLift0 ψ).ofLp v = 0
  rw [sum_ancilla]
  rw [Finset.sum_eq_single ((ancillaEquiv n).symm u).1]
  · simp only [phasePenaltyHamiltonian, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
      realLift0_apply_false, realLift0_apply_true, phaseOrthVec, Bool.true_eq_false]
    ring
  · intro y _ hy
    simp [phasePenaltyHamiltonian, Ne.symm hy]
  · intro hx; exact (hx (Finset.mem_univ _)).elim

theorem phasePenaltyHamiltonian_realLift1 {n : ℕ} {ψ : Cslib.Quantum.Qubits n}
    (hpos : HasPositiveSupport ψ.ofLp) :
    (phasePenaltyHamiltonian ψ).toEuclideanLin (realLift1 ψ) = realLift1 ψ := by
  ext u
  change ∑ v, phasePenaltyHamiltonian ψ u v * (realLift1 ψ).ofLp v = (realLift1 ψ).ofLp u
  set x := ((ancillaEquiv n).symm u).1 with hx_def
  set b := ((ancillaEquiv n).symm u).2 with hb_def
  have hnorm_ne : ‖ψ.ofLp x‖ ≠ 0 := norm_ne_zero_iff.mpr (hpos.apply x)
  have hsq : (ψ.ofLp x).im ^ 2 + (ψ.ofLp x).re ^ 2 = ‖ψ.ofLp x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [sum_ancilla]
  rw [Finset.sum_eq_single x]
  · simp only [phasePenaltyHamiltonian, Matrix.of_apply, Equiv.symm_apply_apply, ← hx_def,
      ← hb_def, ↓reduceIte, realLift1_apply_false, realLift1_apply_true]
    have hcoeff :
        phaseOrthVec ψ x false * -(ψ.ofLp x).im + phaseOrthVec ψ x true * (ψ.ofLp x).re =
          ‖ψ.ofLp x‖ := by
      simp only [phaseOrthVec, ↓reduceIte, Bool.true_eq_false]
      field_simp [hnorm_ne]
      linarith
    have hfac : phaseOrthVec ψ x b * phaseOrthVec ψ x false * -(ψ.ofLp x).im +
        phaseOrthVec ψ x b * phaseOrthVec ψ x true * (ψ.ofLp x).re =
        phaseOrthVec ψ x b *
          (phaseOrthVec ψ x false * -(ψ.ofLp x).im + phaseOrthVec ψ x true * (ψ.ofLp x).re) := by
      ring
    rw [hfac, hcoeff]
    have hu : (realLift1 ψ).ofLp u = if b = false then -(ψ.ofLp x).im else (ψ.ofLp x).re := by
      simp [realLift1, hx_def, hb_def]
    rw [hu, phaseOrthVec]
    cases b <;> simp [div_mul_cancel₀ _ hnorm_ne]
  · intro y _ hy
    simp [phasePenaltyHamiltonian, Ne.symm hy, ← hx_def]
  · intro hx; exact (hx (Finset.mem_univ _)).elim

theorem realReducedHamiltonian_realLift0 {n : ℕ}
    {H : Matrix (BitString n) (BitString n) ℂ} {ψ : Cslib.Quantum.Qubits n} {E : ℝ}
    (hψ : H.toEuclideanLin ψ = (E : ℂ) • ψ) :
    (realReducedHamiltonian H ψ).toEuclideanLin (realLift0 ψ) = E • realLift0 ψ := by
  unfold realReducedHamiltonian
  rw [map_add, LinearMap.add_apply, realDoubledHamiltonian_realLift0 hψ,
    phasePenaltyHamiltonian_realLift0, add_zero]

theorem realReducedHamiltonian_realLift1 {n : ℕ}
    {H : Matrix (BitString n) (BitString n) ℂ} {ψ : Cslib.Quantum.Qubits n} {E : ℝ}
    (hψ : H.toEuclideanLin ψ = (E : ℂ) • ψ) (hpos : HasPositiveSupport ψ.ofLp) :
    (realReducedHamiltonian H ψ).toEuclideanLin (realLift1 ψ) = (E + 1) • realLift1 ψ := by
  unfold realReducedHamiltonian
  rw [map_add, LinearMap.add_apply, realDoubledHamiltonian_realLift1 hψ,
    phasePenaltyHamiltonian_realLift1 hpos, add_smul, one_smul]

/-! ### 3. Rayleigh Lower Bound and Spectral Gap Proof (Lemma 1) -/

/-- General Rayleigh lower bound for $H_{\mathrm{R}}$ on vectors orthogonal to $|\psi_0\rangle$. -/
theorem realReducedHamiltonian_rayleigh_orth {n : ℕ}
    {H : Matrix (BitString n) (BitString n) ℂ} {ψ : Cslib.Quantum.Qubits n}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp)
    {w : EuclideanSpace ℝ (BitString (n + 1))} (horth : inner ℝ (realLift0 ψ) w = 0) :
    (groundEnergy hgs.isHermitian + min 1 (spectralGap hgs.isHermitian hgs.card_ge_two)) *
      ‖w‖ ^ 2 ≤ inner ℝ w ((realReducedHamiltonian H ψ).toEuclideanLin w) := by
  let E₁ := groundEnergy hgs.isHermitian
  let E₂ := secondEigenvalue hgs.isHermitian hgs.card_ge_two
  let γ := spectralGap hgs.isHermitian hgs.card_ge_two
  let α := inner ℝ (realLift1 ψ) w
  let w_perp : EuclideanSpace ℝ (BitString (n + 1)) := w - α • realLift1 ψ
  have hnorm1 : ‖realLift1 ψ‖ = 1 := by rw [norm_realLift1, hgs.norm_eq_one]
  have h10 : inner ℝ (realLift0 ψ) (realLift1 ψ) = 0 := inner_realLift0_realLift1 ψ
  have hw_eq : w = α • realLift1 ψ + w_perp := by simp [w_perp]
  have hw_orth0 : inner ℝ (realLift0 ψ) w_perp = 0 := by
    simp only [w_perp, inner_sub_right, real_inner_smul_right, horth, h10, mul_zero, sub_zero]
  have hw_orth1 : inner ℝ (realLift1 ψ) w_perp = 0 := by
    simp only [w_perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm1,
      one_pow, mul_one, sub_self, α]
  have hnorm_split : ‖w‖ ^ 2 = α ^ 2 + ‖w_perp‖ ^ 2 := by
    conv_lhs => rw [hw_eq]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have hsym : inner ℝ w_perp (realLift1 ψ) = 0 := by rw [real_inner_comm, hw_orth1]
    simp only [real_inner_self_eq_norm_sq, hnorm1, one_pow, hw_orth1, hsym]
    ring
  have hHR_sym : ((realReducedHamiltonian H ψ).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (realReducedHamiltonian_isHermitian hgs.isHermitian ψ)
  have hHR_psi1 : (realReducedHamiltonian H ψ).toEuclideanLin (realLift1 ψ) =
      (E₁ + 1) • realLift1 ψ :=
    realReducedHamiltonian_realLift1 hgs.isEigenvector hpos
  have hquad_split :
      inner ℝ w ((realReducedHamiltonian H ψ).toEuclideanLin w) =
        α ^ 2 * (E₁ + 1) + inner ℝ w_perp ((realReducedHamiltonian H ψ).toEuclideanLin w_perp) := by
    conv_lhs => rw [hw_eq]
    rw [map_add, map_smul, hHR_psi1, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    have hcross1 :
        inner ℝ (realLift1 ψ) ((realReducedHamiltonian H ψ).toEuclideanLin w_perp) = 0 := by
      rw [← hHR_sym, hHR_psi1, real_inner_smul_left, hw_orth1, mul_zero]
    have hcross2 : inner ℝ w_perp (realLift1 ψ) = 0 := by rw [real_inner_comm, hw_orth1]
    simp only [real_inner_self_eq_norm_sq, hnorm1, one_pow, hcross1, hcross2]
    ring
  have hperp_HR :
      E₂ * ‖w_perp‖ ^ 2 ≤ inner ℝ w_perp ((realReducedHamiltonian H ψ).toEuclideanLin w_perp) := by
    have hP : 0 ≤ inner ℝ w_perp ((phasePenaltyHamiltonian ψ).toEuclideanLin w_perp) :=
      inner_phasePenaltyHamiltonian_nonneg ψ w_perp
    have hH' : inner ℝ w_perp ((realDoubledHamiltonian H).toEuclideanLin w_perp) =
        (inner ℂ (unliftAncilla w_perp) (H.toEuclideanLin (unliftAncilla w_perp))).re := by
      rw [← unliftAncilla_realDoubledHamiltonian, inner_unliftAncilla_re]
    have hunlift_orth : inner ℂ ψ (unliftAncilla w_perp) = 0 :=
      inner_unliftAncilla_eq_zero_of_orth ψ hw_orth0 hw_orth1
    have hray := hgs.secondEigenvalue_mul_norm_sq_le_re_inner hunlift_orth
    rw [norm_unliftAncilla, RCLike.re_to_complex] at hray
    have hsplit : inner ℝ w_perp ((realReducedHamiltonian H ψ).toEuclideanLin w_perp) =
        inner ℝ w_perp ((realDoubledHamiltonian H).toEuclideanLin w_perp) +
          inner ℝ w_perp ((phasePenaltyHamiltonian ψ).toEuclideanLin w_perp) := by
      unfold realReducedHamiltonian
      rw [map_add, LinearMap.add_apply, inner_add_right]
    rw [hsplit, hH']
    linarith
  rw [hquad_split, hnorm_split]
  have hm1 : E₁ + min 1 γ ≤ E₁ + 1 := by linarith [min_le_left 1 γ]
  have hm2 : E₁ + min 1 γ ≤ E₂ := by
    have hle : min 1 γ ≤ γ := min_le_right 1 γ
    have hdef : γ = E₂ - E₁ := spectralGap_eq hgs.isHermitian hgs.card_ge_two
    linarith
  have h1 : (E₁ + min 1 γ) * α ^ 2 ≤ α ^ 2 * (E₁ + 1) := by
    nlinarith [sq_nonneg α]
  have h2 : (E₁ + min 1 γ) * ‖w_perp‖ ^ 2 ≤ E₂ * ‖w_perp‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
  linarith

/-- Helper: if a real symmetric matrix $A$ has unit eigenvector $v_0$ with eigenvalue $E_1$ and
satisfies $\langle w, A w \rangle \ge (E_1 + \delta) \|w\|^2$ for every $w \perp v_0$ with
$\delta > 0$, then $v_0$ is the unique ground state of $A$ with ground energy $E_1$ and
spectral gap at least $\delta$. -/
theorem isUniqueGroundState_of_rayleigh_orth {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hcard : 2 ≤ Fintype.card ι)
    {v₀ : EuclideanSpace ℝ ι} (hv₀ : ‖v₀‖ = 1) {E₁ δ : ℝ} (hδ : 0 < δ)
    (heig : A.toEuclideanLin v₀ = E₁ • v₀)
    (hray : ∀ w : EuclideanSpace ℝ ι, inner ℝ v₀ w = 0 →
      (E₁ + δ) * ‖w‖ ^ 2 ≤ inner ℝ w (A.toEuclideanLin w)) :
    groundEnergy hA = E₁ ∧
      E₁ + δ ≤ secondEigenvalue hA hcard ∧
      IsUniqueGroundState A v₀ ∧
      δ ≤ spectralGap hA hcard := by
  have hAsym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  -- Step 1: Lower bound ⟨v, A v⟩ ≥ E₁ ‖v‖² for every vector v, giving groundEnergy hA = E₁.
  have hge_all : ∀ v : EuclideanSpace ℝ ι, E₁ * ‖v‖ ^ 2 ≤ inner ℝ v (A.toEuclideanLin v) := by
    intro v
    let c := inner ℝ v₀ v
    let w := v - c • v₀
    have horth : inner ℝ v₀ w = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv₀,
        one_pow, mul_one, sub_self, c]
    have hv_eq : v = c • v₀ + w := by simp [w]
    have hnorm_sq : ‖v‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
      conv_lhs => rw [hv_eq]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
      have hsym : inner ℝ w v₀ = 0 := by rw [real_inner_comm, horth]
      simp only [real_inner_self_eq_norm_sq, hv₀, one_pow, horth, hsym]
      ring
    have hquad : inner ℝ v (A.toEuclideanLin v) = c ^ 2 * E₁ + inner ℝ w (A.toEuclideanLin w) := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, heig, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      have hc1 : inner ℝ v₀ (A.toEuclideanLin w) = 0 := by
        rw [← hAsym, heig, real_inner_smul_left, horth, mul_zero]
      have hc2 : inner ℝ w v₀ = 0 := by rw [real_inner_comm, horth]
      simp only [real_inner_self_eq_norm_sq, hv₀, one_pow, hc1, hc2]
      ring
    have hw := hray w horth
    rw [hquad, hnorm_sq]
    nlinarith [sq_nonneg ‖w‖]
  have hE1_eq : groundEnergy hA = E₁ := by
    apply le_antisymm
    · have hle := groundEnergy_mul_norm_sq_le_re_inner hA v₀
      rw [hv₀, one_pow, mul_one, heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv₀,
        one_pow, mul_one, RCLike.re_to_real] at hle
      exact hle
    · let j₀ := ascendingEigIndex ι ⟨0, Fintype.card_pos⟩
      let u₀ := hA.eigenvectorBasis j₀
      have hu₀_norm : ‖u₀‖ = 1 := hA.eigenvectorBasis.norm_eq_one j₀
      have h1 := hge_all u₀
      rw [hA.toEuclideanLin_eigenvectorBasis j₀, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu₀_norm, one_pow, mul_one, eigenvalues_ascendingEigIndex hA ⟨0, Fintype.card_pos⟩] at h1
      simpa [groundEnergy_eq_sortedEigenvalue] using h1
  -- Step 2: Lower bound secondEigenvalue hA hcard ≥ E₁ + δ via a 2D test vector in span{u₀, u₁}.
  have hE2_ge : E₁ + δ ≤ secondEigenvalue hA hcard := by
    let j₀ := ascendingEigIndex ι ⟨0, Fintype.card_pos⟩
    let j₁ := ascendingEigIndex ι ⟨1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := by
      intro heq
      have hfin := (ascendingEigIndex ι).injective heq
      have : (0 : ℕ) = 1 := congr_arg Fin.val hfin
      omega
    let u₀ := hA.eigenvectorBasis j₀
    let u₁ := hA.eigenvectorBasis j₁
    have hnorm_u0 : ‖u₀‖ = 1 := hA.eigenvectorBasis.norm_eq_one j₀
    have hnorm_u1 : ‖u₁‖ = 1 := hA.eigenvectorBasis.norm_eq_one j₁
    have hu01 : inner ℝ u₀ u₁ = 0 := hA.eigenvectorBasis.orthonormal.2 hj_ne
    let a0 := inner ℝ v₀ u₀
    let a1 := inner ℝ v₀ u₁
    have hex_w : ∃ w : EuclideanSpace ℝ ι, w ≠ 0 ∧ inner ℝ v₀ w = 0 ∧
        inner ℝ w (A.toEuclideanLin w) ≤ secondEigenvalue hA hcard * ‖w‖ ^ 2 := by
      have hbound : ∀ s t : ℝ,
          inner ℝ (s • u₀ + t • u₁) (A.toEuclideanLin (s • u₀ + t • u₁)) ≤
            secondEigenvalue hA hcard * ‖s • u₀ + t • u₁‖ ^ 2 := by
        intro s t
        have h10 : inner ℝ u₁ u₀ = 0 := by rw [real_inner_comm, hu01]
        have hn : ‖s • u₀ + t • u₁‖ ^ 2 = s ^ 2 + t ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right]
          simp only [real_inner_self_eq_norm_sq, hnorm_u0, hnorm_u1, one_pow, hu01, h10]
          ring
        have hq : inner ℝ (s • u₀ + t • u₁) (A.toEuclideanLin (s • u₀ + t • u₁)) =
            s ^ 2 * groundEnergy hA + t ^ 2 * secondEigenvalue hA hcard := by
          have hu0_eig : A.toEuclideanLin u₀ = groundEnergy hA • u₀ := by
            have h := hA.toEuclideanLin_eigenvectorBasis j₀
            rw [eigenvalues_ascendingEigIndex hA ⟨0, Fintype.card_pos⟩,
              ← groundEnergy_eq_sortedEigenvalue hA] at h
            simpa [u₀] using h
          have hu1_eig : A.toEuclideanLin u₁ = secondEigenvalue hA hcard • u₁ := by
            have h := hA.toEuclideanLin_eigenvectorBasis j₁
            rw [eigenvalues_ascendingEigIndex hA ⟨1, by omega⟩,
              ← secondEigenvalue_eq_sortedEigenvalue hA hcard] at h
            simpa [u₁] using h
          rw [map_add, map_smul, map_smul, hu0_eig, hu1_eig,
            inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
          simp only [real_inner_self_eq_norm_sq, hnorm_u0, hnorm_u1, one_pow, hu01, h10]
          ring
        rw [hq, hn]
        have hle := groundEnergy_le_secondEigenvalue hA hcard
        nlinarith [sq_nonneg s]
      by_cases ha0 : a0 = 0
      · refine ⟨u₀, ?_, ha0, by simpa [one_smul, zero_smul] using hbound 1 0⟩
        intro h0
        rw [h0, norm_zero] at hnorm_u0
        norm_num at hnorm_u0
      · let w := a1 • u₀ + (-a0) • u₁
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hinner := congr_arg (fun z ↦ inner ℝ u₁ z) hw0
          simp only [w, inner_add_right, real_inner_smul_right, inner_zero_right,
            real_inner_self_eq_norm_sq, hnorm_u1, one_pow, mul_one] at hinner
          have h10 : inner ℝ u₁ u₀ = 0 := by rw [real_inner_comm, hu01]
          rw [h10, mul_zero, zero_add] at hinner
          exact ha0 (neg_eq_zero.mp hinner)
        have hw_orth : inner ℝ v₀ w = 0 := by
          simp only [w, inner_add_right, real_inner_smul_right, a0, a1]
          ring
        exact ⟨w, hw_ne, hw_orth, hbound a1 (-a0)⟩
    obtain ⟨w, hw_ne, hw_orth, hw_ub⟩ := hex_w
    have hw_lb := hray w hw_orth
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    nlinarith
  have hgap : δ ≤ spectralGap hA hcard := by
    rw [spectralGap_eq]
    linarith
  refine ⟨hE1_eq, hE2_ge, ⟨hA, hcard, hv₀, ?_, by linarith⟩, hgap⟩
  simpa [hE1_eq] using heig

/-! ### 4. Sparsity, Single-Oracle Entry Evaluation, and Lemma 1 Statement -/

/-- Row sparsity bound for $H_{\mathrm{R}}$: if $H$ is $k$-local on $n \ge 1$ qubits, then each
row of $H_{\mathrm{R}}$ has at most $2(1 + n^k)$ nonzero entries (`main.tex` L277, L310). -/
theorem card_nonzero_row_realReducedHamiltonian {n k : ℕ} (hn : 1 ≤ n)
    {H : Matrix (BitString n) (BitString n) ℂ} (hH : IsKLocalHamiltonian k H)
    (ψ : Cslib.Quantum.Qubits n) (u : BitString (n + 1)) :
    (Finset.univ.filter fun v : BitString (n + 1) ↦ realReducedHamiltonian H ψ u v ≠ 0).card ≤
      2 * (1 + n ^ k) := by
  let x := ((ancillaEquiv n).symm u).1
  let S : Finset (BitString (n + 1)) :=
    (closedHammingBall k x ×ˢ (Finset.univ : Finset Bool)).map (ancillaEquiv n).toEmbedding
  have hsub : (Finset.univ.filter fun v : BitString (n + 1) ↦
      realReducedHamiltonian H ψ u v ≠ 0) ⊆ S := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [S, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
      Equiv.toEmbedding_apply]
    refine ⟨(ancillaEquiv n).symm v, ?_, Equiv.apply_symm_apply _ _⟩
    rw [mem_closedHammingBall]
    by_contra hgt
    push Not at hgt
    have hH0 : H x ((ancillaEquiv n).symm v).1 = 0 :=
      hH.apply_eq_zero_of_hammingDist_gt hgt
    have hne : x ≠ ((ancillaEquiv n).symm v).1 := by
      intro heq
      rw [heq, hammingDist_self] at hgt
      omega
    have hD0 : realDoubledHamiltonian H u v = 0 := by
      simp only [realDoubledHamiltonian, Matrix.of_apply, x] at *
      rw [hH0]
      simp
    have hP0 : phasePenaltyHamiltonian ψ u v = 0 := by
      simp [phasePenaltyHamiltonian, x, hne]
    apply hv
    simp [realReducedHamiltonian, hD0, hP0]
  calc (Finset.univ.filter fun v : BitString (n + 1) ↦ realReducedHamiltonian H ψ u v ≠ 0).card
      ≤ S.card := Finset.card_le_card hsub
    _ = (closedHammingBall k x).card * 2 := by
        simp [S, Finset.card_product]
    _ = 2 * (closedHammingBall k x).card := mul_comm _ _
    _ ≤ 2 * (1 + n ^ k) := Nat.mul_le_mul_left 2 (card_closedHammingBall_le hn k x)

/-- Single-oracle-call evaluation formula for $H_{\mathrm{R}}$ (`main.tex` L277–278, L310 footnote):
fixing the global phase so $\langle 0^n | \psi \rangle \in \mathbb{R} \setminus \{0\}$, every
matrix element of $H_{\mathrm{R}}$ is computed directly from `H` and at most one call to the
amplitude ratio `r = ψ(x) / ψ(0^n)`. -/
theorem realReducedHamiltonian_entry_from_ratio {n : ℕ}
    (H : Matrix (BitString n) (BitString n) ℂ) {ψ : Cslib.Quantum.Qubits n}
    (hpos : HasPositiveSupport ψ.ofLp)
    (h0_im : (ψ.ofLp (fun _ ↦ false)).im = 0)
    (u v : BitString (n + 1)) :
    let p := (ancillaEquiv n).symm u
    let q := (ancillaEquiv n).symm v
    let ratio : ℂ := ψ.ofLp p.1 / ψ.ofLp (fun _ ↦ false)
    realReducedHamiltonian H ψ u v =
      realDoubledHamiltonian H u v +
        if p.1 = q.1 then
          (if p.2 = false then -ratio.im / ‖ratio‖ else ratio.re / ‖ratio‖) *
            (if q.2 = false then -ratio.im / ‖ratio‖ else ratio.re / ‖ratio‖)
        else 0 := by
  dsimp only
  unfold realReducedHamiltonian phasePenaltyHamiltonian
  simp only [Matrix.add_apply, Matrix.of_apply]
  congr 1
  by_cases hpq : ((ancillaEquiv n).symm u).1 = ((ancillaEquiv n).symm v).1
  · simp only [hpq, ↓reduceIte]
    set x := ((ancillaEquiv n).symm v).1
    set z0 := ψ.ofLp (fun _ ↦ false)
    have hz0_ne : z0 ≠ 0 := hpos.apply _
    have hz0_eq : z0 = (z0.re : ℂ) := Complex.ext rfl (by simpa using h0_im)
    have hr_ne : z0.re ≠ 0 := by
      intro h0
      exact hz0_ne (by rw [hz0_eq, h0, Complex.ofReal_zero])
    have hratio : ψ.ofLp x / z0 = ((z0.re)⁻¹ : ℝ) • ψ.ofLp x := by
      rw [hz0_eq, div_eq_inv_mul, Complex.real_smul]
      push_cast
      rfl
    have hre : (ψ.ofLp x / z0).re = (z0.re)⁻¹ * (ψ.ofLp x).re := by
      rw [hratio, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (ψ.ofLp x / z0).im = (z0.re)⁻¹ * (ψ.ofLp x).im := by
      rw [hratio, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnorm : ‖ψ.ofLp x / z0‖ = |z0.re|⁻¹ * ‖ψ.ofLp x‖ := by
      rw [norm_div, div_eq_inv_mul]
      have hz0_norm : ‖z0‖ = |z0.re| := by
        conv_lhs => rw [hz0_eq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hz0_norm]
    let s : ℝ := if 0 < z0.re then 1 else -1
    have hs_sq : s * s = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hdiv_re : (ψ.ofLp x / z0).re / ‖ψ.ofLp x / z0‖ = s * ((ψ.ofLp x).re / ‖ψ.ofLp x‖) := by
      rw [hre, hnorm]
      by_cases hpos_r : 0 < z0.re
      · have hs : s = 1 := by simp [s, hpos_r]
        rw [hs, abs_of_pos hpos_r]
        field_simp [hr_ne]
      · have hneg_r : z0.re < 0 := lt_of_le_of_ne (not_lt.mp hpos_r) hr_ne
        have hs : s = -1 := by simp [s, hpos_r]
        rw [hs, abs_of_neg hneg_r]
        field_simp [hr_ne]
    have hdiv_im : -(ψ.ofLp x / z0).im / ‖ψ.ofLp x / z0‖ =
        s * (-(ψ.ofLp x).im / ‖ψ.ofLp x‖) := by
      rw [him, hnorm]
      by_cases hpos_r : 0 < z0.re
      · have hs : s = 1 := by simp [s, hpos_r]
        rw [hs, abs_of_pos hpos_r]
        field_simp [hr_ne]
      · have hneg_r : z0.re < 0 := lt_of_le_of_ne (not_lt.mp hpos_r) hr_ne
        have hs : s = -1 := by simp [s, hpos_r]
        rw [hs, abs_of_neg hneg_r]
        field_simp [hr_ne]
    have hmul_s : ∀ a b : ℝ, a * b = (s * a) * (s * b) := fun a b ↦ by
      calc a * b = (s * s) * (a * b) := by rw [hs_sq, one_mul]
        _ = (s * a) * (s * b) := by ring
    cases hb : ((ancillaEquiv n).symm u).2 <;> cases hc : ((ancillaEquiv n).symm v).2
    · simp only [phaseOrthVec, ↓reduceIte, hdiv_im]
      exact hmul_s _ _
    · simp only [phaseOrthVec, ↓reduceIte, Bool.true_eq_false, hdiv_im, hdiv_re]
      exact hmul_s _ _
    · simp only [phaseOrthVec, ↓reduceIte, Bool.true_eq_false, hdiv_im, hdiv_re]
      exact hmul_s _ _
    · simp only [phaseOrthVec, Bool.true_eq_false, ↓reduceIte, hdiv_re]
      exact hmul_s _ _
  · simp [hpq]

/-- **Lemma 1 (Reduction to real Hamiltonians, `lem:real`, `main.tex` L276–329)**:
For any $k$-local $n$-qubit ($n \ge 1$) Hermitian Hamiltonian $H$ with unique ground state $\psi$
satisfying Eq. `(eq:pos)` and spectral gap $\gamma > 0$, the real symmetric $(n+1)$-qubit
Hamiltonian $H_{\mathrm{R}} = \mathrm{realReducedHamiltonian}\ H\ \psi$ has:
1. unique ground state $|\psi_0\rangle = \mathrm{Re}(|\psi\rangle)|0\rangle +
   \mathrm{Im}(|\psi\rangle)|1\rangle$ (`realLift0 ψ`) with the same ground energy $\lambda_1(H)$,
2. spectral gap at least $\min\{1, \gamma\}$,
3. row sparsity at most $2(1 + n^k) = O(n^k)$. -/
theorem lemma_reduction_to_real {n k : ℕ} (hn : 1 ≤ n)
    {H : Matrix (BitString n) (BitString n) ℂ} (hloc : IsKLocalHamiltonian k H)
    {ψ : Cslib.Quantum.Qubits n} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp) :
    let HR := realReducedHamiltonian H ψ
    ∃ (hHR : HR.IsHermitian) (hcard : 2 ≤ Fintype.card (BitString (n + 1))),
      IsUniqueGroundState HR (realLift0 ψ) ∧
      groundEnergy hHR = groundEnergy hgs.isHermitian ∧
      min 1 (spectralGap hgs.isHermitian hgs.card_ge_two) ≤ spectralGap hHR hcard ∧
      (∀ u : BitString (n + 1),
        (Finset.univ.filter fun v : BitString (n + 1) ↦ HR u v ≠ 0).card ≤ 2 * (1 + n ^ k)) := by
  have hHR : (realReducedHamiltonian H ψ).IsHermitian :=
    realReducedHamiltonian_isHermitian hgs.isHermitian ψ
  have hcard : 2 ≤ Fintype.card (BitString (n + 1)) := by
    rw [card_bitString]
    have hpow : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hδ : 0 < min 1 (spectralGap hgs.isHermitian hgs.card_ge_two) :=
    lt_min zero_lt_one hgs.spectralGap_pos
  have hres := isUniqueGroundState_of_rayleigh_orth hHR hcard
    (by rw [norm_realLift0, hgs.norm_eq_one]) hδ
    (realReducedHamiltonian_realLift0 hgs.isEigenvector)
    (fun w horth ↦ realReducedHamiltonian_rayleigh_orth hgs hpos horth)
  exact ⟨hHR, hcard, hres.2.2.1, hres.1, hres.2.2.2,
    fun u ↦ card_nonzero_row_realReducedHamiltonian hn hloc ψ u⟩

/-- Existence of a unit global phase $c \in \mathbb{C}$ ($‖c‖ = 1$) such that the real lift
`realLift0 (c • ψ)` is strictly nonzero on all $2^{n+1}$ computational basis states. -/
theorem exists_phase_realLift0_posSupport {n : ℕ} {ψ : Cslib.Quantum.Qubits n}
    (hpos : HasPositiveSupport ψ.ofLp) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ HasPositiveSupport (realLift0 (c • ψ)).ofLp := by
  let bad : Set ℝ :=
    ⋃ x : BitString n,
      {t : ℝ | ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).re = 0} ∪
      {t : ℝ | ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).im = 0}
  have hre_formula : ∀ (x : BitString n) (t : ℝ),
      ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).re = (ψ.ofLp x).re - t * (ψ.ofLp x).im := by
    intro x t
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im]
    ring
  have him_formula : ∀ (x : BitString n) (t : ℝ),
      ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).im = (ψ.ofLp x).im + t * (ψ.ofLp x).re := by
    intro x t
    simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im]
    ring
  have hbad_fin : bad.Finite := by
    refine Set.finite_iUnion fun x ↦ Set.Finite.union ?_ ?_
    · by_cases him : (ψ.ofLp x).im = 0
      · have hre : (ψ.ofLp x).re ≠ 0 := fun hr ↦ hpos.apply x (Complex.ext hr him)
        have hempty : {t : ℝ | ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).re = 0} = ∅ := by
          ext t
          simp [hre_formula, him, hre]
        rw [hempty]
        exact Set.finite_empty
      · have hsing : {t : ℝ | ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).re = 0} =
            {(ψ.ofLp x).re / (ψ.ofLp x).im} := by
          ext t
          rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hre_formula]
          constructor
          · intro h
            have h1 : t * (ψ.ofLp x).im = (ψ.ofLp x).re := by linarith
            exact eq_div_of_mul_eq him h1
          · intro h
            rw [h, div_mul_cancel₀ _ him, sub_self]
        rw [hsing]
        exact Set.finite_singleton _
    · by_cases hre : (ψ.ofLp x).re = 0
      · have him : (ψ.ofLp x).im ≠ 0 := fun hi ↦ hpos.apply x (Complex.ext hre hi)
        have hempty : {t : ℝ | ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).im = 0} = ∅ := by
          ext t
          simp [him_formula, hre, him]
        rw [hempty]
        exact Set.finite_empty
      · have hsing : {t : ℝ | ((1 + (t : ℂ) * Complex.I) * ψ.ofLp x).im = 0} =
            {-(ψ.ofLp x).im / (ψ.ofLp x).re} := by
          ext t
          rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, him_formula]
          constructor
          · intro h
            have h1 : t * (ψ.ofLp x).re = -(ψ.ofLp x).im := by linarith
            exact eq_div_of_mul_eq hre h1
          · intro h
            rw [h, div_mul_cancel₀ _ hre, add_neg_cancel]
        rw [hsing]
        exact Set.finite_singleton _
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht_not : t ∉ bad := ht.2
  let z : ℂ := 1 + (t : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp [z] at hre
  let c : ℂ := z / (‖z‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz_ne)]
  refine ⟨c, hc_norm, hasPositiveSupport_iff.mpr fun u ↦ ?_⟩
  set p := (ancillaEquiv n).symm u
  have hre_ne : (z * ψ.ofLp p.1).re ≠ 0 := by
    intro h0
    exact ht_not (Set.mem_iUnion.mpr ⟨p.1, Or.inl h0⟩)
  have him_ne : (z * ψ.ofLp p.1).im ≠ 0 := by
    intro h0
    exact ht_not (Set.mem_iUnion.mpr ⟨p.1, Or.inr h0⟩)
  have hnorm_pos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
  simp only [realLift0, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, c, div_mul_eq_mul_div]
  change (if p.2 = false then (z * ψ.ofLp p.1 / ↑‖z‖).re else (z * ψ.ofLp p.1 / ↑‖z‖).im) ≠ 0
  cases p.2
  · simp only [↓reduceIte, Complex.div_ofReal_re]
    exact div_ne_zero hre_ne hnorm_pos
  · simp only [Bool.true_eq_false, ↓reduceIte, Complex.div_ofReal_im]
    exact div_ne_zero him_ne hnorm_pos

end Papers.arxiv_2207_07044

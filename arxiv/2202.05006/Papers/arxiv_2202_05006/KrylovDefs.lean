module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v1), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Krylov Space Foundations, Lanczos Operators, and Finite-Dimensional Evolution

Foundational definitions and API for *Ultimate Speed Limits to the Growth of Operator
Complexity* (`arXiv:2202.05006v1`):
1. Lanczos coefficient sequence predicates (`IsLanczosSeq`, `IsStrictLanczosSeq`).
2. Algebraic Liouvillian superoperator $\mathcal{L} = [H, \cdot]$ and trace inner product
   properties (`KCbound.tex:302–310`).
3. Finite-dimensional Krylov space (`KrylovSpaceFin D`), ladder operators $\mathcal{L}_\pm$,
   Liouvillian $\mathcal{L}$, anti-Hermitian conjugate $\mathcal{B}$, complexity operator
   $\mathcal{K}$, $\tilde{\mathcal{K}} = [\mathcal{L}, \mathcal{B}]$, unitary evolution
   `evolveFin`, real amplitudes `amplitudeFin`, and Krylov complexity `krylovComplexityFin`.
(Infinite-dimensional `lp` operators and trajectories live in `KrylovInfDefs.lean`.)
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace LinearPMap Matrix
open Filter

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. Lanczos Coefficient Sequences -/

/-- A sequence `b : ℕ → ℝ` is a valid Lanczos hopping sequence for Krylov dimension `D : ℕ∞`
when `b 0 = 0`, every `b n ≥ 0`, and `b n = 0` for all `n ≥ D`. -/
def IsLanczosSeq (D : ℕ∞) (b : ℕ → ℝ) : Prop :=
  b 0 = 0 ∧ (∀ n : ℕ, 0 ≤ b n) ∧ ∀ n : ℕ, D ≤ (n : ℕ∞) → b n = 0

lemma isLanczosSeq_iff (D : ℕ∞) (b : ℕ → ℝ) :
    IsLanczosSeq D b ↔
      b 0 = 0 ∧ (∀ n : ℕ, 0 ≤ b n) ∧ ∀ n : ℕ, D ≤ (n : ℕ∞) → b n = 0 :=
  Iff.rfl

lemma IsLanczosSeq.b_zero {D : ℕ∞} {b : ℕ → ℝ} (hb : IsLanczosSeq D b) : b 0 = 0 :=
  hb.1

lemma IsLanczosSeq.b_nonneg {D : ℕ∞} {b : ℕ → ℝ} (hb : IsLanczosSeq D b) (n : ℕ) :
    0 ≤ b n :=
  hb.2.1 n

lemma IsLanczosSeq.b_ge_dim {D : ℕ∞} {b : ℕ → ℝ} (hb : IsLanczosSeq D b) {n : ℕ}
    (hn : D ≤ (n : ℕ∞)) : b n = 0 :=
  hb.2.2 n hn

/-- A Lanczos sequence `b` is strict for Krylov dimension `D : ℕ∞` if in addition `b n > 0`
for all `1 ≤ n < D` (ensuring the Lanczos algorithm does not terminate before step `D`). -/
def IsStrictLanczosSeq (D : ℕ∞) (b : ℕ → ℝ) : Prop :=
  IsLanczosSeq D b ∧ ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) < D → 0 < b n

lemma isStrictLanczosSeq_iff (D : ℕ∞) (b : ℕ → ℝ) :
    IsStrictLanczosSeq D b ↔
      IsLanczosSeq D b ∧ ∀ n : ℕ, 1 ≤ n → (n : ℕ∞) < D → 0 < b n :=
  Iff.rfl

lemma IsStrictLanczosSeq.toIsLanczosSeq {D : ℕ∞} {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq D b) : IsLanczosSeq D b :=
  hb.1

lemma IsStrictLanczosSeq.b_pos {D : ℕ∞} {b : ℕ → ℝ} (hb : IsStrictLanczosSeq D b)
    {n : ℕ} (hn1 : 1 ≤ n) (hnD : (n : ℕ∞) < D) : 0 < b n :=
  hb.2 n hn1 hnD

lemma IsStrictLanczosSeq.b_ne_zero {D : ℕ∞} {b : ℕ → ℝ} (hb : IsStrictLanczosSeq D b)
    {n : ℕ} (hn1 : 1 ≤ n) (hnD : (n : ℕ∞) < D) : b n ≠ 0 :=
  (hb.b_pos hn1 hnD).ne'

/-! ### 2. Algebraic Liouvillian Superoperator (`KCbound.tex:302–310`) -/

/-- The Liouvillian superoperator $\mathcal{L}(A) = [H, A] = H A - A H$ on an associative
$\mathbb{C}$-algebra `E`. -/
def liouvillianMap {E : Type*} [Ring E] [Algebra ℂ E] (H : E) : E →ₗ[ℂ] E where
  toFun A := H * A - A * H
  map_add' A B := by simp only [mul_add, add_mul]; abel
  map_smul' c A := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply, smul_sub]

lemma liouvillianMap_def {E : Type*} [Ring E] [Algebra ℂ E] (H : E) :
    (liouvillianMap H : E → E) = fun A ↦ H * A - A * H := by
  ext A
  unfold liouvillianMap
  rfl

@[simp]
lemma liouvillianMap_apply {E : Type*} [Ring E] [Algebra ℂ E] (H A : E) :
    liouvillianMap H A = H * A - A * H := by
  unfold liouvillianMap
  rfl

/-- Hilbert–Schmidt trace inner product $\langle A | B \rangle_{\mathrm{tr}} =
\mathrm{Tr}(A^\dagger B)$ on `Matrix N N ℂ`. -/
def traceInner {N : Type*} [Fintype N] (A B : Matrix N N ℂ) : ℂ :=
  (Aᴴ * B).trace

lemma traceInner_def {N : Type*} [Fintype N] (A B : Matrix N N ℂ) :
    traceInner A B = (Aᴴ * B).trace := by
  unfold traceInner
  rfl

@[simp]
lemma traceInner_apply {N : Type*} [Fintype N] (A B : Matrix N N ℂ) :
    traceInner A B = (Aᴴ * B).trace := by
  unfold traceInner
  rfl

/-- Property (1) (`KCbound.tex:307`): for Hermitian $H$, $\mathcal{L} = [H, \cdot]$ is
symmetric with respect to `traceInner`. -/
theorem traceInner_liouvillianMap {N : Type*} [Fintype N] [DecidableEq N]
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (A B : Matrix N N ℂ) :
    traceInner A (liouvillianMap H B) = traceInner (liouvillianMap H A) B := by
  simp only [traceInner_apply, liouvillianMap_apply, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [← Matrix.mul_assoc Aᴴ H B, Matrix.mul_assoc H Aᴴ B,
    Matrix.trace_mul_comm H (Aᴴ * B), Matrix.mul_assoc Aᴴ B H]

/-- Property (2) (`KCbound.tex:308`): for Hermitian $A$, $\langle A | \mathcal{L} A \rangle = 0$
under the trace inner product, so $A$ and $\mathcal{L} A$ are orthogonal. -/
theorem traceInner_liouvillianMap_self {N : Type*} [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    traceInner A (liouvillianMap H A) = 0 := by
  simp only [traceInner_apply, liouvillianMap_apply, hA.eq, Matrix.mul_sub, Matrix.trace_sub]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * H) A, sub_self]

/-- Abstract orthogonality from a vanishing inner product $\langle \mathcal{O}, \mathcal{L}
\mathcal{O} \rangle = 0$. -/
private lemma inner_self_liouvillian_eq_zero_iff_ortho {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (L : H →ₗ[ℂ] H) (O : H) :
    ⟪O, L O⟫_ℂ = 0 ↔ ⟪L O, O⟫_ℂ = 0 := by
  rw [← inner_conj_symm O (L O), map_eq_zero]

/-! ### 3. Finite-Dimensional Krylov Space and Operators -/

/-- Canonical $D$-dimensional Krylov Hilbert space $\mathbb{C}^D$ with $\ell^2$ inner product. -/
public abbrev KrylovSpaceFin (D : ℕ) : Type :=
  EuclideanSpace ℂ (Fin D)

/-- The $n$-th Krylov basis ket $|\mathcal{O}_n\rangle$ in `KrylovSpaceFin D`. -/
def ketFin (D : ℕ) (n : Fin D) : KrylovSpaceFin D :=
  EuclideanSpace.single n (1 : ℂ)

lemma ketFin_def (D : ℕ) (n : Fin D) : ketFin D n = EuclideanSpace.single n (1 : ℂ) := by
  unfold ketFin
  rfl

@[simp]
lemma ketFin_ofLp (D : ℕ) (n k : Fin D) :
    (ketFin D n).ofLp k = if k = n then 1 else 0 := by
  simp [ketFin_def]

lemma orthonormal_ketFin (D : ℕ) : Orthonormal ℂ (ketFin D) := by
  simpa only [show ketFin D = fun i ↦ EuclideanSpace.single i (1 : ℂ) from funext (ketFin_def D)]
    using EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin D)

lemma inner_ketFin (D : ℕ) (m n : Fin D) :
    ⟪ketFin D m, ketFin D n⟫_ℂ = if m = n then 1 else 0 := by
  rw [ketFin_def, ketFin_def, EuclideanSpace.inner_single_left]
  simp

lemma inner_ketFin_left (D : ℕ) (n : Fin D) (ψ : KrylovSpaceFin D) :
    ⟪ketFin D n, ψ⟫_ℂ = ψ.ofLp n := by
  rw [ketFin_def, EuclideanSpace.inner_single_left, map_one, one_mul]

lemma inner_ketFin_right (D : ℕ) (ψ : KrylovSpaceFin D) (n : Fin D) :
    ⟪ψ, ketFin D n⟫_ℂ = starRingEnd ℂ (ψ.ofLp n) := by
  rw [ketFin_def, EuclideanSpace.inner_single_right, one_mul]

lemma isNormalizedState_ketFin (D : ℕ) (n : Fin D) :
    QuantumInformation.IsNormalizedState (ketFin D n) := by
  rw [QuantumInformation.isNormalizedState_iff, ketFin_def]
  simp

/-- The Krylov raising operator $\mathcal{L}_+$ acting by
$\mathcal{L}_+ |\mathcal{O}_n\rangle = b_{n+1} |\mathcal{O}_{n+1}\rangle$. -/
def raisingOpFin (D : ℕ) (b : ℕ → ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D where
  toFun ψ := WithLp.toLp 2 fun i : Fin D ↦
    if h : 0 < (i : ℕ) then (b i : ℂ) * ψ.ofLp ⟨i - 1, by omega⟩ else 0
  map_add' ψ₁ ψ₂ := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c ψ := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_left_comm]

lemma raisingOpFin_def (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    raisingOpFin D b ψ = WithLp.toLp 2 fun i : Fin D ↦
      if h : 0 < (i : ℕ) then (b i : ℂ) * ψ.ofLp ⟨i - 1, by omega⟩ else 0 := by
  unfold raisingOpFin
  rfl

@[simp]
lemma raisingOpFin_ofLp (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) (i : Fin D) :
    (raisingOpFin D b ψ).ofLp i =
      if h : 0 < (i : ℕ) then (b i : ℂ) * ψ.ofLp ⟨i - 1, by omega⟩ else 0 := by
  unfold raisingOpFin
  rfl

lemma raisingOpFin_ketFin (D : ℕ) (b : ℕ → ℝ) (n : Fin D) :
    raisingOpFin D b (ketFin D n) =
      if h : (n : ℕ) + 1 < D then (b ((n : ℕ) + 1) : ℂ) • ketFin D ⟨n + 1, h⟩ else 0 := by
  ext i
  rw [raisingOpFin_ofLp]
  split_ifs with hi hn hni
  · have h1 : (⟨(i : ℕ) - 1, by omega⟩ : Fin D) = n ↔ i = ⟨n + 1, hn⟩ := by
      simp [Fin.ext_iff]; omega
    simp only [ketFin_ofLp, h1, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h0
    · subst h0; rfl
    · rfl
  · have hneq : (⟨(i : ℕ) - 1, by omega⟩ : Fin D) ≠ n := by
      intro h0
      have := congrArg Fin.val h0
      dsimp at this
      omega
    simp [hneq]
  · simp only [ketFin_ofLp, PiLp.smul_apply, smul_eq_mul]
    split_ifs with h0
    · subst h0; simp at hi
    · simp
  · simp

/-- The Krylov lowering operator $\mathcal{L}_-$ acting by
$\mathcal{L}_- |\mathcal{O}_n\rangle = b_n |\mathcal{O}_{n-1}\rangle$ (with
$\mathcal{L}_- |\mathcal{O}_0\rangle = 0$). -/
def loweringOpFin (D : ℕ) (b : ℕ → ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D where
  toFun ψ := WithLp.toLp 2 fun i : Fin D ↦
    if h : (i : ℕ) + 1 < D then (b ((i : ℕ) + 1) : ℂ) * ψ.ofLp ⟨i + 1, h⟩ else 0
  map_add' ψ₁ ψ₂ := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c ψ := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_left_comm]

lemma loweringOpFin_def (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    loweringOpFin D b ψ = WithLp.toLp 2 fun i : Fin D ↦
      if h : (i : ℕ) + 1 < D then (b ((i : ℕ) + 1) : ℂ) * ψ.ofLp ⟨i + 1, h⟩ else 0 := by
  unfold loweringOpFin
  rfl

@[simp]
lemma loweringOpFin_ofLp (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) (i : Fin D) :
    (loweringOpFin D b ψ).ofLp i =
      if h : (i : ℕ) + 1 < D then (b ((i : ℕ) + 1) : ℂ) * ψ.ofLp ⟨i + 1, h⟩ else 0 := by
  unfold loweringOpFin
  rfl

lemma loweringOpFin_ketFin (D : ℕ) (b : ℕ → ℝ) (n : Fin D) :
    loweringOpFin D b (ketFin D n) =
      if h : 0 < (n : ℕ) then (b n : ℂ) • ketFin D ⟨n - 1, by omega⟩ else 0 := by
  ext i
  rw [loweringOpFin_ofLp]
  split_ifs with hi hn hni
  · have h1 : (⟨(i : ℕ) + 1, hi⟩ : Fin D) = n ↔ i = ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp only [ketFin_ofLp, h1, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h0
    · have : (i : ℕ) + 1 = (n : ℕ) := by rw [h0]; dsimp; omega
      rw [this]
    · rfl
  · have hneq : (⟨(i : ℕ) + 1, hi⟩ : Fin D) ≠ n := by
      intro h0
      have := congrArg Fin.val h0
      dsimp at this
      omega
    simp [hneq]
  · simp only [PiLp.smul_apply, ketFin_ofLp, smul_eq_mul]
    split_ifs with h0
    · exfalso; have := congrArg Fin.val h0; dsimp at this; omega
    · simp
  · simp

/-- $\mathcal{L}_-$ is the formal adjoint of $\mathcal{L}_+$ on `KrylovSpaceFin D`. -/
theorem inner_raisingOpFin_eq_loweringOpFin (D : ℕ) (b : ℕ → ℝ)
    (x y : KrylovSpaceFin D) :
    ⟪raisingOpFin D b x, y⟫_ℂ = ⟪x, loweringOpFin D b y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, raisingOpFin_ofLp, loweringOpFin_ofLp]
  cases D with
  | zero => simp
  | succ d =>
    have hl : (∑ i : Fin (d + 1),
        y.ofLp i * (starRingEnd ℂ) (if h : 0 < (i : ℕ) then
          (b i : ℂ) * x.ofLp ⟨i - 1, by omega⟩ else 0)) =
        ∑ k : Fin d, (b ((k : ℕ) + 1) : ℂ) *
          (starRingEnd ℂ) (x.ofLp k.castSucc) * y.ofLp k.succ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, map_zero, mul_zero, zero_add,
        Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hx : (⟨(k : ℕ), Nat.lt_trans k.isLt (Nat.lt_succ_self d)⟩ : Fin (d + 1)) =
          k.castSucc := rfl
      simp only [map_mul, Complex.conj_ofReal]
      rw [hx]
      ring
    have hr : (∑ j : Fin (d + 1),
        (if h : (j : ℕ) + 1 < d + 1 then
          (b ((j : ℕ) + 1) : ℂ) * y.ofLp ⟨j + 1, h⟩ else 0) * (starRingEnd ℂ) (x.ofLp j)) =
        ∑ k : Fin d, (b ((k : ℕ) + 1) : ℂ) *
          (starRingEnd ℂ) (x.ofLp k.castSucc) * y.ofLp k.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, zero_mul, add_zero, Fin.val_castSucc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dite_eq_left (Nat.add_lt_add_right k.isLt 1)]
      have heq : (⟨(k : ℕ) + 1, Nat.add_lt_add_right k.isLt 1⟩ : Fin (d + 1)) = k.succ := rfl
      rw [heq]
      ring
    exact hl.trans hr.symm

theorem inner_loweringOpFin_eq_raisingOpFin (D : ℕ) (b : ℕ → ℝ)
    (x y : KrylovSpaceFin D) :
    ⟪loweringOpFin D b x, y⟫_ℂ = ⟪x, raisingOpFin D b y⟫_ℂ := by
  rw [← inner_conj_symm (loweringOpFin D b x) y, ← inner_raisingOpFin_eq_loweringOpFin,
    inner_conj_symm]

/-- The tridiagonal Liouvillian $\mathcal{L} = \mathcal{L}_+ + \mathcal{L}_-$ on
`KrylovSpaceFin D`. -/
def liouvillianFin (D : ℕ) (b : ℕ → ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D :=
  raisingOpFin D b + loweringOpFin D b

lemma liouvillianFin_def (D : ℕ) (b : ℕ → ℝ) :
    liouvillianFin D b = raisingOpFin D b + loweringOpFin D b := by
  unfold liouvillianFin
  rfl

@[simp]
lemma liouvillianFin_apply (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    liouvillianFin D b ψ = raisingOpFin D b ψ + loweringOpFin D b ψ := by
  unfold liouvillianFin
  rfl

theorem isSymmetric_liouvillianFin (D : ℕ) (b : ℕ → ℝ) :
    (liouvillianFin D b).IsSymmetric := by
  intro x y
  simp only [liouvillianFin_apply, inner_add_left, inner_add_right]
  rw [inner_raisingOpFin_eq_loweringOpFin, inner_loweringOpFin_eq_raisingOpFin, add_comm]

theorem liouvillianFin_ketFin (D : ℕ) (b : ℕ → ℝ) (n : Fin D) :
    liouvillianFin D b (ketFin D n) =
      (if h : (n : ℕ) + 1 < D then (b ((n : ℕ) + 1) : ℂ) • ketFin D ⟨n + 1, h⟩ else 0) +
      (if h : 0 < (n : ℕ) then (b n : ℂ) • ketFin D ⟨n - 1, by omega⟩ else 0) := by
  rw [liouvillianFin_apply, raisingOpFin_ketFin, loweringOpFin_ketFin]

/-- The anti-Hermitian conjugate operator $\mathcal{B} = \mathcal{L}_+ - \mathcal{L}_-$ on
`KrylovSpaceFin D` (`KCbound.tex:341, 500`). -/
def conjugateOpFin (D : ℕ) (b : ℕ → ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D :=
  raisingOpFin D b - loweringOpFin D b

lemma conjugateOpFin_def (D : ℕ) (b : ℕ → ℝ) :
    conjugateOpFin D b = raisingOpFin D b - loweringOpFin D b := by
  unfold conjugateOpFin
  rfl

@[simp]
lemma conjugateOpFin_apply (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    conjugateOpFin D b ψ = raisingOpFin D b ψ - loweringOpFin D b ψ := by
  unfold conjugateOpFin
  rfl

theorem inner_conjugateOpFin_skew (D : ℕ) (b : ℕ → ℝ) (x y : KrylovSpaceFin D) :
    ⟪conjugateOpFin D b x, y⟫_ℂ = -⟪x, conjugateOpFin D b y⟫_ℂ := by
  simp only [conjugateOpFin_apply, inner_sub_left, inner_sub_right]
  rw [inner_raisingOpFin_eq_loweringOpFin, inner_loweringOpFin_eq_raisingOpFin]
  ring

theorem conjugateOpFin_ketFin (D : ℕ) (b : ℕ → ℝ) (n : Fin D) :
    conjugateOpFin D b (ketFin D n) =
      (if h : (n : ℕ) + 1 < D then (b ((n : ℕ) + 1) : ℂ) • ketFin D ⟨n + 1, h⟩ else 0) -
      (if h : 0 < (n : ℕ) then (b n : ℂ) • ketFin D ⟨n - 1, by omega⟩ else 0) := by
  rw [conjugateOpFin_apply, raisingOpFin_ketFin, loweringOpFin_ketFin]

/-- The Krylov complexity operator $\mathcal{K} = \sum_{n=0}^{D-1} n |\mathcal{O}_n\rangle
\langle \mathcal{O}_n|$ on `KrylovSpaceFin D` (`KCbound.tex:317`). -/
def complexityOpFin (D : ℕ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D where
  toFun ψ := WithLp.toLp 2 fun i : Fin D ↦ ((i : ℕ) : ℂ) * ψ.ofLp i
  map_add' ψ₁ ψ₂ := by ext i; simp [mul_add]
  map_smul' c ψ := by ext i; simp [mul_left_comm]

lemma complexityOpFin_def (D : ℕ) (ψ : KrylovSpaceFin D) :
    complexityOpFin D ψ = WithLp.toLp 2 fun i : Fin D ↦ ((i : ℕ) : ℂ) * ψ.ofLp i := by
  unfold complexityOpFin
  rfl

@[simp]
lemma complexityOpFin_ofLp (D : ℕ) (ψ : KrylovSpaceFin D) (i : Fin D) :
    (complexityOpFin D ψ).ofLp i = ((i : ℕ) : ℂ) * ψ.ofLp i := by
  unfold complexityOpFin
  rfl

lemma complexityOpFin_ketFin (D : ℕ) (n : Fin D) :
    complexityOpFin D (ketFin D n) = ((n : ℕ) : ℂ) • ketFin D n := by
  ext i
  simp only [complexityOpFin_ofLp, ketFin_ofLp, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; rfl
  · simp

theorem isSymmetric_complexityOpFin (D : ℕ) : (complexityOpFin D).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, complexityOpFin_ofLp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, Complex.conj_natCast]
  ring

/-- The commutator $\tilde{\mathcal{K}} = [\mathcal{L}, \mathcal{B}]$ on `KrylovSpaceFin D`
(`KCbound.tex:341, 506`). -/
def tildeKFin (D : ℕ) (b : ℕ → ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D :=
  QuantumInformation.commutatorOp (liouvillianFin D b) (conjugateOpFin D b)

lemma tildeKFin_def (D : ℕ) (b : ℕ → ℝ) :
    tildeKFin D b = QuantumInformation.commutatorOp (liouvillianFin D b) (conjugateOpFin D b) := by
  unfold tildeKFin
  rfl

/-- Matrix representation of $\mathcal{L}$ in the Krylov basis on `Fin D`. -/
def liouvillianMatFin (D : ℕ) (b : ℕ → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j : Fin D ↦
    if (i : ℕ) = (j : ℕ) + 1 then (b i : ℂ)
    else if (j : ℕ) = (i : ℕ) + 1 then (b j : ℂ) else 0

@[simp]
lemma liouvillianMatFin_apply (D : ℕ) (b : ℕ → ℝ) (i j : Fin D) :
    liouvillianMatFin D b i j =
      if (i : ℕ) = (j : ℕ) + 1 then (b i : ℂ)
      else if (j : ℕ) = (i : ℕ) + 1 then (b j : ℂ) else 0 := by
  unfold liouvillianMatFin
  rfl

lemma liouvillianMatFin_isHermitian (D : ℕ) (b : ℕ → ℝ) :
    (liouvillianMatFin D b).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, liouvillianMatFin_apply]
  split_ifs <;> first | omega | simp

lemma toEuclideanLin_liouvillianMatFin (D : ℕ) (b : ℕ → ℝ) :
    (liouvillianMatFin D b).toEuclideanLin = liouvillianFin D b := by
  let B := (EuclideanSpace.basisFun (Fin D) ℂ).toBasis
  apply B.ext
  intro k
  have hb : B k = ketFin D k := by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ← ketFin_def]
  have hmat : ∀ i : Fin D,
      ((liouvillianMatFin D b).toEuclideanLin (ketFin D k)).ofLp i = liouvillianMatFin D b i k := by
    intro i
    rw [← hb, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_self]
    simp only [WithLp.ofLp_sum, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hji
      simp [EuclideanSpace.single, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  ext i
  rw [hb, hmat, liouvillianMatFin_apply, liouvillianFin_ketFin, PiLp.add_apply]
  have hr_eq : ∀ hk1 : (k : ℕ) + 1 < D, (i : ℕ) = (k : ℕ) + 1 →
      (if h : (k : ℕ) + 1 < D then
        (b ((k : ℕ) + 1) : ℂ) • ketFin D ⟨(k : ℕ) + 1, h⟩ else 0).ofLp i =
      (b i : ℂ) := fun hk1 hik ↦ by
    rw [dite_eq_left hk1, PiLp.smul_apply, ketFin_ofLp, smul_eq_mul,
      ite_eq_left (Fin.ext hik), mul_one, hik]
  have hr_zero : ¬((i : ℕ) = (k : ℕ) + 1) →
      (if h : (k : ℕ) + 1 < D then
        (b ((k : ℕ) + 1) : ℂ) • ketFin D ⟨(k : ℕ) + 1, h⟩ else 0).ofLp i = 0 := fun hik ↦ by
    by_cases hk1 : (k : ℕ) + 1 < D
    · rw [dite_eq_left hk1, PiLp.smul_apply, ketFin_ofLp, smul_eq_mul,
        ite_eq_right (fun h ↦ hik (congrArg Fin.val h)), mul_zero]
    · simp [hk1]
  have hl_eq : ∀ hk0 : 0 < (k : ℕ), (k : ℕ) = (i : ℕ) + 1 →
      (if h : 0 < (k : ℕ) then
        (b (k : ℕ) : ℂ) • ketFin D ⟨(k : ℕ) - 1, by omega⟩ else 0).ofLp i =
      (b k : ℂ) := fun hk0 hki ↦ by
    rw [dite_eq_left hk0, PiLp.smul_apply, ketFin_ofLp, smul_eq_mul,
      ite_eq_left (Fin.ext (show (i : ℕ) = (k : ℕ) - 1 by omega)), mul_one]
  have hl_zero : ¬((k : ℕ) = (i : ℕ) + 1) →
      (if h : 0 < (k : ℕ) then
        (b (k : ℕ) : ℂ) • ketFin D ⟨(k : ℕ) - 1, by omega⟩ else 0).ofLp i = 0 := fun hki ↦ by
    by_cases hk0 : 0 < (k : ℕ)
    · rw [dite_eq_left hk0, PiLp.smul_apply, ketFin_ofLp, smul_eq_mul,
        ite_eq_right (fun h ↦ hki (by have := congrArg Fin.val h; dsimp at this; omega)), mul_zero]
    · simp [hk0]
  by_cases hik : (i : ℕ) = (k : ℕ) + 1 <;> by_cases hki : (k : ℕ) = (i : ℕ) + 1
  · exfalso; omega
  · have hk1 : (k : ℕ) + 1 < D := hik ▸ i.isLt
    rw [ite_eq_left hik, hr_eq hk1 hik, hl_zero hki, add_zero]
  · have hk0 : 0 < (k : ℕ) := by omega
    rw [ite_eq_right hik, ite_eq_left hki, hr_zero hik, hl_eq hk0 hki, zero_add]
  · rw [ite_eq_right hik, ite_eq_right hki, hr_zero hik, hl_zero hki, add_zero]

/-- Real skew-symmetric tridiagonal generator matrix $J$ for amplitude ODE
$\partial_t \varphi_n = b_n \varphi_{n-1} - b_{n+1}\varphi_{n+1}$. -/
def lanczosAmpMatFin (D : ℕ) (b : ℕ → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j : Fin D ↦
    if (i : ℕ) = (j : ℕ) + 1 then b i
    else if (j : ℕ) = (i : ℕ) + 1 then -b j else 0

@[simp]
lemma lanczosAmpMatFin_apply (D : ℕ) (b : ℕ → ℝ) (i j : Fin D) :
    lanczosAmpMatFin D b i j =
      if (i : ℕ) = (j : ℕ) + 1 then b i
      else if (j : ℕ) = (i : ℕ) + 1 then -b j else 0 := by
  unfold lanczosAmpMatFin
  rfl

lemma lanczosAmpMatFin_transpose (D : ℕ) (b : ℕ → ℝ) :
    (lanczosAmpMatFin D b)ᵀ = -(lanczosAmpMatFin D b) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, lanczosAmpMatFin_apply]
  split_ifs <;> first | omega | simp [*]

/-- Unitary evolution operator $e^{i t \mathcal{L}}$ on `KrylovSpaceFin D`. -/
def evolveFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ) : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D :=
  NormedSpace.exp (t • (Complex.I • (liouvillianFin D b).toContinuousLinearMap))

lemma evolveFin_def (D : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    evolveFin D b t =
      NormedSpace.exp (t • (Complex.I • (liouvillianFin D b).toContinuousLinearMap)) := by
  unfold evolveFin
  rfl

@[simp]
lemma evolveFin_zero (D : ℕ) (b : ℕ → ℝ) : evolveFin D b 0 = 1 := by
  rw [evolveFin_def, zero_smul, NormedSpace.exp_zero]

lemma evolveFin_add (D : ℕ) (b : ℕ → ℝ) (s t : ℝ) :
    evolveFin D b (s + t) = evolveFin D b s * evolveFin D b t := by
  rw [evolveFin_def, evolveFin_def, evolveFin_def, add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    ((Commute.refl _).smul_left s |>.smul_right t)
    (NormedSpace.expSeries_radius_eq_top ℝ (KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D) ▸
      edist_lt_top _ _)
    (NormedSpace.expSeries_radius_eq_top ℝ (KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D) ▸
      edist_lt_top _ _)

lemma evolveFin_neg_mul (D : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    evolveFin D b (-t) * evolveFin D b t = 1 := by
  rw [← evolveFin_add, neg_add_cancel, evolveFin_zero]

lemma evolveFin_mul_neg (D : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    evolveFin D b t * evolveFin D b (-t) = 1 := by
  rw [← evolveFin_add, add_neg_cancel, evolveFin_zero]

lemma evolveFin_comm_liouvillianFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ) (ψ : KrylovSpaceFin D) :
    evolveFin D b t (liouvillianFin D b ψ) = liouvillianFin D b (evolveFin D b t ψ) := by
  let Lc : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D := (liouvillianFin D b).toContinuousLinearMap
  have hcomm : Commute Lc (t • (Complex.I • Lc)) :=
    ((Commute.refl Lc).smul_right Complex.I).smul_right t
  have hce : Commute Lc (evolveFin D b t) := by
    rw [evolveFin_def]
    exact hcomm.exp_right
  have happly := congrArg (fun f : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D ↦ f ψ) hce.symm
  simpa [mul_apply_eq_comp, Lc] using happly

lemma hasDerivAt_evolveFin_clm (D : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (evolveFin D b)
      (evolveFin D b t * (Complex.I • (liouvillianFin D b).toContinuousLinearMap)) t := by
  have h : evolveFin D b = fun u : ℝ ↦
      NormedSpace.exp (u • (Complex.I • (liouvillianFin D b).toContinuousLinearMap)) :=
    funext (evolveFin_def D b)
  rw [h]
  exact hasDerivAt_exp_smul_const (Complex.I • (liouvillianFin D b).toContinuousLinearMap) t

lemma hasDerivAt_evolveFin (D : ℕ) (b : ℕ → ℝ) (ψ₀ : KrylovSpaceFin D) (t : ℝ) :
    HasDerivAt (fun s ↦ evolveFin D b s ψ₀)
      (Complex.I • liouvillianFin D b (evolveFin D b t ψ₀)) t := by
  let eval : (KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D) →L[ℝ] KrylovSpaceFin D :=
    (ContinuousLinearMap.apply ℂ (KrylovSpaceFin D) ψ₀).restrictScalars ℝ
  have hclm := eval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_evolveFin_clm D b t)
  convert hclm using 1
  · rfl
  · simp only [eval, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
      mul_apply_eq_comp, smul_apply, LinearMap.coe_toContinuousLinearMap']
    rw [ContinuousLinearMap.map_smul, evolveFin_comm_liouvillianFin]

theorem inner_evolveFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ) (x y : KrylovSpaceFin D) :
    ⟪evolveFin D b t x, evolveFin D b t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let f : ℝ → ℂ := fun s ↦ ⟪evolveFin D b s x, evolveFin D b s y⟫_ℂ
  have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hi := (hasDerivAt_evolveFin D b x s).inner ℂ (hasDerivAt_evolveFin D b y s)
    convert hi using 1
    simp only [inner_smul_left, inner_smul_right, Complex.conj_I]
    rw [isSymmetric_liouvillianFin D b (evolveFin D b s x) (evolveFin D b s y)]
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  simpa [f] using hconst

theorem norm_evolveFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ) (ψ : KrylovSpaceFin D) :
    ‖evolveFin D b t ψ‖ = ‖ψ‖ := by
  have hsq : ‖evolveFin D b t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hin := congrArg Complex.re (inner_evolveFin D b t ψ ψ)
    simp only [inner_self_eq_norm_sq_to_K] at hin
    exact_mod_cast hin
  nlinarith [norm_nonneg (evolveFin D b t ψ), norm_nonneg ψ]

theorem isNormalizedState_evolveFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ) {ψ : KrylovSpaceFin D}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsNormalizedState (evolveFin D b t ψ) := by
  rwa [QuantumInformation.isNormalizedState_iff, norm_evolveFin,
    ← QuantumInformation.isNormalizedState_iff]

/-- The time-evolved Krylov state $|\mathcal{O}(t)\rangle = e^{it\mathcal{L}}|\mathcal{O}_0\rangle$
in `KrylovSpaceFin D`. -/
def krylovStateFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) : KrylovSpaceFin D :=
  evolveFin D b t (ketFin D ⟨0, hD⟩)

lemma krylovStateFin_def (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    krylovStateFin D b hD t = evolveFin D b t (ketFin D ⟨0, hD⟩) := by
  unfold krylovStateFin
  rfl

@[simp]
lemma krylovStateFin_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    krylovStateFin D b hD 0 = ketFin D ⟨0, hD⟩ := by
  rw [krylovStateFin_def, evolveFin_zero, one_apply_eq_self]

theorem isNormalizedState_krylovStateFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    QuantumInformation.IsNormalizedState (krylovStateFin D b hD t) :=
  isNormalizedState_evolveFin D b t (isNormalizedState_ketFin D ⟨0, hD⟩)

theorem hasDerivAt_krylovStateFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    HasDerivAt (krylovStateFin D b hD)
      (Complex.I • liouvillianFin D b (krylovStateFin D b hD t)) t := by
  simpa only [show krylovStateFin D b hD = fun s ↦ evolveFin D b s (ketFin D ⟨0, hD⟩)
    from funext (krylovStateFin_def D b hD)] using hasDerivAt_evolveFin D b (ketFin D ⟨0, hD⟩) t

/-- Real tridiagonal amplitude ODE generator $J : \mathbb{R}^D \to \mathbb{R}^D$ mapping
$(v_n) \mapsto (b_n v_{n-1} - b_{n+1} v_{n+1})$. -/
def lanczosAmpOpFin (D : ℕ) (b : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun v := WithLp.toLp 2 fun i : Fin D ↦
    (if h : 0 < (i : ℕ) then b i * v.ofLp ⟨i - 1, by omega⟩ else 0) -
    (if h : (i : ℕ) + 1 < D then b ((i : ℕ) + 1) * v.ofLp ⟨i + 1, h⟩ else 0)
  map_add' v₁ v₂ := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp]
lemma lanczosAmpOpFin_ofLp (D : ℕ) (b : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    (lanczosAmpOpFin D b v).ofLp i =
      (if h : 0 < (i : ℕ) then b i * v.ofLp ⟨i - 1, by omega⟩ else 0) -
      (if h : (i : ℕ) + 1 < D then b ((i : ℕ) + 1) * v.ofLp ⟨i + 1, h⟩ else 0) := by
  unfold lanczosAmpOpFin
  rfl

/-- Real unitary phase map `v ↦ (i^n v_n)` embedding `EuclideanSpace ℝ (Fin D)` into
`KrylovSpaceFin D`. -/
def phaseMapFin (D : ℕ) : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] KrylovSpaceFin D where
  toFun v := WithLp.toLp 2 fun i : Fin D ↦ Complex.I ^ (i : ℕ) * (v.ofLp i : ℂ)
  map_add' v₁ v₂ := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul]
    ring

@[simp]
lemma phaseMapFin_ofLp (D : ℕ) (v : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    (phaseMapFin D v).ofLp i = Complex.I ^ (i : ℕ) * (v.ofLp i : ℂ) := by
  unfold phaseMapFin
  rfl

lemma phaseMapFin_single_zero (D : ℕ) (hD : 0 < D) :
    phaseMapFin D (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)) = ketFin D ⟨0, hD⟩ := by
  ext i
  simp only [phaseMapFin_ofLp, ketFin_ofLp, PiLp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma phaseMapFin_lanczosAmpOpFin (D : ℕ) (b : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    phaseMapFin D (lanczosAmpOpFin D b v) = Complex.I • liouvillianFin D b (phaseMapFin D v) := by
  ext i
  simp only [phaseMapFin_ofLp, lanczosAmpOpFin_ofLp, PiLp.smul_apply, smul_eq_mul,
    liouvillianFin_apply, raisingOpFin_ofLp, loweringOpFin_ofLp, PiLp.add_apply, Complex.ofReal_sub]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  by_cases h0 : 0 < (i : ℕ) <;> by_cases h1 : (i : ℕ) + 1 < D
  · have hp : Complex.I ^ (i : ℕ) = Complex.I * Complex.I ^ ((i : ℕ) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h0]
    have hq : Complex.I ^ ((i : ℕ) + 1) = -Complex.I ^ ((i : ℕ) - 1) := by
      calc Complex.I ^ ((i : ℕ) + 1) = Complex.I * Complex.I ^ (i : ℕ) := pow_succ' _ _
        _ = (Complex.I * Complex.I) * Complex.I ^ ((i : ℕ) - 1) := by rw [hp]; ring
        _ = -Complex.I ^ ((i : ℕ) - 1) := by rw [hI2]; ring
    simp only [h0, h1, ↓reduceDIte, Complex.ofReal_mul, hp, hq]
    ring
  · have hp : Complex.I ^ (i : ℕ) = Complex.I * Complex.I ^ ((i : ℕ) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h0]
    simp only [h0, h1, ↓reduceDIte, Complex.ofReal_mul, Complex.ofReal_zero, hp]
    ring
  · have hq : Complex.I ^ ((i : ℕ) + 1) = Complex.I * Complex.I ^ (i : ℕ) := pow_succ' _ _
    simp only [h0, h1, ↓reduceDIte, Complex.ofReal_mul, Complex.ofReal_zero, hq]
    linear_combination -(b ((i : ℕ) + 1) : ℂ) * (v.ofLp ⟨(i : ℕ) + 1, h1⟩ : ℂ) *
      Complex.I ^ (i : ℕ) * hI2
  · simp [h0, h1]

/-- Real amplitude propagator $e^{t J}$ on `EuclideanSpace ℝ (Fin D)`. -/
def ampEvolveFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  NormedSpace.exp (t • (lanczosAmpOpFin D b).toContinuousLinearMap)

lemma ampEvolveFin_def (D : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    ampEvolveFin D b t = NormedSpace.exp (t • (lanczosAmpOpFin D b).toContinuousLinearMap) := by
  unfold ampEvolveFin
  rfl

@[simp]
lemma ampEvolveFin_zero (D : ℕ) (b : ℕ → ℝ) : ampEvolveFin D b 0 = 1 := by
  rw [ampEvolveFin_def, zero_smul, NormedSpace.exp_zero]

lemma ampEvolveFin_comm_lanczosAmpOpFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ampEvolveFin D b t (lanczosAmpOpFin D b v) = lanczosAmpOpFin D b (ampEvolveFin D b t v) := by
  let Jc := (lanczosAmpOpFin D b).toContinuousLinearMap
  have hce : Commute Jc (ampEvolveFin D b t) := by
    rw [ampEvolveFin_def]
    exact ((Commute.refl Jc).smul_right t).exp_right
  have happly := congrArg (fun f : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) ↦ f v)
    hce.symm
  simpa [mul_apply_eq_comp, Jc] using happly

lemma hasDerivAt_ampEvolveFin (D : ℕ) (b : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    HasDerivAt (fun s ↦ ampEvolveFin D b s v)
      (lanczosAmpOpFin D b (ampEvolveFin D b t v)) t := by
  let eval : (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) →L[ℝ]
      EuclideanSpace ℝ (Fin D) := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin D)) v
  have h1 : ampEvolveFin D b = fun u : ℝ ↦
      NormedSpace.exp (u • (lanczosAmpOpFin D b).toContinuousLinearMap) :=
    funext (ampEvolveFin_def D b)
  have hclm := eval.hasFDerivAt.comp_hasDerivAt t
    (h1 ▸ hasDerivAt_exp_smul_const (lanczosAmpOpFin D b).toContinuousLinearMap t)
  convert hclm using 1
  · rfl
  · simp only [eval, ContinuousLinearMap.apply_apply, mul_apply_eq_comp,
      LinearMap.coe_toContinuousLinearMap']
    rw [← ampEvolveFin_def, ampEvolveFin_comm_lanczosAmpOpFin]

lemma evolveFin_phaseMapFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    evolveFin D b t (phaseMapFin D v) = phaseMapFin D (ampEvolveFin D b t v) := by
  let φCLM := (phaseMapFin D).toContinuousLinearMap
  refine ext_inner_left ℂ fun w ↦ ?_
  let f : ℝ → ℂ := fun s ↦
    ⟪evolveFin D b (s - t) w, phaseMapFin D (ampEvolveFin D b s v)⟫_ℂ
  have hderiv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hshift : HasDerivAt (fun u : ℝ ↦ u - t) 1 s := (hasDerivAt_id s).sub_const t
    have hu : HasDerivAt (fun u ↦ evolveFin D b (u - t) w)
        (Complex.I • liouvillianFin D b (evolveFin D b (s - t) w)) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_evolveFin D b w (s - t)).scomp s hshift
    have hg : HasDerivAt (fun u ↦ phaseMapFin D (ampEvolveFin D b u v))
        (Complex.I • liouvillianFin D b (phaseMapFin D (ampEvolveFin D b s v))) s := by
      have hc := φCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ampEvolveFin D b v s)
      simpa [Function.comp_def, φCLM, phaseMapFin_lanczosAmpOpFin] using hc
    have hi := hu.inner ℂ hg
    convert hi using 1
    simp only [inner_smul_left, inner_smul_right, Complex.conj_I]
    rw [isSymmetric_liouvillianFin D b (evolveFin D b (s - t) w)
      (phaseMapFin D (ampEvolveFin D b s v))]
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have h0 : f 0 = ⟪w, evolveFin D b t (phaseMapFin D v)⟫_ℂ := by
    simp only [f, zero_sub, ampEvolveFin_zero, one_apply_eq_self]
    rw [← inner_evolveFin D b t (evolveFin D b (-t) w) (phaseMapFin D v)]
    have hmul : evolveFin D b t (evolveFin D b (-t) w) = w := by
      have := congrArg (fun g : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D ↦ g w)
        (evolveFin_mul_neg D b t)
      simpa [mul_apply_eq_comp] using this
    rw [hmul]
  have ht : f t = ⟪w, phaseMapFin D (ampEvolveFin D b t v)⟫_ℂ := by
    simp [f, sub_self]
  rw [← h0, ← ht]
  exact hconst.symm

/-- The real Krylov amplitude $\varphi_n(t) \in \mathbb{R}$ (`KCbound.tex:312`) satisfying
$|\mathcal{O}(t)\rangle = \sum_{n=0}^{D-1} i^n \varphi_n(t) |\mathcal{O}_n\rangle$. -/
def amplitudeFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (n : Fin D) (t : ℝ) : ℝ :=
  (ampEvolveFin D b t (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ))).ofLp n

lemma amplitudeFin_def (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (n : Fin D) (t : ℝ) :
    amplitudeFin D b hD n t =
      (ampEvolveFin D b t (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ))).ofLp n := by
  unfold amplitudeFin
  rfl

theorem krylovStateFin_ofLp_eq (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) (n : Fin D) :
    (krylovStateFin D b hD t).ofLp n = Complex.I ^ (n : ℕ) * (amplitudeFin D b hD n t : ℂ) := by
  rw [krylovStateFin_def, ← phaseMapFin_single_zero D hD, evolveFin_phaseMapFin,
    phaseMapFin_ofLp, amplitudeFin_def]

@[simp]
theorem amplitudeFin_zero_init (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (n : Fin D) :
    amplitudeFin D b hD n 0 = if n = ⟨0, hD⟩ then 1 else 0 := by
  simp [amplitudeFin_def, PiLp.single_apply]

theorem sum_sq_amplitudeFin_eq_one (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    ∑ n : Fin D, amplitudeFin D b hD n t ^ 2 = 1 := by
  have hnorm := (isNormalizedState_krylovStateFin D b hD t).re_inner_self_eq_one (𝕜 := ℂ)
  change (⟪krylovStateFin D b hD t, krylovStateFin D b hD t⟫_ℂ).re = 1 at hnorm
  rw [PiLp.inner_apply, Complex.re_sum] at hnorm
  simp only [RCLike.inner_apply, krylovStateFin_ofLp_eq, map_mul, Complex.conj_ofReal] at hnorm
  have hterm : ∀ n : Fin D, ((Complex.I ^ (n : ℕ) * (amplitudeFin D b hD n t : ℂ)) *
      ((starRingEnd ℂ) (Complex.I ^ (n : ℕ)) * (amplitudeFin D b hD n t : ℂ))).re =
      amplitudeFin D b hD n t ^ 2 := fun n ↦ by
    have hIc : Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ)) = 1 := by
      rw [Complex.mul_conj, map_pow, Complex.normSq_I, one_pow, Complex.ofReal_one]
    calc ((Complex.I ^ (n : ℕ) * (amplitudeFin D b hD n t : ℂ)) *
          ((starRingEnd ℂ) (Complex.I ^ (n : ℕ)) * (amplitudeFin D b hD n t : ℂ))).re
        = ((Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ))) *
            ((amplitudeFin D b hD n t : ℂ) * (amplitudeFin D b hD n t : ℂ))).re := by ring_nf
      _ = ((amplitudeFin D b hD n t : ℂ) * (amplitudeFin D b hD n t : ℂ)).re := by
          rw [hIc, one_mul]
      _ = amplitudeFin D b hD n t ^ 2 := by simp [sq]
  simpa only [hterm] using hnorm

theorem hasDerivAt_amplitudeFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (n : Fin D) (t : ℝ) :
    HasDerivAt (amplitudeFin D b hD n)
      ((if h0 : 0 < (n : ℕ) then b n * amplitudeFin D b hD ⟨n - 1, by omega⟩ t else 0) -
       (if hn : (n : ℕ) + 1 < D then b ((n : ℕ) + 1) * amplitudeFin D b hD ⟨n + 1, hn⟩ t else 0))
      t := by
  let proj : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D) n : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
  have hproj := proj.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_ampEvolveFin D b (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)) t)
  convert hproj using 1
  · ext s; simp [proj, amplitudeFin_def]
  · simp [proj, lanczosAmpOpFin_ofLp, amplitudeFin_def]

/-- Krylov complexity $K(t) = \sum_{n=0}^{D-1} n |\varphi_n(t)|^2$ on `KrylovSpaceFin D`
(`KCbound.tex:314`). -/
def krylovComplexityFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) : ℝ :=
  ∑ n : Fin D, ((n : ℕ) : ℝ) * amplitudeFin D b hD n t ^ 2

lemma krylovComplexityFin_def (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    krylovComplexityFin D b hD t = ∑ n : Fin D, ((n : ℕ) : ℝ) * amplitudeFin D b hD n t ^ 2 := by
  unfold krylovComplexityFin
  rfl

@[simp]
lemma krylovComplexityFin_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    krylovComplexityFin D b hD 0 = 0 := by
  simp only [krylovComplexityFin_def, amplitudeFin_zero_init]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  split_ifs with h
  · simp [h]
  · simp

theorem krylovComplexityFin_eq_expectationValue (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    krylovComplexityFin D b hD t =
      QuantumInformation.expectationValue (complexityOpFin D) (krylovStateFin D b hD t) := by
  rw [krylovComplexityFin_def, QuantumInformation.expectationValue_apply, PiLp.inner_apply,
    Complex.re_sum]
  simp only [RCLike.inner_apply, complexityOpFin_ofLp, krylovStateFin_ofLp_eq,
    map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hIc : Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ)) = 1 := by
    rw [Complex.mul_conj, map_pow, Complex.normSq_I, one_pow, Complex.ofReal_one]
  calc ((n : ℕ) : ℝ) * amplitudeFin D b hD n t ^ 2
      = (((n : ℕ) : ℂ) * (amplitudeFin D b hD n t : ℂ) *
          (amplitudeFin D b hD n t : ℂ)).re := by
        simp [sq]; ring
    _ = (((((n : ℕ) : ℂ) * (Complex.I ^ (n : ℕ) * (amplitudeFin D b hD n t : ℂ))) *
          ((starRingEnd ℂ) (Complex.I ^ (n : ℕ)) * (amplitudeFin D b hD n t : ℂ)))).re := by
        have heq : (((n : ℕ) : ℂ) * (Complex.I ^ (n : ℕ) * (amplitudeFin D b hD n t : ℂ))) *
              ((starRingEnd ℂ) (Complex.I ^ (n : ℕ)) * (amplitudeFin D b hD n t : ℂ)) =
            ((n : ℕ) : ℂ) * (amplitudeFin D b hD n t : ℂ) *
              (amplitudeFin D b hD n t : ℂ) := by
          calc _ = (Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ))) *
                (((n : ℕ) : ℂ) * (amplitudeFin D b hD n t : ℂ) *
                  (amplitudeFin D b hD n t : ℂ)) := by
                ring
            _ = _ := by rw [hIc, one_mul]
        rw [heq]

theorem hasDerivAt_krylovComplexityFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    HasDerivAt (krylovComplexityFin D b hD)
      (∑ n : Fin D, ((n : ℕ) : ℝ) * (2 * amplitudeFin D b hD n t *
        deriv (amplitudeFin D b hD n) t)) t := by
  have h : krylovComplexityFin D b hD = fun s ↦
      ∑ n : Fin D, ((n : ℕ) : ℝ) * amplitudeFin D b hD n s ^ 2 :=
    funext (krylovComplexityFin_def D b hD)
  rw [h]
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hd := ((hasDerivAt_amplitudeFin D b hD n t).pow 2).const_mul ((n : ℕ) : ℝ)
  convert hd using 1
  rw [(hasDerivAt_amplitudeFin D b hD n t).deriv]
  ring

end

end Papers.arxiv_2202_05006

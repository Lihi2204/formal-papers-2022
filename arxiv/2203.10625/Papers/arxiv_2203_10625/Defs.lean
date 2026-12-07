module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrikant Utagi, Subhashish Banerjee, R.
   Srikanth, "On the eternal non-Markovianity of non-unital quantum channels", arXiv:2203.10625
   (v1), https://arxiv.org/abs/2203.10625, DOI: https://doi.org/10.1142/S0219749923500399.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

/-!
# Divisibility, Choi Criterion, and Generalized Affine Bloch Representation

This module formalizes the general finite-dimensional definitions, divisibility predicates,
trace-norm contractivity, and generalized Gell-Mann / orthonormal Hermitian affine Bloch
representation from Section I of Shrikant Utagi, Subhashish Banerjee, and R. Srikanth, *On the
eternal non-Markovianity of non-unital quantum channels* (`arXiv:2203.10625v2`).

## Main declarations

- `Papers.arxiv_2203_10625.IsUnitalMap`, `Papers.arxiv_2203_10625.IsUnitalGenerator`:
  unitality predicates $\Phi(I) = I$ and $\mathcal{L}(I) = 0$.
- `Papers.arxiv_2203_10625.choiBipartiteMatrix`,
  `Papers.arxiv_2203_10625.isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef`:
  normalized Choi--Jamiołkowski state and complete-positivity criterion.
- `Papers.arxiv_2203_10625.IsCPDivisible`, `Papers.arxiv_2203_10625.IsPDivisible`,
  `Papers.arxiv_2203_10625.IsEternallyCPIndivisible`: CP-divisibility, P-divisibility, and
  eternal CP-indivisibility via two-time intermediate maps.
- `Papers.arxiv_2203_10625.traceNorm_apply_le_of_isPositiveMap`,
  `Papers.arxiv_2203_10625.traceNorm_idTensorMap_sub_nonincreasing`,
  `Papers.arxiv_2203_10625.traceNorm_sub_nonincreasing`: trace-norm contractivity criteria for
  CP- and P-divisibility.
- `Papers.arxiv_2203_10625.OrthonormalHermitianBasis`,
  `Papers.arxiv_2203_10625.channelBlockMatrix`,
  `Papers.arxiv_2203_10625.blochDampingMatrix`, `Papers.arxiv_2203_10625.blochShiftVector`:
  generalized Gell-Mann / orthonormal Hermitian affine representation $F(t)$ transforming Bloch
  coordinates by $r \mapsto M(t) r + \tau(t)$ and satisfying $M(t) = M(t,s) M(s)$ and
  $\tau(t) = \tau(t,s) + M(t,s)\tau(s)$.
- `Papers.arxiv_2203_10625.IsPurelyNonUnitalNonMarkovian`: purely non-unital non-Markovianity
  originating solely from the shift $\tau(t)$.

## Source correspondence

- `arXiv_version.tex` L157--175: `IsCPDivisible`, `IsPDivisible`, `IsEternallyCPIndivisible`,
  `choiBipartiteMatrix`, `isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef`,
  `traceNorm_idTensorMap_sub_nonincreasing`, `traceNorm_sub_nonincreasing`.
- `arXiv_version.tex` L197--217: `OrthonormalHermitianBasis`, `channelBlockMatrix`,
  `blochCoord_apply_eq_affine`, `blochCoord_sub_eq_mulVec`, `blochComposition_eq`,
  `IsPurelyNonUnitalNonMarkovian`.

## Formalization Notes

None for the formal definitions; note that  (`arXiv_version.tex` L147) prints
a minus sign before the dissipative sum, which is normalized to the standard positive GKSL sign
matching  and  (L376).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10625

open Matrix Complex
open scoped MatrixOrder ComplexOrder

/-! ### 1. Unitality, Choi Matrix, and Equivalence of Complete-Positivity Predicates -/

section UnitalPredicates

variable {m n : Type*}

/-- A matrix linear map $\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is **unital** if it preserves
the identity matrix, $\Phi(I_m) = I_n$. -/
def IsUnitalMap [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  Φ 1 = 1

theorem isUnitalMap_def [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsUnitalMap Φ = (Φ 1 = 1) := by rfl

@[simp]
theorem isUnitalMap_iff [DecidableEq m] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsUnitalMap Φ ↔ Φ 1 = 1 := by rfl

/-- A superoperator generator $\mathcal{L} \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ is
**unital-generating** if $\mathcal{L}(I_n) = 0$. -/
def IsUnitalGenerator [DecidableEq n] (ℒ : Module.End ℂ (Matrix n n ℂ)) : Prop :=
  ℒ 1 = 0

theorem isUnitalGenerator_def [DecidableEq n] (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    IsUnitalGenerator ℒ = (ℒ 1 = 0) := by rfl

@[simp]
theorem isUnitalGenerator_iff [DecidableEq n] {ℒ : Module.End ℂ (Matrix n n ℂ)} :
    IsUnitalGenerator ℒ ↔ ℒ 1 = 0 := by rfl

end UnitalPredicates

section ChoiEquivalence

private lemma isCompletelyPositiveMap_krausChannel {m n ι : Type*} [Fintype m] [Finite n]
    [Fintype ι] (K : ι → Matrix n m ℂ) : IsCompletelyPositiveMap (krausChannel K) := by
  intro k X hX
  let M : ι → Matrix (Fin k × n) (Fin k × m) ℂ :=
    fun r ↦ Matrix.of fun p q ↦ if p.1 = q.1 then K r p.2 q.2 else 0
  have hsum : idTensorMap (Fin k) (krausChannel K) X =
      ∑ r, M r * X * (M r)ᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [idTensorMap_apply, krausChannel_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [M, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
      conjTranspose_apply, submatrix_apply, apply_ite star, star_zero]
    symm
    calc ∑ x : Fin k, ∑ y : m,
          (∑ z : Fin k, ∑ w : m, (if a = z then K r i w else 0) * X (z, w) (x, y)) *
            (if b = x then star (K r j y) else 0)
        = ∑ y : m, (∑ w : m, K r i w * X (a, w) (b, y)) * star (K r j y) := by
            rw [Finset.sum_eq_single b]
            · refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp only [↓reduceIte]
              congr 1
              rw [Finset.sum_eq_single a]
              · simp
              · intro z _ hza; simp [Ne.symm hza]
              · simp
            · intro x _ hxb; simp [Ne.symm hxb]
            · simp
      _ = (K r * X.submatrix (a, ·) (b, ·) * (K r)ᴴ) i j := by
            simp [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [hsum]
  exact posSemidef_sum _ fun r _ ↦ hX.mul_mul_conjTranspose_same (M r)

variable {n : Type*} [Fintype n]

/-- Normalized Choi--Jamiołkowski state $(\mathrm{id}_n \otimes \Phi)(|\Psi\rangle\langle\Psi|)$ on
$M_{n \times n}(\mathbb{C})$ with $|\Psi\rangle = \frac{1}{\sqrt{|n|}}\sum_i |i,i\rangle$,
corresponding to . -/
def choiBipartiteMatrix [DecidableEq n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  (Fintype.card n : ℝ)⁻¹ •
    Matrix.of fun (p q : n × n) ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2

theorem choiBipartiteMatrix_def [DecidableEq n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiBipartiteMatrix Φ =
      (Fintype.card n : ℝ)⁻¹ •
        Matrix.of fun (p q : n × n) ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

@[simp]
theorem choiBipartiteMatrix_apply [DecidableEq n] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (p q : n × n) :
    choiBipartiteMatrix Φ p q =
      (Fintype.card n : ℝ)⁻¹ • Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by
  simp [choiBipartiteMatrix_def]

/-- Equivalence between `Matrix.IsCompletelyPositiveMap` and `Matrix.IsCompletelyPositive` on
square complex matrix algebras. -/
theorem isCompletelyPositiveMap_iff_isCompletelyPositive
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔ IsCompletelyPositive Φ := by
  classical
  refine ⟨fun hΦ ↦ ?_, fun hΦ ↦ ?_⟩
  · rw [isCompletelyPositive_iff_posSemidef]
    let v : n × n → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
    let P : Matrix (n × n) (n × n) ℂ := vecMulVec v (star v)
    have hP : P.PosSemidef := posSemidef_vecMulVec_self_star v
    have hSub (a b : n) : P.submatrix (a, ·) (b, ·) = Matrix.single a b 1 := by
      ext i j
      simp only [P, submatrix_apply, vecMulVec_apply, Pi.star_apply, v, Matrix.single]
      by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]
    have hEq : idTensorMap n Φ P =
        Matrix.of fun (p q : n × n) ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [idTensorMap_apply, hSub]
    rw [← hEq]
    exact hΦ.isPositiveMap_idTensorMap n hP
  · obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
    have heq : Φ = krausChannel L := by
      ext ρ i j
      simp [hL ρ, krausChannel_apply]
    rw [heq]
    exact isCompletelyPositiveMap_krausChannel L

/-- Choi's theorem for `choiBipartiteMatrix`: a matrix endomorphism on a nonempty finite index
type is completely positive if and only if its normalized Choi matrix is positive semidefinite. -/
theorem isCompletelyPositiveMap_iff_choiBipartiteMatrix_posSemidef [DecidableEq n] [Nonempty n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCompletelyPositiveMap Φ ↔ (choiBipartiteMatrix Φ).PosSemidef := by
  rw [isCompletelyPositiveMap_iff_isCompletelyPositive, isCompletelyPositive_iff_posSemidef,
    choiBipartiteMatrix_def]
  have hc_pos : (0 : ℝ) < (Fintype.card n : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨fun hC ↦ hC.smul hc_pos.le, fun hC ↦ ?_⟩
  have hinv := hC.smul (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ Fintype.card n)
  rwa [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul] at hinv

/-- Equivalence between `Matrix.IsQuantumChannel` and `Matrix.IsCPTP` on square complex matrix
algebras. -/
theorem isQuantumChannel_iff_isCPTP (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQuantumChannel Φ ↔ IsCPTP Φ := by
  rw [isQuantumChannel_iff, isCPTP_def, isCompletelyPositiveMap_iff_isCompletelyPositive,
    isTracePreservingMap_iff, isTracePreserving_def]

end ChoiEquivalence

/-! ### 2. Trace-Norm Contractivity and CP/P-Divisibility Criteria -/

section Divisibility

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Ruskai trace-norm contractivity: every positive trace-preserving linear map
$\Phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ contracts the trace norm on Hermitian matrices,
$\|\Phi(X)\|_1 \le \|X\|_1$. -/
theorem traceNorm_apply_le_of_isPositiveMap
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hpos : IsPositiveMap Φ) (htr : IsTracePreservingMap Φ)
    {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    (Φ X).traceNorm ≤ X.traceNorm := by
  classical
  let P : Matrix m m ℂ := hX.posSemidefPart
  let Q : Matrix m m ℂ := hX.neg.posSemidefPart
  have hP_psd : P.PosSemidef := hX.posSemidef_posSemidefPart
  have hQ_psd : Q.PosSemidef := hX.neg.posSemidef_posSemidefPart
  have hPQ : P - Q = X := hX.posSemidefPart_sub_neg
  have hU_mem : (hX.eigenvectorUnitary : Matrix m m ℂ) ∈ unitaryGroup m ℂ :=
    SetLike.coe_mem hX.eigenvectorUnitary
  have hUHU : (hX.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
      (hX.eigenvectorUnitary : Matrix m m ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem
  have hP_tr : RCLike.re P.trace = ∑ i, max (hX.eigenvalues i) 0 := by
    rw [← posPartTrace_eq hX, hX.posPartTrace_eq_sum_eigenvalues]
  have hQ_eq : Q = P - X := by
    rw [← hPQ]
    abel
  have hX_tr : RCLike.re X.trace = ∑ i, hX.eigenvalues i := by
    conv_lhs => rw [hX.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    have htrX : ((hX.eigenvectorUnitary : Matrix m m ℂ) *
        diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
        star (hX.eigenvectorUnitary : Matrix m m ℂ)).trace =
        ∑ i, (hX.eigenvalues i : ℂ) := by
      rw [star_eq_conjTranspose, trace_mul_cycle, hUHU, Matrix.one_mul, trace_diagonal]
      rfl
    rw [htrX]
    simp
  have hQ_tr : RCLike.re Q.trace = ∑ i, max (-hX.eigenvalues i) 0 := by
    have hsub : RCLike.re Q.trace = RCLike.re P.trace - RCLike.re X.trace := by
      rw [hQ_eq, trace_sub]
      rfl
    rw [hsub, hP_tr, hX_tr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_self]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub]
  calc (Φ X).traceNorm
      = (Φ P - Φ Q).traceNorm := by rw [← map_sub, hPQ]
    _ = (Φ P + -Φ Q).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ (Φ P).traceNorm + (-Φ Q).traceNorm := traceNorm_add_le _ _
    _ = (Φ P).traceNorm + (Φ Q).traceNorm := by rw [traceNorm_neg]
    _ = RCLike.re (Φ P).trace + RCLike.re (Φ Q).trace := by
          rw [(hpos hP_psd).traceNorm_eq_re_trace, (hpos hQ_psd).traceNorm_eq_re_trace]
    _ = RCLike.re P.trace + RCLike.re Q.trace := by rw [htr P, htr Q]
    _ = ∑ i, (max (hX.eigenvalues i) 0 + max (-hX.eigenvalues i) 0) := by
          rw [hP_tr, hQ_tr, ← Finset.sum_add_distrib]
    _ = ∑ i, |hX.eigenvalues i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases le_total 0 (hX.eigenvalues i) with h | h
          · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
          · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    _ = X.traceNorm := hX.traceNorm_eq_sum_abs_eigenvalues.symm

/-- A one-parameter dynamical family $\mathcal{E} : \mathbb{R} \to M_n(\mathbb{C}) \to
M_n(\mathbb{C})$ is **CP-divisible** on $[0, \infty)$ if for all $0 \le t_1 \le t_2$ there exists a
CPTP intermediate map $\Phi$ such that $\mathcal{E}(t_2) = \Phi \circ \mathcal{E}(t_1)$. -/
def IsCPDivisible (ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
    ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, IsQuantumChannel Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁)

theorem isCPDivisible_def (ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsCPDivisible ℰ = ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, IsQuantumChannel Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁) := by
  rfl

@[simp]
theorem isCPDivisible_iff {ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsCPDivisible ℰ ↔ ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, IsQuantumChannel Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁) := by
  rfl

/-- A one-parameter dynamical family $\mathcal{E} : \mathbb{R} \to M_n(\mathbb{C}) \to
M_n(\mathbb{C})$ is **P-divisible** on $[0, \infty)$ if for all $0 \le t_1 \le t_2$ there exists a
positive trace-preserving intermediate map $\Phi$ such that
$\mathcal{E}(t_2) = \Phi \circ \mathcal{E}(t_1)$. -/
def IsPDivisible (ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
    ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
      IsPositiveMap Φ ∧ IsTracePreservingMap Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁)

theorem isPDivisible_def (ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsPDivisible ℰ = ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
        IsPositiveMap Φ ∧ IsTracePreservingMap Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁) := by
  rfl

@[simp]
theorem isPDivisible_iff {ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsPDivisible ℰ ↔ ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∃ Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
        IsPositiveMap Φ ∧ IsTracePreservingMap Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁) := by
  rfl

/-- A dynamical family $\mathcal{E}$ is **eternally CP-indivisible** on $(0, \infty)$ if for every
pair of strictly positive times $0 < t_1 < t_2$, there is no completely positive intermediate map
$\Phi$ satisfying $\mathcal{E}(t_2) = \Phi \circ \mathcal{E}(t_1)$. -/
def IsEternallyCPIndivisible {n₁ : Type*}
    (ℰ : ℝ → Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) : Prop :=
  ∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ < t₂ →
    ¬ ∃ Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ,
      IsCompletelyPositiveMap Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁)

theorem isEternallyCPIndivisible_def {n₁ : Type*}
    (ℰ : ℝ → Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :
    IsEternallyCPIndivisible ℰ = ∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ < t₂ →
      ¬ ∃ Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ,
        IsCompletelyPositiveMap Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁) := by
  rfl

@[simp]
theorem isEternallyCPIndivisible_iff {n₁ : Type*}
    {ℰ : ℝ → Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} :
    IsEternallyCPIndivisible ℰ ↔ ∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ < t₂ →
      ¬ ∃ Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ,
        IsCompletelyPositiveMap Φ ∧ ℰ t₂ = Φ.comp (ℰ t₁) := by
  rfl

/-- Every eternally CP-indivisible dynamical family fails CP-divisibility on $[0, \infty)$. -/
theorem IsEternallyCPIndivisible.not_isCPDivisible
    {ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsEternallyCPIndivisible ℰ) :
    ¬ IsCPDivisible ℰ := by
  intro hCP
  obtain ⟨Φ, hΦ, hcomp⟩ := hCP (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)
  exact h (by norm_num) (by norm_num) ⟨Φ, hΦ.isCompletelyPositiveMap, hcomp⟩

/-- Every CP-divisible dynamical family is P-divisible. -/
theorem IsCPDivisible.isPDivisible {ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : IsCPDivisible ℰ) : IsPDivisible ℰ := by
  intro t₁ t₂ ht₁ ht₁₂
  obtain ⟨Φ, hΦ, hcomp⟩ := h ht₁ ht₁₂
  exact ⟨Φ, hΦ.isPositiveMap, hΦ.isTracePreservingMap, hcomp⟩

/-- Under P-divisibility, the trace distance $\|\mathcal{E}(t)(\rho_1 - \rho_2)\|_1$ is
non-increasing on $[0, \infty)$ for any pair of Hermitian operators (in particular density
matrices), establishing . -/
theorem traceNorm_sub_nonincreasing
    {ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hP : IsPDivisible ℰ) (hStar : ∀ t ≥ 0, IsStarPreservingMap (ℰ t))
    {ρ₁ ρ₂ : Matrix n n ℂ} (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (ℰ t₂ (ρ₁ - ρ₂)).traceNorm ≤ (ℰ t₁ (ρ₁ - ρ₂)).traceNorm := by
  obtain ⟨Φ, hΦpos, hΦtr, hcomp⟩ := hP ht₁ ht₁₂
  rw [hcomp, LinearMap.comp_apply]
  exact traceNorm_apply_le_of_isPositiveMap hΦpos hΦtr ((hStar t₁ ht₁).isHermitian (hρ₁.sub hρ₂))

/-- Under CP-divisibility, the bipartite trace distance
$\|(\mathrm{id}_k \otimes \mathcal{E}(t))(\rho_1 - \rho_2)\|_1$ is non-increasing on $[0, \infty)$
for every ancilla index type $k$ (including $k = \mathrm{Fin}\,(d + 1)$) and every pair of
bipartite Hermitian operators, establishing . -/
theorem traceNorm_idTensorMap_sub_nonincreasing
    (k : Type*) [Fintype k]
    {ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hCP : IsCPDivisible ℰ) (hCh : ∀ t ≥ 0, IsQuantumChannel (ℰ t))
    {ρ₁ ρ₂ : Matrix (k × n) (k × n) ℂ} (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (idTensorMap k (ℰ t₂) (ρ₁ - ρ₂)).traceNorm ≤ (idTensorMap k (ℰ t₁) (ρ₁ - ρ₂)).traceNorm := by
  obtain ⟨Φ, hΦ, hcomp⟩ := hCP ht₁ ht₁₂
  rw [hcomp, idTensorMap_comp, LinearMap.comp_apply]
  have hpos_t₁ : IsPositiveMap (idTensorMap k (ℰ t₁)) :=
    (hCh t₁ ht₁).isCompletelyPositiveMap.isPositiveMap_idTensorMap k
  exact traceNorm_apply_le_of_isPositiveMap
    (hΦ.isCompletelyPositiveMap.isPositiveMap_idTensorMap k)
    (hΦ.isTracePreservingMap.idTensorMap)
    (hpos_t₁.isHermitian (hρ₁.sub hρ₂))

end Divisibility

/-! ### 3. Affine Bloch / Generalized Gell-Mann Representation -/

section AffineBlochDefs

/-- An orthonormal Hermitian operator basis $(G_0, \{G_i\}_{i \in \iota})$ of $M_n(\mathbb{C})$
with $G_0 = \frac{1}{\sqrt{|n|}} I_n$ and traceless Hermitian generators $G_i$ satisfying
$\mathrm{Tr}(G_i G_j) = \delta_{ij}$, as in `arXiv_version.tex` L205--208. -/
structure OrthonormalHermitianBasis (n ι : Type*) [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] where
  /-- Traceless Hermitian basis operators $G_i$. -/
  gen : ι → Matrix n n ℂ
  /-- Each $G_i$ is Hermitian. -/
  isHermitian_gen : ∀ i, (gen i).IsHermitian
  /-- Each $G_i$ is traceless. -/
  trace_gen : ∀ i, (gen i).trace = 0
  /-- Hilbert--Schmidt orthonormality $\mathrm{Tr}(G_i G_j) = \delta_{ij}$. -/
  trace_gen_mul_gen : ∀ i j, (gen i * gen j).trace = if i = j then 1 else 0
  /-- Completeness of $(G_0, \{G_i\})$ on all matrices $X \in M_n(\mathbb{C})$. -/
  decomp : ∀ X : Matrix n n ℂ,
    X = (((Fintype.card n : ℝ)⁻¹ : ℂ) * X.trace) • (1 : Matrix n n ℂ) +
      ∑ i : ι, (gen i * X).trace • gen i

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The normalized identity element $G_0 = \frac{1}{\sqrt{|n|}} I_n$. -/
def OrthonormalHermitianBasis.g0 (_B : OrthonormalHermitianBasis n ι) : Matrix n n ℂ :=
  (Real.sqrt (Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ)

theorem OrthonormalHermitianBasis.g0_def (B : OrthonormalHermitianBasis n ι) :
    B.g0 = (Real.sqrt (Fintype.card n : ℝ))⁻¹ • (1 : Matrix n n ℂ) := by rfl

/-- Full indexed basis `Option ι → Matrix n n ℂ` sending `none` to $G_0$ and `some i` to $G_i$. -/
def OrthonormalHermitianBasis.elem (B : OrthonormalHermitianBasis n ι) :
    Option ι → Matrix n n ℂ
  | none => B.g0
  | some i => B.gen i

@[simp]
theorem OrthonormalHermitianBasis.elem_none (B : OrthonormalHermitianBasis n ι) :
    B.elem none = B.g0 := by rfl

@[simp]
theorem OrthonormalHermitianBasis.elem_some (B : OrthonormalHermitianBasis n ι) (i : ι) :
    B.elem (some i) = B.gen i := by rfl

/-- Matrix representation $F_{\alpha\beta} = \mathrm{Re}\,\mathrm{Tr}(G_\alpha \Phi(G_\beta))$ of
a superoperator $\Phi$ in the basis $(G_0, \{G_i\}_{i \in \iota})$. -/
def channelBlockMatrix (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun α β ↦ ((B.elem α * Φ (B.elem β)).trace).re

theorem channelBlockMatrix_def (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    channelBlockMatrix B Φ =
      Matrix.of fun α β ↦ ((B.elem α * Φ (B.elem β)).trace).re := by rfl

@[simp]
theorem channelBlockMatrix_apply (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (α β : Option ι) :
    channelBlockMatrix B Φ α β = ((B.elem α * Φ (B.elem β)).trace).re := by rfl

/-- Unital / Bloch-damping submatrix $M_{ij} = \mathrm{Re}\,\mathrm{Tr}(G_i \Phi(G_j))$. -/
def blochDampingMatrix (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ((B.gen i * Φ (B.gen j)).trace).re

theorem blochDampingMatrix_def (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    blochDampingMatrix B Φ = Matrix.of fun i j ↦ ((B.gen i * Φ (B.gen j)).trace).re := by rfl

@[simp]
theorem blochDampingMatrix_apply (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (i j : ι) :
    blochDampingMatrix B Φ i j = ((B.gen i * Φ (B.gen j)).trace).re := by rfl

/-- Non-unital shift vector $\tau_i = \mathrm{Re}\,\mathrm{Tr}(G_i \Phi(G_0))$. -/
def blochShiftVector (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : ι → ℝ :=
  fun i ↦ ((B.gen i * Φ B.g0).trace).re

theorem blochShiftVector_def (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    blochShiftVector B Φ = fun i ↦ ((B.gen i * Φ B.g0).trace).re := by rfl

@[simp]
theorem blochShiftVector_apply (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (i : ι) :
    blochShiftVector B Φ i = ((B.gen i * Φ B.g0).trace).re := by rfl

/-- Generalized Bloch coordinate vector $r_i(\rho) = \sqrt{|n|}\,\mathrm{Re}\,\mathrm{Tr}(G_i \rho)$
associated with a state $\rho = \frac{1}{\sqrt{|n|}}(G_0 + \sum_i r_i G_i)$. -/
def blochCoord (B : OrthonormalHermitianBasis n ι) (ρ : Matrix n n ℂ) : ι → ℝ :=
  fun i ↦ Real.sqrt (Fintype.card n : ℝ) * ((B.gen i * ρ).trace).re

theorem blochCoord_def (B : OrthonormalHermitianBasis n ι) (ρ : Matrix n n ℂ) :
    blochCoord B ρ = fun i ↦ Real.sqrt (Fintype.card n : ℝ) * ((B.gen i * ρ).trace).re := by rfl

@[simp]
theorem blochCoord_apply (B : OrthonormalHermitianBasis n ι) (ρ : Matrix n n ℂ) (i : ι) :
    blochCoord B ρ i = Real.sqrt (Fintype.card n : ℝ) * ((B.gen i * ρ).trace).re := by rfl

/-- Purely non-unital non-Markovianity (, `arXiv_version.tex` L215--217): a
dynamical family $\mathcal{E}$ exhibits **purely non-unital non-Markovianity** (with respect to an
orthonormal Hermitian basis $B$) if its unital / Bloch-damping part $M(t)$ arises from a
CP-divisible unital quantum-channel family while $\mathcal{E}$ itself is not CP-divisible, so that
all non-Markovianity originates solely from the non-unital shift $\tau(t)$. -/
def IsPurelyNonUnitalNonMarkovian (B : OrthonormalHermitianBasis n ι)
    (ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  (∃ ℰ_u : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
      (∀ t ≥ 0, IsQuantumChannel (ℰ_u t) ∧ IsUnitalMap (ℰ_u t)) ∧ IsCPDivisible ℰ_u ∧
      ∀ t ≥ 0, blochDampingMatrix B (ℰ t) = blochDampingMatrix B (ℰ_u t)) ∧
    ¬ IsCPDivisible ℰ

theorem isPurelyNonUnitalNonMarkovian_def (B : OrthonormalHermitianBasis n ι)
    (ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsPurelyNonUnitalNonMarkovian B ℰ =
      ((∃ ℰ_u : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
          (∀ t ≥ 0, IsQuantumChannel (ℰ_u t) ∧ IsUnitalMap (ℰ_u t)) ∧ IsCPDivisible ℰ_u ∧
          ∀ t ≥ 0, blochDampingMatrix B (ℰ t) = blochDampingMatrix B (ℰ_u t)) ∧
        ¬ IsCPDivisible ℰ) := by rfl

@[simp]
theorem isPurelyNonUnitalNonMarkovian_iff (B : OrthonormalHermitianBasis n ι)
    {ℰ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsPurelyNonUnitalNonMarkovian B ℰ ↔
      (∃ ℰ_u : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
          (∀ t ≥ 0, IsQuantumChannel (ℰ_u t) ∧ IsUnitalMap (ℰ_u t)) ∧ IsCPDivisible ℰ_u ∧
          ∀ t ≥ 0, blochDampingMatrix B (ℰ t) = blochDampingMatrix B (ℰ_u t)) ∧
        ¬ IsCPDivisible ℰ := by rfl

end AffineBlochDefs

section AffineBlochTheorems

private lemma trace_hermitian_mul_hermitian_im_eq_zero {n : Type*} [Fintype n]
    {A C : Matrix n n ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    (A * C).trace.im = 0 := by
  have hconj : star (A * C).trace = (A * C).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hC.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma isHermitian_real_smul {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [DecidableEq ι]

/-- Block form of $F$ for any trace-preserving map: $F_{0,0} = 1$,
$F_{0,j} = 0$, $F_{i,0} = \tau_i$, and $F_{i,j} = M_{i,j}$. -/
theorem channelBlockMatrix_entries (B : OrthonormalHermitianBasis n ι)
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (htr : IsTracePreservingMap Φ) :
    channelBlockMatrix B Φ none none = 1 ∧
      (∀ j : ι, channelBlockMatrix B Φ none (some j) = 0) ∧
      (∀ i : ι, channelBlockMatrix B Φ (some i) none = blochShiftVector B Φ i) ∧
      (∀ i j : ι, channelBlockMatrix B Φ (some i) (some j) = blochDampingMatrix B Φ i j) := by
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_, fun j ↦ ?_, fun i ↦ rfl, fun i j ↦ rfl⟩
  · have hΦg0 : (B.g0 * Φ B.g0).trace = 1 := by
      have hlin : Φ B.g0 = (Real.sqrt (Fintype.card n : ℝ))⁻¹ • Φ 1 := by
        rw [OrthonormalHermitianBasis.g0_def, ← Complex.coe_smul, LinearMap.map_smul,
          Complex.coe_smul]
      rw [hlin, OrthonormalHermitianBasis.g0_def, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, trace_smul, trace_smul, htr 1, trace_one, smul_smul,
        ← mul_inv, Real.mul_self_sqrt hcard_pos.le, Complex.real_smul]
      norm_cast
      exact inv_mul_cancel₀ hcard_pos.ne'
    simp [hΦg0]
  · simp [OrthonormalHermitianBasis.g0_def, trace_smul, htr (B.gen j), B.trace_gen j]

/-- Affine Bloch transformation law: for every Hermitian matrix $\rho$ of
unit trace and every $\mathbb{C}$-linear map $\Phi$,
$r(\Phi(\rho)) = M(\Phi)\,r(\rho) + \tau(\Phi)$. -/
theorem blochCoord_apply_eq_affine (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (htrρ : ρ.trace = 1) :
    blochCoord B (Φ ρ) = blochDampingMatrix B Φ *ᵥ blochCoord B ρ + blochShiftVector B Φ := by
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : Real.sqrt (Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
  ext i
  have hdecomp := B.decomp ρ
  rw [htrρ, mul_one] at hdecomp
  have hg0 : (((Fintype.card n : ℝ)⁻¹ : ℂ) • (1 : Matrix n n ℂ)) =
      (Real.sqrt (Fintype.card n : ℝ))⁻¹ • B.g0 := by
    rw [OrthonormalHermitianBasis.g0_def, smul_smul, ← mul_inv, Real.mul_self_sqrt hcard_pos.le,
      ← Complex.ofReal_inv, Complex.coe_smul]
  rw [hg0] at hdecomp
  have hreal_coeff (j : ι) : (B.gen j * ρ).trace = (((B.gen j * ρ).trace).re : ℂ) := by
    apply Complex.ext <;> simp [trace_hermitian_mul_hermitian_im_eq_zero (B.isHermitian_gen j) hρ]
  have hΦρ : Φ ρ = (Real.sqrt (Fintype.card n : ℝ))⁻¹ • Φ B.g0 +
      ∑ j : ι, (B.gen j * ρ).trace • Φ (B.gen j) := by
    conv_lhs => rw [hdecomp, ← Complex.coe_smul]
    rw [map_add, LinearMap.map_smul, Complex.coe_smul, map_sum]
    simp
  have htr_re : ((B.gen i * Φ ρ).trace).re =
      (Real.sqrt (Fintype.card n : ℝ))⁻¹ * ((B.gen i * Φ B.g0).trace).re +
        ∑ j : ι, ((B.gen j * ρ).trace).re * ((B.gen i * Φ (B.gen j)).trace).re := by
    rw [hΦρ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, trace_add, trace_smul, trace_sum,
      add_re, Complex.re_sum]
    congr 1
    · rw [smul_re, smul_eq_mul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hreal_coeff j, Complex.coe_smul, Matrix.mul_smul, trace_smul, smul_re, smul_eq_mul,
        ofReal_re]
  simp only [blochCoord_apply, htr_re, Pi.add_apply, mulVec, dotProduct, blochDampingMatrix_apply,
    blochShiftVector_apply]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul, Finset.mul_sum]
  have hcomm : ∑ x : ι, Real.sqrt (Fintype.card n : ℝ) *
      (((B.gen x * ρ).trace).re * ((B.gen i * Φ (B.gen x)).trace).re) =
      ∑ x : ι, ((B.gen i * Φ (B.gen x)).trace).re *
        (Real.sqrt (Fintype.card n : ℝ) * ((B.gen x * ρ).trace).re) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  linarith [hcomm]

/-- Trace-difference insensitivity to $\tau(t)$ (`arXiv_version.tex` L209--210): for any two
unit-trace Hermitian states $\rho_1, \rho_2$, the Bloch coordinates of $\Phi(\rho_1 - \rho_2)$
equal $M(\Phi)(r(\rho_1) - r(\rho_2))$, independent of $\tau(\Phi)$. -/
theorem blochCoord_sub_eq_mulVec (B : OrthonormalHermitianBasis n ι)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {ρ₁ ρ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.IsHermitian) (htr₁ : ρ₁.trace = 1)
    (hρ₂ : ρ₂.IsHermitian) (htr₂ : ρ₂.trace = 1) :
    blochCoord B (Φ (ρ₁ - ρ₂)) =
      blochDampingMatrix B Φ *ᵥ (blochCoord B ρ₁ - blochCoord B ρ₂) := by
  have h1 := blochCoord_apply_eq_affine B Φ hρ₁ htr₁
  have h2 := blochCoord_apply_eq_affine B Φ hρ₂ htr₂
  ext i
  have hlin : blochCoord B (Φ (ρ₁ - ρ₂)) i =
      blochCoord B (Φ ρ₁) i - blochCoord B (Φ ρ₂) i := by
    simp [blochCoord_apply, map_sub, trace_sub, mul_sub]
  rw [hlin, congr_fun h1 i, congr_fun h2 i, mulVec_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Composition law for the unital and non-unital parts of an intermediate decomposition
$\Phi_{20} = \Phi_{21} \circ \Phi_{10}$:
$M(\Phi_{21} \circ \Phi_{10}) = M(\Phi_{21}) M(\Phi_{10})$ and
$\tau(\Phi_{21} \circ \Phi_{10}) = \tau(\Phi_{21}) + M(\Phi_{21})\,\tau(\Phi_{10})$. -/
theorem blochComposition_eq (B : OrthonormalHermitianBasis n ι)
    {Φ₂₁ Φ₁₀ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hStar₁₀ : IsStarPreservingMap Φ₁₀) (htr₁₀ : IsTracePreservingMap Φ₁₀) :
    blochDampingMatrix B (Φ₂₁.comp Φ₁₀) =
        blochDampingMatrix B Φ₂₁ * blochDampingMatrix B Φ₁₀ ∧
      blochShiftVector B (Φ₂₁.comp Φ₁₀) =
        blochShiftVector B Φ₂₁ + blochDampingMatrix B Φ₂₁ *ᵥ blochShiftVector B Φ₁₀ := by
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hg0_herm : B.g0.IsHermitian := by
    rw [OrthonormalHermitianBasis.g0_def]
    exact isHermitian_real_smul isHermitian_one _
  refine ⟨?_, ?_⟩
  · ext i k
    have hdec := B.decomp (Φ₁₀ (B.gen k))
    rw [htr₁₀ (B.gen k), B.trace_gen k, mul_zero, zero_smul, zero_add] at hdec
    have hreal (j : ι) :
        (B.gen j * Φ₁₀ (B.gen k)).trace = (((B.gen j * Φ₁₀ (B.gen k)).trace).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [trace_hermitian_mul_hermitian_im_eq_zero (B.isHermitian_gen j)
          (hStar₁₀.isHermitian (B.isHermitian_gen k))]
    have hΦ : Φ₂₁ (Φ₁₀ (B.gen k)) =
        ∑ j : ι, (B.gen j * Φ₁₀ (B.gen k)).trace • Φ₂₁ (B.gen j) := by
      conv_lhs => rw [hdec]
      simp [map_sum]
    simp only [blochDampingMatrix_apply, LinearMap.comp_apply, hΦ, Matrix.mul_sum,
      Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hreal j, Complex.coe_smul, smul_re, smul_eq_mul, mul_comm, ofReal_re]
  · ext i
    have hdec := B.decomp (Φ₁₀ B.g0)
    have htrg0 : (Φ₁₀ B.g0).trace = (Real.sqrt (Fintype.card n : ℝ))⁻¹ • (Fintype.card n : ℂ) := by
      rw [htr₁₀ B.g0, OrthonormalHermitianBasis.g0_def, trace_smul, trace_one]
    have hlead : (((Fintype.card n : ℝ)⁻¹ : ℂ) * (Φ₁₀ B.g0).trace) • (1 : Matrix n n ℂ) = B.g0 := by
      rw [htrg0, OrthonormalHermitianBasis.g0_def]
      have hsc : ((Fintype.card n : ℝ)⁻¹ : ℂ) *
          ((Real.sqrt (Fintype.card n : ℝ))⁻¹ • (Fintype.card n : ℂ)) =
          (((Real.sqrt (Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.real_smul]
        norm_cast
        rw [← mul_assoc, mul_comm (Fintype.card n : ℝ)⁻¹, mul_assoc,
          inv_mul_cancel₀ hcard_pos.ne', mul_one]
      rw [hsc, Complex.coe_smul]
    rw [hlead] at hdec
    have hreal (j : ι) :
        (B.gen j * Φ₁₀ B.g0).trace = (((B.gen j * Φ₁₀ B.g0).trace).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [trace_hermitian_mul_hermitian_im_eq_zero (B.isHermitian_gen j)
          (hStar₁₀.isHermitian hg0_herm)]
    have hΦ : Φ₂₁ (Φ₁₀ B.g0) =
        Φ₂₁ B.g0 + ∑ j : ι, (B.gen j * Φ₁₀ B.g0).trace • Φ₂₁ (B.gen j) := by
      conv_lhs => rw [hdec]
      simp [map_add, map_sum]
    simp only [blochShiftVector_apply, LinearMap.comp_apply, hΦ, Matrix.mul_add, Matrix.mul_sum,
      Matrix.mul_smul, trace_add, trace_sum, trace_smul, add_re, Complex.re_sum, Pi.add_apply,
      mulVec, dotProduct, blochDampingMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hreal j, Complex.coe_smul, smul_re, smul_eq_mul, mul_comm, ofReal_re]

end AffineBlochTheorems

end Papers.arxiv_2203_10625

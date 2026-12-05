module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pádraig Daly, "Axiomatic Approach to
   Quantum Superchannels", arXiv:2210.00370 (v1), https://arxiv.org/abs/2210.00370. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Foundational Definitions for Quantum Superchannels on Channel Operator Systems

Shared definitions and bridges for the formalization of Pádraig C. Daly, *Axiomatic Approach to
Quantum Superchannels* (`arXiv:2210.00370v1`), building directly on `CStarMatrix`,
`CStarMatrix.trace`, `Matrix.partialTraceRight`, `Matrix.partialTraceLeft`, `Matrix.kronecker`,
`CStarMatrix.choiMatrix`, `OperatorSubsystem`, `CompletelyPositiveMap`,
`QuantumInformation.IsTracePreserving`, and `QuantumInformation.QuantumChannel`.

## Main declarations

- `cstarBlockPartialTraceRight`, `cstarPartialTraceRight`, `cstarPartialTraceLeft`,
  `cstarKronecker`: `CStarMatrix` partial trace and Kronecker product bridges to
  `Matrix.partialTraceRight`, `Matrix.partialTraceLeft`, and `Matrix.kronecker`, plus trace and
  matrix-algebra helpers on `CStarMatrix.trace`.
- `IsLinearMapCP`, `IsCPTP`, `isCPTP_iff_exists_quantumChannel`, `hsAdjoint`,
  `hsAdjoint_eq_dual_of_isLinearMapCP`: finite-dimensional complete positivity, CPTP channels
  bridged to `QuantumInformation.IsTracePreserving` and `QuantumInformation.QuantumChannel`, and
  the Hilbert–Schmidt dual bridged to `CompletelyPositiveMap.dual`.
- `exists_four_pos_decomp_of_isOperatorSystem`: 4-positive decomposition in any operator
  subsystem of a unital C⋆-algebra.
- `scptpSubmodule`, `channelChoiSystem`, `scptpMatrixToMap`, `IsSCPTPMatrixNonneg`: the linear
  span $SCPTP(d, r)$ of CPTP maps with its matrix order, and the block-trace operator subsystem
  $S(d, r) \subseteq M_d(M_r)$.
- `linearMapTensor`, `linearMapTensorEmbed`, `scptpTensorEmbed`: tensor product of matrix linear
  maps and canonical embedding of $SCPTP(d_1, r_1) \otimes SCPTP(d_2, r_2)$ into
  $SCPTP(d_1 \times d_2, r_1 \times r_2)$.
- `IsQSC`, `IsQuantumSuperchannel`, `choiLift`, `depolarizingChannel`: quantum superchannels on
  $SCPTP$ (QSCs), standard quantum superchannels on $\mathcal{L}(M_d, M_r)$, Choi-picture lifting
  $\Gamma \mapsto \widetilde{\Gamma}$, and the depolarizing channel.

## Source correspondence

Formalizes the preliminary definitions and Section 3–4 definitions of
`main.tex` (`arXiv:2210.00370v1`): Preliminaries, `SCPTP(d, r)`,
`S(d, r)`, matrix order, QSC, induced Choi map, quantum superchannel, depolarizing channel, and
dual map $\phi^*$.

-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Kronecker Matrix MatrixOrder TensorProduct

namespace Papers.arxiv_2210_00370

/-! ### Trace, Partial Trace, and Kronecker Bridges on `CStarMatrix` -/

section TraceAndKronecker

theorem cstarTrace_eq_sum {d : Type*} [Fintype d] (X : CStarMatrix d d ℂ) :
    CStarMatrix.trace X = ∑ i : d, X i i := by rfl

theorem cstarTrace_real_smul {d : Type*} [Fintype d] (r : ℝ) (X : CStarMatrix d d ℂ) :
    CStarMatrix.trace (r • X) = (r : ℂ) * CStarMatrix.trace X := by
  rw [CStarMatrix.trace_smul, Complex.real_smul]

theorem cstarTrace_star {d : Type*} [Fintype d] (X : CStarMatrix d d ℂ) :
    CStarMatrix.trace (star X) = star (CStarMatrix.trace X) :=
  CStarMatrix.trace_conjTranspose X

theorem cstarTrace_nonneg_of_nonneg {d : Type*} [Fintype d] {X : CStarMatrix d d ℂ}
    (hX : 0 ≤ X) : 0 ≤ CStarMatrix.trace X := by
  classical
  rw [← one_mul X]
  exact CStarMatrix.trace_mul_nonneg zero_le_one hX

theorem cstarTrace_eq_zero_iff_of_nonneg {d : Type*} [Fintype d] {X : CStarMatrix d d ℂ}
    (hX : 0 ≤ X) : CStarMatrix.trace X = 0 ↔ X = 0 := by
  have hpsd : (CStarMatrix.ofMatrix.symm X).PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hX
  rw [CStarMatrix.trace_def, hpsd.trace_eq_zero_iff]
  exact ⟨fun h ↦ CStarMatrix.ofMatrix.symm.injective h, fun h ↦ by subst h; rfl⟩

/-- The `ℂ`-linear trace functional on `CStarMatrix d d ℂ`. -/
def cstarTraceLinearMap (d : Type*) [Fintype d] : CStarMatrix d d ℂ →ₗ[ℂ] ℂ where
  toFun := CStarMatrix.trace
  map_add' := CStarMatrix.trace_add
  map_smul' c X := by simp

@[simp, grind =]
theorem cstarTraceLinearMap_apply {d : Type*} [Fintype d] (X : CStarMatrix d d ℂ) :
    cstarTraceLinearMap d X = CStarMatrix.trace X := by rfl

theorem trace_star_stdBasis_mul {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (X : CStarMatrix n n ℂ) :
    CStarMatrix.trace (star (CStarMatrix.stdBasis i j) * X) = X i j := by
  rw [CStarMatrix.star_stdBasis, CStarMatrix.trace_stdBasis_mul]

theorem cstar_conjTranspose_sum {ι n m : Type*} (s : Finset ι)
    (f : ι → CStarMatrix n m ℂ) :
    (∑ i ∈ s, f i).conjTranspose = ∑ i ∈ s, (f i).conjTranspose := by
  ext a b
  simp [CStarMatrix.sum_apply]

theorem cstar_conjTranspose_smul {n m : Type*} (c : ℂ) (A : CStarMatrix n m ℂ) :
    (c • A).conjTranspose = star c • A.conjTranspose := by
  ext a b
  simp

theorem cstar_mul_sum {ι l m n : Type*} [Fintype m] (s : Finset ι)
    (A : CStarMatrix l m ℂ) (f : ι → CStarMatrix m n ℂ) :
    A * (∑ i ∈ s, f i) = ∑ i ∈ s, A * f i := by
  ext a b
  simp only [CStarMatrix.mul_apply, CStarMatrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cstar_sum_mul {ι l m n : Type*} [Fintype m] (s : Finset ι)
    (f : ι → CStarMatrix l m ℂ) (B : CStarMatrix m n ℂ) :
    (∑ i ∈ s, f i) * B = ∑ i ∈ s, f i * B := by
  ext a b
  simp only [CStarMatrix.mul_apply, CStarMatrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem cstar_mul_assoc {k l m n : Type*} [Fintype l] [Fintype m]
    (A : CStarMatrix k l ℂ) (B : CStarMatrix l m ℂ) (C : CStarMatrix m n ℂ) :
    A * B * C = A * (B * C) := by
  ext a b
  change ((CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B) *
    CStarMatrix.ofMatrix.symm C) a b =
    (CStarMatrix.ofMatrix.symm A *
      (CStarMatrix.ofMatrix.symm B * CStarMatrix.ofMatrix.symm C)) a b
  rw [Matrix.mul_assoc]

theorem cstar_mul_one {m n : Type*} [Fintype n] [DecidableEq n]
    (A : CStarMatrix m n ℂ) :
    A * (1 : CStarMatrix n n ℂ) = A := by
  ext i j
  simp [CStarMatrix.mul_apply, CStarMatrix.one_apply]

/-- Partial trace over the second factor $M_r$ on block matrices $M_d(M_r)$, sending
$(P_{ij})_{i,j}$ to $(\mathrm{Tr}(P_{ij}))_{i,j} \in M_d$. -/
def cstarBlockPartialTraceRight {d r : Type*} [Fintype r] :
    CStarMatrix d d (CStarMatrix r r ℂ) →ₗ[ℂ] CStarMatrix d d ℂ where
  toFun P := CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.trace (P i j)
  map_add' P Q := by ext i j; exact CStarMatrix.trace_add (P i j) (Q i j)
  map_smul' c P := by ext i j; exact CStarMatrix.trace_smul c (P i j)

@[simp, grind =]
theorem cstarBlockPartialTraceRight_apply {d r : Type*} [Fintype r]
    (P : CStarMatrix d d (CStarMatrix r r ℂ)) (i j : d) :
    cstarBlockPartialTraceRight P i j = CStarMatrix.trace (P i j) := by rfl

/-- Partial trace over the second factor $M_r$ on flattened `CStarMatrix (d × r) (d × r) ℂ`. -/
def cstarPartialTraceRight {d r : Type*} [Fintype r] :
    CStarMatrix (d × r) (d × r) ℂ →ₗ[ℂ] CStarMatrix d d ℂ where
  toFun Y := CStarMatrix.ofMatrix (Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm Y))
  map_add' Y Z := by
    ext i j
    simp [Matrix.partialTraceRight_apply, Finset.sum_add_distrib]
  map_smul' c Y := by
    ext i j
    simp [Matrix.partialTraceRight_apply, Finset.mul_sum]

@[simp, grind =]
theorem cstarPartialTraceRight_apply {d r : Type*} [Fintype r]
    (Y : CStarMatrix (d × r) (d × r) ℂ) (i j : d) :
    cstarPartialTraceRight Y i j = ∑ k : r, Y (i, k) (j, k) := by
  change Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm Y) i j = _
  simp [Matrix.partialTraceRight_apply]

theorem cstarPartialTraceRight_blockEquiv {d r : Type*} [Fintype d] [Fintype r]
    (P : CStarMatrix d d (CStarMatrix r r ℂ)) :
    cstarPartialTraceRight (CStarMatrix.blockNonUnitalStarAlgEquiv P) =
      cstarBlockPartialTraceRight P := by
  ext i j
  simp [cstarTrace_eq_sum]

/-- Partial trace over the first factor $M_d$ on flattened `CStarMatrix (d × r) (d × r) ℂ`. -/
def cstarPartialTraceLeft {d r : Type*} [Fintype d] :
    CStarMatrix (d × r) (d × r) ℂ →ₗ[ℂ] CStarMatrix r r ℂ where
  toFun Y := CStarMatrix.ofMatrix (Matrix.partialTraceLeft (CStarMatrix.ofMatrix.symm Y))
  map_add' Y Z := by
    ext i j
    simp [Matrix.partialTraceLeft_apply, Finset.sum_add_distrib]
  map_smul' c Y := by
    ext i j
    simp [Matrix.partialTraceLeft_apply, Finset.mul_sum]

@[simp, grind =]
theorem cstarPartialTraceLeft_apply {d r : Type*} [Fintype d]
    (Y : CStarMatrix (d × r) (d × r) ℂ) (i j : r) :
    cstarPartialTraceLeft Y i j = ∑ k : d, Y (k, i) (k, j) := by
  change Matrix.partialTraceLeft (CStarMatrix.ofMatrix.symm Y) i j = _
  simp [Matrix.partialTraceLeft_apply]

theorem cstarPartialTraceRight_nonneg {d r : Type*} [Fintype d] [Fintype r]
    {Y : CStarMatrix (d × r) (d × r) ℂ} (hY : 0 ≤ Y) :
    0 ≤ cstarPartialTraceRight Y := by
  rw [CStarMatrix.nonneg_iff_posSemidef] at hY ⊢
  exact hY.partialTraceRight

theorem cstarBlockPartialTraceRight_nonneg {d r : Type*} [Fintype d] [Fintype r]
    {P : CStarMatrix d d (CStarMatrix r r ℂ)} (hP : 0 ≤ P) :
    0 ≤ cstarBlockPartialTraceRight P := by
  rw [← cstarPartialTraceRight_blockEquiv]
  exact cstarPartialTraceRight_nonneg ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff P).mpr hP)

/-- Kronecker product on `CStarMatrix`, bridged directly to `Matrix.kronecker`. -/
def cstarKronecker {l m n p : Type*} (A : CStarMatrix l m ℂ) (B : CStarMatrix n p ℂ) :
    CStarMatrix (l × n) (m × p) ℂ :=
  CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm A) ⊗ₖ (CStarMatrix.ofMatrix.symm B))

theorem cstarKronecker_def {l m n p : Type*} (A : CStarMatrix l m ℂ) (B : CStarMatrix n p ℂ) :
    cstarKronecker A B =
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm A) ⊗ₖ (CStarMatrix.ofMatrix.symm B)) := by
  rfl

@[simp, grind =]
theorem cstarKronecker_apply {l m n p : Type*} (A : CStarMatrix l m ℂ) (B : CStarMatrix n p ℂ)
    (i : l × n) (j : m × p) :
    cstarKronecker A B i j = A i.1 j.1 * B i.2 j.2 := by rfl

@[simp]
theorem cstarKronecker_zero_left {l m n p : Type*} (B : CStarMatrix n p ℂ) :
    cstarKronecker (0 : CStarMatrix l m ℂ) B = 0 := by
  ext; simp

@[simp]
theorem cstarKronecker_zero_right {l m n p : Type*} (A : CStarMatrix l m ℂ) :
    cstarKronecker A (0 : CStarMatrix n p ℂ) = 0 := by
  ext; simp

theorem cstarKronecker_add_left {l m n p : Type*} (A₁ A₂ : CStarMatrix l m ℂ)
    (B : CStarMatrix n p ℂ) :
    cstarKronecker (A₁ + A₂) B = cstarKronecker A₁ B + cstarKronecker A₂ B := by
  ext; simp [add_mul]

theorem cstarKronecker_add_right {l m n p : Type*} (A : CStarMatrix l m ℂ)
    (B₁ B₂ : CStarMatrix n p ℂ) :
    cstarKronecker A (B₁ + B₂) = cstarKronecker A B₁ + cstarKronecker A B₂ := by
  ext; simp [mul_add]

theorem cstarKronecker_smul_left {l m n p : Type*} (c : ℂ) (A : CStarMatrix l m ℂ)
    (B : CStarMatrix n p ℂ) :
    cstarKronecker (c • A) B = c • cstarKronecker A B := by
  ext; simp [mul_assoc]

theorem cstarKronecker_smul_right {l m n p : Type*} (c : ℂ) (A : CStarMatrix l m ℂ)
    (B : CStarMatrix n p ℂ) :
    cstarKronecker A (c • B) = c • cstarKronecker A B := by
  ext; simp [mul_left_comm]

@[simp]
theorem cstarKronecker_one_one {d r : Type*} [DecidableEq d] [DecidableEq r] :
    cstarKronecker (1 : CStarMatrix d d ℂ) (1 : CStarMatrix r r ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [cstarKronecker_apply, CStarMatrix.one_apply, Prod.mk.injEq]
  split_ifs with h1 h2 <;> simp_all

@[simp]
theorem cstarKronecker_star {d r : Type*} (A : CStarMatrix d d ℂ) (B : CStarMatrix r r ℂ) :
    star (cstarKronecker A B) = cstarKronecker (star A) (star B) := by
  ext; simp [CStarMatrix.star_apply]

theorem cstarKronecker_mul {d r : Type*} [Fintype d] [Fintype r]
    (A₁ A₂ : CStarMatrix d d ℂ) (B₁ B₂ : CStarMatrix r r ℂ) :
    cstarKronecker A₁ B₁ * cstarKronecker A₂ B₂ = cstarKronecker (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change ((CStarMatrix.ofMatrix.symm (cstarKronecker A₁ B₁)) *
    (CStarMatrix.ofMatrix.symm (cstarKronecker A₂ B₂))) (i, k) (j, l) = _
  rw [cstarKronecker_def, cstarKronecker_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← Matrix.mul_kronecker_mul]
  rfl

theorem cstarKronecker_nonneg {d r : Type*} [Fintype d] [Fintype r]
    {A : CStarMatrix d d ℂ} {B : CStarMatrix r r ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ cstarKronecker A B := by
  rw [CStarMatrix.nonneg_iff_posSemidef] at hA hB ⊢
  exact hA.kronecker hB

@[simp]
theorem cstarTrace_cstarKronecker {d r : Type*} [Fintype d] [Fintype r]
    (A : CStarMatrix d d ℂ) (B : CStarMatrix r r ℂ) :
    CStarMatrix.trace (cstarKronecker A B) = CStarMatrix.trace A * CStarMatrix.trace B := by
  rw [CStarMatrix.trace_def, cstarKronecker_def, Equiv.symm_apply_apply, Matrix.trace_kronecker]
  rfl

@[simp]
theorem cstarPartialTraceRight_cstarKronecker {d r : Type*} [Fintype r]
    (A : CStarMatrix d d ℂ) (B : CStarMatrix r r ℂ) :
    cstarPartialTraceRight (cstarKronecker A B) = CStarMatrix.trace B • A := by
  ext i j
  simp [cstarTrace_eq_sum, Finset.sum_mul, mul_comm (A i j)]

@[simp]
theorem cstarPartialTraceLeft_cstarKronecker {d r : Type*} [Fintype d]
    (A : CStarMatrix d d ℂ) (B : CStarMatrix r r ℂ) :
    cstarPartialTraceLeft (cstarKronecker A B) = CStarMatrix.trace A • B := by
  ext i j
  simp [cstarTrace_eq_sum, Finset.sum_mul]

/-- Bilinear map packaging of `cstarKronecker`. -/
def cstarKroneckerBilinear (l m n p : Type*) :
    CStarMatrix l m ℂ →ₗ[ℂ] CStarMatrix n p ℂ →ₗ[ℂ] CStarMatrix (l × n) (m × p) ℂ where
  toFun A :=
    { toFun := fun B ↦ cstarKronecker A B
      map_add' := cstarKronecker_add_right A
      map_smul' := fun c B ↦ cstarKronecker_smul_right c A B }
  map_add' A₁ A₂ := by
    ext B i j
    exact congrArg (fun Z : CStarMatrix (l × n) (m × p) ℂ ↦ Z i j)
      (cstarKronecker_add_left A₁ A₂ B)
  map_smul' c A := by
    ext B i j
    exact congrArg (fun Z : CStarMatrix (l × n) (m × p) ℂ ↦ Z i j)
      (cstarKronecker_smul_left c A B)

@[simp, grind =]
theorem cstarKroneckerBilinear_apply {l m n p : Type*} (A : CStarMatrix l m ℂ)
    (B : CStarMatrix n p ℂ) : cstarKroneckerBilinear l m n p A B = cstarKronecker A B := by rfl

end TraceAndKronecker

/-! ### Complete Positivity, Trace Preservation, CPTP Channels, and Duals -/

section CPTPAndDual

/-- Complete positivity of a `ℂ`-linear map between ordered non-unital C⋆-algebras:
every $k \times k$ matrix amplification preserves positivity. -/
def IsLinearMapCP {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (Φ : A →ₗ[ℂ] B) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map Φ

theorem isLinearMapCP_def {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : A →ₗ[ℂ] B) :
    IsLinearMapCP Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map Φ := Iff.rfl

@[simp, grind =]
theorem isLinearMapCP_iff {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : A →ₗ[ℂ] B) :
    IsLinearMapCP Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map Φ := Iff.rfl

theorem isLinearMapCP_id {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsLinearMapCP (LinearMap.id : A →ₗ[ℂ] A) := fun _ M hM ↦ by
  simpa using hM

theorem IsLinearMapCP.comp {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {Ψ : B →ₗ[ℂ] C} {Φ : A →ₗ[ℂ] B} (hΨ : IsLinearMapCP Ψ) (hΦ : IsLinearMapCP Φ) :
    IsLinearMapCP (Ψ.comp Φ) := fun k M hM ↦ by
  have heq : M.map (Ψ.comp Φ) = (M.map Φ).map Ψ := by ext; rfl
  rw [heq]; exact hΨ k _ (hΦ k M hM)

theorem IsLinearMapCP.add {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {Φ Ψ : A →ₗ[ℂ] B} (hΦ : IsLinearMapCP Φ) (hΨ : IsLinearMapCP Ψ) :
    IsLinearMapCP (Φ + Ψ) := fun k M hM ↦ by
  have heq : M.map (Φ + Ψ) = M.map Φ + M.map Ψ := by ext; rfl
  rw [heq]; exact add_nonneg (hΦ k M hM) (hΨ k M hM)

theorem IsLinearMapCP.smul {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {Φ : A →ₗ[ℂ] B} (hΦ : IsLinearMapCP Φ) {c : ℝ} (hc : 0 ≤ c) :
    IsLinearMapCP (c • Φ) := fun k M hM ↦ by
  have heq : M.map (c • Φ) = c • M.map Φ := by ext; rfl
  rw [heq]
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hΦ k M hM)
  rw [hR]
  have hsq : c • (star R * R) = star (((Real.sqrt c : ℝ) : ℂ) • R) *
      (((Real.sqrt c : ℝ) : ℂ) • R) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
    exact (Complex.coe_smul c (star R * R)).symm
  rw [hsq]
  exact star_mul_self_nonneg _

theorem IsLinearMapCP.map_nonneg {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {Φ : A →ₗ[ℂ] B} (hΦ : IsLinearMapCP Φ) {a : A} (ha : 0 ≤ a) : 0 ≤ Φ a := by
  let M : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ a)
  have hM : 0 ≤ M := by
    have heq : M = (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom a := by ext; rfl
    rw [heq]
    exact _root_.map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom ha
  have hpos := hΦ 1 M hM
  have heq' : M.map Φ = (CStarMatrix.toOneByOne (Fin 1) ℂ B).toNonUnitalStarAlgHom (Φ a) := by
    ext; rfl
  rw [heq'] at hpos
  exact (CStarMatrix.toOneByOne (Fin 1) ℂ B).symm_apply_apply (Φ a) ▸
    _root_.map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ B).symm.toNonUnitalStarAlgHom hpos

theorem isLinearMapCP_iff_choiMatrix_nonneg {n B : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] B) :
    IsLinearMapCP Φ ↔ 0 ≤ CStarMatrix.choiMatrix Φ :=
  CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg Φ

theorem isLinearMapCP_iff_exists_completelyPositiveMap {n B : Type*} [Fintype n]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] B) :
    IsLinearMapCP Φ ↔ ∃ φ : CStarMatrix n n ℂ →CP B, φ.toLinearMap = Φ := by
  classical
  rw [isLinearMapCP_iff_choiMatrix_nonneg,
    CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg]

theorem isLinearMapCP_iff_exists_kraus {n m : Type*} [Fintype n] [Fintype m]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsLinearMapCP Φ ↔
      ∃ K : (n × m) → CStarMatrix n m ℂ,
        ∀ X, Φ X = ∑ s : n × m, (K s).conjTranspose * X * K s :=
  CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus Φ

theorem IsLinearMapCP.map_star {n B : Type*} [Fintype n]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] B} (hΦ : IsLinearMapCP Φ) (X : CStarMatrix n n ℂ) :
    Φ (star X) = star (Φ X) := by
  classical
  obtain ⟨φ, hφ⟩ := (isLinearMapCP_iff_exists_completelyPositiveMap Φ).mp hΦ
  rw [← hφ]
  exact LinearMap.map_star_of_cstarMatrix_fin_two φ.toLinearMap
    (fun M hM ↦ φ.map_cstarMatrix_nonneg M hM) X

theorem isTracePreserving_iff_choiMatrix {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    QuantumInformation.IsTracePreserving φ ↔
      cstarBlockPartialTraceRight (CStarMatrix.choiMatrix φ) = 1 := by
  constructor
  · intro htp
    ext i j
    rw [cstarBlockPartialTraceRight_apply, CStarMatrix.choiMatrix_apply, htp,
      CStarMatrix.trace_stdBasis, CStarMatrix.one_apply]
  · intro hpt X
    rw [CStarMatrix.apply_eq_sum_choiMatrix φ X]
    have htr (i j : d) :
        CStarMatrix.trace (CStarMatrix.choiMatrix φ i j) = if i = j then 1 else 0 := by
      simpa [cstarBlockPartialTraceRight_apply, CStarMatrix.one_apply] using
        congrArg (fun M ↦ M i j) hpt
    have hlin : CStarMatrix.trace (∑ i : d, ∑ j : d, X i j • CStarMatrix.choiMatrix φ i j) =
        ∑ i : d, ∑ j : d, X i j * CStarMatrix.trace (CStarMatrix.choiMatrix φ i j) := by
      rw [← cstarTraceLinearMap_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hlin]
    simp_rw [htr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (cstarTrace_eq_sum X).symm

/-- A linear map $\phi : M_d(\mathbb{C}) \to M_r(\mathbb{C})$ is a finite-dimensional quantum
channel (`CPTP`) if it is completely positive and trace-preserving. -/
def IsCPTP {d r : Type*} [Fintype d] [Fintype r]
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) : Prop :=
  IsLinearMapCP φ ∧ QuantumInformation.IsTracePreserving φ

theorem isCPTP_def {d r : Type*} [Fintype d] [Fintype r]
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    IsCPTP φ ↔ IsLinearMapCP φ ∧ QuantumInformation.IsTracePreserving φ := Iff.rfl

@[simp, grind =]
theorem isCPTP_iff {d r : Type*} [Fintype d] [Fintype r]
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    IsCPTP φ ↔ IsLinearMapCP φ ∧ QuantumInformation.IsTracePreserving φ := Iff.rfl

theorem isCPTP_id {d : Type*} [Fintype d] :
    IsCPTP (LinearMap.id : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix d d ℂ) :=
  ⟨isLinearMapCP_id, QuantumInformation.isTracePreserving_id d⟩

theorem IsCPTP.comp {d₁ d₂ d₃ : Type*} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    {ψ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix d₃ d₃ ℂ}
    {φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ}
    (hψ : IsCPTP ψ) (hφ : IsCPTP φ) : IsCPTP (ψ.comp φ) :=
  ⟨hψ.1.comp hφ.1, hψ.2.comp hφ.2⟩

theorem isCPTP_convex {d r : Type*} [Fintype d] [Fintype r] :
    Convex ℝ { φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ | IsCPTP φ } := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨(hφ.1.smul ha).add (hψ.1.smul hb), fun X ↦ ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, CStarMatrix.trace_add,
    cstarTrace_real_smul, hφ.2 X, hψ.2 X]
  rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]

/-- Equivalence between `IsCPTP φ` and factoring through a canonical
`QuantumInformation.QuantumChannel`. -/
theorem isCPTP_iff_exists_quantumChannel {d r : Type*} [Fintype d] [Fintype r]
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    IsCPTP φ ↔
      ∃ ψ : QuantumInformation.QuantumChannel d r, ψ.toCP.toLinearMap = φ := by
  constructor
  · rintro ⟨hcp, htp⟩
    obtain ⟨ψ, hψ⟩ := (isLinearMapCP_iff_exists_completelyPositiveMap φ).mp hcp
    refine ⟨QuantumInformation.QuantumChannel.mk ψ (by simpa [hψ] using htp), ?_⟩
    simpa [QuantumInformation.QuantumChannel.toCP_mk] using hψ
  · rintro ⟨ψ, rfl⟩
    exact ⟨(isLinearMapCP_iff_exists_completelyPositiveMap _).mpr ⟨ψ.toCP, rfl⟩,
      ψ.isTracePreserving⟩

/-- Bridge between `IsCPTP` on `CStarMatrix d d ℂ` and `Matrix.IsCPTP` on `Matrix d d ℂ`. -/
theorem isCPTP_toCStarMatrixEnd_iff {d : Type*} [Fintype d]
    (Φ : Module.End ℂ (Matrix d d ℂ)) :
    IsCPTP (Matrix.toCStarMatrixEnd Φ) ↔ Matrix.IsCPTP Φ := by
  rw [isCPTP_iff, Matrix.isCPTP_def]
  refine and_congr Iff.rfl ⟨fun htp ρ ↦ ?_, fun htp X ↦ ?_⟩
  · simpa [QuantumInformation.isTracePreserving_iff, CStarMatrix.trace_def] using
      htp (CStarMatrix.ofMatrix ρ)
  · simpa [CStarMatrix.trace_def] using htp (CStarMatrix.ofMatrix.symm X)

/-- The Hilbert–Schmidt dual $\phi^* : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ of a linear map
$\phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, uniquely characterized by
$\mathrm{Tr}(A^* \phi^*(B)) = \mathrm{Tr}(\phi(A)^* B)$. -/
def hsAdjoint {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun B := ∑ i : n, ∑ j : n,
    CStarMatrix.trace (star (φ (CStarMatrix.stdBasis i j)) * B) • CStarMatrix.stdBasis i j
  map_add' B₁ B₂ := by
    simp only [mul_add, CStarMatrix.trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c B := by
    simp only [RingHom.id_apply, mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul, smul_smul,
      Finset.smul_sum]

@[simp, grind =]
theorem hsAdjoint_apply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (B : CStarMatrix m m ℂ) :
    hsAdjoint φ B = ∑ i : n, ∑ j : n,
      CStarMatrix.trace (star (φ (CStarMatrix.stdBasis i j)) * B) •
        CStarMatrix.stdBasis i j := by rfl

theorem hsAdjoint_entry {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (B : CStarMatrix m m ℂ) (a b : n) :
    hsAdjoint φ B a b = CStarMatrix.trace (star (φ (CStarMatrix.stdBasis a b)) * B) := by
  rw [hsAdjoint_apply, CStarMatrix.sum_apply]
  rw [Finset.sum_eq_single a]
  · rw [CStarMatrix.sum_apply, Finset.sum_eq_single b]
    · simp [CStarMatrix.stdBasis_apply]
    · intro j _ hjb; simp [CStarMatrix.stdBasis_apply, hjb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hia
    rw [CStarMatrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [CStarMatrix.stdBasis_apply, hia]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

theorem cstarTrace_star_mul_hsAdjoint {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (A : CStarMatrix n n ℂ) (B : CStarMatrix m m ℂ) :
    CStarMatrix.trace (star A * hsAdjoint φ B) = CStarMatrix.trace (star (φ A) * B) := by
  have hbasis (a b : n) :
      CStarMatrix.trace (star (CStarMatrix.stdBasis a b) * hsAdjoint φ B) =
        CStarMatrix.trace (star (φ (CStarMatrix.stdBasis a b)) * B) := by
    rw [trace_star_stdBasis_mul, hsAdjoint_entry]
  conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis A]
  conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis A]
  simp only [map_sum, map_smul, star_sum, star_smul, Finset.sum_mul, smul_mul_assoc]
  rw [← cstarTraceLinearMap_apply, map_sum]
  symm
  rw [← cstarTraceLinearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [cstarTraceLinearMap_apply, CStarMatrix.trace_smul, smul_eq_mul, hbasis]

theorem hsAdjoint_eq_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    hsAdjoint φ = ψ ↔
      ∀ A B, CStarMatrix.trace (star A * ψ B) = CStarMatrix.trace (star (φ A) * B) := by
  constructor
  · rintro rfl A B
    exact cstarTrace_star_mul_hsAdjoint φ A B
  · intro h
    ext B i j
    have h0 := (cstarTrace_star_mul_hsAdjoint φ (CStarMatrix.stdBasis i j) B).trans
      (h (CStarMatrix.stdBasis i j) B).symm
    rwa [trace_star_stdBasis_mul, trace_star_stdBasis_mul] at h0

/-- For a completely positive map, `hsAdjoint φ.toLinearMap` agrees with
`CompletelyPositiveMap.dual`. -/
theorem hsAdjoint_eq_dual_of_isLinearMapCP {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ) :
    hsAdjoint φ.toLinearMap = φ.dual.toLinearMap := by
  rw [hsAdjoint_eq_iff]
  intro A B
  have hstar : φ.toLinearMap (star A) = star (φ.toLinearMap A) :=
    LinearMap.map_star_of_cstarMatrix_fin_two φ.toLinearMap
      (fun M hM ↦ φ.map_cstarMatrix_nonneg M hM) A
  have hdual := φ.trace_mul_dual (star A) B
  change CStarMatrix.trace (star A * φ.dual.toLinearMap B) =
    CStarMatrix.trace (φ.toLinearMap (star A) * B) at hdual
  rwa [hstar] at hdual

theorem hsAdjoint_krausLinearMap {ι n m : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Fintype m] (V : ι → CStarMatrix n m ℂ) (B : CStarMatrix m m ℂ) :
    hsAdjoint (CStarMatrix.krausLinearMap V) B = ∑ s : ι, V s * B * (V s).conjTranspose := by
  have hterm (A : CStarMatrix n n ℂ) (s : ι) :
      CStarMatrix.trace (star A * (V s * B * (V s).conjTranspose)) =
        CStarMatrix.trace (star ((V s).conjTranspose * A * V s) * B) := by
    let Am : Matrix n n ℂ := CStarMatrix.ofMatrix.symm A
    let Bm : Matrix m m ℂ := CStarMatrix.ofMatrix.symm B
    let Vm : Matrix n m ℂ := CStarMatrix.ofMatrix.symm (V s)
    have hL : CStarMatrix.ofMatrix.symm (star A * (V s * B * (V s).conjTranspose)) =
        Amᴴ * (Vm * Bm * Vmᴴ) := rfl
    have hR : CStarMatrix.ofMatrix.symm (star ((V s).conjTranspose * A * V s) * B) =
        (Vmᴴ * Am * Vm)ᴴ * Bm := rfl
    rw [CStarMatrix.trace_def, CStarMatrix.trace_def, hL, hR]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc (Amᴴ * (Vm * (Bm * Vmᴴ))).trace
        = (Amᴴ * (Vm * Bm) * Vmᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Vmᴴ * (Amᴴ * (Vm * Bm))).trace := Matrix.trace_mul_comm _ _
      _ = (Vmᴴ * (Amᴴ * (Vm * Bm))).trace := rfl
  ext i j
  have h1 := cstarTrace_star_mul_hsAdjoint (CStarMatrix.krausLinearMap V)
    (CStarMatrix.stdBasis i j) B
  rw [trace_star_stdBasis_mul] at h1
  rw [h1, CStarMatrix.krausLinearMap_apply, star_sum, Finset.sum_mul, ← cstarTraceLinearMap_apply,
    map_sum]
  symm
  rw [← trace_star_stdBasis_mul i j (∑ s : ι, V s * B * (V s).conjTranspose), Finset.mul_sum,
    ← cstarTraceLinearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact hterm (CStarMatrix.stdBasis i j) s

theorem isTracePreserving_iff_hsAdjoint_one {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    QuantumInformation.IsTracePreserving φ ↔ hsAdjoint φ 1 = 1 := by
  constructor
  · intro htp
    ext i j
    have h1 := cstarTrace_star_mul_hsAdjoint φ (CStarMatrix.stdBasis i j) 1
    rw [trace_star_stdBasis_mul, mul_one, cstarTrace_star, htp, ← cstarTrace_star,
      ← mul_one (star (CStarMatrix.stdBasis i j)), trace_star_stdBasis_mul] at h1
    exact h1
  · intro hone A
    have h1 := cstarTrace_star_mul_hsAdjoint φ A 1
    rw [hone, mul_one, mul_one, cstarTrace_star, cstarTrace_star] at h1
    exact star_injective h1.symm

theorem hsAdjoint_hsAdjoint {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    hsAdjoint (hsAdjoint φ) = φ := by
  rw [hsAdjoint_eq_iff]
  intro B A
  have h1 := congrArg star (cstarTrace_star_mul_hsAdjoint φ A B)
  rw [← cstarTrace_star, ← cstarTrace_star] at h1
  simpa [star_mul, star_star] using h1.symm

private lemma isLinearMapCP_hsAdjoint_of_isLinearMapCP {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] (ψ : CStarMatrix a a ℂ →ₗ[ℂ] CStarMatrix b b ℂ) (hψ : IsLinearMapCP ψ) :
    IsLinearMapCP (hsAdjoint ψ) := by
  obtain ⟨K, hK⟩ := (isLinearMapCP_iff_exists_kraus ψ).mp hψ
  have hψ_eq : ψ = CStarMatrix.krausLinearMap K := by ext X i j; simp [hK X]
  rw [hψ_eq]
  have hdual : hsAdjoint (CStarMatrix.krausLinearMap K) =
      CStarMatrix.krausLinearMap (fun s : b × a ↦ (K (s.2, s.1)).conjTranspose) := by
    ext B i j
    rw [hsAdjoint_krausLinearMap, CStarMatrix.krausLinearMap_apply, CStarMatrix.sum_apply,
      CStarMatrix.sum_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [CStarMatrix.conjTranspose_conjTranspose]
  rw [hdual, isLinearMapCP_iff_exists_kraus]
  exact ⟨fun s ↦ (K (s.2, s.1)).conjTranspose, fun _ ↦ rfl⟩

theorem isLinearMapCP_hsAdjoint_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsLinearMapCP (hsAdjoint φ) ↔ IsLinearMapCP φ := by
  classical
  exact ⟨fun h ↦ by
    rw [← hsAdjoint_hsAdjoint φ]
    exact isLinearMapCP_hsAdjoint_of_isLinearMapCP (hsAdjoint φ) h,
    isLinearMapCP_hsAdjoint_of_isLinearMapCP φ⟩

end CPTPAndDual

/-! ### Operator-System Positive Decomposition -/

section OperatorSystemDecomp

/-- Every element of a concrete operator subsystem $S \subseteq A$ admits a decomposition into four
positive elements $p_1, p_2, p_3, p_4 \in S$ as $x = (p_1 - p_2) + i(p_3 - p_4)$. -/
theorem exists_four_pos_decomp_of_isOperatorSystem {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : OperatorSubsystem A) {x : A} (hx : x ∈ S) :
    ∃ p₁ p₂ p₃ p₄ : A,
      p₁ ∈ S ∧ p₂ ∈ S ∧ p₃ ∈ S ∧ p₄ ∈ S ∧
      0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧ 0 ≤ p₄ ∧
      x = (p₁ - p₂) + Complex.I • (p₃ - p₄) := by
  have sa_decomp : ∀ {h : A}, h ∈ S → IsSelfAdjoint h →
      ∃ p q : A, p ∈ S ∧ q ∈ S ∧ 0 ≤ p ∧ 0 ≤ q ∧ h = p - q := by
    intro h hh hsa
    let c : ℂ := ((‖h‖ : ℝ) : ℂ)
    let halfR : ℝ := (2 : ℝ)⁻¹
    let half : ℂ := (halfR : ℂ)
    let p : A := halfR • (c • (1 : A) + h)
    let q : A := halfR • (c • (1 : A) - h)
    have hp_mem : p ∈ S := S.real_smul_mem halfR (add_mem (S.carrier.smul_mem c S.one_mem') hh)
    have hq_mem : q ∈ S := S.real_smul_mem halfR (sub_mem (S.carrier.smul_mem c S.one_mem') hh)
    have hp_pos : 0 ≤ p := by
      have h1 : 0 ≤ c • (1 : A) + h := by
        have hle := hsa.neg_algebraMap_norm_le_self
        rw [Algebra.algebraMap_eq_smul_one] at hle
        have := sub_nonneg.mpr hle
        rwa [sub_neg_eq_add, add_comm] at this
      exact smul_nonneg (by positivity : (0 : ℝ) ≤ halfR) h1
    have hq_pos : 0 ≤ q := by
      have h1 : 0 ≤ c • (1 : A) - h := by
        have hle := hsa.le_algebraMap_norm_self
        rw [Algebra.algebraMap_eq_smul_one] at hle
        exact sub_nonneg.mpr hle
      exact smul_nonneg (by positivity : (0 : ℝ) ≤ halfR) h1
    have hpq : h = p - q := by
      have hhalf : halfR + halfR = (1 : ℝ) := by norm_num [halfR]
      calc h = (1 : ℝ) • h := (one_smul ℝ h).symm
        _ = (halfR + halfR) • h := by rw [hhalf]
        _ = halfR • h + halfR • h := add_smul halfR halfR h
        _ = halfR • (c • (1 : A) + h) - halfR • (c • (1 : A) - h) := by
            rw [smul_add, smul_sub]; abel
    exact ⟨p, q, hp_mem, hq_mem, hp_pos, hq_pos, hpq⟩
  obtain ⟨p₁, p₂, hp₁m, hp₂m, hp₁p, hp₂p, hre⟩ :=
    sa_decomp (S.realPart_mem hx) (ℜ x).2
  obtain ⟨p₃, p₄, hp₃m, hp₄m, hp₃p, hp₄p, him⟩ :=
    sa_decomp (S.imaginaryPart_mem hx) (ℑ x).2
  refine ⟨p₁, p₂, p₃, p₄, hp₁m, hp₂m, hp₃m, hp₄m, hp₁p, hp₂p, hp₃p, hp₄p, ?_⟩
  rw [← hre, ← him]
  exact (realPart_add_I_smul_imaginaryPart x).symm

end OperatorSystemDecomp

/-! ### `SCPTP(d, r)`, `S(d, r)`, Matrix Order, Tensor Embeddings, and Superchannels -/

section ChannelSpaces

variable (d r : Type*) [Fintype d] [Fintype r]

/-- The `ℂ`-linear span of all finite-dimensional quantum channels (CPTP maps)
$M_d(\mathbb{C}) \to M_r(\mathbb{C})$. -/
def scptpSubmodule : Submodule ℂ (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :=
  Submodule.span ℂ { φ | IsCPTP φ }

theorem scptpSubmodule_def :
    scptpSubmodule d r = Submodule.span ℂ { φ | IsCPTP φ } := by rfl

@[simp, grind =]
theorem mem_scptpSubmodule_iff {φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ} :
    φ ∈ scptpSubmodule d r ↔ φ ∈ Submodule.span ℂ { ψ | IsCPTP ψ } := Iff.rfl

theorem mem_scptpSubmodule_of_isCPTP {φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ}
    (hφ : IsCPTP φ) : φ ∈ scptpSubmodule d r :=
  Submodule.subset_span hφ

variable [DecidableEq d] [DecidableEq r]

/-- The concrete operator subsystem $S(d, r) \subseteq M_d(M_r)$ consisting of block matrices
$(P_{ij})$ whose diagonal blocks have equal trace and off-diagonal blocks have trace zero. -/
def channelChoiSystem : OperatorSubsystem (CStarMatrix d d (CStarMatrix r r ℂ)) where
  carrier :=
    { carrier := { P | (∀ i j : d, CStarMatrix.trace (P i i) = CStarMatrix.trace (P j j)) ∧
        (∀ i j : d, i ≠ j → CStarMatrix.trace (P i j) = 0) }
      zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
      add_mem' := fun {P Q} hP hQ ↦
        ⟨fun i j ↦ by simp [hP.1 i j, hQ.1 i j],
         fun i j hij ↦ by simp [hP.2 i j hij, hQ.2 i j hij]⟩
      smul_mem' := fun c {P} hP ↦
        ⟨fun i j ↦ by simp [hP.1 i j],
         fun i j hij ↦ by simp [hP.2 i j hij]⟩ }
  one_mem' := by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · simp
    · simp [hij]
  star_mem' := fun {P} hP ↦ by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [CStarMatrix.star_apply, cstarTrace_star, hP.1 i j]
    · simp only [CStarMatrix.star_apply, cstarTrace_star, hP.2 j i hij.symm, star_zero]

@[simp, grind =]
theorem mem_channelChoiSystem_iff {P : CStarMatrix d d (CStarMatrix r r ℂ)} :
    P ∈ channelChoiSystem d r ↔
      (∀ i j : d, CStarMatrix.trace (P i i) = CStarMatrix.trace (P j j)) ∧
        (∀ i j : d, i ≠ j → CStarMatrix.trace (P i j) = 0) := Iff.rfl

theorem choiMatrix_mem_channelChoiSystem_of_isTracePreserving
    {φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ}
    (hφ : QuantumInformation.IsTracePreserving φ) :
    CStarMatrix.choiMatrix φ ∈ channelChoiSystem d r := by
  rw [mem_channelChoiSystem_iff]
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [CStarMatrix.choiMatrix_apply, CStarMatrix.choiMatrix_apply, hφ, hφ,
      CStarMatrix.trace_stdBasis, CStarMatrix.trace_stdBasis]
    simp
  · rw [CStarMatrix.choiMatrix_apply, hφ, CStarMatrix.trace_stdBasis]
    simp [hij]

/-- Block-trace formula characterizing membership in `channelChoiSystem d r` as
$\mathrm{Tr}_r(P) \in \mathbb{C} \cdot I_d$. -/
theorem mem_channelChoiSystem_iff_partialTrace_eq_smul_one
    {P : CStarMatrix d d (CStarMatrix r r ℂ)} :
    P ∈ channelChoiSystem d r ↔ ∃ c : ℂ, cstarBlockPartialTraceRight P = c • 1 := by
  constructor
  · intro hP
    by_cases hd : Nonempty d
    · obtain ⟨i₀⟩ := hd
      refine ⟨CStarMatrix.trace (P i₀ i₀), ?_⟩
      ext i j
      rw [cstarBlockPartialTraceRight_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hP.1 i i₀]
      · simp [hij, hP.2 i j hij]
    · exact ⟨0, by ext i; exact False.elim (hd ⟨i⟩)⟩
  · rintro ⟨c, hc⟩
    rw [mem_channelChoiSystem_iff]
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi := congrArg (fun M ↦ M i i) hc
      have hj := congrArg (fun M ↦ M j j) hc
      simp only [cstarBlockPartialTraceRight_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
        ite_true, smul_eq_mul, mul_one] at hi hj
      exact hi.trans hj.symm
    · have hij' := congrArg (fun M ↦ M i j) hc
      simp only [cstarBlockPartialTraceRight_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
        hij, ite_false, smul_eq_mul, mul_zero] at hij'
      exact hij'

end ChannelSpaces

section MatrixOrderAndTensor

/-- Given an $n \times n$ matrix $(\phi_{ij})$ of linear maps $M_d \to M_r$, form the associated
linear map $\Phi : M_d \to M_n(M_r)$ sending $x \mapsto (\phi_{ij}(x))_{ij}$. -/
def matrixOfMapsToMap {n d r : Type*}
    (M : CStarMatrix n n (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ)) :
    CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix n n (CStarMatrix r r ℂ) where
  toFun x := M.map fun φ ↦ φ x
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

@[simp, grind =]
theorem matrixOfMapsToMap_apply {n d r : Type*}
    (M : CStarMatrix n n (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ))
    (x : CStarMatrix d d ℂ) (i j : n) :
    matrixOfMapsToMap M x i j = M i j x := by rfl

/-- Given a $k \times k$ matrix $(\phi_{ij})$ with entries in `scptpSubmodule d r`, form the
associated map $\Phi : M_d \to M_k(M_r)$ defining the matrix order on $SCPTP(d, r)$. -/
def scptpMatrixToMap {d r : Type*} [Fintype d] [Fintype r] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)) :
    CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) (CStarMatrix r r ℂ) :=
  matrixOfMapsToMap (M.map Subtype.val)

@[simp, grind =]
theorem scptpMatrixToMap_apply {d r : Type*} [Fintype d] [Fintype r] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r))
    (x : CStarMatrix d d ℂ) (i j : Fin k) :
    scptpMatrixToMap M x i j = (M i j).1 x := by rfl

/-- The matrix order on $SCPTP(d, r)$: a $k \times k$ matrix $(\phi_{ij})$ over $SCPTP(d, r)$ is
positive iff the associated map $x \mapsto (\phi_{ij}(x))$ from $M_d$ to $M_k(M_r)$ is
completely positive. -/
def IsSCPTPMatrixNonneg {d r : Type*} [Fintype d] [Fintype r] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)) : Prop :=
  IsLinearMapCP (scptpMatrixToMap M)

theorem isSCPTPMatrixNonneg_def {d r : Type*} [Fintype d] [Fintype r] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)) :
    IsSCPTPMatrixNonneg M ↔ IsLinearMapCP (scptpMatrixToMap M) := Iff.rfl

@[simp, grind =]
theorem isSCPTPMatrixNonneg_iff {d r : Type*} [Fintype d] [Fintype r] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)) :
    IsSCPTPMatrixNonneg M ↔ IsLinearMapCP (scptpMatrixToMap M) := Iff.rfl

/-- Tensor product $\phi_1 \otimes \phi_2 : M_{d_1 \times d_2} \to M_{r_1 \times r_2}$ of two
matrix linear maps $\phi_1 : M_{d_1} \to M_{r_1}$ and $\phi_2 : M_{d_2} \to M_{r_2}$. -/
def linearMapTensor {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    CStarMatrix (d₁ × d₂) (d₁ × d₂) ℂ →ₗ[ℂ] CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ where
  toFun X := ∑ i₁ : d₁, ∑ j₁ : d₁, ∑ i₂ : d₂, ∑ j₂ : d₂,
    X (i₁, i₂) (j₁, j₂) •
      cstarKronecker (φ₁ (CStarMatrix.stdBasis i₁ j₁)) (φ₂ (CStarMatrix.stdBasis i₂ j₂))
  map_add' X Y := by
    simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem linearMapTensor_apply {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)
    (X : CStarMatrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    linearMapTensor φ₁ φ₂ X = ∑ i₁ : d₁, ∑ j₁ : d₁, ∑ i₂ : d₂, ∑ j₂ : d₂,
      X (i₁, i₂) (j₁, j₂) •
        cstarKronecker (φ₁ (CStarMatrix.stdBasis i₁ j₁)) (φ₂ (CStarMatrix.stdBasis i₂ j₂)) := by
  rfl

@[simp]
theorem linearMapTensor_kronecker {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)
    (A : CStarMatrix d₁ d₁ ℂ) (B : CStarMatrix d₂ d₂ ℂ) :
    linearMapTensor φ₁ φ₂ (cstarKronecker A B) = cstarKronecker (φ₁ A) (φ₂ B) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [linearMapTensor_apply, cstarKronecker_apply]
  have hL : (∑ i₁ : d₁, ∑ j₁ : d₁, ∑ i₂ : d₂, ∑ j₂ : d₂,
      cstarKronecker A B (i₁, i₂) (j₁, j₂) •
        cstarKronecker (φ₁ (CStarMatrix.stdBasis i₁ j₁))
          (φ₂ (CStarMatrix.stdBasis i₂ j₂))) (a₁, a₂) (b₁, b₂) =
      ∑ i₁ : d₁, ∑ j₁ : d₁, ∑ i₂ : d₂, ∑ j₂ : d₂,
        (A i₁ j₁ * B i₂ j₂) *
          (φ₁ (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ * φ₂ (CStarMatrix.stdBasis i₂ j₂) a₂ b₂) := by
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, cstarKronecker_apply]
  have h1 : φ₁ A a₁ b₁ = ∑ i₁ : d₁, ∑ j₁ : d₁, A i₁ j₁ * φ₁ (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ := by
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis A]
    simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  have h2 : φ₂ B a₂ b₂ = ∑ i₂ : d₂, ∑ j₂ : d₂, B i₂ j₂ * φ₂ (CStarMatrix.stdBasis i₂ j₂) a₂ b₂ := by
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis B]
    simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  rw [hL, h1, h2]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

@[simp]
theorem linearMapTensor_zero_left {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    linearMapTensor (0 : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) φ₂ = 0 := by
  ext X p q
  simp [linearMapTensor_apply]

@[simp]
theorem linearMapTensor_zero_right {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) :
    linearMapTensor φ₁ (0 : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) = 0 := by
  ext X p q
  simp [linearMapTensor_apply]

theorem linearMapTensor_add_left {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ ψ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    linearMapTensor (φ₁ + ψ₁) φ₂ = linearMapTensor φ₁ φ₂ + linearMapTensor ψ₁ φ₂ := by
  ext X p q
  simp only [linearMapTensor_apply, LinearMap.add_apply, cstarKronecker_add_left, smul_add,
    Finset.sum_add_distrib, CStarMatrix.sum_apply, CStarMatrix.add_apply]

theorem linearMapTensor_add_right {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ ψ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    linearMapTensor φ₁ (φ₂ + ψ₂) = linearMapTensor φ₁ φ₂ + linearMapTensor φ₁ ψ₂ := by
  ext X p q
  simp only [linearMapTensor_apply, LinearMap.add_apply, cstarKronecker_add_right, smul_add,
    Finset.sum_add_distrib, CStarMatrix.sum_apply, CStarMatrix.add_apply]

theorem linearMapTensor_smul_left {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (c : ℂ)
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    linearMapTensor (c • φ₁) φ₂ = c • linearMapTensor φ₁ φ₂ := by
  ext X p q
  rw [LinearMap.smul_apply, CStarMatrix.smul_apply]
  simp only [linearMapTensor_apply, LinearMap.smul_apply, cstarKronecker_smul_left, smul_smul,
    CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem linearMapTensor_smul_right {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (c : ℂ)
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    linearMapTensor φ₁ (c • φ₂) = c • linearMapTensor φ₁ φ₂ := by
  ext X p q
  rw [LinearMap.smul_apply, CStarMatrix.smul_apply]
  simp only [linearMapTensor_apply, LinearMap.smul_apply, cstarKronecker_smul_right, smul_smul,
    CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem stdBasis_prod {d₁ d₂ : Type*} [DecidableEq d₁] [DecidableEq d₂]
    (p q : d₁ × d₂) :
    CStarMatrix.stdBasis p q =
      cstarKronecker (CStarMatrix.stdBasis p.1 q.1) (CStarMatrix.stdBasis p.2 q.2) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [CStarMatrix.stdBasis_apply, cstarKronecker_apply, Prod.mk.injEq]
  by_cases h1 : p₁ = a₁ <;> by_cases h2 : p₂ = a₂ <;>
    by_cases h3 : q₁ = b₁ <;> by_cases h4 : q₂ = b₂ <;> simp [h1, h2, h3, h4]

theorem choiMatrix_linearMapTensor {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)
    (p q : d₁ × d₂) :
    CStarMatrix.choiMatrix (linearMapTensor φ₁ φ₂) p q =
      cstarKronecker (CStarMatrix.choiMatrix φ₁ p.1 q.1) (CStarMatrix.choiMatrix φ₂ p.2 q.2) := by
  rw [CStarMatrix.choiMatrix_apply, stdBasis_prod, linearMapTensor_kronecker,
    CStarMatrix.choiMatrix_apply, CStarMatrix.choiMatrix_apply]

theorem isLinearMapCP_linearMapTensor {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ}
    {φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ}
    (h₁ : IsLinearMapCP φ₁) (h₂ : IsLinearMapCP φ₂) :
    IsLinearMapCP (linearMapTensor φ₁ φ₂) := by
  obtain ⟨K₁, hK₁⟩ := (isLinearMapCP_iff_exists_kraus φ₁).mp h₁
  obtain ⟨K₂, hK₂⟩ := (isLinearMapCP_iff_exists_kraus φ₂).mp h₂
  let V : (d₁ × r₁) × (d₂ × r₂) → CStarMatrix (d₁ × d₂) (r₁ × r₂) ℂ :=
    fun s ↦ cstarKronecker (K₁ s.1) (K₂ s.2)
  have heq : linearMapTensor φ₁ φ₂ = (CStarMatrix.krausMap V).toLinearMap := by
    have hbasis (p q : d₁ × d₂) :
        linearMapTensor φ₁ φ₂ (CStarMatrix.stdBasis p q) =
          (CStarMatrix.krausMap V).toLinearMap (CStarMatrix.stdBasis p q) := by
      rw [stdBasis_prod, linearMapTensor_kronecker, hK₁, hK₂,
        CStarMatrix.toLinearMap_krausMap, CStarMatrix.krausLinearMap_apply]
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      rw [cstarKronecker_apply, CStarMatrix.sum_apply, CStarMatrix.sum_apply,
        CStarMatrix.sum_apply]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      have hV : CStarMatrix.ofMatrix.symm ((V (s₁, s₂)).conjTranspose *
          cstarKronecker (CStarMatrix.stdBasis p.1 q.1) (CStarMatrix.stdBasis p.2 q.2) *
          V (s₁, s₂)) =
          ((CStarMatrix.ofMatrix.symm (K₁ s₁))ᴴ *
            CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis p.1 q.1) *
            CStarMatrix.ofMatrix.symm (K₁ s₁)) ⊗ₖ
          ((CStarMatrix.ofMatrix.symm (K₂ s₂))ᴴ *
            CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis p.2 q.2) *
            CStarMatrix.ofMatrix.symm (K₂ s₂)) := by
        have hct : CStarMatrix.ofMatrix.symm (V (s₁, s₂)).conjTranspose =
            (CStarMatrix.ofMatrix.symm (K₁ s₁))ᴴ ⊗ₖ (CStarMatrix.ofMatrix.symm (K₂ s₂))ᴴ := by
          ext; simp [V]
        change CStarMatrix.ofMatrix.symm (V (s₁, s₂)).conjTranspose *
          (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis p.1 q.1) ⊗ₖ
            CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis p.2 q.2)) *
          (CStarMatrix.ofMatrix.symm (K₁ s₁) ⊗ₖ CStarMatrix.ofMatrix.symm (K₂ s₂)) = _
        rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      exact (congrArg (fun M : Matrix (r₁ × r₂) (r₁ × r₂) ℂ ↦ M (a₁, a₂) (b₁, b₂)) hV).symm
    ext X i j
    have hX : linearMapTensor φ₁ φ₂ X = (CStarMatrix.krausMap V).toLinearMap X := by
      conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
      conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
      simp only [map_sum, map_smul, hbasis]
    exact congrArg (fun Z ↦ Z i j) hX
  rw [heq, isLinearMapCP_iff_choiMatrix_nonneg]
  exact (CStarMatrix.krausMap V).choiMatrix_nonneg

theorem isTracePreserving_linearMapTensor {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ}
    {φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ}
    (h₁ : QuantumInformation.IsTracePreserving φ₁)
    (h₂ : QuantumInformation.IsTracePreserving φ₂) :
    QuantumInformation.IsTracePreserving (linearMapTensor φ₁ φ₂) := by
  intro X
  rw [linearMapTensor_apply]
  have hL : CStarMatrix.trace (∑ i₁ : d₁, ∑ j₁ : d₁, ∑ i₂ : d₂, ∑ j₂ : d₂,
      X (i₁, i₂) (j₁, j₂) •
        cstarKronecker (φ₁ (CStarMatrix.stdBasis i₁ j₁)) (φ₂ (CStarMatrix.stdBasis i₂ j₂))) =
      ∑ i₁ : d₁, ∑ j₁ : d₁, ∑ i₂ : d₂, ∑ j₂ : d₂,
        X (i₁, i₂) (j₁, j₂) * (CStarMatrix.trace (CStarMatrix.stdBasis i₁ j₁) *
          CStarMatrix.trace (CStarMatrix.stdBasis i₂ j₂)) := by
    rw [← cstarTraceLinearMap_apply, map_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [map_smul, cstarTraceLinearMap_apply, cstarTrace_cstarKronecker, h₁, h₂, smul_eq_mul]
  rw [hL, cstarTrace_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_eq_single i₁]
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₂]
    · simp
    · intro j₂ _ hj₂; simp [Ne.symm hj₂]
    · intro hi₂; exact False.elim (hi₂ (Finset.mem_univ i₂))
  · intro j₁ _ hj₁
    refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    simp [Ne.symm hj₁]
  · intro hi₁; exact False.elim (hi₁ (Finset.mem_univ i₁))

theorem isCPTP_linearMapTensor {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ}
    {φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ}
    (h₁ : IsCPTP φ₁) (h₂ : IsCPTP φ₂) : IsCPTP (linearMapTensor φ₁ φ₂) :=
  ⟨isLinearMapCP_linearMapTensor h₁.1 h₂.1, isTracePreserving_linearMapTensor h₁.2 h₂.2⟩

/-- Bilinear tensor embedding of linear maps $\mathcal{L}(M_{d_1}, M_{r_1}) \otimes
\mathcal{L}(M_{d_2}, M_{r_2}) \to \mathcal{L}(M_{d_1 \times d_2}, M_{r_1 \times r_2})$. -/
def linearMapTensorEmbed (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] :
    ((CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) →ₗ[ℂ]
    (CStarMatrix (d₁ × d₂) (d₁ × d₂) ℂ →ₗ[ℂ] CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ) :=
  TensorProduct.lift
    { toFun := fun φ₁ ↦
        { toFun := fun φ₂ ↦ linearMapTensor φ₁ φ₂
          map_add' := linearMapTensor_add_right φ₁
          map_smul' := fun c φ₂ ↦ linearMapTensor_smul_right c φ₁ φ₂ }
      map_add' := fun φ₁ ψ₁ ↦ by
        ext φ₂ X p q; exact congrArg (fun F ↦ F X p q) (linearMapTensor_add_left φ₁ ψ₁ φ₂)
      map_smul' := fun c φ₁ ↦ by
        ext φ₂ X p q; exact congrArg (fun F ↦ F X p q) (linearMapTensor_smul_left c φ₁ φ₂) }

@[simp, grind =]
theorem linearMapTensorEmbed_tmul {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    linearMapTensorEmbed d₁ r₁ d₂ r₂ (φ₁ ⊗ₜ[ℂ] φ₂) = linearMapTensor φ₁ φ₂ := by rfl

private lemma linearMapTensor_mem_scptpSubmodule {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ}
    {ψ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ}
    (hφ : φ ∈ scptpSubmodule d₁ r₁) (hψ : ψ ∈ scptpSubmodule d₂ r₂) :
    linearMapTensor φ ψ ∈ scptpSubmodule (d₁ × d₂) (r₁ × r₂) := by
  let L₁ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix (d₁ × d₂) (d₁ × d₂) ℂ →ₗ[ℂ] CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ) :=
    { toFun := fun a ↦ linearMapTensor a ψ
      map_add' := fun a b ↦ linearMapTensor_add_left a b ψ
      map_smul' := fun c a ↦ linearMapTensor_smul_left c a ψ }
  have hle₁ : scptpSubmodule d₁ r₁ ≤ (scptpSubmodule (d₁ × d₂) (r₁ × r₂)).comap L₁ := by
    rw [scptpSubmodule_def, Submodule.span_le]
    intro a ha
    let L₂ : (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) →ₗ[ℂ]
        (CStarMatrix (d₁ × d₂) (d₁ × d₂) ℂ →ₗ[ℂ] CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ) :=
      { toFun := fun b ↦ linearMapTensor a b
        map_add' := fun b₁ b₂ ↦ linearMapTensor_add_right a b₁ b₂
        map_smul' := fun c b ↦ linearMapTensor_smul_right c a b }
    have hle₂ : scptpSubmodule d₂ r₂ ≤ (scptpSubmodule (d₁ × d₂) (r₁ × r₂)).comap L₂ := by
      rw [scptpSubmodule_def, Submodule.span_le]
      intro b hb
      exact mem_scptpSubmodule_of_isCPTP (d₁ × d₂) (r₁ × r₂) (isCPTP_linearMapTensor ha hb)
    exact hle₂ hψ
  exact hle₁ hφ

/-- Canonical embedding of $SCPTP(d_1, r_1) \otimes SCPTP(d_2, r_2)$ into
$SCPTP(d_1 \times d_2, r_1 \times r_2)$. -/
def scptpTensorEmbed (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] :
    (scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₂ r₂) →ₗ[ℂ]
      scptpSubmodule (d₁ × d₂) (r₁ × r₂) :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨linearMapTensor x.1 y.1, linearMapTensor_mem_scptpSubmodule x.2 y.2⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (linearMapTensor_add_right x.1 y₁.1 y₂.1)
          map_smul' := fun c y ↦ Subtype.ext (linearMapTensor_smul_right c x.1 y.1) }
      map_add' := fun x₁ x₂ ↦ by
        ext y X p q
        exact congrArg (fun F ↦ F X p q) (linearMapTensor_add_left x₁.1 x₂.1 y.1)
      map_smul' := fun c x ↦ by
        ext y X p q
        exact congrArg (fun F ↦ F X p q) (linearMapTensor_smul_left c x.1 y.1) }

@[simp, grind =]
theorem coe_scptpTensorEmbed_tmul {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (x : scptpSubmodule d₁ r₁) (y : scptpSubmodule d₂ r₂) :
    (scptpTensorEmbed d₁ r₁ d₂ r₂ (x ⊗ₜ[ℂ] y)).1 = linearMapTensor x.1 y.1 := by rfl

theorem coe_scptpTensorEmbed_apply {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₂ r₂) :
    (scptpTensorEmbed d₁ r₁ d₂ r₂ z).1 =
      linearMapTensorEmbed d₁ r₁ d₂ r₂
        (TensorProduct.map (scptpSubmodule d₁ r₁).subtype (scptpSubmodule d₂ r₂).subtype z) := by
  refine TensorProduct.inductionOn (motive := fun w ↦
      (scptpTensorEmbed d₁ r₁ d₂ r₂ w).1 =
        linearMapTensorEmbed d₁ r₁ d₂ r₂
          (TensorProduct.map (scptpSubmodule d₁ r₁).subtype (scptpSubmodule d₂ r₂).subtype w))
    z (fun x y ↦ rfl) (fun u v hu hv ↦ by simp only [map_add, Submodule.coe_add, hu, hv])

/-- A `QSC` (quantum superchannel on the channel operator system $SCPTP$) is a linear map
$\Gamma : SCPTP(d_1, r_1) \to SCPTP(d_2, r_2)$ that sends CPTP maps to CPTP maps and whose
amplifications $\Gamma \otimes \mathrm{id}_{d_3, r_3}$ preserve complete positivity for all
$d_3, r_3 \ge 1$. -/
def IsQSC {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) : Prop :=
  (∀ φ : scptpSubmodule d₁ r₁, IsCPTP φ.1 → IsCPTP (Γ φ).1) ∧
    (∀ (d₃ r₃ : ℕ), 0 < d₃ → 0 < r₃ →
      ∀ z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule (Fin d₃) (Fin r₃),
        IsLinearMapCP (scptpTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) z).1 →
          IsLinearMapCP (scptpTensorEmbed d₂ r₂ (Fin d₃) (Fin r₃)
            (TensorProduct.map Γ LinearMap.id z)).1)

theorem isQSC_def {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    IsQSC Γ ↔
      (∀ φ : scptpSubmodule d₁ r₁, IsCPTP φ.1 → IsCPTP (Γ φ).1) ∧
        (∀ (d₃ r₃ : ℕ), 0 < d₃ → 0 < r₃ →
          ∀ z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule (Fin d₃) (Fin r₃),
            IsLinearMapCP (scptpTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) z).1 →
              IsLinearMapCP (scptpTensorEmbed d₂ r₂ (Fin d₃) (Fin r₃)
                (TensorProduct.map Γ LinearMap.id z)).1) := Iff.rfl

@[simp, grind =]
theorem isQSC_iff {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    IsQSC Γ ↔
      (∀ φ : scptpSubmodule d₁ r₁, IsCPTP φ.1 → IsCPTP (Γ φ).1) ∧
        (∀ (d₃ r₃ : ℕ), 0 < d₃ → 0 < r₃ →
          ∀ z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule (Fin d₃) (Fin r₃),
            IsLinearMapCP (scptpTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) z).1 →
              IsLinearMapCP (scptpTensorEmbed d₂ r₂ (Fin d₃) (Fin r₃)
                (TensorProduct.map Γ LinearMap.id z)).1) := Iff.rfl

/-- A standard *quantum superchannel* on all linear maps
$S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$ is a linear map that is
CP preserving, completely CP preserving ($S \otimes \mathrm{id}_{d_3, r_3}$ preserves CP for all
$d_3, r_3 \ge 1$), and TP preserving. -/
def IsQuantumSuperchannel {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) : Prop :=
  (∀ φ, IsLinearMapCP φ → IsLinearMapCP (S φ)) ∧
    (∀ (d₃ r₃ : ℕ), 0 < d₃ → 0 < r₃ →
      ∀ Φ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
          (CStarMatrix (Fin d₃) (Fin d₃) ℂ →ₗ[ℂ] CStarMatrix (Fin r₃) (Fin r₃) ℂ),
        IsLinearMapCP (linearMapTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) Φ) →
          IsLinearMapCP (linearMapTensorEmbed d₂ r₂ (Fin d₃) (Fin r₃)
            (TensorProduct.map S LinearMap.id Φ))) ∧
    (∀ φ, QuantumInformation.IsTracePreserving φ →
      QuantumInformation.IsTracePreserving (S φ))

theorem isQuantumSuperchannel_def {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) :
    IsQuantumSuperchannel S ↔
      (∀ φ, IsLinearMapCP φ → IsLinearMapCP (S φ)) ∧
        (∀ (d₃ r₃ : ℕ), 0 < d₃ → 0 < r₃ →
          ∀ Φ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
              (CStarMatrix (Fin d₃) (Fin d₃) ℂ →ₗ[ℂ] CStarMatrix (Fin r₃) (Fin r₃) ℂ),
            IsLinearMapCP (linearMapTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) Φ) →
              IsLinearMapCP (linearMapTensorEmbed d₂ r₂ (Fin d₃) (Fin r₃)
                (TensorProduct.map S LinearMap.id Φ))) ∧
        (∀ φ, QuantumInformation.IsTracePreserving φ →
          QuantumInformation.IsTracePreserving (S φ)) := Iff.rfl

@[simp, grind =]
theorem isQuantumSuperchannel_iff {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) :
    IsQuantumSuperchannel S ↔
      (∀ φ, IsLinearMapCP φ → IsLinearMapCP (S φ)) ∧
        (∀ (d₃ r₃ : ℕ), 0 < d₃ → 0 < r₃ →
          ∀ Φ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
              (CStarMatrix (Fin d₃) (Fin d₃) ℂ →ₗ[ℂ] CStarMatrix (Fin r₃) (Fin r₃) ℂ),
            IsLinearMapCP (linearMapTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) Φ) →
              IsLinearMapCP (linearMapTensorEmbed d₂ r₂ (Fin d₃) (Fin r₃)
                (TensorProduct.map S LinearMap.id Φ))) ∧
        (∀ φ, QuantumInformation.IsTracePreserving φ →
          QuantumInformation.IsTracePreserving (S φ)) := Iff.rfl

/-- Equivalence lifting a map $S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$
to the Choi-matrix picture $\widetilde{S} : M_{d_1}(M_{r_1}) \to M_{d_2}(M_{r_2})$ via
$\widetilde{S}(C_\phi) = C_{S(\phi)}$. -/
def choiLift (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] :
    ((CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) ≃ₗ[ℂ]
    (CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)) where
  toFun S :=
    ((CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).toLinearMap.comp S).comp
      (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm.toLinearMap
  invFun S' :=
    ((CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).symm.toLinearMap.comp S').comp
      (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).toLinearMap
  left_inv S := by
    ext φ X i j
    change ((CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).symm
      (CStarMatrix.choiEquiv (S ((CStarMatrix.choiEquiv
        (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm (CStarMatrix.choiEquiv φ))))) X i j = S φ X i j
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv S' := by
    ext C i j a b
    change (CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)
      ((CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).symm
        (S' (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)
          ((CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm C))))) i j a b =
      S' C i j a b
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' S₁ S₂ := by ext C i j a b; rfl
  map_smul' c S := by ext C i j a b; rfl

@[simp, grind =]
theorem choiLift_apply {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    (φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) :
    choiLift d₁ r₁ d₂ r₂ S (CStarMatrix.choiMatrix φ) = CStarMatrix.choiMatrix (S φ) := by
  change CStarMatrix.choiMatrix
    (S ((CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm
      (CStarMatrix.choiEquiv φ))) = CStarMatrix.choiMatrix (S φ)
  rw [LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem choiMatrix_choiLift_symm {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (S' : CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ))
    (φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) :
    CStarMatrix.choiMatrix ((choiLift d₁ r₁ d₂ r₂).symm S' φ) = S' (CStarMatrix.choiMatrix φ) := by
  change CStarMatrix.choiEquiv
    ((CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).symm
      (S' (CStarMatrix.choiMatrix φ))) = _
  rw [LinearEquiv.apply_symm_apply]

/-- The completely depolarizing channel $\Delta : M_d(\mathbb{C}) \to M_r(\mathbb{C})$,
$\Delta(\rho) = \frac{\mathrm{Tr}(\rho)}{r} I_r$. -/
def depolarizingChannel (d r : Type*) [Fintype d] [Fintype r] [DecidableEq r] :
    CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ where
  toFun ρ := (CStarMatrix.trace ρ / (Fintype.card r : ℂ)) • (1 : CStarMatrix r r ℂ)
  map_add' ρ₁ ρ₂ := by simp [add_div, add_smul]
  map_smul' c ρ := by simp [mul_div_assoc, smul_smul]

@[simp, grind =]
theorem depolarizingChannel_apply {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (ρ : CStarMatrix d d ℂ) :
    depolarizingChannel d r ρ =
      (CStarMatrix.trace ρ / (Fintype.card r : ℂ)) • (1 : CStarMatrix r r ℂ) := by rfl

theorem isCPTP_depolarizingChannel {d r : Type*} [Fintype d]
    [Fintype r] [DecidableEq r] [Nonempty r] :
    IsCPTP (depolarizingChannel d r) := by
  classical
  have hr : (Fintype.card r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · rw [isLinearMapCP_iff_choiMatrix_nonneg, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_posSemidef]
    have heq : CStarMatrix.ofMatrix.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.choiMatrix (depolarizingChannel d r))) =
        ((Fintype.card r : ℝ)⁻¹ : ℝ) • (1 : Matrix (d × r) (d × r) ℂ) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
        CStarMatrix.choiMatrix_apply, depolarizingChannel_apply, CStarMatrix.trace_stdBasis,
        CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul, Matrix.smul_apply,
        Matrix.one_apply, Prod.mk.injEq, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab, one_div]
    rw [heq]
    have hinv : (0 : ℝ) ≤ (Fintype.card r : ℝ)⁻¹ := by positivity
    exact Matrix.PosSemidef.one.smul hinv
  · intro X
    simp [depolarizingChannel_apply, div_mul_cancel₀ _ hr]

theorem depolarizingChannel_mem_scptpSubmodule {d r : Type*} [Fintype d]
    [Fintype r] [DecidableEq r] [Nonempty r] :
    depolarizingChannel d r ∈ scptpSubmodule d r :=
  mem_scptpSubmodule_of_isCPTP d r isCPTP_depolarizingChannel

end MatrixOrderAndTensor

end Papers.arxiv_2210_00370

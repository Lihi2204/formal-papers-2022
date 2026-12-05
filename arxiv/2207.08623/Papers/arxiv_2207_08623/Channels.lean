module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Manabendra Nath Bera,
   "Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum Mechanics",
   arXiv:2207.08623 (v1), https://arxiv.org/abs/2207.08623. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08623.Defs
public import PaperLib.Analysis.OperatorSpace.Choi
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Trace.Duality
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# CPTP Channels, Trace Duality, Star Products, and Conditional States (`arXiv:2207.08623v1`)

This module formalizes the quantum channel, Hilbert–Schmidt trace-duality, Leifer–Spekkens
$\star$-product, and causal conditional-state foundations of Section 2 of Mohit Lal Bera and
Manabendra Nath Bera, *Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in
Quantum Mechanics* (`arXiv:2207.08623v1`), proved under standard Lean axioms:

1. Rectangular trace-preserving linear maps (`IsTracePreserving`), completely positive maps via
   canonical `CStarMatrix.choiMatrix` (`IsCompletelyPositive`, `IsCPTP`), Kraus decomposition via
   `CStarMatrix.choiMatrix_nonneg_iff_exists_kraus`, and density-matrix preservation.
2. The Hilbert–Schmidt trace dual (`traceDual`), characterized via
   `LinearMap.existsUnique_trace_mul_eq`, together with involution, unitality, and preservation of
   complete positivity.
3. The Leifer–Spekkens $\star$-product (`starProd`, `starProdLeft`, `starProdRight`) via continuous
   functional calculus (`CFC.sqrt`), its partial-trace reduction identities, and isometric/unitary
   evolution channels (`isoChannel`, `isCPTP_isoChannel`, `isDensityMatrix_isoChannel`).
4. Forward and backward Leifer–Spekkens quantum causal conditional states
   $\mathcal{P}_{R|S}^\Lambda$ and $\mathcal{P}_{S|R}^\Phi$ (`condStateFwd`, `condStateBwd`),
   basis-invariance over arbitrary complete orthonormal bases, universal trace duality
   $\mathcal{P}_{S|R}^{\Lambda^\dagger} = \mathcal{P}_{R|S}^\Lambda$ (`condStateBwd_traceDual`),
   forward/backward state-transformation identities, and isometric expansions
   (`condStateBwd_isoChannel_conjTranspose`, `condStateFwd_isoChannel_eq_sum`,
   `condStateBwd_isoChannel_conjTranspose_eq_sum`).

## Main declarations

* `Papers.arxiv_2207_08623.IsTracePreserving`, `Papers.arxiv_2207_08623.IsCompletelyPositive`,
  `Papers.arxiv_2207_08623.isCompletelyPositive_iff_exists_completelyPositiveMap`,
  `Papers.arxiv_2207_08623.isCompletelyPositive_iff_exists_kraus`,
  `Papers.arxiv_2207_08623.IsCPTP`: CPTP channels, Choi/Kraus characterizations, and state
  preservation.
* `Papers.arxiv_2207_08623.traceDual`,
  `Papers.arxiv_2207_08623.trace_mul_apply_eq_trace_traceDual_mul`,
  `Papers.arxiv_2207_08623.isTracePreserving_iff_traceDual_one`: Hilbert–Schmidt trace duality.
* `Papers.arxiv_2207_08623.starProd`, `Papers.arxiv_2207_08623.starProdLeft`,
  `Papers.arxiv_2207_08623.starProdRight`, `Papers.arxiv_2207_08623.isoChannel`,
  `Papers.arxiv_2207_08623.isCPTP_isoChannel`: Leifer–Spekkens $\star$-products and isometric
  channels.
* `Papers.arxiv_2207_08623.condStateFwd`, `Papers.arxiv_2207_08623.condStateBwd`,
  `Papers.arxiv_2207_08623.condStateBwd_traceDual`,
  `Papers.arxiv_2207_08623.partialTraceLeft_starProdLeft_condStateFwd`,
  `Papers.arxiv_2207_08623.partialTraceRight_starProdRight_condStateBwd`: forward and backward
  causal conditional states and state transformations.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Eq. (1) (lines 142–146): `IsTracePreserving`,
  `IsCompletelyPositive`, `IsCPTP`, `traceDual`, `starProd`, `starProdLeft`, `starProdRight`,
  `condStateFwd`, `condStateFwd_eq_sum_of_isOrthonormalBasis`, `condStateBwd`,
  `condStateBwd_eq_sum_of_isOrthonormalBasis`, `condStateBwd_traceDual`,
  `partialTraceLeft_starProdLeft_condStateFwd`, `partialTraceRight_starProdRight_condStateBwd`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Eqs. (4)–(5) (lines 156–162): `isoChannel`,
  `isCPTP_isoChannel`, `isDensityMatrix_isoChannel`, `condStateBwd_isoChannel_conjTranspose`,
  `condStateFwd_isoChannel_eq_sum`, `condStateBwd_isoChannel_conjTranspose_eq_sum`,
  `partialTraceLeft_starProdLeft_condStateFwd_pureProj`,
  `partialTraceRight_starProdRight_condStateBwd_pureProj`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2207_08623

/-! ### CPTP Maps and Hilbert–Schmidt Trace Dual -/

/-- A linear map $\Lambda : M_S(\mathbb{C}) \to M_R(\mathbb{C})$ is trace-preserving when
$\mathrm{Tr}[\Lambda(X)] = \mathrm{Tr}[X]$ for every operator $X$. -/
def IsTracePreserving {S R : Type*} [Fintype S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) : Prop :=
  ∀ X, (Λ X).trace = X.trace

lemma isTracePreserving_def {S R : Type*} [Fintype S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsTracePreserving Λ ↔ ∀ X, (Λ X).trace = X.trace := by rfl

@[simp, grind =]
lemma isTracePreserving_iff {S R : Type*} [Fintype S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsTracePreserving Λ ↔ ∀ X, (Λ X).trace = X.trace := by rfl

/-- Transport a linear map $M_S(\mathbb{C}) \to M_R(\mathbb{C})$ to `CStarMatrix` algebras. -/
def toCStarMatrixLinearMap {S R : Type*} (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    CStarMatrix S S ℂ →ₗ[ℂ] CStarMatrix R R ℂ :=
  CStarMatrix.ofMatrixₗ.toLinearMap ∘ₗ Λ ∘ₗ CStarMatrix.ofMatrixₗ.symm.toLinearMap

@[simp, grind =]
lemma toCStarMatrixLinearMap_apply {S R : Type*} (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ)
    (X : CStarMatrix S S ℂ) :
    toCStarMatrixLinearMap Λ X = CStarMatrix.ofMatrix (Λ (CStarMatrix.ofMatrix.symm X)) := by rfl

/-- A rectangular matrix superoperator $\Lambda : M_S(\mathbb{C}) \to M_R(\mathbb{C})$ is
completely positive when its Choi matrix `CStarMatrix.choiMatrix` is positive in
$M_S(M_R(\mathbb{C}))$ (equivalently, all matrix amplifications preserve positivity by Choi's
theorem `CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg`). -/
def IsCompletelyPositive {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) : Prop :=
  0 ≤ CStarMatrix.choiMatrix (toCStarMatrixLinearMap Λ)

lemma isCompletelyPositive_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsCompletelyPositive Λ ↔ 0 ≤ CStarMatrix.choiMatrix (toCStarMatrixLinearMap Λ) := by rfl

@[simp, grind =]
lemma isCompletelyPositive_iff {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsCompletelyPositive Λ ↔ 0 ≤ CStarMatrix.choiMatrix (toCStarMatrixLinearMap Λ) := by rfl

/-- Exact equivalence between `IsCompletelyPositive` and Mathlib's canonical
`CompletelyPositiveMap` (`CStarMatrix S S ℂ →CP CStarMatrix R R ℂ`). -/
theorem isCompletelyPositive_iff_exists_completelyPositiveMap {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsCompletelyPositive Λ ↔
      ∃ φ : CStarMatrix S S ℂ →CP CStarMatrix R R ℂ,
        φ.toLinearMap = toCStarMatrixLinearMap Λ :=
  ⟨fun h ↦ ⟨CompletelyPositiveMap.ofChoiNonneg _ h,
    CompletelyPositiveMap.toLinearMap_ofChoiNonneg _ h⟩,
   fun ⟨φ, hφ⟩ ↦ by
     rw [isCompletelyPositive_iff, ← hφ]
     exact CompletelyPositiveMap.choiMatrix_nonneg φ⟩

/-- Kraus characterization of `IsCompletelyPositive` via
`CStarMatrix.choiMatrix_nonneg_iff_exists_kraus`. -/
theorem isCompletelyPositive_iff_exists_kraus {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsCompletelyPositive Λ ↔
      ∃ L : (S × R) → Matrix R S ℂ, ∀ X, Λ X = ∑ k : S × R, L k * X * (L k)ᴴ := by
  rw [isCompletelyPositive_iff, CStarMatrix.choiMatrix_nonneg_iff_exists_kraus]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨fun k ↦ Matrix.of fun r s ↦ star (K k s r), fun X ↦ ?_⟩,
    fun ⟨L, hL⟩ ↦ ⟨fun k ↦ CStarMatrix.ofMatrix (Matrix.of fun s r ↦ star (L k r s)), fun X ↦ ?_⟩⟩
  · have hX := congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix X))
    simp only [toCStarMatrixLinearMap_apply, Equiv.symm_apply_apply] at hX
    rw [hX]; ext r₁ r₂
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (∑ s₁ : S, (∑ s₂ : S, star (K k s₂ r₁) * X s₂ s₁) * K k s₁ r₂) =
      ((Matrix.of fun r s ↦ star (K k s r)) * X * (Matrix.of fun r s ↦ star (K k s r))ᴴ) r₁ r₂
    simp [Matrix.mul_apply, conjTranspose_apply]
  · ext r₁ r₂
    have hX := congrArg (fun Z ↦ Z r₁ r₂) (hL (CStarMatrix.ofMatrix.symm X))
    simp only [toCStarMatrixLinearMap_apply, CStarMatrix.ofMatrix_apply, hX, Matrix.sum_apply,
      CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let Kk : CStarMatrix S R ℂ := CStarMatrix.ofMatrix (Matrix.of fun s r ↦ star (L k r s))
    change (L k * CStarMatrix.ofMatrix.symm X * (L k)ᴴ) r₁ r₂ =
      ∑ s₁ : S, (∑ s₂ : S, star (Kk s₂ r₁) * X s₂ s₁) * Kk s₁ r₂
    simp [Kk, Matrix.mul_apply, conjTranspose_apply]

/-- Every completely positive map preserves positive-semidefinite operators. -/
theorem IsCompletelyPositive.posSemidef {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ}
    (hΛ : IsCompletelyPositive Λ) {ρ : Matrix S S ℂ} (hρ : ρ.PosSemidef) :
    (Λ ρ).PosSemidef := by
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Λ).mp hΛ
  rw [hL ρ]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun k _ ↦ hρ.mul_mul_conjTranspose_same (L k)

/-- A quantum evolution $\Lambda : M_S(\mathbb{C}) \to M_R(\mathbb{C})$ is completely positive and
trace-preserving (CPTP). -/
def IsCPTP {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) : Prop :=
  IsCompletelyPositive Λ ∧ IsTracePreserving Λ

lemma isCPTP_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsCPTP Λ ↔ IsCompletelyPositive Λ ∧ IsTracePreserving Λ := by rfl

@[simp, grind =]
lemma isCPTP_iff {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsCPTP Λ ↔ IsCompletelyPositive Λ ∧ IsTracePreserving Λ := by rfl

/-- Every CPTP quantum channel maps canonical density matrices (`Matrix.IsDensityMatrix`) on $S$ to
density matrices on $R$. -/
theorem IsCPTP.isDensityMatrix {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ} (hΛ : IsCPTP Λ)
    {ρ : Matrix S S ℂ} (hρ : ρ.IsDensityMatrix) :
    (Λ ρ).IsDensityMatrix := by
  obtain ⟨hcp, htp⟩ := (isCPTP_iff Λ).mp hΛ
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hcp.posSemidef hρ.posSemidef, ((isTracePreserving_iff Λ).mp htp ρ).trans hρ.trace⟩

/-- The trace dual $\Lambda^\dagger : M_R(\mathbb{C}) \to M_S(\mathbb{C})$ of a linear map
$\Lambda : M_S(\mathbb{C}) \to M_R(\mathbb{C})$, uniquely characterized via
`LinearMap.existsUnique_trace_mul_eq` by $\mathrm{Tr}[Y\,\Lambda(X)] =
\mathrm{Tr}[\Lambda^\dagger(Y)\,X]$ for all $X$ and $Y$. -/
def traceDual {S R : Type*} [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ where
  toFun Y := Matrix.of fun m n ↦ (Y * Λ (Matrix.single n m 1)).trace
  map_add' Y₁ Y₂ := by ext m n; simp [Matrix.add_mul]
  map_smul' c Y := by ext m n; simp

lemma traceDual_def {S R : Type*} [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (Y : Matrix R R ℂ) :
    traceDual Λ Y = Matrix.of fun m n ↦ (Y * Λ (Matrix.single n m 1)).trace := by rfl

@[simp, grind =]
lemma traceDual_apply {S R : Type*} [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (Y : Matrix R R ℂ) (m n : S) :
    traceDual Λ Y m n = (Y * Λ (Matrix.single n m 1)).trace := by rfl

/-- Defining trace-duality identity $\mathrm{Tr}[Y\,\Lambda(X)] =
\mathrm{Tr}[\Lambda^\dagger(Y)\,X]$ for all operators $X$ and $Y$. -/
lemma trace_mul_apply_eq_trace_traceDual_mul {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (X : Matrix S S ℂ) (Y : Matrix R R ℂ) :
    (Y * Λ X).trace = (traceDual Λ Y * X).trace := by
  conv_lhs => rw [LinearMap.apply_eq_sum_sum_smul_single Λ X]
  simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceDual_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Uniqueness of the trace dual via `LinearMap.existsUnique_trace_mul_eq`: if
$\mathrm{Tr}[Y\,\Lambda(X)] = \mathrm{Tr}[Z\,X]$ for all $X \in M_S(\mathbb{C})$, then
$Z = \Lambda^\dagger(Y)$. -/
lemma eq_traceDual_of_trace_eq {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (Y : Matrix R R ℂ) (Z : Matrix S S ℂ)
    (h : ∀ X, (Y * Λ X).trace = (Z * X).trace) :
    Z = traceDual Λ Y := by
  let f : Matrix S S ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ (Y * Λ X).trace
      map_add' := fun X₁ X₂ ↦ by simp [Matrix.mul_add]
      map_smul' := fun c X ↦ by simp }
  exact (LinearMap.existsUnique_trace_mul_eq f).unique (fun X ↦ (h X))
    (fun X ↦ trace_mul_apply_eq_trace_traceDual_mul Λ X Y)

@[simp, grind =]
lemma traceDual_traceDual {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    traceDual (traceDual Λ) = Λ := by
  ext X i j
  have h : (Λ X * Matrix.single j i 1).trace =
      (traceDual (traceDual Λ) X * Matrix.single j i 1).trace := by
    rw [Matrix.trace_mul_comm (Λ X), trace_mul_apply_eq_trace_traceDual_mul,
      Matrix.trace_mul_comm (traceDual Λ _), trace_mul_apply_eq_trace_traceDual_mul]
  simpa [Matrix.trace_mul_single] using h.symm

/-- A linear map $\Lambda$ is trace-preserving if and only if its trace dual is unital,
$\Lambda^\dagger(I_R) = I_S$. -/
lemma isTracePreserving_iff_traceDual_one {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    IsTracePreserving Λ ↔ traceDual Λ 1 = 1 := by
  rw [isTracePreserving_iff]
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · symm
    refine eq_traceDual_of_trace_eq Λ 1 1 fun X ↦ ?_
    rw [Matrix.one_mul, Matrix.one_mul, h X]
  · have htr := trace_mul_apply_eq_trace_traceDual_mul Λ X 1
    rwa [Matrix.one_mul, h, Matrix.one_mul] at htr

/-- Complete positivity is preserved under taking the Hilbert–Schmidt trace dual
$\Lambda^\dagger$. -/
lemma IsCompletelyPositive.traceDual {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ}
    (hΛ : IsCompletelyPositive Λ) :
    IsCompletelyPositive (traceDual Λ) := by
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Λ).mp hΛ
  rw [isCompletelyPositive_iff_exists_kraus]
  refine ⟨fun k : R × S ↦ (L k.swap)ᴴ, fun Y ↦ ?_⟩
  symm
  refine eq_traceDual_of_trace_eq Λ Y _ fun X ↦ ?_
  rw [hL X, Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
  rw [← (Equiv.prodComm R S).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Equiv.prodComm_apply, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc Y (L k.swap * X) (L k.swap)ᴴ, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

/-! ### Leifer–Spekkens Star Product and Partial-Trace Reductions -/

/-- The Leifer–Spekkens $\star$-product $X \star Y = Y^{1/2} X Y^{1/2}$ of two square matrices,
where $Y^{1/2}$ is the continuous-functional-calculus matrix square root `CFC.sqrt Y`. -/
noncomputable def starProd {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt Y * X * CFC.sqrt Y

lemma starProd_def {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    starProd X Y = CFC.sqrt Y * X * CFC.sqrt Y := by rfl

@[simp, grind =]
lemma starProd_apply_eq {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    starProd X Y = CFC.sqrt Y * X * CFC.sqrt Y := by rfl

/-- Subsystem Leifer–Spekkens $\star$-product on the first factor of a bipartite operator
$P \in M_{S \times R}(\mathbb{C})$ with an operator $\rho_S \in M_S(\mathbb{C})$:
$P \star (\rho_S \otimes I_R) = (\rho_S^{1/2} \otimes I_R)\,P\,(\rho_S^{1/2} \otimes I_R)$. -/
noncomputable def starProdLeft {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (P : Matrix (S × R) (S × R) ℂ) (ρS : Matrix S S ℂ) : Matrix (S × R) (S × R) ℂ :=
  (CFC.sqrt ρS ⊗ₖ (1 : Matrix R R ℂ)) * P * (CFC.sqrt ρS ⊗ₖ (1 : Matrix R R ℂ))

lemma starProdLeft_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (P : Matrix (S × R) (S × R) ℂ) (ρS : Matrix S S ℂ) :
    starProdLeft P ρS =
      (CFC.sqrt ρS ⊗ₖ (1 : Matrix R R ℂ)) * P * (CFC.sqrt ρS ⊗ₖ (1 : Matrix R R ℂ)) := by rfl

/-- Subsystem Leifer–Spekkens $\star$-product on the second factor of a bipartite operator
$P \in M_{S \times R}(\mathbb{C})$ with an operator $\sigma_R \in M_R(\mathbb{C})$:
$P \star (I_S \otimes \sigma_R) = (I_S \otimes \sigma_R^{1/2})\,P\,(I_S \otimes \sigma_R^{1/2})$. -/
noncomputable def starProdRight {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (P : Matrix (S × R) (S × R) ℂ) (σR : Matrix R R ℂ) : Matrix (S × R) (S × R) ℂ :=
  ((1 : Matrix S S ℂ) ⊗ₖ CFC.sqrt σR) * P * ((1 : Matrix S S ℂ) ⊗ₖ CFC.sqrt σR)

lemma starProdRight_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (P : Matrix (S × R) (S × R) ℂ) (σR : Matrix R R ℂ) :
    starProdRight P σR =
      ((1 : Matrix S S ℂ) ⊗ₖ CFC.sqrt σR) * P * ((1 : Matrix S S ℂ) ⊗ₖ CFC.sqrt σR) := by rfl

/-- Cyclicity of the left partial trace $\mathrm{Tr}_S$ with respect to operators on the first
factor: $\mathrm{Tr}_S[P\,(A \otimes I_R)] = \mathrm{Tr}_S[(A \otimes I_R)\,P]$. -/
lemma partialTraceLeft_mul_kronecker_one {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]
    (P : Matrix (S × R) (S × R) ℂ) (A : Matrix S S ℂ) :
    Matrix.partialTraceLeft (P * (A ⊗ₖ (1 : Matrix R R ℂ))) =
      Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix R R ℂ)) * P) := by
  ext r₁ r₂
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  ring

/-- Cyclicity of the right partial trace $\mathrm{Tr}_R$ with respect to operators on the second
factor: $\mathrm{Tr}_R[P\,(I_S \otimes B)] = \mathrm{Tr}_R[(I_S \otimes B)\,P]$. -/
lemma partialTraceRight_mul_one_kronecker {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (P : Matrix (S × R) (S × R) ℂ) (B : Matrix R R ℂ) :
    Matrix.partialTraceRight (P * ((1 : Matrix S S ℂ) ⊗ₖ B)) =
      Matrix.partialTraceRight (((1 : Matrix S S ℂ) ⊗ₖ B) * P) := by
  ext s₁ s₂
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  ring

/-- For a positive-semidefinite operator $\rho_S$, the left partial trace of
$P \star (\rho_S \otimes I_R)$ reduces to $\mathrm{Tr}_S[(\rho_S \otimes I_R)\,P]$. -/
lemma partialTraceLeft_starProdLeft {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (P : Matrix (S × R) (S × R) ℂ) {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) :
    Matrix.partialTraceLeft (starProdLeft P ρS) =
      Matrix.partialTraceLeft ((ρS ⊗ₖ (1 : Matrix R R ℂ)) * P) := by
  rw [starProdLeft_def, partialTraceLeft_mul_kronecker_one, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self ρS hρS.nonneg, Matrix.mul_one]

/-- For a positive-semidefinite operator $\sigma_R$, the right partial trace of
$P \star (I_S \otimes \sigma_R)$ reduces to $\mathrm{Tr}_R[(I_S \otimes \sigma_R)\,P]$. -/
lemma partialTraceRight_starProdRight {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (P : Matrix (S × R) (S × R) ℂ) {σR : Matrix R R ℂ} (hσR : σR.PosSemidef) :
    Matrix.partialTraceRight (starProdRight P σR) =
      Matrix.partialTraceRight (((1 : Matrix S S ℂ) ⊗ₖ σR) * P) := by
  rw [starProdRight_def, partialTraceRight_mul_one_kronecker, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self σR hσR.nonneg]

/-- For positive-semidefinite $\rho_S$, `starProdLeft P ρS` coincides with the full bipartite
$\star$-product `starProd P (ρS ⊗ₖ 1)`. -/
theorem starProdLeft_eq_starProd {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (P : Matrix (S × R) (S × R) ℂ)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) :
    starProdLeft P ρS = starProd P (ρS ⊗ₖ (1 : Matrix R R ℂ)) := by
  have hposA : (CFC.sqrt ρS).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg ρS
  have hsqrt : CFC.sqrt (ρS ⊗ₖ (1 : Matrix R R ℂ)) = CFC.sqrt ρS ⊗ₖ (1 : Matrix R R ℂ) := by
    refine (CFC.sqrt_eq_iff (ρS ⊗ₖ (1 : Matrix R R ℂ)) (CFC.sqrt ρS ⊗ₖ (1 : Matrix R R ℂ))
      (hρS.kronecker PosSemidef.one).nonneg (hposA.kronecker PosSemidef.one).nonneg).mpr ?_
    rw [← sq, sq, ← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self ρS hρS.nonneg, Matrix.mul_one]
  rw [starProd_def, hsqrt, starProdLeft_def]

/-- For positive-semidefinite $\sigma_R$, `starProdRight P σR` coincides with the full bipartite
$\star$-product `starProd P (1 ⊗ₖ σR)`. -/
theorem starProdRight_eq_starProd {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (P : Matrix (S × R) (S × R) ℂ)
    {σR : Matrix R R ℂ} (hσR : σR.PosSemidef) :
    starProdRight P σR = starProd P ((1 : Matrix S S ℂ) ⊗ₖ σR) := by
  have hposB : (CFC.sqrt σR).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg σR
  have hsqrt : CFC.sqrt ((1 : Matrix S S ℂ) ⊗ₖ σR) = (1 : Matrix S S ℂ) ⊗ₖ CFC.sqrt σR := by
    refine (CFC.sqrt_eq_iff ((1 : Matrix S S ℂ) ⊗ₖ σR) ((1 : Matrix S S ℂ) ⊗ₖ CFC.sqrt σR)
      (PosSemidef.one.kronecker hσR).nonneg (PosSemidef.one.kronecker hposB).nonneg).mpr ?_
    rw [← sq, sq, ← Matrix.mul_kronecker_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self σR hσR.nonneg]
  rw [starProd_def, hsqrt, starProdRight_def]

/-! ### Isometric and Unitary Evolution Channels -/

/-- The quantum evolution channel $\Lambda_U(X) = U X U^\dagger$ generated by an isometry or
unitary matrix $U : M_{R \times S}(\mathbb{C})$. -/
def isoChannel {S R : Type*} [Fintype S] (U : Matrix R S ℂ) :
    Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ where
  toFun X := U * X * Uᴴ
  map_add' X₁ X₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

lemma isoChannel_def {S R : Type*} [Fintype S] (U : Matrix R S ℂ) (X : Matrix S S ℂ) :
    isoChannel U X = U * X * Uᴴ := by rfl

@[simp, grind =]
lemma isoChannel_apply {S R : Type*} [Fintype S] (U : Matrix R S ℂ) (X : Matrix S S ℂ) :
    isoChannel U X = U * X * Uᴴ := by rfl

lemma isoChannel_ketBra {S R : Type*} [Fintype S] (U : Matrix R S ℂ) (u v : S → ℂ) :
    isoChannel U (ketBra u v) = ketBra (U *ᵥ u) (U *ᵥ v) := by
  rw [isoChannel_apply, mul_ketBra, ketBra_mul, conjTranspose_conjTranspose]

@[grind =]
lemma isoChannel_pureProj {S R : Type*} [Fintype S] (U : Matrix R S ℂ) (ψ : S → ℂ) :
    isoChannel U (pureProj ψ) = pureProj (U *ᵥ ψ) := by
  rw [pureProj_def, pureProj_def, isoChannel_ketBra]

@[simp, grind =]
lemma traceDual_isoChannel {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (U : Matrix R S ℂ) :
    traceDual (isoChannel U) = isoChannel Uᴴ := by
  ext Y i j
  have h : isoChannel Uᴴ Y = traceDual (isoChannel U) Y := by
    refine eq_traceDual_of_trace_eq (isoChannel U) Y (isoChannel Uᴴ Y) fun X ↦ ?_
    simp only [isoChannel_apply, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc Y (U * X) Uᴴ, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  exact congrFun (congrFun h.symm i) j

/-- Every conjugation map $\Lambda_U(X) = U X U^\dagger$ is completely positive. -/
lemma isCompletelyPositive_isoChannel {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (U : Matrix R S ℂ) :
    IsCompletelyPositive (isoChannel U) := by
  classical
  by_cases hne : Nonempty (S × R)
  · obtain ⟨k₀⟩ := hne
    rw [isCompletelyPositive_iff_exists_kraus]
    refine ⟨fun k ↦ if k = k₀ then U else 0, fun X ↦ ?_⟩
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · rw [not_nonempty_iff] at hne
    rw [isCompletelyPositive_iff_exists_kraus]
    refine ⟨fun k ↦ (hne.false k).elim, fun X ↦ ?_⟩
    ext r₁ r₂
    by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      exact (hne.false (s₀, r₁)).elim
    · rw [not_nonempty_iff] at hS
      simp [isoChannel_apply, Matrix.mul_apply]

/-- For an isometry $U$ satisfying $U^\dagger U = I_S$, $\Lambda_U$ is trace-preserving. -/
lemma isTracePreserving_isoChannel {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {U : Matrix R S ℂ} (hU : Uᴴ * U = 1) :
    IsTracePreserving (isoChannel U) := by
  rw [isTracePreserving_iff]
  exact Matrix.trace_conj_of_conjTranspose_mul_self hU

/-- For an isometry $U$ ($U^\dagger U = I_S$), $\Lambda_U$ is CPTP and preserves canonical density
matrices (`Matrix.IsDensityMatrix`). -/
theorem isCPTP_isoChannel {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {U : Matrix R S ℂ} (hU : Uᴴ * U = 1) :
    IsCPTP (isoChannel U) :=
  (isCPTP_iff _).mpr ⟨isCompletelyPositive_isoChannel U, isTracePreserving_isoChannel hU⟩

/-- Isometric channels preserve canonical `Matrix.IsDensityMatrix` (bridged to
`Matrix.IsDensityMatrix.conj_of_conjTranspose_mul_self`). -/
theorem isDensityMatrix_isoChannel {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {U : Matrix R S ℂ} (hU : Uᴴ * U = 1) {ρ : Matrix S S ℂ} (hρ : ρ.IsDensityMatrix) :
    (isoChannel U ρ).IsDensityMatrix :=
  hρ.conj_of_conjTranspose_mul_self hU

/-! ### Forward and Backward Quantum Causal Conditional States -/

/-- The forward quantum causal conditional state
$\mathcal{P}_{R|S}^\Lambda = \sum_{m, n} |n_S\rangle\langle m_S| \otimes
\Lambda(|m_{S'}\rangle\langle n_{S'}|)$ encoding a quantum evolution
$\Lambda : M_S(\mathbb{C}) \to M_R(\mathbb{C})$ on the composite space $S \times R$. -/
def condStateFwd {S R : Type*} [Fintype S] [DecidableEq S]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) : Matrix (S × R) (S × R) ℂ :=
  ∑ m : S, ∑ n : S, Matrix.single n m (1 : ℂ) ⊗ₖ Λ (Matrix.single m n 1)

lemma condStateFwd_def {S R : Type*} [Fintype S] [DecidableEq S]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    condStateFwd Λ = ∑ m : S, ∑ n : S, Matrix.single n m (1 : ℂ) ⊗ₖ Λ (Matrix.single m n 1) := by
  rfl

@[simp, grind =]
lemma condStateFwd_apply {S R : Type*} [Fintype S] [DecidableEq S]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (p q : S × R) :
    condStateFwd Λ p q = Λ (Matrix.single q.1 p.1 1) p.2 q.2 := by
  simp only [condStateFwd, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single q.1, Finset.sum_eq_single p.1]
  · simp
  · intro n _ hn; simp [hn]
  · simp
  · intro m _ hm; exact Finset.sum_eq_zero fun n _ ↦ by simp [hm]
  · simp

/-- Basis-invariance of the forward conditional state: for any complete orthonormal basis
$\{|b_m\rangle\}_{m \in \iota}$ of $S \to \mathbb{C}$,
$\mathcal{P}_{R|S}^\Lambda = \sum_{m,n} |b_n\rangle\langle b_m| \otimes
\Lambda(|b_m\rangle\langle b_n|)$. -/
theorem condStateFwd_eq_sum_of_isOrthonormalBasis {ι S R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    {b : ι → S → ℂ} (hb : IsOrthonormalBasis b) (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    condStateFwd Λ = ∑ m : ι, ∑ n : ι, ketBra (b n) (b m) ⊗ₖ Λ (ketBra (b m) (b n)) := by
  have hb₂ := ((isOrthonormalBasis_iff b).mp hb).2
  have hres : ∀ p q : S,
      ∑ m : ι, ∑ n : ι, (b n p * star (b m q)) • ketBra (b m) (b n) = Matrix.single q p 1 := by
    intro p q
    ext i j
    have hiq0 := congrFun (congrFun hb₂ i) q
    have hpj0 := congrFun (congrFun hb₂ p) j
    simp only [Matrix.sum_apply, ketBra_apply, Matrix.one_apply] at hiq0 hpj0
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketBra_apply, smul_eq_mul, Matrix.single_apply]
    have hsum :
        (∑ m : ι, ∑ n : ι, b n p * star (b m q) * (b m i * star (b n j))) =
          (∑ m : ι, b m i * star (b m q)) * (∑ n : ι, b n p * star (b n j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum, hiq0, hpj0]
    by_cases hiq : q = i <;> by_cases hpj : p = j <;> simp [hiq, hpj, eq_comm]
  ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
  rw [condStateFwd_apply, ← hres s₁ s₂, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    ketBra_apply, smul_eq_mul]

/-- The backward quantum causal conditional state
$\mathcal{P}_{S|R}^\Phi = \sum_{m, n} \Phi(|n_{R'}\rangle\langle m_{R'}|) \otimes
|m_R\rangle\langle n_R|$ encoding a reverse evolution
$\Phi : M_R(\mathbb{C}) \to M_S(\mathbb{C})$ on the composite space $S \times R$. -/
def condStateBwd {S R : Type*} [Fintype R] [DecidableEq R]
    (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) : Matrix (S × R) (S × R) ℂ :=
  ∑ m : R, ∑ n : R, Φ (Matrix.single n m 1) ⊗ₖ Matrix.single m n (1 : ℂ)

lemma condStateBwd_def {S R : Type*} [Fintype R] [DecidableEq R]
    (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) :
    condStateBwd Φ = ∑ m : R, ∑ n : R, Φ (Matrix.single n m 1) ⊗ₖ Matrix.single m n (1 : ℂ) := by
  rfl

@[simp, grind =]
lemma condStateBwd_apply {S R : Type*} [Fintype R] [DecidableEq R]
    (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) (p q : S × R) :
    condStateBwd Φ p q = Φ (Matrix.single q.2 p.2 1) p.1 q.1 := by
  simp only [condStateBwd, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p.2, Finset.sum_eq_single q.2]
  · simp
  · intro n _ hn; simp [hn]
  · simp
  · intro m _ hm; exact Finset.sum_eq_zero fun n _ ↦ by simp [hm]
  · simp

/-- Basis-invariance of the backward conditional state: for any complete orthonormal basis
$\{|c_m\rangle\}_{m \in \iota}$ of $R \to \mathbb{C}$,
$\mathcal{P}_{S|R}^\Phi = \sum_{m,n} \Phi(|c_n\rangle\langle c_m|) \otimes
|c_m\rangle\langle c_n|$. -/
theorem condStateBwd_eq_sum_of_isOrthonormalBasis {ι S R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    {c : ι → R → ℂ} (hc : IsOrthonormalBasis c) (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) :
    condStateBwd Φ = ∑ m : ι, ∑ n : ι, Φ (ketBra (c n) (c m)) ⊗ₖ ketBra (c m) (c n) := by
  have hc₂ := ((isOrthonormalBasis_iff c).mp hc).2
  have hres : ∀ p q : R,
      ∑ m : ι, ∑ n : ι, (c m p * star (c n q)) • ketBra (c n) (c m) = Matrix.single q p 1 := by
    intro p q
    ext i j
    have hij := congrFun (congrFun hc₂ p) j
    have hqi := congrFun (congrFun hc₂ i) q
    simp only [Matrix.sum_apply, ketBra_apply, Matrix.one_apply] at hij hqi
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketBra_apply, smul_eq_mul, Matrix.single_apply]
    have hsum :
        (∑ m : ι, ∑ n : ι, c m p * star (c n q) * (c n i * star (c m j))) =
          (∑ m : ι, c m p * star (c m j)) * (∑ n : ι, c n i * star (c n q)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum, hij, hqi]
    by_cases hiq : q = i <;> by_cases hpj : p = j <;> simp [hiq, hpj, eq_comm]
  ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
  rw [condStateBwd_apply, ← hres r₁ r₂, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    ketBra_apply, smul_eq_mul, mul_comm]

/-- Universal duality between forward and backward causal conditional states:
$\mathcal{P}_{S|R}^{\Lambda^\dagger} = \mathcal{P}_{R|S}^\Lambda$. -/
theorem condStateBwd_traceDual {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) :
    condStateBwd (traceDual Λ) = condStateFwd Λ := by
  ext p q
  rw [condStateBwd_apply, traceDual_apply, Matrix.trace_mul_comm]
  simp [Matrix.trace_mul_single]

/-- Linear forward state transformation via the forward causal conditional state:
$\mathrm{Tr}_S[(\rho_S \otimes I_R)\,\mathcal{P}_{R|S}^\Lambda] = \Lambda(\rho_S)$. -/
theorem partialTraceLeft_mul_condStateFwd {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) :
    Matrix.partialTraceLeft ((ρS ⊗ₖ (1 : Matrix R R ℂ)) * condStateFwd Λ) = Λ ρS := by
  ext r₁ r₂
  conv_rhs => rw [LinearMap.apply_eq_sum_sum_smul_single Λ ρS]
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, condStateFwd_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Forward Leifer–Spekkens state transformation identity: for any positive-semidefinite input
state $\rho_S$, $\mathrm{Tr}_S[\mathcal{P}_{R|S}^\Lambda \star \rho_S] = \Lambda(\rho_S)$. -/
theorem partialTraceLeft_starProdLeft_condStateFwd {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) :
    Matrix.partialTraceLeft (starProdLeft (condStateFwd Λ) ρS) = Λ ρS := by
  rw [partialTraceLeft_starProdLeft (condStateFwd Λ) hρS, partialTraceLeft_mul_condStateFwd]

/-- Linear backward state transformation via the backward causal conditional state:
$\mathrm{Tr}_R[(I_S \otimes \sigma_R)\,\mathcal{P}_{S|R}^\Phi] = \Phi(\sigma_R)$. -/
theorem partialTraceRight_mul_condStateBwd {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) (σR : Matrix R R ℂ) :
    Matrix.partialTraceRight (((1 : Matrix S S ℂ) ⊗ₖ σR) * condStateBwd Φ) = Φ σR := by
  ext s₁ s₂
  conv_rhs => rw [LinearMap.apply_eq_sum_sum_smul_single Φ σR]
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, condStateBwd_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Backward Leifer–Spekkens state transformation identity: for any positive-semidefinite state
$\sigma_R$, $\mathrm{Tr}_R[\mathcal{P}_{S|R}^\Phi \star \sigma_R] = \Phi(\sigma_R)$. -/
theorem partialTraceRight_starProdRight_condStateBwd {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ)
    {σR : Matrix R R ℂ} (hσR : σR.PosSemidef) :
    Matrix.partialTraceRight (starProdRight (condStateBwd Φ) σR) = Φ σR := by
  rw [partialTraceRight_starProdRight (condStateBwd Φ) hσR, partialTraceRight_mul_condStateBwd]

/-- For any isometric or unitary evolution $U$, the backward conditional state for $U^\dagger$
equals the forward conditional state for $U$, independent of any reference prior:
$\mathcal{P}_{S|R}^{U^\dagger} = \mathcal{P}_{R|S}^U$. -/
theorem condStateBwd_isoChannel_conjTranspose {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (U : Matrix R S ℂ) :
    condStateBwd (isoChannel Uᴴ) = condStateFwd (isoChannel U) := by
  rw [← traceDual_isoChannel, condStateBwd_traceDual]

/-- Explicit orthonormal-basis expansion of $\mathcal{P}_{R|S}^U$:
$\mathcal{P}_{R|S}^U = \sum_{m,n} |b_n\rangle\langle b_m| \otimes
U|b_m\rangle\langle b_n|U^\dagger$. -/
theorem condStateFwd_isoChannel_eq_sum {ι S R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    {b : ι → S → ℂ} (hb : IsOrthonormalBasis b) (U : Matrix R S ℂ) :
    condStateFwd (isoChannel U) =
      ∑ m : ι, ∑ n : ι, ketBra (b n) (b m) ⊗ₖ (U * ketBra (b m) (b n) * Uᴴ) := by
  simpa [isoChannel_apply] using condStateFwd_eq_sum_of_isOrthonormalBasis hb (isoChannel U)

/-- Explicit orthonormal-basis expansion of $\mathcal{P}_{S|R}^{U^\dagger}$:
$\mathcal{P}_{S|R}^{U^\dagger} = \sum_{m,n} U^\dagger|c_n\rangle\langle c_m|U \otimes
|c_m\rangle\langle c_n|$. -/
theorem condStateBwd_isoChannel_conjTranspose_eq_sum {ι S R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    {c : ι → R → ℂ} (hc : IsOrthonormalBasis c) (U : Matrix R S ℂ) :
    condStateBwd (isoChannel Uᴴ) =
      ∑ m : ι, ∑ n : ι, (Uᴴ * ketBra (c n) (c m) * U) ⊗ₖ ketBra (c m) (c n) := by
  simpa [isoChannel_apply] using condStateBwd_eq_sum_of_isOrthonormalBasis hc (isoChannel Uᴴ)

/-- Forward conditional-state transformation of a pure state $|\psi\rangle$ under an isometric
evolution $U$:
$\mathrm{Tr}_S[\mathcal{P}_{R|S}^U \star |\psi\rangle\langle\psi|] =
|U\psi\rangle\langle U\psi|$. -/
theorem partialTraceLeft_starProdLeft_condStateFwd_pureProj {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (U : Matrix R S ℂ) (ψ : S → ℂ) :
    Matrix.partialTraceLeft
      (starProdLeft (condStateFwd (isoChannel U)) (pureProj ψ)) = pureProj (U *ᵥ ψ) := by
  rw [partialTraceLeft_starProdLeft_condStateFwd _ (posSemidef_pureProj ψ), isoChannel_pureProj]

/-- Backward conditional-state transformation of a pure state $|\phi\rangle$ under the reverse
evolution $U^\dagger$:
$\mathrm{Tr}_R[\mathcal{P}_{S|R}^{U^\dagger} \star |\phi\rangle\langle\phi|] =
|U^\dagger\phi\rangle\langle U^\dagger\phi|$. -/
theorem partialTraceRight_starProdRight_condStateBwd_pureProj {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (U : Matrix R S ℂ) (φ : R → ℂ) :
    Matrix.partialTraceRight
      (starProdRight (condStateBwd (isoChannel Uᴴ)) (pureProj φ)) = pureProj (Uᴴ *ᵥ φ) := by
  rw [partialTraceRight_starProdRight_condStateBwd _ (posSemidef_pureProj φ), isoChannel_pureProj]

end Papers.arxiv_2207_08623

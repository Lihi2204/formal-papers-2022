module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.GrassmannSpace
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.PiTensorProduct.Annihilator
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.Dual

/-!
# Core Definitions for Tensor Codes, Anticodes, and Generalized Weights

This module formalizes the core definitions of Sections 2–3 of
Giuseppe Cotardo, *Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`),
under standard Lean axioms, built directly on canonical shared carriers from
`Mathlib`, `TauCeti`, and `PaperLib`:

* Ambient $r$-tensor space `TensorSpace Fq dims` as `⨂[Fq] i : Fin r, (Fin (dims i) → Fq)`,
  reusing `PiTensorProduct.IsDecomposable`, `PiTensorProduct.tensorRank`, and
  `PiTensorProduct.piFunEquiv`.
* Tensor codes `TensorCode Fq dims`, coordinate bilinear form `tensorDot`, orthogonal dual
  `dualCode`, and $3$-tensor generator and parity-check matrix predicates bridged to
  `TauCeti.LinearCode.IsGeneratorMatrix`.
* Perfect spaces and the four canonical anticode families (`perfectAnticodes`,
  `closureAnticodes`, `delsarteAnticodes`, `ravagnaniAnticodes`).
* Generalized tensor weights `tensorWeight`, dual tensor weights `dualTensorWeight`,
  binomial moments `binomMoment`, weight distributions `weightDist`, weight enumerators
  `weightEnumerator`, $j$-TBMD, Wei-type index sets, and $j$-TMRD predicates.

## Main declarations

* `Papers.arxiv_2212_06249.TensorSpace`
* `Papers.arxiv_2212_06249.TensorCode`
* `Papers.arxiv_2212_06249.IsTensorDims`
* `Papers.arxiv_2212_06249.IsPerfectSubspace`
* `Papers.arxiv_2212_06249.tensorDot`
* `Papers.arxiv_2212_06249.dualCode`
* `Papers.arxiv_2212_06249.anticodeFamily`
* `Papers.arxiv_2212_06249.tensorWeight`
* `Papers.arxiv_2212_06249.binomMoment`
* `Papers.arxiv_2212_06249.weightDist`
* `Papers.arxiv_2212_06249.weightEnumerator`
* `Papers.arxiv_2212_06249.IsJTBMD`
* `Papers.arxiv_2212_06249.IsJTMRD`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Sections 2–3:
  `def:anticodes`, `def:tj`, `thm:weiduality`.

## Formalization notes

* In the definition of integer $q$-binomial coefficients (`L494–504`), `0 ≤ a ≤ b` overlaps
  with `a ≥ b > 0` at `a = b` and the negative-upper-index branch is commented out in TeX
  despite being required by $q$-Vandermonde and the dual binomial moment identity; `intQBinom`
  uses the standard integer-upper-index product formula uniformly for all `b ≥ 0`.
* In `thm:weiduality` (`L542`), the upper range bound in $S_p(\mathcal{C}^\perp)$ is
  $\dim_{\mathbb{F}_q}(\mathcal{C}^\perp) = n - k$ rather than $k$; `weiDualSet` uses the exact
  dual dimension.
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators TensorProduct

/-! ### Ambient Tensor Space, Standing Dimension Assumptions, and Rank Invariants -/

/-- The ambient $r$-tensor product space $\bigotimes_{i=1}^r \mathbb{F}_q^{n_i}$. -/
abbrev TensorSpace (Fq : Type*) [CommSemiring Fq] {r : ℕ} (dims : Fin r → ℕ) : Type _ :=
  ⨂[Fq] i : Fin r, (Fin (dims i) → Fq)

/-- A linear tensor code as an $\mathbb{F}_q$-subspace of the ambient $r$-tensor space. -/
abbrev TensorCode (Fq : Type*) [CommSemiring Fq] {r : ℕ} (dims : Fin r → ℕ) : Type _ :=
  Submodule Fq (TensorSpace Fq dims)

private theorem finite_tensorSpace (Fq : Type*) [CommSemiring Fq] [Finite Fq] {r : ℕ}
    (dims : Fin r → ℕ) : Finite (TensorSpace Fq dims) :=
  Finite.of_equiv _
    (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).symm.toEquiv

private theorem finite_tensorCode (Fq : Type*) [CommSemiring Fq] [Finite Fq] {r : ℕ}
    (dims : Fin r → ℕ) : Finite (TensorCode Fq dims) := by
  have := finite_tensorSpace Fq dims
  infer_instance

/-- Total ambient dimension $n = \prod_{i=1}^r n_i$. -/
def totalDim {r : ℕ} (dims : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, dims i

theorem totalDim_def {r : ℕ} (dims : Fin r → ℕ) :
    totalDim dims = ∏ i : Fin r, dims i := by rfl

/-- First factor dimension $n_1$ (with `0` when `r = 0`). -/
def firstDim {r : ℕ} (dims : Fin r → ℕ) : ℕ :=
  if h : 0 < r then dims ⟨0, h⟩ else 0

theorem firstDim_def {r : ℕ} (dims : Fin r → ℕ) :
    firstDim dims = if h : 0 < r then dims ⟨0, h⟩ else 0 := by rfl

@[simp]
theorem firstDim_of_pos {r : ℕ} (dims : Fin r → ℕ) (h : 0 < r) :
    firstDim dims = dims ⟨0, h⟩ := by
  simp [firstDim, h]

/-- Last factor dimension $n_r$ (with `0` when `r = 0`). -/
def lastDim {r : ℕ} (dims : Fin r → ℕ) : ℕ :=
  if h : 0 < r then dims ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0

theorem lastDim_def {r : ℕ} (dims : Fin r → ℕ) :
    lastDim dims = if h : 0 < r then dims ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0 := by rfl

@[simp]
theorem lastDim_of_pos {r : ℕ} (dims : Fin r → ℕ) (h : 0 < r) :
    lastDim dims = dims ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ := by
  simp [lastDim, h]

/-- Co-first-factor dimension step $n / n_1$. -/
def ravagnaniStep {r : ℕ} (dims : Fin r → ℕ) : ℕ :=
  totalDim dims / firstDim dims

theorem ravagnaniStep_def {r : ℕ} (dims : Fin r → ℕ) :
    ravagnaniStep dims = totalDim dims / firstDim dims := by rfl

/-- Standing dimension assumptions: $r \ge 2$, $n_1 \ge 2$, $n_1 = \min_i n_i$, and
$n_r = \max_i n_i$. -/
def IsTensorDims {r : ℕ} (dims : Fin r → ℕ) : Prop :=
  2 ≤ r ∧ 2 ≤ firstDim dims ∧ (∀ i : Fin r, firstDim dims ≤ dims i) ∧
    ∀ i : Fin r, dims i ≤ lastDim dims

@[simp]
theorem isTensorDims_iff {r : ℕ} {dims : Fin r → ℕ} :
    IsTensorDims dims ↔
      2 ≤ r ∧ 2 ≤ firstDim dims ∧ (∀ i : Fin r, firstDim dims ≤ dims i) ∧
        ∀ i : Fin r, dims i ≤ lastDim dims := by rfl

/-- A subspace $V$ of the $r$-tensor space is perfect if it admits a basis consisting of
decomposable (simple) tensors. -/
def IsPerfectSubspace {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (V : TensorCode Fq dims) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank Fq V)) Fq V,
    ∀ k : Fin (Module.finrank Fq V),
      PiTensorProduct.IsDecomposable Fq (fun i : Fin r ↦ Fin (dims i) → Fq) (b k).1

@[simp]
theorem isPerfectSubspace_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {V : TensorCode Fq dims} :
    IsPerfectSubspace V ↔
      ∃ b : Module.Basis (Fin (Module.finrank Fq V)) Fq V,
        ∀ k : Fin (Module.finrank Fq V),
          PiTensorProduct.IsDecomposable Fq (fun i : Fin r ↦ Fin (dims i) → Fq) (b k).1 := by
  rfl

/-- Maximum tensor rank $\mathrm{maxrk}(\mathcal{C}) = \max\{\mathrm{rk}(C) : C \in \mathcal{C}\}$
of a tensor code. -/
noncomputable def maxRank {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) : ℕ :=
  sSup ((fun c : C ↦
    PiTensorProduct.tensorRank Fq (fun i : Fin r ↦ Fin (dims i) → Fq) c.1) '' Set.univ)

theorem maxRank_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) :
    maxRank C = sSup ((fun c : C ↦
      PiTensorProduct.tensorRank Fq (fun i : Fin r ↦ Fin (dims i) → Fq) c.1) '' Set.univ) := by
  rfl

/-- Tensor rank $\mathrm{trk}(\mathcal{C})$ of a code: minimum dimension of a perfect subspace
containing $\mathcal{C}$. -/
noncomputable def codeTensorRank {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) : ℕ :=
  sInf { d : ℕ | ∃ V : TensorCode Fq dims, IsPerfectSubspace V ∧ C ≤ V ∧ Module.finrank Fq V = d }

theorem codeTensorRank_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) :
    codeTensorRank C =
      sInf { d : ℕ | ∃ V : TensorCode Fq dims,
        IsPerfectSubspace V ∧ C ≤ V ∧ Module.finrank Fq V = d } := by rfl

/-- Minimum tensor rank distance $d(\mathcal{C}) = \min\{\mathrm{rk}(C) : C \in \mathcal{C},
C \neq 0\}$. -/
noncomputable def minRankDist {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) : ℕ :=
  sInf { d : ℕ | ∃ c ∈ C, c ≠ 0 ∧
    PiTensorProduct.tensorRank Fq (fun i : Fin r ↦ Fin (dims i) → Fq) c = d }

theorem minRankDist_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) :
    minRankDist C =
      sInf { d : ℕ | ∃ c ∈ C, c ≠ 0 ∧
        PiTensorProduct.tensorRank Fq (fun i : Fin r ↦ Fin (dims i) → Fq) c = d } := by rfl

/-! ### Coordinate Bilinear Form $*$, Dual Tensor Codes, and $3$-Tensor Matrices -/

/-- Coordinate dot-product bilinear form $X * Y = \sum_{j_1,\ldots,j_r} X_{j_1,\ldots,j_r}
Y_{j_1,\ldots,j_r}$ on the $r$-tensor space. -/
noncomputable def tensorDot (Fq : Type*) [CommSemiring Fq] {r : ℕ} (dims : Fin r → ℕ) :
    LinearMap.BilinForm Fq (TensorSpace Fq dims) :=
  (dotProductBilin Fq Fq).compl₁₂
    (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).toLinearMap
    (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).toLinearMap

theorem tensorDot_def (Fq : Type*) [CommSemiring Fq] {r : ℕ} (dims : Fin r → ℕ) :
    tensorDot Fq dims =
      (dotProductBilin Fq Fq).compl₁₂
        (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).toLinearMap
        (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).toLinearMap := by
  rfl

@[simp]
theorem tensorDot_apply {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (X Y : TensorSpace Fq dims) :
    tensorDot Fq dims X Y =
      PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i)) X ⬝ᵥ
        PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i)) Y := by rfl

/-- Orthogonal dual code $\mathcal{C}^\perp = \{X \in \mathbb{F} : \forall C \in \mathcal{C},\;
X * C = 0\}$. -/
noncomputable def dualCode {Fq : Type*} [CommRing Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) : TensorCode Fq dims :=
  LinearMap.BilinForm.orthogonal (tensorDot Fq dims) C

theorem dualCode_def {Fq : Type*} [CommRing Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) :
    dualCode C = LinearMap.BilinForm.orthogonal (tensorDot Fq dims) C := by rfl

@[simp]
theorem mem_dualCode_iff {Fq : Type*} [CommRing Fq] {r : ℕ} {dims : Fin r → ℕ}
    {C : TensorCode Fq dims} {X : TensorSpace Fq dims} :
    X ∈ dualCode C ↔ ∀ Y ∈ C, tensorDot Fq dims Y X = 0 := by
  rw [dualCode_def, LinearMap.BilinForm.mem_orthogonal_iff]

/-- Slice-then-row-major index equivalence `(∀ i : Fin 3, Fin (![n₁, n₂, n₃] i)) ≃
Fin (n₁ * n₂ * n₃)` representing a $3$-tensor as `(X_1 | ... | X_{n_3})` with rows of each
$n_1 \times n_2$ slice concatenated. -/
def threeTensorIndexEquiv (n₁ n₂ n₃ : ℕ) :
    (∀ i : Fin 3, Fin (![n₁, n₂, n₃] i)) ≃ Fin (n₁ * n₂ * n₃) :=
  ({ toFun := fun f ↦ ((f 2, f 0), f 1)
     invFun := fun p i ↦
       match i with
       | 0 => p.1.2
       | 1 => p.2
       | 2 => p.1.1
     left_inv := fun f ↦ by
       funext i
       fin_cases i <;> rfl
     right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl } :
      (∀ i : Fin 3, Fin (![n₁, n₂, n₃] i)) ≃ (Fin n₃ × Fin n₁) × Fin n₂).trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin n₂))).trans
      (finProdFinEquiv.trans (finCongr (by ring))))

@[simp]
theorem threeTensorIndexEquiv_apply (n₁ n₂ n₃ : ℕ)
    (f : ∀ i : Fin 3, Fin (![n₁, n₂, n₃] i)) :
    (threeTensorIndexEquiv n₁ n₂ n₃ f).1 =
      ((f 2).1 * n₁ + (f 0).1) * n₂ + (f 1).1 := by
  change (f 1).1 + n₂ * ((f 0).1 + n₁ * (f 2).1) = _
  ring

/-- Vector representation $\mathbb{F}_q^{n_1} \otimes \mathbb{F}_q^{n_2} \otimes
\mathbb{F}_q^{n_3} \simeq_{\mathbb{F}_q} \mathbb{F}_q^{n_1 n_2 n_3}$. -/
noncomputable def threeTensorVecEquiv (Fq : Type*) [CommSemiring Fq] (n₁ n₂ n₃ : ℕ) :
    TensorSpace Fq ![n₁, n₂, n₃] ≃ₗ[Fq] (Fin (n₁ * n₂ * n₃) → Fq) :=
  (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin 3 ↦ Fin (![n₁, n₂, n₃] i))).trans
    (LinearEquiv.funCongrLeft Fq Fq (threeTensorIndexEquiv n₁ n₂ n₃).symm)

theorem threeTensorVecEquiv_def (Fq : Type*) [CommSemiring Fq] (n₁ n₂ n₃ : ℕ) :
    threeTensorVecEquiv Fq n₁ n₂ n₃ =
      (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin 3 ↦ Fin (![n₁, n₂, n₃] i))).trans
        (LinearEquiv.funCongrLeft Fq Fq (threeTensorIndexEquiv n₁ n₂ n₃).symm) := by rfl

/-- A matrix $G \in \mathbb{F}_q^{k \times n_1 n_2 n_3}$ is a generator matrix of a $3$-tensor
code $\mathcal{C}$ of dimension $k$ if its rows form the vector representation of a basis of
$\mathcal{C}$ (bridged to `TauCeti.LinearCode.IsGeneratorMatrix`). -/
def IsThreeTensorGeneratorMatrix {Fq : Type*} [Field Fq] {n₁ n₂ n₃ k : ℕ}
    (C : TensorCode Fq ![n₁, n₂, n₃]) (G : Matrix (Fin k) (Fin (n₁ * n₂ * n₃)) Fq) : Prop :=
  TauCeti.LinearCode.IsGeneratorMatrix
    (C.map (threeTensorVecEquiv Fq n₁ n₂ n₃).toLinearMap) G ∧
    LinearIndependent Fq G.row

@[simp]
theorem isThreeTensorGeneratorMatrix_iff {Fq : Type*} [Field Fq] {n₁ n₂ n₃ k : ℕ}
    {C : TensorCode Fq ![n₁, n₂, n₃]} {G : Matrix (Fin k) (Fin (n₁ * n₂ * n₃)) Fq} :
    IsThreeTensorGeneratorMatrix C G ↔
      TauCeti.LinearCode.IsGeneratorMatrix
        (C.map (threeTensorVecEquiv Fq n₁ n₂ n₃).toLinearMap) G ∧
        LinearIndependent Fq G.row := by rfl

/-- A matrix $H \in \mathbb{F}_q^{m \times n_1 n_2 n_3}$ is a parity-check matrix of a $3$-tensor
code $\mathcal{C}$ if its rows form the vector representation of a basis of $\mathcal{C}^\perp$. -/
def IsThreeTensorParityCheckMatrix {Fq : Type*} [Field Fq] {n₁ n₂ n₃ m : ℕ}
    (C : TensorCode Fq ![n₁, n₂, n₃]) (H : Matrix (Fin m) (Fin (n₁ * n₂ * n₃)) Fq) : Prop :=
  IsThreeTensorGeneratorMatrix (dualCode C) H

@[simp]
theorem isThreeTensorParityCheckMatrix_iff {Fq : Type*} [Field Fq] {n₁ n₂ n₃ m : ℕ}
    {C : TensorCode Fq ![n₁, n₂, n₃]} {H : Matrix (Fin m) (Fin (n₁ * n₂ * n₃)) Fq} :
    IsThreeTensorParityCheckMatrix C H ↔ IsThreeTensorGeneratorMatrix (dualCode C) H := by rfl

/-! ### Anticode Families (`def:anticodes`) -/

/-- Closure-type tensor subspace $\bigotimes_{i=1}^r A^{(i)}$ associated to factor subspaces
$A^{(i)} \le \mathbb{F}_q^{n_i}$. -/
def closureSubspace {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) : TensorCode Fq dims :=
  Submodule.span Fq
    { X : TensorSpace Fq dims | ∃ x : ∀ i : Fin r, Fin (dims i) → Fq,
      (∀ i : Fin r, x i ∈ U i) ∧ (⨂ₜ[Fq] i, x i) = X }

theorem closureSubspace_def {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    closureSubspace U = Submodule.span Fq
      { X : TensorSpace Fq dims | ∃ x : ∀ i : Fin r, Fin (dims i) → Fq,
        (∀ i : Fin r, x i ∈ U i) ∧ (⨂ₜ[Fq] i, x i) = X } := by rfl

/-- Single-slot tensor subspace $\mathbb{F}_q^{n_1} \otimes \cdots \otimes W \otimes \cdots
\otimes \mathbb{F}_q^{n_r}$ restricting coordinate $i$ to $W \le \mathbb{F}_q^{n_i}$. -/
def slotAnticode {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) : TensorCode Fq dims :=
  closureSubspace fun j : Fin r ↦
    if h : j = i then W.map (LinearEquiv.funCongrLeft Fq Fq
      (finCongr (congrArg dims h))).toLinearMap else ⊤

theorem slotAnticode_def {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) :
    slotAnticode i W = closureSubspace fun j : Fin r ↦
      if h : j = i then W.map (LinearEquiv.funCongrLeft Fq Fq
        (finCongr (congrArg dims h))).toLinearMap else ⊤ := by rfl

/-- Family $\mathcal{A}^{\mathrm{ps}}$ of all perfect subspaces of the ambient $r$-tensor space. -/
noncomputable def perfectAnticodes (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) : Finset (TensorCode Fq dims) := by
  classical
  have := finite_tensorCode Fq dims
  let _ : Fintype (TensorCode Fq dims) := Fintype.ofFinite _
  exact Finset.univ.filter IsPerfectSubspace

@[simp]
theorem mem_perfectAnticodes_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims} :
    A ∈ perfectAnticodes Fq dims ↔ IsPerfectSubspace A := by
  classical
  simp [perfectAnticodes]

/-- Family $\mathcal{A}^{\mathrm{cl}}$ of closure-type anticodes $\bigotimes_{i=1}^r A^{(i)}$. -/
noncomputable def closureAnticodes (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) : Finset (TensorCode Fq dims) := by
  classical
  have : ∀ i : Fin r, Finite (Submodule Fq (Fin (dims i) → Fq)) := fun _ ↦ inferInstance
  let _ : Fintype (∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) := Fintype.ofFinite _
  exact Finset.univ.image (closureSubspace (Fq := Fq) (dims := dims))

@[simp]
theorem mem_closureAnticodes_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims} :
    A ∈ closureAnticodes Fq dims ↔
      ∃ U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq), closureSubspace U = A := by
  classical
  simp [closureAnticodes]

/-- Family $\mathcal{A}^{\mathrm{D}}$ of Delsarte-type anticodes:
$\bigcup_{p : n_p = n_r} \{\text{slotAnticode } i\, A^{(i)} : i \neq p,\; A^{(i)} \le
\mathbb{F}_q^{n_i}\}$. -/
noncomputable def delsarteAnticodes (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) : Finset (TensorCode Fq dims) := by
  classical
  have := finite_tensorCode Fq dims
  let _ : Fintype (TensorCode Fq dims) := Fintype.ofFinite _
  exact Finset.univ.filter fun A ↦
    ∃ p : Fin r, dims p = lastDim dims ∧
      ∃ i : Fin r, i ≠ p ∧ ∃ W : Submodule Fq (Fin (dims i) → Fq), slotAnticode i W = A

@[simp]
theorem mem_delsarteAnticodes_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims} :
    A ∈ delsarteAnticodes Fq dims ↔
      ∃ p : Fin r, dims p = lastDim dims ∧
        ∃ i : Fin r, i ≠ p ∧ ∃ W : Submodule Fq (Fin (dims i) → Fq), slotAnticode i W = A := by
  classical
  simp [delsarteAnticodes]

/-- Family $\mathcal{A}^{\mathrm{R}}$ of Ravagnani-type anticodes:
$\{\text{slotAnticode } i\, A^{(i)} : n_i = n_1,\; A^{(i)} \le \mathbb{F}_q^{n_i}\}$. -/
noncomputable def ravagnaniAnticodes (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) : Finset (TensorCode Fq dims) := by
  classical
  have := finite_tensorCode Fq dims
  let _ : Fintype (TensorCode Fq dims) := Fintype.ofFinite _
  exact Finset.univ.filter fun A ↦
    ∃ i : Fin r, dims i = firstDim dims ∧
      ∃ W : Submodule Fq (Fin (dims i) → Fq), slotAnticode i W = A

@[simp]
theorem mem_ravagnaniAnticodes_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims} :
    A ∈ ravagnaniAnticodes Fq dims ↔
      ∃ i : Fin r, dims i = firstDim dims ∧
        ∃ W : Submodule Fq (Fin (dims i) → Fq), slotAnticode i W = A := by
  classical
  simp [ravagnaniAnticodes]

/-- Tag indexing the four classified anticode families (`ps`, `cl`, `D`, `R`). -/
inductive AnticodeKind : Type
  /-- Perfect spaces $\mathcal{A}^{\mathrm{ps}}$. -/
  | ps
  /-- Closure-type anticodes $\mathcal{A}^{\mathrm{cl}}$. -/
  | cl
  /-- Delsarte-type anticodes $\mathcal{A}^{\mathrm{D}}$. -/
  | D
  /-- Ravagnani-type anticodes $\mathcal{A}^{\mathrm{R}}$. -/
  | R
  deriving DecidableEq, Repr

/-- Tag indexing the three product-lattice anticode families (`cl`, `D`, `R`). -/
inductive RefinedKind : Type
  /-- Closure-type anticodes $\mathcal{A}^{\mathrm{cl}}$. -/
  | cl
  /-- Delsarte-type anticodes $\mathcal{A}^{\mathrm{D}}$. -/
  | D
  /-- Ravagnani-type anticodes $\mathcal{A}^{\mathrm{R}}$. -/
  | R
  deriving DecidableEq, Repr

/-- Inclusion of `RefinedKind` into `AnticodeKind`. -/
def RefinedKind.toAnticodeKind : RefinedKind → AnticodeKind
  | .cl => .cl
  | .D => .D
  | .R => .R

@[simp] theorem RefinedKind.toAnticodeKind_cl : RefinedKind.cl.toAnticodeKind = .cl := by rfl
@[simp] theorem RefinedKind.toAnticodeKind_D : RefinedKind.D.toAnticodeKind = .D := by rfl
@[simp] theorem RefinedKind.toAnticodeKind_R : RefinedKind.R.toAnticodeKind = .R := by rfl

/-- Anticode family $\mathcal{A}$ selected by `AnticodeKind`. -/
noncomputable def anticodeFamily (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) : AnticodeKind → Finset (TensorCode Fq dims)
  | .ps => perfectAnticodes Fq dims
  | .cl => closureAnticodes Fq dims
  | .D => delsarteAnticodes Fq dims
  | .R => ravagnaniAnticodes Fq dims

@[simp]
theorem anticodeFamily_ps (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ) :
    anticodeFamily Fq dims .ps = perfectAnticodes Fq dims := by rfl

@[simp]
theorem anticodeFamily_cl (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ) :
    anticodeFamily Fq dims .cl = closureAnticodes Fq dims := by rfl

@[simp]
theorem anticodeFamily_D (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ) :
    anticodeFamily Fq dims .D = delsarteAnticodes Fq dims := by rfl

@[simp]
theorem anticodeFamily_R (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ) :
    anticodeFamily Fq dims .R = ravagnaniAnticodes Fq dims := by rfl

/-- Slice $\mathcal{A}_a = \{A \in \mathcal{A} : \dim_{\mathbb{F}_q}(A) = a\}$. -/
noncomputable def anticodesOfDim {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (a : ℕ) : Finset (TensorCode Fq dims) := by
  classical
  exact A.filter fun B ↦ Module.finrank Fq ↥B = a

@[simp]
theorem mem_anticodesOfDim_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {a : ℕ} {B : TensorCode Fq dims} :
    B ∈ anticodesOfDim A a ↔ B ∈ A ∧ Module.finrank Fq ↥B = a := by
  classical
  simp [anticodesOfDim]

/-- Dual anticode family $\overline{\mathcal{A}} = \{A^\perp : A \in \mathcal{A}\}$. -/
noncomputable def dualAnticodeFamily {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) : Finset (TensorCode Fq dims) := by
  classical
  exact A.image dualCode

@[simp]
theorem mem_dualAnticodeFamily_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {B : TensorCode Fq dims} :
    B ∈ dualAnticodeFamily A ↔ ∃ A' ∈ A, dualCode A' = B := by
  classical
  simp [dualAnticodeFamily]

/-! ### Generalized Tensor Weights, Binomial Moments, Weight Distributions & $q$-Binomials -/

/-- The $j$-th generalized tensor weight $t_j(\mathcal{C})$ with respect to an anticode family
$\mathcal{A}$, adopting the convention $t_1(\{0\}) = n + n / n_1$ whenever no $A \in \mathcal{A}$
satisfies $\dim(\mathcal{C} \cap A) \ge j$. -/
noncomputable def tensorWeight {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) : ℕ := by
  classical
  let cand : Finset ℕ :=
    (A.filter fun B : TensorCode Fq dims ↦ j ≤ Module.finrank Fq ↥(C ⊓ B)).image
      fun B : TensorCode Fq dims ↦ Module.finrank Fq ↥B
  exact if h : cand.Nonempty then cand.min' h else totalDim dims + ravagnaniStep dims

theorem tensorWeight_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    tensorWeight A C j =
      if ∃ B ∈ A, j ≤ Module.finrank Fq ↥(C ⊓ B) then
        sInf { d : ℕ | ∃ B ∈ A, j ≤ Module.finrank Fq ↥(C ⊓ B) ∧ Module.finrank Fq ↥B = d }
      else totalDim dims + ravagnaniStep dims := by
  classical
  let cand : Finset ℕ :=
    (A.filter fun B : TensorCode Fq dims ↦ j ≤ Module.finrank Fq ↥(C ⊓ B)).image
      fun B : TensorCode Fq dims ↦ Module.finrank Fq ↥B
  have hcand_iff : cand.Nonempty ↔ ∃ B ∈ A, j ≤ Module.finrank Fq ↥(C ⊓ B) := by
    simp [cand, Finset.Nonempty]
  change (if h : cand.Nonempty then cand.min' h else _) = _
  split_ifs with hne hex hex
  · apply le_antisymm
    · apply le_csInf
      · rcases hex with ⟨B, hBA, hjB⟩
        exact ⟨Module.finrank Fq ↥B, B, hBA, hjB, rfl⟩
      · rintro d ⟨B, hBA, hjB, rfl⟩
        exact Finset.min'_le cand _
          (Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hBA, hjB⟩, rfl⟩)
    · apply Nat.sInf_le
      have hmem := Finset.min'_mem cand hne
      rcases Finset.mem_image.mp hmem with ⟨B, hBf, hBd⟩
      rcases Finset.mem_filter.mp hBf with ⟨hBA, hjB⟩
      exact ⟨B, hBA, hjB, hBd⟩
  · exact absurd (hcand_iff.mp hne) hex
  · exact absurd (hcand_iff.mpr hex) hne
  · rfl

/-- The $j$-th dual tensor weight $s_j(\mathcal{C}) = t_j^{\overline{\mathcal{A}}}(\mathcal{C})$. -/
noncomputable def dualTensorWeight {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) : ℕ :=
  tensorWeight (dualAnticodeFamily A) C j

theorem dualTensorWeight_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    dualTensorWeight A C j = tensorWeight (dualAnticodeFamily A) C j := by rfl

/-- Integer-indexed rational Gaussian $q$-binomial coefficient $\begin{bmatrix} a \\ b
\end{bmatrix}_q$: zero for $b < 0$, one for $b = 0$, and $\prod_{i=0}^{b-1} \frac{q^{a-i}-1}
{q^{i+1}-1}$ for $b > 0$. -/
def intQBinom (q : ℚ) (a b : ℤ) : ℚ :=
  if b < 0 then 0
  else ∏ i ∈ Finset.range b.toNat, (q ^ (a - (i : ℤ)) - 1) / (q ^ ((i : ℤ) + 1) - 1)

theorem intQBinom_def (q : ℚ) (a b : ℤ) :
    intQBinom q a b =
      if b < 0 then 0
      else ∏ i ∈ Finset.range b.toNat, (q ^ (a - (i : ℤ)) - 1) / (q ^ ((i : ℤ) + 1) - 1) := by
  rfl

@[simp]
theorem intQBinom_of_neg (q : ℚ) (a : ℤ) {b : ℤ} (hb : b < 0) :
    intQBinom q a b = 0 := by
  simp [intQBinom, hb]

@[simp]
theorem intQBinom_zero_right (q : ℚ) (a : ℤ) :
    intQBinom q a 0 = 1 := by
  simp [intQBinom]

/-- Per-anticode $j$-th binomial moment $B_A^{(j)}(\mathcal{C}) = \begin{bmatrix}
\dim(\mathcal{C} \cap A) \\ j \end{bmatrix}_q$. -/
noncomputable def binomMomentAt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C A : TensorCode Fq dims) (j : ℕ) : ℚ :=
  (qBinom (Fintype.card Fq) (Module.finrank Fq ↥(C ⊓ A)) j : ℚ)

theorem binomMomentAt_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C A : TensorCode Fq dims) (j : ℕ) :
    binomMomentAt C A j =
      (qBinom (Fintype.card Fq) (Module.finrank Fq ↥(C ⊓ A)) j : ℚ) := by rfl

@[simp]
theorem binomMomentAt_apply {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C A : TensorCode Fq dims) (j : ℕ) :
    binomMomentAt C A j =
      (qBinom (Fintype.card Fq) (Module.finrank Fq ↥(C ⊓ A)) j : ℚ) := by rfl

/-- The $(a, j)$-th tensor binomial moment $B_a^{(j)}(\mathcal{C}) = \sum_{A \in \mathcal{A}_a}
B_A^{(j)}(\mathcal{C})$. -/
noncomputable def binomMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) : ℚ :=
  ∑ B ∈ anticodesOfDim A a, binomMomentAt C B j

theorem binomMoment_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) :
    binomMoment A C j a = ∑ B ∈ anticodesOfDim A a, binomMomentAt C B j := by rfl

/-- The $(a, j)$-th dual tensor binomial moment $\overline{B}_a^{(j)}(\mathcal{C})$. -/
noncomputable def dualBinomMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) : ℚ :=
  binomMoment (dualAnticodeFamily A) C j a

theorem dualBinomMoment_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) :
    dualBinomMoment A C j a = binomMoment (dualAnticodeFamily A) C j a := by rfl

/-- Per-anticode $j$-th weight count $W_B^{(j)}(\mathcal{C}) = |\{\mathcal{D} \le \mathcal{C} \cap
B : \dim \mathcal{D} = j \text{ and } (\mathcal{D} \le B' \le B, B' \in \mathcal{A} \Rightarrow
B' = B)\}|$. -/
noncomputable def weightDistAt {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C B : TensorCode Fq dims) (j : ℕ) : ℚ :=
  ({ D : TensorCode Fq dims | D ≤ C ⊓ B ∧ Module.finrank Fq ↥D = j ∧
    ∀ B' ∈ A, D ≤ B' → B' ≤ B → B' = B }.ncard : ℚ)

theorem weightDistAt_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C B : TensorCode Fq dims) (j : ℕ) :
    weightDistAt A C B j =
      ({ D : TensorCode Fq dims | D ≤ C ⊓ B ∧ Module.finrank Fq ↥D = j ∧
        ∀ B' ∈ A, D ≤ B' → B' ≤ B → B' = B }.ncard : ℚ) := by rfl

/-- The $(a, j)$-th tensor weight distribution entry $W_a^{(j)}(\mathcal{C}) =
\sum_{B \in \mathcal{A}_a} W_B^{(j)}(\mathcal{C})$. -/
noncomputable def weightDist {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) : ℚ :=
  ∑ B ∈ anticodesOfDim A a, weightDistAt A C B j

theorem weightDist_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) :
    weightDist A C j a = ∑ B ∈ anticodesOfDim A a, weightDistAt A C B j := by rfl

/-- The $(a, j)$-th dual tensor weight distribution entry $\overline{W}_a^{(j)}(\mathcal{C})$. -/
noncomputable def dualWeightDist {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) : ℚ :=
  weightDist (dualAnticodeFamily A) C j a

theorem dualWeightDist_def {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j a : ℕ) :
    dualWeightDist A C j a = weightDist (dualAnticodeFamily A) C j a := by rfl

/-- Bivariate $j$-th tensor weight enumerator $\mathcal{W}_{\mathcal{C}}^{(j)}(X, Y) =
\sum_{a=0}^n W_a^{(j)}(\mathcal{C}) X^{n-a} Y^a \in \mathbb{Q}[X, Y]$ (with $X = X_0, Y = X_1$). -/
noncomputable def weightEnumerator {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ a ∈ Finset.range (totalDim dims + 1),
    MvPolynomial.C (weightDist A C j a) *
      MvPolynomial.X 0 ^ (totalDim dims - a) * MvPolynomial.X 1 ^ a

theorem weightEnumerator_def {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    weightEnumerator A C j =
      ∑ a ∈ Finset.range (totalDim dims + 1),
        MvPolynomial.C (weightDist A C j a) *
          MvPolynomial.X 0 ^ (totalDim dims - a) * MvPolynomial.X 1 ^ a := by rfl

/-- Bivariate $j$-th dual tensor weight enumerator $\overline{\mathcal{W}}_{\mathcal{C}}^{(j)}
(X, Y)$. -/
noncomputable def dualWeightEnumerator {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    MvPolynomial (Fin 2) ℚ :=
  weightEnumerator (dualAnticodeFamily A) C j

theorem dualWeightEnumerator_def {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    dualWeightEnumerator A C j = weightEnumerator (dualAnticodeFamily A) C j := by rfl

/-- A tensor code $\mathcal{C}$ is $j$-tensor binomial moment determined ($j$-TBMD) with respect
to $\mathcal{A}$ if $n - s_1(\mathcal{C}^\perp) - t_j(\mathcal{C}) < 0$ in $\mathbb{Z}$. -/
def IsJTBMD {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) : Prop :=
  (totalDim dims : ℤ) - (dualTensorWeight A (dualCode C) 1 : ℤ) - (tensorWeight A C j : ℤ) < 0

@[simp]
theorem isJTBMD_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {C : TensorCode Fq dims} {j : ℕ} :
    IsJTBMD A C j ↔
      (totalDim dims : ℤ) - (dualTensorWeight A (dualCode C) 1 : ℤ) -
        (tensorWeight A C j : ℤ) < 0 := by rfl

/-- A tensor code $\mathcal{C}$ is minimally $j$-TBMD if $j \in [k]$ is $j$-TBMD and no smaller
$p \in [k]$ is $p$-TBMD. -/
def IsMinimallyJTBMD {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ Module.finrank Fq ↥C ∧ IsJTBMD A C j ∧
    ∀ p : ℕ, 1 ≤ p → p < j → ¬IsJTBMD A C p

@[simp]
theorem isMinimallyJTBMD_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {C : TensorCode Fq dims} {j : ℕ} :
    IsMinimallyJTBMD A C j ↔
      1 ≤ j ∧ j ≤ Module.finrank Fq ↥C ∧ IsJTBMD A C j ∧
        ∀ p : ℕ, 1 ≤ p → p < j → ¬IsJTBMD A C p := by rfl

/-! ### Wei Duality Sets and $j$-TMRD Codes (`sec:TMRD`) -/

/-- Ravagnani tensor weight shorthand $t_j^{\mathrm{R}}(\mathcal{C})$. -/
noncomputable def ravagnaniWeight {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) : ℕ :=
  tensorWeight (ravagnaniAnticodes Fq dims) C j

theorem ravagnaniWeight_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) :
    ravagnaniWeight C j = tensorWeight (ravagnaniAnticodes Fq dims) C j := by rfl

/-- Dual Wei-type index set $S_p(\mathcal{C}^\perp) = \{\frac{n_1}{n}
t_{p + i \frac{n}{n_1}}^{\mathrm{R}}(\mathcal{C}^\perp) : i \in \mathbb{Z},\;
1 \le p + i \frac{n}{n_1} \le \dim \mathcal{C}^\perp\}$ (with $\dim \mathcal{C}^\perp = n - k$). -/
noncomputable def weiDualSet {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (p : ℤ) : Set ℕ :=
  { s : ℕ | ∃ i : ℤ,
    let idx : ℤ := p + i * (ravagnaniStep dims : ℤ)
    1 ≤ idx ∧ idx ≤ (Module.finrank Fq ↥(dualCode C) : ℤ) ∧
      ravagnaniWeight (dualCode C) idx.toNat / ravagnaniStep dims = s }

theorem weiDualSet_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (p : ℤ) :
    weiDualSet C p =
      { s : ℕ | ∃ i : ℤ,
        1 ≤ p + i * (ravagnaniStep dims : ℤ) ∧
        p + i * (ravagnaniStep dims : ℤ) ≤ (Module.finrank Fq ↥(dualCode C) : ℤ) ∧
        ravagnaniWeight (dualCode C) (p + i * (ravagnaniStep dims : ℤ)).toNat /
          ravagnaniStep dims = s } := by rfl

/-- Primal complementary Wei-type index set $\overline{S}_q(\mathcal{C}) = \{n_1 + 1 -
\frac{n_1}{n} t_{q + i \frac{n}{n_1}}^{\mathrm{R}}(\mathcal{C}) : i \in \mathbb{Z},\;
1 \le q + i \frac{n}{n_1} \le \dim \mathcal{C}\}$. -/
noncomputable def weiPrimalBarSet {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (qIdx : ℤ) : Set ℕ :=
  { s : ℕ | ∃ i : ℤ,
    let idx : ℤ := qIdx + i * (ravagnaniStep dims : ℤ)
    1 ≤ idx ∧ idx ≤ (Module.finrank Fq ↥C : ℤ) ∧
      firstDim dims + 1 - ravagnaniWeight C idx.toNat / ravagnaniStep dims = s }

theorem weiPrimalBarSet_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (qIdx : ℤ) :
    weiPrimalBarSet C qIdx =
      { s : ℕ | ∃ i : ℤ,
        1 ≤ qIdx + i * (ravagnaniStep dims : ℤ) ∧
        qIdx + i * (ravagnaniStep dims : ℤ) ≤ (Module.finrank Fq ↥C : ℤ) ∧
        firstDim dims + 1 - ravagnaniWeight C (qIdx + i * (ravagnaniStep dims : ℤ)).toNat /
          ravagnaniStep dims = s } := by rfl

/-- A tensor code $\mathcal{C}$ is $j$-tensor maximum rank distance ($j$-TMRD) with respect to
$\mathcal{A}^{\mathrm{R}}$ if $t_j^{\mathrm{R}}(\mathcal{C}) = n - \frac{n}{n_1} \lfloor
\frac{n_1}{n}(k - j)\rfloor$ in $\mathbb{Z}$. -/
def IsJTMRD {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j : ℕ) : Prop :=
  (ravagnaniWeight C j : ℤ) =
    (totalDim dims : ℤ) -
      (ravagnaniStep dims : ℤ) *
        Int.ediv ((Module.finrank Fq ↥C : ℤ) - (j : ℤ)) (ravagnaniStep dims : ℤ)

@[simp]
theorem isJTMRD_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    {C : TensorCode Fq dims} {j : ℕ} :
    IsJTMRD C j ↔
      (ravagnaniWeight C j : ℤ) =
        (totalDim dims : ℤ) -
          (ravagnaniStep dims : ℤ) *
            Int.ediv ((Module.finrank Fq ↥C : ℤ) - (j : ℤ)) (ravagnaniStep dims : ℤ) := by rfl

end Papers.arxiv_2212_06249

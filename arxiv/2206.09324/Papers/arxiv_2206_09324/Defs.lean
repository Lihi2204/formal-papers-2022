module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Choi matrices revisited",
   arXiv:2206.09324 (v1), https://arxiv.org/abs/2206.09324, DOI:
   https://doi.org/10.1063/5.0107646. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalPermutation

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Core Definitions for Generalized and Paulsen–Shultz Choi Matrices

Core definitions and definitional equations for `arXiv:2206.09324v1` (*Choi matrices revisited*,
S.-H. Kye):
1. Block-matrix tensor products `tensorProd` and rank-one ket-bra operators `ketBra`.
2. Block positivity `IsBlockPositive`, unbundled complete positivity `IsCompletelyPositive`,
   right-conjugation maps `adMap`, generalized Choi matrices `genChoi`, Paulsen–Shultz seed and
   Choi matrices `basisSigma`/`basisChoi`, `SatisfiesChoiCorrespondence`, and `IsCompleteOrderIso`.
3. Trace-transpose bilinear pairings `matrixPairing` and `mapPairing`, transpose-dual map
   `transposeDual`, and dual cone `dualCone`.
4. Paulsen–Shultz basis operators `stdUnitsBasis`, `paulsenShultzC`, `paulsenShultzMatrix`,
   `paulsenShultzCT`, and `paulsenShultzM`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix
open CStarMatrix

namespace Papers.arxiv_2206_09324

section CoreOps
variable {n m : Type*}

/-- Block-matrix tensor product $X \otimes Y \in M_n(M_m(\mathbb{C}))$ with $(i, j)$-block
$X_{ij} Y$. -/
@[nolint defsWithUnderscore]
def tensorProd (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) :
    CStarMatrix n n (CStarMatrix m m ℂ) :=
  ofMatrix fun i j ↦ X i j • Y

/-- Explicit block formula for `tensorProd`. -/
theorem tensorProd_def (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ) :
    tensorProd X Y = ofMatrix fun i j ↦ X i j • Y := by rfl

@[simp, grind =] theorem tensorProd_apply (X : CStarMatrix n n ℂ) (Y : CStarMatrix m m ℂ)
    (i j : n) : tensorProd X Y i j = X i j • Y := by rfl

/-- Rank-one ket-bra operator $|\xi\rangle\langle\eta| \in M_n(\mathbb{C})$ with $(i, j)$-entry
$\xi_i \overline{\eta_j}$. -/
@[nolint defsWithUnderscore]
def ketBra (ξ η : n → ℂ) : CStarMatrix n n ℂ := ofMatrix (Matrix.vecMulVec ξ (star η))

/-- Explicit outer-product formula for `ketBra`. -/
theorem ketBra_def (ξ η : n → ℂ) : ketBra ξ η = ofMatrix (Matrix.vecMulVec ξ (star η)) := by rfl

@[simp, grind =] theorem ketBra_apply (ξ η : n → ℂ) (i j : n) :
    ketBra ξ η i j = ξ i * star (η j) := by rfl

/-- Block positivity of $C \in M_n(M_m(\mathbb{C}))$: all separable quadratic forms
$\langle \xi \otimes \eta, C (\xi \otimes \eta) \rangle$ are nonnegative. -/
@[nolint defsWithUnderscore]
def IsBlockPositive [Fintype n] [Fintype m]
    (C : CStarMatrix n n (CStarMatrix m m ℂ)) : Prop :=
  ∀ (ξ : n → ℂ) (η : m → ℂ),
    0 ≤ ∑ i : n, ∑ j : n, ∑ k : m, ∑ l : m, star (ξ i * η k) * C i j k l * (ξ j * η l)

/-- Explicit definition of `IsBlockPositive`. -/
theorem isBlockPositive_def [Fintype n] [Fintype m]
    (C : CStarMatrix n n (CStarMatrix m m ℂ)) :
    IsBlockPositive C =
      (∀ (ξ : n → ℂ) (η : m → ℂ),
        0 ≤ ∑ i : n, ∑ j : n, ∑ k : m, ∑ l : m,
          star (ξ i * η k) * C i j k l * (ξ j * η l)) := by rfl

@[simp, grind =] theorem isBlockPositive_iff [Fintype n] [Fintype m]
    (C : CStarMatrix n n (CStarMatrix m m ℂ)) :
    IsBlockPositive C ↔
      ∀ (ξ : n → ℂ) (η : m → ℂ),
        0 ≤ ∑ i : n, ∑ j : n, ∑ k : m, ∑ l : m,
          star (ξ i * η k) * C i j k l * (ξ j * η l) := by rfl

/-- Predicate asserting that $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ is completely positive,
i.e., lifts to `CStarMatrix n n ℂ →CP CStarMatrix m m ℂ`. -/
@[nolint defsWithUnderscore]
def IsCompletelyPositive [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : Prop :=
  ∃ ψ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ, ψ.toLinearMap = φ

/-- Explicit definition of `IsCompletelyPositive`. -/
theorem isCompletelyPositive_def [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ =
      (∃ ψ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ, ψ.toLinearMap = φ) := by rfl

@[grind =] theorem isCompletelyPositive_iff [Fintype n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ ↔
      ∃ ψ : CStarMatrix n n ℂ →CP CStarMatrix m m ℂ, ψ.toLinearMap = φ := by rfl

/-- Right-conjugation linear map $\mathrm{Ad}_s : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ sending
$x \mapsto s^* x s$. -/
@[nolint defsWithUnderscore]
def adMap [Fintype n] (s : CStarMatrix n n ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
  krausLinearMap (fun _ : Unit ↦ s)

/-- Explicit definition of `adMap` as a single-Kraus linear map. -/
theorem adMap_def [Fintype n] (s : CStarMatrix n n ℂ) :
    adMap s = krausLinearMap (fun _ : Unit ↦ s) := by rfl

@[simp, grind =] theorem adMap_apply [Fintype n] (s x : CStarMatrix n n ℂ) :
    adMap s x = star s * x * s := by rw [adMap_def, krausLinearMap_apply, Fintype.sum_unique]; rfl

/-- Generalized Choi matrix $C^S_\varphi = (\mathrm{id}_n \otimes \varphi)(S) \in
M_n(M_m(\mathbb{C}))$ associated to $S \in M_n(M_n(\mathbb{C}))$. -/
@[nolint defsWithUnderscore]
def genChoi (S : CStarMatrix n n (CStarMatrix n n ℂ))
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : CStarMatrix n n (CStarMatrix m m ℂ) :=
  S.map φ

/-- Explicit definition of `genChoi` as blockwise `.map φ`. -/
theorem genChoi_def (S : CStarMatrix n n (CStarMatrix n n ℂ))
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : genChoi S φ = S.map φ := by rfl

@[simp, grind =] theorem genChoi_apply (S : CStarMatrix n n (CStarMatrix n n ℂ))
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (i j : n) :
    genChoi S φ i j = φ (S i j) := by rfl

/-- Seed matrix $\Sigma_{\mathcal{B}} = \sum_{p \in n \times n} B_p \otimes B_p \in
M_n(M_n(\mathbb{C}))$ associated to an $(n \times n)$-indexed family $\mathcal{B}$. -/
@[nolint defsWithUnderscore]
def basisSigma [Fintype n] (B : (n × n) → CStarMatrix n n ℂ) :
    CStarMatrix n n (CStarMatrix n n ℂ) :=
  ∑ p : n × n, tensorProd (B p) (B p)

/-- Explicit sum formula for `basisSigma`. -/
theorem basisSigma_def [Fintype n] (B : (n × n) → CStarMatrix n n ℂ) :
    basisSigma B = ∑ p : n × n, tensorProd (B p) (B p) := by rfl

/-- Paulsen–Shultz generalized Choi matrix $C^{\mathcal{B}}_\varphi = \sum_{p \in n \times n}
B_p \otimes \varphi(B_p) \in M_n(M_m(\mathbb{C}))$. -/
@[nolint defsWithUnderscore]
def basisChoi [Fintype n] (B : (n × n) → CStarMatrix n n ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : CStarMatrix n n (CStarMatrix m m ℂ) :=
  ∑ p : n × n, tensorProd (B p) (φ (B p))

/-- Explicit sum formula for `basisChoi`. -/
theorem basisChoi_def [Fintype n] (B : (n × n) → CStarMatrix n n ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    basisChoi B φ = ∑ p : n × n, tensorProd (B p) (φ (B p)) := by rfl

/-- Predicate asserting that $S \in M_n(M_n(\mathbb{C}))$ satisfies the Choi correspondence: for
every $m \ge 1$ and $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$, $\varphi \in \mathbb{CP} \iff
0 \le C^S_\varphi$. -/
@[nolint defsWithUnderscore]
def SatisfiesChoiCorrespondence [Fintype n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) : Prop :=
  ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
    IsCompletelyPositive φ ↔ 0 ≤ genChoi S φ

/-- Explicit definition of `SatisfiesChoiCorrespondence`. -/
theorem satisfiesChoiCorrespondence_def [Fintype n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    SatisfiesChoiCorrespondence S =
      (∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ genChoi S φ) := by rfl

@[simp, grind =] theorem satisfiesChoiCorrespondence_iff [Fintype n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    SatisfiesChoiCorrespondence S ↔
      ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ genChoi S φ := by rfl

/-- Predicate asserting that $\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is a complete order
isomorphism: a linear bijection with both $\sigma$ and $\sigma^{-1}$ completely positive. -/
@[nolint defsWithUnderscore]
def IsCompleteOrderIso [Fintype n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∃ e : CStarMatrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ,
    e.toLinearMap = σ ∧ IsCompletelyPositive e.toLinearMap ∧
      IsCompletelyPositive e.symm.toLinearMap

/-- Explicit definition of `IsCompleteOrderIso`. -/
theorem isCompleteOrderIso_def [Fintype n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompleteOrderIso σ =
      (∃ e : CStarMatrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ,
        e.toLinearMap = σ ∧ IsCompletelyPositive e.toLinearMap ∧
          IsCompletelyPositive e.symm.toLinearMap) := by rfl

@[simp, grind =] theorem isCompleteOrderIso_iff [Fintype n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompleteOrderIso σ ↔
      ∃ e : CStarMatrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ,
        e.toLinearMap = σ ∧ IsCompletelyPositive e.toLinearMap ∧
          IsCompletelyPositive e.symm.toLinearMap := by rfl
end CoreOps

section PairingAndPaulsenShultz
variable {k n m : Type*} [Fintype k] [Fintype n]

/-- Symmetric $\mathbb{C}$-bilinear matrix pairing $\langle X, Y \rangle =
\mathrm{Tr}(X Y^{\mathsf{T}})$ on $M_k(\mathbb{C})$. -/
@[nolint defsWithUnderscore]
def matrixPairing (X Y : CStarMatrix k k ℂ) : ℂ :=
  (ofMatrix.symm X * (ofMatrix.symm Y).transpose).trace

/-- Explicit trace-transpose formula for `matrixPairing`. -/
theorem matrixPairing_def (X Y : CStarMatrix k k ℂ) :
    matrixPairing X Y = (ofMatrix.symm X * (ofMatrix.symm Y).transpose).trace := by rfl

/-- Entrywise sum formula $\langle X, Y \rangle = \sum_{i, j} X_{ij} Y_{ij}$. -/
theorem matrixPairing_eq_sum (X Y : CStarMatrix k k ℂ) :
    matrixPairing X Y = ∑ i : k, ∑ j : k, X i j * Y i j := by
  simp [matrixPairing_def, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Bilinear pairing $\langle \varphi, \psi \rangle = \langle C_\varphi, C_\psi \rangle$ on linear
maps $M_n(\mathbb{C}) \to M_m(\mathbb{C})$. -/
@[nolint defsWithUnderscore]
def mapPairing [DecidableEq n] [Fintype m]
    (φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) : ℂ :=
  matrixPairing (blockNonUnitalStarAlgEquiv (choiMatrix φ))
    (blockNonUnitalStarAlgEquiv (choiMatrix ψ))

/-- Explicit Choi-matrix formula for `mapPairing`. -/
theorem mapPairing_def [DecidableEq n] [Fintype m]
    (φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    mapPairing φ ψ =
      matrixPairing (blockNonUnitalStarAlgEquiv (choiMatrix φ))
        (blockNonUnitalStarAlgEquiv (choiMatrix ψ)) := by rfl

/-- Transpose-dual linear map $\varphi^* : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ characterized by
$\langle \varphi^*(x), y \rangle = \langle x, \varphi(y) \rangle$. -/
@[nolint defsWithUnderscore]
def transposeDual [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun x := ∑ i : n, ∑ j : n, matrixPairing x (φ (stdBasis i j)) • stdBasis i j
  map_add' _ _ := by
    simp [matrixPairing_eq_sum, add_mul, Finset.sum_add_distrib, add_smul]
  map_smul' _ _ := by
    simp [matrixPairing_eq_sum, mul_assoc, Finset.mul_sum, smul_smul, Finset.smul_sum]

/-- Explicit matrix-unit expansion of `transposeDual`. -/
theorem transposeDual_def [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (x : CStarMatrix m m ℂ) :
    transposeDual φ x =
      ∑ i : n, ∑ j : n, matrixPairing x (φ (stdBasis i j)) • stdBasis i j := by rfl

@[simp, grind =] theorem transposeDual_apply_entry [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (x : CStarMatrix m m ℂ) (i j : n) :
    transposeDual φ x i j = matrixPairing x (φ (stdBasis i j)) := by
  simp only [transposeDual_def, CStarMatrix.sum_apply, CStarMatrix.smul_apply, stdBasis_apply,
    smul_eq_mul]
  rw [Fintype.sum_eq_single i fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha]]
  rw [Fintype.sum_eq_single j fun b hb ↦ by simp [hb]]; simp

/-- Dual cone $K^\circ = \{ \varphi \mid \forall \psi \in K,\, 0 \le \langle \varphi, \psi \rangle
\}$ with respect to `mapPairing`. -/
@[nolint defsWithUnderscore]
def dualCone [DecidableEq n] [Fintype m]
    (K : Set (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)) :
    Set (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :=
  {φ | ∀ ψ ∈ K, 0 ≤ mapPairing φ ψ}

/-- Explicit set-comprehension formula for `dualCone`. -/
theorem dualCone_def [DecidableEq n] [Fintype m]
    (K : Set (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)) :
    dualCone K = {φ | ∀ ψ ∈ K, 0 ≤ mapPairing φ ψ} := by rfl

@[simp, grind =] theorem mem_dualCone_iff [DecidableEq n] [Fintype m]
    {K : Set (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)}
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ} :
    φ ∈ dualCone K ↔ ∀ ψ ∈ K, 0 ≤ mapPairing φ ψ := by rfl
end PairingAndPaulsenShultz

section PaulsenShultzDefs

/-- Canonical basis of $M_n(\mathbb{C})$ indexed by $n \times n$ consisting of the standard matrix
units $p \mapsto E_{p_1, p_2}$. -/
@[nolint defsWithUnderscore]
def stdUnitsBasis (n : Type*) [Fintype n] :
    Module.Basis (n × n) ℂ (CStarMatrix n n ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun M p ↦ M p.1 p.2, invFun := fun w ↦ ofMatrix fun i j ↦ w (i, j),
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Explicit `ofEquivFun` definition of `stdUnitsBasis`. -/
theorem stdUnitsBasis_def (n : Type*) [Fintype n] :
    stdUnitsBasis n =
      Module.Basis.ofEquivFun
        { toFun := fun M p ↦ M p.1 p.2, invFun := fun w ↦ ofMatrix fun i j ↦ w (i, j),
          left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl
end PaulsenShultzDefs

section PaulsenShultzFamily
variable {n : Type*} [Fintype n]

@[simp, grind =] theorem stdUnitsBasis_apply [DecidableEq n] (p : n × n) :
    stdUnitsBasis n p = stdBasis p.1 p.2 := by
  ext i j; rw [stdUnitsBasis_def, Module.Basis.coe_ofEquivFun, stdBasis_apply]
  change Pi.single (M := fun _ ↦ ℂ) p 1 (i, j) = if p.1 = i ∧ p.2 = j then 1 else 0
  by_cases hp : (i, j) = p
  · subst hp; simp
  · have hne : ¬(p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
    simp [Pi.single_eq_of_ne hp, hne]

@[simp, grind =] theorem stdUnitsBasis_repr_apply (M : CStarMatrix n n ℂ) (p : n × n) :
    (stdUnitsBasis n).repr M p = M p.1 p.2 := by
  rw [stdUnitsBasis_def, Module.Basis.ofEquivFun_repr_apply]; rfl

/-- Paulsen–Shultz basis-change map $C_{\mathcal{B}} : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ sending
each matrix unit $E_{ij}$ to $B_{(i, j)}$. -/
@[nolint defsWithUnderscore]
def paulsenShultzC (B : (n × n) → CStarMatrix n n ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
  (stdUnitsBasis n).constr ℂ B

/-- Explicit `Basis.constr` definition of `paulsenShultzC`. -/
theorem paulsenShultzC_def (B : (n × n) → CStarMatrix n n ℂ) :
    paulsenShultzC B = (stdUnitsBasis n).constr ℂ B := by rfl

@[simp, grind =] theorem paulsenShultzC_stdBasis [DecidableEq n]
    (B : (n × n) → CStarMatrix n n ℂ) (i j : n) :
    paulsenShultzC B (stdBasis i j) = B (i, j) := by
  have h : stdBasis i j = stdUnitsBasis n (i, j) := (stdUnitsBasis_apply (i, j)).symm
  rw [h, paulsenShultzC_def, Module.Basis.constr_basis]

/-- Representing $(n \times n) \times (n \times n)$ matrix $[C_{\mathcal{B}}]$ of `paulsenShultzC B`
with respect to `stdUnitsBasis n`. -/
@[nolint defsWithUnderscore]
def paulsenShultzMatrix [DecidableEq n] (B : (n × n) → CStarMatrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  LinearMap.toMatrix (stdUnitsBasis n) (stdUnitsBasis n) (paulsenShultzC B)

/-- Explicit `LinearMap.toMatrix` definition of `paulsenShultzMatrix`. -/
theorem paulsenShultzMatrix_def [DecidableEq n] (B : (n × n) → CStarMatrix n n ℂ) :
    paulsenShultzMatrix B =
      LinearMap.toMatrix (stdUnitsBasis n) (stdUnitsBasis n) (paulsenShultzC B) := by rfl

@[simp, grind =] theorem paulsenShultzMatrix_apply [DecidableEq n]
    (B : (n × n) → CStarMatrix n n ℂ) (p q : n × n) : paulsenShultzMatrix B p q = B q p.1 p.2 := by
  rw [paulsenShultzMatrix_def, LinearMap.toMatrix_apply, stdUnitsBasis_apply,
    paulsenShultzC_stdBasis, stdUnitsBasis_repr_apply]

/-- Paulsen–Shultz transposed linear map $C_{\mathcal{B}}^T : M_n(\mathbb{C}) \to M_n(\mathbb{C})$
whose matrix in `stdUnitsBasis n` is $[C_{\mathcal{B}}]^{\mathsf{T}}$. -/
@[nolint defsWithUnderscore]
def paulsenShultzCT [DecidableEq n] (B : (n × n) → CStarMatrix n n ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
  Matrix.toLin (stdUnitsBasis n) (stdUnitsBasis n) (paulsenShultzMatrix B).transpose

/-- Explicit `Matrix.toLin` definition of `paulsenShultzCT`. -/
theorem paulsenShultzCT_def [DecidableEq n] (B : (n × n) → CStarMatrix n n ℂ) :
    paulsenShultzCT B =
      Matrix.toLin (stdUnitsBasis n) (stdUnitsBasis n) (paulsenShultzMatrix B).transpose := by rfl

@[simp] theorem toMatrix_paulsenShultzCT [DecidableEq n] (B : (n × n) → CStarMatrix n n ℂ) :
    LinearMap.toMatrix (stdUnitsBasis n) (stdUnitsBasis n) (paulsenShultzCT B) =
      (paulsenShultzMatrix B).transpose := by
  rw [paulsenShultzCT_def, LinearMap.toMatrix_toLin]

@[simp, grind =] theorem paulsenShultzCT_stdBasis [DecidableEq n]
    (B : (n × n) → CStarMatrix n n ℂ) (i j : n) :
    paulsenShultzCT B (stdBasis i j) = ∑ q : n × n, B q i j • stdBasis q.1 q.2 := by
  have h : stdBasis i j = stdUnitsBasis n (i, j) := (stdUnitsBasis_apply (i, j)).symm
  rw [h, paulsenShultzCT_def, Matrix.toLin_self]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Matrix.transpose_apply, paulsenShultzMatrix_apply, stdUnitsBasis_apply]

/-- Paulsen–Shultz operator $M_{\mathcal{B}} = C_{\mathcal{B}} \circ C_{\mathcal{B}}^T :
M_n(\mathbb{C}) \to M_n(\mathbb{C})$ represented in `stdUnitsBasis n` by
$[C_{\mathcal{B}}] [C_{\mathcal{B}}]^{\mathsf{T}}$. -/
@[nolint defsWithUnderscore]
def paulsenShultzM [DecidableEq n] (B : (n × n) → CStarMatrix n n ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
  (paulsenShultzC B).comp (paulsenShultzCT B)

/-- Explicit composition definition of `paulsenShultzM`. -/
theorem paulsenShultzM_def [DecidableEq n] (B : (n × n) → CStarMatrix n n ℂ) :
    paulsenShultzM B = (paulsenShultzC B).comp (paulsenShultzCT B) := by rfl
end PaulsenShultzFamily

end Papers.arxiv_2206_09324

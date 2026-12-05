module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2203_14366.WeightedTutte
public import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.FinCases

/-!
# Tutte Categorification Algebra, Bigraded Dimensions, and Tensor Bidegree Spaces

This module develops the bigraded algebra and dimension infrastructure for Section 7.2 of
`arXiv:2203.14366` under standard Lean axioms (cochain groups, Tutte differentials, cohomology,
bigraded Euler--Poincar\'e, and `\label{Thm:TutteCate}` continue in
`TutteCategorificationHomology`):

1. Rational rank `tutteZRank`, bigraded dimension `bigradedQDim`, weighted bigraded dimension
   `bigradedFQDim`, and finite-sum / direct-sum characterizations.
2. The truncated polynomial rings `TutteAlgA` ($A = \mathbb{Z}[x]/(x^2)$) and `TutteAlgB`
   ($B = \mathbb{Z}[y]/(y^2)$), their canonical bases `tutteAlgABasis` and `tutteAlgBBasis`,
   internal bidegree decompositions `tutteAlgABideg_isInternal` and `tutteAlgBBideg_isInternal`,
   and dimension identities `bigradedQDim_tutteAlgA`, `bigradedQDim_tutteAlgB`.
3. Tensor spaces `TutteTensor κ n` ($A^{\otimes \kappa} \otimes_{\mathbb{Z}} B^{\otimes n}$),
   canonical basis `tutteTensorBasis`, bidegree submodules `tutteTensorBideg`, and
   `bigradedQDim_tutteTensor` ($(1 + x)^m (1 + y)^n$).

## Main declarations
- `tutteZRank`, `tutteZRank_eq_finrank`, `tutteZRank_directSum`, `bigradedQDim`, `bigradedFQDim`.
- `TutteAlgA`, `TutteAlgB`, `tutteAlgAX`, `tutteAlgBY`, `tutteAlgABasis`, `tutteAlgBBasis`,
  `tutteAlgABideg`, `tutteAlgBBideg`, `tutteAlgABideg_isInternal`, `tutteAlgBBideg_isInternal`,
  `bigradedQDim_tutteAlgA`, `bigradedQDim_tutteAlgB`.
- `TutteTensor`, `tutteTensorBasis`, `tutteTensorEquivFinsupp`, `tuttePairBideg`,
  `tutteTensorBideg`, `tutteTensorBidegEquivFinsupp`, `bigradedQDim_tutteTensor`.

## Source correspondence (`main.tex`)
- `\label{Sec:CateHarmTutte}` (`L2221`--`L2250`): bigraded $\mathbb{Z}$-modules, `TutteAlgA`,
  `TutteAlgB`, `bigradedQDim_tutteAlgA`, `bigradedQDim_tutteAlgB`, and `bigradedQDim_tutteTensor`.

## Formalization notes
None in the bigraded algebra and tensor-space definitions covered by this module; see
`Papers/arxiv-2203.14366/TutteCategorificationHomology.lean` and
`Papers/arxiv-2203.14366/README.md` for `\label{Thm:TutteCate}` (`L2375`, `L2377`).
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph Matroid TensorProduct DirectSum

/-! ### Bigraded $\mathbb{Z}$-modules, $q\mathrm{dim}$, $fq\mathrm{dim}$, and rings $A, B$ -/

section BigradedDim

/-- Rational rank $\dim_{\mathbb{Q}}(M \otimes_{\mathbb{Z}} \mathbb{Q})$ of a $\mathbb{Z}$-module
`M`. -/
noncomputable def tutteZRank (M : Type*) [AddCommGroup M] [Module ℤ M] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ M)

/-- Definitional expansion of `tutteZRank`. -/
theorem tutteZRank_def (M : Type*) [AddCommGroup M] [Module ℤ M] :
    tutteZRank M = Module.finrank ℚ (TensorProduct ℤ ℚ M) := by rfl

/-- Base-change invariance: `tutteZRank M = Module.finrank ℤ M`. -/
theorem tutteZRank_eq_finrank (M : Type*) [AddCommGroup M] [Module ℤ M] :
    tutteZRank M = Module.finrank ℤ M :=
  (TensorProduct.isBaseChange ℤ M ℚ).finrank_eq

/-- Linear-equivalence invariance of `tutteZRank`. -/
theorem tutteZRank_congr {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (e : M ≃ₗ[ℤ] N) : tutteZRank M = tutteZRank N := by
  rw [tutteZRank_eq_finrank, tutteZRank_eq_finrank, e.finrank_eq]

/-- Additive-equivalence invariance of `tutteZRank`. -/
theorem tutteZRank_congr_addEquiv {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (e : M ≃+ N) : tutteZRank M = tutteZRank N :=
  tutteZRank_congr (@AddEquiv.toIntLinearEquiv M N _ _ _ _ e)

/-- Rational rank of a finitely supported `ℤ`-module `γ →₀ ℤ` over a finite index type `γ`. -/
@[simp] theorem tutteZRank_finsupp (γ : Type*) [Fintype γ] :
    tutteZRank (γ →₀ ℤ) = Fintype.card γ := by
  rw [tutteZRank_eq_finrank, (Finsupp.linearEquivFunOnFinite ℤ ℤ γ).finrank_eq,
    Module.finrank_pi_fintype, sum_const, card_univ, Module.finrank_self, smul_eq_mul, mul_one]

/-- Rational rank of a `Subsingleton` `ℤ`-module is `0`. -/
theorem tutteZRank_eq_zero_of_subsingleton (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Subsingleton M] : tutteZRank M = 0 := by
  rw [tutteZRank_eq_finrank, Module.finrank_zero_of_subsingleton]

private def addHomIntLinearTutte {A B : Type*} [AddCommGroup A] [instA : Module ℤ A]
    [AddCommGroup B] [instB : Module ℤ B] (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    rcases Subsingleton.elim instA (AddCommGroup.toIntModule A) with rfl
    rcases Subsingleton.elim instB (AddCommGroup.toIntModule B) with rfl
    exact map_zsmul f c x

@[simp] private lemma addHomIntLinearTutte_apply {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (f : A →+ B) (x : A) :
    addHomIntLinearTutte f x = f x := rfl

private lemma finite_tensorProduct_rat_tutte (M : Type*) [AddCommGroup M] [instM : Module ℤ M]
    [Module.Finite ℤ M] : Module.Finite ℚ (TensorProduct ℤ ℚ M) := by
  classical
  rcases Subsingleton.elim instM (AddCommGroup.toIntModule M) with rfl
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  refine Module.finite_def.mpr ?_
  refine ⟨Finset.univ.image (fun i : Fin n ↦ (1 : ℚ) ⊗ₜ[ℤ] s i), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    have hm : m ∈ Submodule.span ℤ (Set.range s) := hs ▸ Submodule.mem_top
    have h1 : (1 : ℚ) ⊗ₜ[ℤ] m ∈
        Submodule.span ℚ (Set.range fun i : Fin n ↦ (1 : ℚ) ⊗ₜ[ℤ] s i) := by
      induction hm using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp [zero_mem]
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
      | smul c a _ ha =>
        rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ c ((1 : ℚ) ⊗ₜ[ℤ] a)]
        exact Submodule.smul_mem _ _ ha
    have hqm : q ⊗ₜ[ℤ] m = q • ((1 : ℚ) ⊗ₜ[ℤ] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hqm]
    exact Submodule.smul_mem _ _ h1
  | add x y hx hy => exact add_mem hx hy

private noncomputable def tensorPiEquivPiTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] :
    TensorProduct ℤ ℚ (Π i, M i) ≃ₗ[ℚ] Π i, TensorProduct ℤ ℚ (M i) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
      (addHomIntLinearTutte (LinearMap.proj (R := ℤ) i).toAddMonoidHom))
    (∑ i : ι, (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
      (addHomIntLinearTutte (LinearMap.single ℤ M i).toAddMonoidHom)).comp
        (LinearMap.proj (R := ℚ) i))
    (by
      refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply,
        LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single i]
      · induction x i using TensorProduct.inductionOn with
        | tmul q m =>
          simp [TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.single_apply]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
      · intro j _ hji
        induction x j using TensorProduct.inductionOn with
        | tmul q m =>
          simp [TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.single_apply, hji.symm]
        | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      · intro hi; exact absurd (mem_univ i) hi)
    (by
      refine LinearMap.ext fun z ↦ ?_
      induction z using TensorProduct.inductionOn with
      | tmul q f =>
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
          LinearMap.id_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
          addHomIntLinearTutte_apply, LinearMap.toAddMonoidHom_coe, LinearMap.proj_apply,
          LinearMap.single_apply]
        rw [← TensorProduct.tmul_sum]
        congr 1
        ext j
        simp [Finset.sum_apply]
      | add a b ha hb =>
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.id_apply, map_add]
          at ha hb ⊢
        rw [ha, hb])

/-- Rational rank of a finite direct sum of finitely generated `ℤ`-modules is the sum of ranks. -/
theorem tutteZRank_directSum {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] [∀ i, Module.Finite ℤ (M i)] :
    tutteZRank (⨁ i, M i) = ∑ i, tutteZRank (M i) := by
  classical
  let e : (⨁ i, M i) ≃+ (Π i, M i) :=
    { toEquiv := DFinsupp.equivFunOnFintype, map_add' := fun _ _ ↦ rfl }
  rw [show tutteZRank (⨁ i, M i) = tutteZRank (Π i, M i) from
    @tutteZRank_congr_addEquiv (⨁ i, M i) (Π i, M i) _ (AddCommGroup.toIntModule _) _
      (AddCommGroup.toIntModule _) e]
  have h1 : TensorProduct ℤ ℚ (Π i, M i) ≃ₗ[ℚ] Π i, TensorProduct ℤ ℚ (M i) :=
    tensorPiEquivPiTensor M
  have hfin : ∀ i, Module.Finite ℚ (TensorProduct ℤ ℚ (M i)) := fun i ↦
    finite_tensorProduct_rat_tutte (M i)
  rw [tutteZRank_def, h1.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- Bigraded dimension $q\mathrm{dim}(\mathcal{A}) = \sum_{i,j} \mathrm{rank}(A_{i,j}) x^i y^j$ of
a $\mathbb{N} \times \mathbb{N}$-bigraded $\mathbb{Z}$-module. -/
noncomputable def bigradedQDim (M : ℕ × ℕ → Type*) [∀ p, AddCommGroup (M p)]
    [∀ p, Module ℤ (M p)] : MvPolynomial (Fin 2) ℝ :=
  ∑ᶠ p : ℕ × ℕ, MvPolynomial.C (tutteZRank (M p) : ℝ) *
    (MvPolynomial.X 0) ^ p.1 * (MvPolynomial.X 1) ^ p.2

/-- Definitional expansion of `bigradedQDim`. -/
theorem bigradedQDim_def (M : ℕ × ℕ → Type*) [∀ p, AddCommGroup (M p)] [∀ p, Module ℤ (M p)] :
    bigradedQDim M = ∑ᶠ p : ℕ × ℕ, MvPolynomial.C (tutteZRank (M p) : ℝ) *
      (MvPolynomial.X 0) ^ p.1 * (MvPolynomial.X 1) ^ p.2 := by rfl

/-- Reduction of `bigradedQDim` to a finite sum when support is contained in a `Finset`. -/
theorem bigradedQDim_eq_sum {M : ℕ × ℕ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module ℤ (M p)]
    {S : Finset (ℕ × ℕ)} (hS : ∀ p, p ∉ S → tutteZRank (M p) = 0) :
    bigradedQDim M = ∑ p ∈ S, MvPolynomial.C (tutteZRank (M p) : ℝ) *
      (MvPolynomial.X 0) ^ p.1 * (MvPolynomial.X 1) ^ p.2 := by
  rw [bigradedQDim_def]
  refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
  by_contra hpS
  simp [Function.mem_support, hS p hpS] at hp

/-- Weighted bigraded dimension $fq\mathrm{dim}$ of an indexed family of bigraded
$\mathbb{Z}$-modules with scalar weights `w : ι → ℝ`. -/
noncomputable def bigradedFQDim {ι : Type*} [Fintype ι] (M : ι → ℕ × ℕ → Type*)
    [∀ a p, AddCommGroup (M a p)] [∀ a p, Module ℤ (M a p)] (w : ι → ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ᶠ p : ℕ × ℕ, MvPolynomial.C (∑ a : ι, w a * (tutteZRank (M a p) : ℝ)) *
    (MvPolynomial.X 0) ^ p.1 * (MvPolynomial.X 1) ^ p.2

/-- Definitional expansion of `bigradedFQDim`. -/
theorem bigradedFQDim_def {ι : Type*} [Fintype ι] (M : ι → ℕ × ℕ → Type*)
    [∀ a p, AddCommGroup (M a p)] [∀ a p, Module ℤ (M a p)] (w : ι → ℝ) :
    bigradedFQDim M w = ∑ᶠ p : ℕ × ℕ,
      MvPolynomial.C (∑ a : ι, w a * (tutteZRank (M a p) : ℝ)) *
        (MvPolynomial.X 0) ^ p.1 * (MvPolynomial.X 1) ^ p.2 := by rfl

/-- When all components of `M` have rank support inside a common finite set `S`, `bigradedFQDim`
equals the `w`-weighted sum of the component `bigradedQDim`s. -/
theorem bigradedFQDim_eq_sum {ι : Type*} [Fintype ι] (M : ι → ℕ × ℕ → Type*)
    [∀ a p, AddCommGroup (M a p)] [∀ a p, Module ℤ (M a p)] (w : ι → ℝ)
    {S : Finset (ℕ × ℕ)} (hS : ∀ a p, p ∉ S → tutteZRank (M a p) = 0) :
    bigradedFQDim M w = ∑ a : ι, MvPolynomial.C (w a) * bigradedQDim (M a) := by
  rw [bigradedFQDim_def, finsum_eq_sum_of_support_subset (s := S) _ fun p hp ↦ ?_]
  · simp_rw [map_sum, map_mul, sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [bigradedQDim_eq_sum (hS a), mul_sum]
    exact sum_congr rfl fun p _ ↦ by ring
  · by_contra hpS
    have hz : (∑ a : ι, w a * (tutteZRank (M a p) : ℝ)) = 0 :=
      sum_eq_zero fun a _ ↦ by simp [hS a p hpS]
    have hcz : MvPolynomial.C (∑ a : ι, w a * (tutteZRank (M a p) : ℝ)) =
        (0 : MvPolynomial (Fin 2) ℝ) := by rw [hz, map_zero]
    rw [Function.mem_support, hcz, zero_mul, zero_mul] at hp
    exact hp rfl

/-! ### Truncated polynomial rings $A = \mathbb{Z}[x]/(x^2)$ and $B = \mathbb{Z}[y]/(y^2)$ -/

/-- The truncated polynomial ring $A = \mathbb{Z}[x]/(x^2)$ with $\deg x = (1, 0)$. -/
abbrev TutteAlgA : Type := AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℤ)

/-- The truncated polynomial ring $B = \mathbb{Z}[y]/(y^2)$ with $\deg y = (0, 1)$. -/
abbrev TutteAlgB : Type := AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℤ)

/-- Distinguished generator $x \in A = \mathbb{Z}[x]/(x^2)$. -/
noncomputable def tutteAlgAX : TutteAlgA := AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial ℤ)

/-- Distinguished generator $y \in B = \mathbb{Z}[y]/(y^2)$. -/
noncomputable def tutteAlgBY : TutteAlgB := AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial ℤ)

@[simp] theorem tutteAlgAX_sq : tutteAlgAX ^ 2 = 0 := by
  have h := AdjoinRoot.isRoot_root (Polynomial.X ^ 2 : Polynomial ℤ)
  simpa [tutteAlgAX] using h

@[simp] theorem tutteAlgBY_sq : tutteAlgBY ^ 2 = 0 := by
  have h := AdjoinRoot.isRoot_root (Polynomial.X ^ 2 : Polynomial ℤ)
  simpa [tutteAlgBY] using h

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical `ℤ`-basis `{1, x}` of `TutteAlgA` indexed by `Bool` (`false ↦ 1`, `true ↦ x`). -/
noncomputable def tutteAlgABasis : Module.Basis Bool ℤ TutteAlgA :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ℤ) 2)).basis.reindex
    ((finCongr (by simp [AdjoinRoot.powerBasis'_dim])).trans boolEquivFinTwo.symm)

/-- Canonical `ℤ`-basis `{1, y}` of `TutteAlgB` indexed by `Bool` (`false ↦ 1`, `true ↦ y`). -/
noncomputable def tutteAlgBBasis : Module.Basis Bool ℤ TutteAlgB :=
  tutteAlgABasis

@[simp] theorem tutteAlgABasis_false : tutteAlgABasis false = 1 := by
  rw [tutteAlgABasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm]
  simp only [boolEquivFinTwo, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
    finCongr_symm, finCongr_apply, PowerBasis.basis_eq_pow, Fin.val_cast, Fin.val_zero, pow_zero]

@[simp] theorem tutteAlgABasis_true : tutteAlgABasis true = tutteAlgAX := by
  rw [tutteAlgABasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm]
  simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, finCongr_symm,
    finCongr_apply, PowerBasis.basis_eq_pow, Fin.val_cast, Fin.val_one, pow_one,
    AdjoinRoot.powerBasis'_gen, tutteAlgAX]

@[simp] theorem tutteAlgBBasis_false : tutteAlgBBasis false = 1 :=
  tutteAlgABasis_false

@[simp] theorem tutteAlgBBasis_true : tutteAlgBBasis true = tutteAlgBY :=
  tutteAlgABasis_true

private theorem tutteAlgABasis_mul (b₁ b₂ : Bool) :
    tutteAlgABasis b₁ * tutteAlgABasis b₂ =
      if b₁ && b₂ then 0 else tutteAlgABasis (b₁ || b₂) := by
  cases b₁ <;> cases b₂ <;> simp [← sq]

/-- Bidegree-`(i, j)` homogeneous submodule of `TutteAlgA` ($\deg 1 = (0,0)$, $\deg x = (1,0)$). -/
noncomputable def tutteAlgABideg (p : ℕ × ℕ) : Submodule ℤ TutteAlgA :=
  if p = (0, 0) then Submodule.span ℤ {1}
  else if p = (1, 0) then Submodule.span ℤ {tutteAlgAX}
  else ⊥

/-- Bidegree-`(i, j)` homogeneous submodule of `TutteAlgB` ($\deg 1 = (0,0)$, $\deg y = (0,1)$). -/
noncomputable def tutteAlgBBideg (p : ℕ × ℕ) : Submodule ℤ TutteAlgB :=
  if p = (0, 0) then Submodule.span ℤ {1}
  else if p = (0, 1) then Submodule.span ℤ {tutteAlgBY}
  else ⊥

private noncomputable def span_basis_singleton_equiv {M : Type*} [AddCommGroup M] [Module ℤ M]
    {ι : Type*} (B : Module.Basis ι ℤ M) (i : ι) :
    Submodule.span ℤ ({B i} : Set M) ≃+ ℤ where
  toFun x := B.repr x.1 i
  invFun r := ⟨LinearMap.toSpanSingleton ℤ M (B i) r, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
    simp [← hr]
  right_inv r := by simp
  map_add' x y := by simp

/-- `TutteAlgA` is the internal direct sum of its bidegree pieces `tutteAlgABideg`. -/
theorem tutteAlgABideg_isInternal : DirectSum.IsInternal tutteAlgABideg := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro p
    rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨hp, hsup⟩ := Submodule.mem_inf.mp hx
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [tutteAlgABideg, ↓reduceIte, Submodule.mem_span_singleton] at hp
      obtain ⟨r, rfl⟩ := hp
      have hsub : (⨆ q ≠ ((0, 0) : ℕ × ℕ), tutteAlgABideg q) ≤ Submodule.span ℤ {tutteAlgAX} := by
        refine iSup₂_le fun q hq ↦ ?_
        by_cases hq1 : q = (1, 0)
        · subst hq1; simp [tutteAlgABideg]
        · simp [tutteAlgABideg, hq, hq1]
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hsub hsup)
      have hr : r • tutteAlgABasis false + (-s) • tutteAlgABasis true = 0 := by
        simp [hs]
      have h0 := Fintype.linearIndependent_iff.mp tutteAlgABasis.linearIndependent
        (fun b ↦ if b then -s else r) (by simpa [Fintype.sum_bool, add_comm] using hr) false
      simp at h0
      simp [h0]
    · by_cases hp1 : p = (1, 0)
      · subst hp1
        simp only [tutteAlgABideg, Prod.mk.injEq, one_ne_zero, and_true, ↓reduceIte,
          Submodule.mem_span_singleton] at hp
        obtain ⟨r, rfl⟩ := hp
        have hsub : (⨆ q ≠ ((1, 0) : ℕ × ℕ), tutteAlgABideg q) ≤ Submodule.span ℤ {1} := by
          refine iSup₂_le fun q hq ↦ ?_
          by_cases hq0 : q = (0, 0)
          · subst hq0; simp [tutteAlgABideg]
          · simp [tutteAlgABideg, hq, hq0]
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hsub hsup)
        have hr : (-s) • tutteAlgABasis false + r • tutteAlgABasis true = 0 := by
          simp [hs]
        have h0 := Fintype.linearIndependent_iff.mp tutteAlgABasis.linearIndependent
          (fun b ↦ if b then r else -s) (by simpa [Fintype.sum_bool, add_comm] using hr) true
        simp at h0
        simp [h0]
      · simp only [tutteAlgABideg, hp0, ↓reduceIte, hp1, Submodule.mem_bot] at hp
        exact hp ▸ rfl
  · rw [eq_top_iff]
    intro a _
    have ha : a = (tutteAlgABasis.repr a false) • (1 : TutteAlgA) +
        (tutteAlgABasis.repr a true) • tutteAlgAX := by
      have h := tutteAlgABasis.sum_repr a
      rw [Fintype.sum_bool, add_comm] at h
      simpa using h.symm
    rw [ha]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mem_iSup_of_mem (0, 0) ?_
      simp only [tutteAlgABideg, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · refine Submodule.mem_iSup_of_mem (1, 0) ?_
      simp only [tutteAlgABideg, Prod.mk.injEq, one_ne_zero, and_true, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- `TutteAlgB` is the internal direct sum of its bidegree pieces `tutteAlgBBideg`. -/
theorem tutteAlgBBideg_isInternal : DirectSum.IsInternal tutteAlgBBideg := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro p
    rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨hp, hsup⟩ := Submodule.mem_inf.mp hx
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [tutteAlgBBideg, ↓reduceIte, Submodule.mem_span_singleton] at hp
      obtain ⟨r, rfl⟩ := hp
      have hsub : (⨆ q ≠ ((0, 0) : ℕ × ℕ), tutteAlgBBideg q) ≤ Submodule.span ℤ {tutteAlgBY} := by
        refine iSup₂_le fun q hq ↦ ?_
        by_cases hq1 : q = (0, 1)
        · subst hq1; simp [tutteAlgBBideg]
        · simp [tutteAlgBBideg, hq, hq1]
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hsub hsup)
      have hr : r • tutteAlgBBasis false + (-s) • tutteAlgBBasis true = 0 := by
        simp [hs]
      have h0 := Fintype.linearIndependent_iff.mp tutteAlgBBasis.linearIndependent
        (fun b ↦ if b then -s else r) (by simpa [Fintype.sum_bool, add_comm] using hr) false
      simp at h0
      simp [h0]
    · by_cases hp1 : p = (0, 1)
      · subst hp1
        simp only [tutteAlgBBideg, Prod.mk.injEq, one_ne_zero, true_and, ↓reduceIte,
          Submodule.mem_span_singleton] at hp
        obtain ⟨r, rfl⟩ := hp
        have hsub : (⨆ q ≠ ((0, 1) : ℕ × ℕ), tutteAlgBBideg q) ≤ Submodule.span ℤ {1} := by
          refine iSup₂_le fun q hq ↦ ?_
          by_cases hq0 : q = (0, 0)
          · subst hq0; simp [tutteAlgBBideg]
          · simp [tutteAlgBBideg, hq, hq0]
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hsub hsup)
        have hr : (-s) • tutteAlgBBasis false + r • tutteAlgBBasis true = 0 := by
          simp [hs]
        have h0 := Fintype.linearIndependent_iff.mp tutteAlgBBasis.linearIndependent
          (fun b ↦ if b then r else -s) (by simpa [Fintype.sum_bool, add_comm] using hr) true
        simp at h0
        simp [h0]
      · simp only [tutteAlgBBideg, hp0, ↓reduceIte, hp1, Submodule.mem_bot] at hp
        exact hp ▸ rfl
  · rw [eq_top_iff]
    intro b _
    have hb : b = (tutteAlgBBasis.repr b false) • (1 : TutteAlgB) +
        (tutteAlgBBasis.repr b true) • tutteAlgBY := by
      have h := tutteAlgBBasis.sum_repr b
      rw [Fintype.sum_bool, add_comm] at h
      simpa using h.symm
    rw [hb]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mem_iSup_of_mem (0, 0) ?_
      simp only [tutteAlgBBideg, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · refine Submodule.mem_iSup_of_mem (0, 1) ?_
      simp only [tutteAlgBBideg, Prod.mk.injEq, one_ne_zero, true_and, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Bigraded dimension $q\mathrm{dim}(A) = 1 + x$. -/
theorem bigradedQDim_tutteAlgA :
    bigradedQDim (fun p ↦ ↥(tutteAlgABideg p)) = 1 + MvPolynomial.X 0 := by
  have hrank : ∀ p : ℕ × ℕ, tutteZRank ↥(tutteAlgABideg p) =
      if p = (0, 0) ∨ p = (1, 0) then 1 else 0 := fun p ↦ by
    by_cases hp0 : p = (0, 0)
    · subst hp0
      have heq : tutteAlgABideg (0, 0) = Submodule.span ℤ {tutteAlgABasis false} := by
        simp [tutteAlgABideg]
      have he : ↥(tutteAlgABideg (0, 0)) ≃+ ℤ :=
        (LinearEquiv.ofEq _ _ heq).toAddEquiv.trans
          (span_basis_singleton_equiv tutteAlgABasis false)
      rw [tutteZRank_congr_addEquiv he, tutteZRank_eq_finrank, Module.finrank_self]; simp
    · by_cases hp1 : p = (1, 0)
      · subst hp1
        have heq : tutteAlgABideg (1, 0) = Submodule.span ℤ {tutteAlgABasis true} := by
          simp [tutteAlgABideg]
        have he : ↥(tutteAlgABideg (1, 0)) ≃+ ℤ :=
          (LinearEquiv.ofEq _ _ heq).toAddEquiv.trans
            (span_basis_singleton_equiv tutteAlgABasis true)
        rw [tutteZRank_congr_addEquiv he, tutteZRank_eq_finrank, Module.finrank_self]; simp
      · have hbot : tutteAlgABideg p = ⊥ := by simp [tutteAlgABideg, hp0, hp1]
        have : Subsingleton ↥(tutteAlgABideg p) := by rw [hbot]; infer_instance
        rw [tutteZRank_eq_zero_of_subsingleton]; simp [hp0, hp1]
  rw [bigradedQDim_eq_sum (S := {(0, 0), (1, 0)}) fun p hp ↦ by
    rw [hrank]; simp at hp; simp [hp]]
  rw [sum_pair (by decide), hrank (0, 0), hrank (1, 0)]
  simp

/-- Bigraded dimension $q\mathrm{dim}(B) = 1 + y$. -/
theorem bigradedQDim_tutteAlgB :
    bigradedQDim (fun p ↦ ↥(tutteAlgBBideg p)) = 1 + MvPolynomial.X 1 := by
  have hrank : ∀ p : ℕ × ℕ, tutteZRank ↥(tutteAlgBBideg p) =
      if p = (0, 0) ∨ p = (0, 1) then 1 else 0 := fun p ↦ by
    by_cases hp0 : p = (0, 0)
    · subst hp0
      have heq : tutteAlgBBideg (0, 0) = Submodule.span ℤ {tutteAlgBBasis false} := by
        simp [tutteAlgBBideg]
      have he : ↥(tutteAlgBBideg (0, 0)) ≃+ ℤ :=
        (LinearEquiv.ofEq _ _ heq).toAddEquiv.trans
          (span_basis_singleton_equiv tutteAlgBBasis false)
      rw [tutteZRank_congr_addEquiv he, tutteZRank_eq_finrank, Module.finrank_self]; simp
    · by_cases hp1 : p = (0, 1)
      · subst hp1
        have heq : tutteAlgBBideg (0, 1) = Submodule.span ℤ {tutteAlgBBasis true} := by
          simp [tutteAlgBBideg]
        have he : ↥(tutteAlgBBideg (0, 1)) ≃+ ℤ :=
          (LinearEquiv.ofEq _ _ heq).toAddEquiv.trans
            (span_basis_singleton_equiv tutteAlgBBasis true)
        rw [tutteZRank_congr_addEquiv he, tutteZRank_eq_finrank, Module.finrank_self]; simp
      · have hbot : tutteAlgBBideg p = ⊥ := by simp [tutteAlgBBideg, hp0, hp1]
        have : Subsingleton ↥(tutteAlgBBideg p) := by rw [hbot]; infer_instance
        rw [tutteZRank_eq_zero_of_subsingleton]; simp [hp0, hp1]
  rw [bigradedQDim_eq_sum (S := {(0, 0), (0, 1)}) fun p hp ↦ by
    rw [hrank]; simp at hp; simp [hp]]
  rw [sum_pair (by decide), hrank (0, 0), hrank (0, 1)]
  simp

/-- The tensor product $A^{\otimes \kappa} \otimes_{\mathbb{Z}} B^{\otimes n}$. -/
abbrev TutteTensor (κ : Type*) (n : ℕ) : Type _ :=
  (⨂[ℤ] (_ : κ), TutteAlgA) ⊗[ℤ] (⨂[ℤ] (_ : Fin n), TutteAlgB)

/-- Canonical `ℤ`-basis of `TutteTensor κ n` indexed by `(κ → Bool) × (Fin n → Bool)`. -/
noncomputable def tutteTensorBasis (κ : Type*) [Finite κ] (n : ℕ) :
    Module.Basis ((κ → Bool) × (Fin n → Bool)) ℤ (TutteTensor κ n) :=
  (Basis.piTensorProduct (fun _ : κ ↦ tutteAlgABasis)).tensorProduct
    (Basis.piTensorProduct (fun _ : Fin n ↦ tutteAlgBBasis))

/-- Canonical `ℤ`-linear isomorphism between `TutteTensor κ n` and the free `ℤ`-module
`((κ → Bool) × (Fin n → Bool)) →₀ ℤ`. -/
noncomputable def tutteTensorEquivFinsupp (κ : Type*) [Finite κ] (n : ℕ) :
    TutteTensor κ n ≃ₗ[ℤ] (((κ → Bool) × (Fin n → Bool)) →₀ ℤ) :=
  (tutteTensorBasis κ n).repr

@[simp] theorem tutteTensorEquivFinsupp_symm_single (κ : Type*) [Finite κ] (n : ℕ)
    (a : κ → Bool) (b : Fin n → Bool) :
    (tutteTensorEquivFinsupp κ n).symm (Finsupp.single (a, b) 1) =
      (⨂ₜ[ℤ] c, tutteAlgABasis (a c)) ⊗ₜ[ℤ] (⨂ₜ[ℤ] t, tutteAlgBBasis (b t)) := by
  rw [tutteTensorEquivFinsupp, Module.Basis.repr_symm_single, one_smul]
  change ((Basis.piTensorProduct fun _ : κ ↦ tutteAlgABasis).tensorProduct
    (Basis.piTensorProduct fun _ : Fin n ↦ tutteAlgBBasis)) (a, b) = _
  rw [Module.Basis.tensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]

/-- Bidegree `(#{c | a c = true}, #{t | b t = true})` of a tensor basis label `(a, b)`. -/
def tuttePairBideg {κ : Type*} [Fintype κ] {n : ℕ} (ab : (κ → Bool) × (Fin n → Bool)) :
    ℕ × ℕ :=
  (#(univ.filter fun c ↦ ab.1 c = true), #(univ.filter fun t ↦ ab.2 t = true))

/-- Bidegree-`p` homogeneous submodule of `TutteTensor κ n`. -/
noncomputable def tutteTensorBideg (κ : Type*) [Fintype κ] (n : ℕ) (p : ℕ × ℕ) :
    Submodule ℤ (TutteTensor κ n) :=
  (Finsupp.supported ℤ ℤ {ab : (κ → Bool) × (Fin n → Bool) | tuttePairBideg ab = p}).comap
    (tutteTensorEquivFinsupp κ n).toLinearMap

/-- Canonical `ℤ`-linear equivalence between `tutteTensorBideg κ n p` and free combinations of
basis pairs of bidegree `p`. -/
noncomputable def tutteTensorBidegEquivFinsupp (κ : Type*) [Fintype κ] (n : ℕ) (p : ℕ × ℕ) :
    tutteTensorBideg κ n p ≃ₗ[ℤ]
      ({ab : (κ → Bool) × (Fin n → Bool) // tuttePairBideg ab = p} →₀ ℤ) :=
  (LinearEquiv.ofSubmodule' (tutteTensorEquivFinsupp κ n) _).trans
    (Finsupp.supportedEquivFinsupp _)

private lemma card_boolFun_filter_eq (κ : Type*) [Fintype κ] [DecidableEq κ] (i : ℕ) :
    Fintype.card {a : κ → Bool // #(univ.filter fun c ↦ a c = true) = i} =
      (Fintype.card κ).choose i := by
  let eqv : {a : κ → Bool // #(univ.filter fun c ↦ a c = true) = i} ≃
      {S : Finset κ // #S = i} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨univ.filter fun c ↦ a c = true, ha⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨fun c ↦ decide (c ∈ S), by
        simpa [Finset.ext_iff] using hS⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext <| funext fun c ↦ by simp
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext <| by ext c; simp }
  rw [Fintype.card_congr eqv, Fintype.card_subtype]
  have hf : (univ.filter fun S : Finset κ ↦ #S = i) = univ.powersetCard i := by
    ext S; simp [mem_powersetCard]
  rw [hf, card_powersetCard, card_univ]

/-- Bigraded dimension of $A^{\otimes \kappa} \otimes_{\mathbb{Z}} B^{\otimes n}$ equals
$(1 + x)^m (1 + y)^n$ whenever $|\kappa| = m$. -/
theorem bigradedQDim_tutteTensor (κ : Type*) [Fintype κ] {m n : ℕ} (hm : Fintype.card κ = m) :
    bigradedQDim (fun p ↦ ↥(tutteTensorBideg κ n p)) =
      (1 + MvPolynomial.X 0) ^ m * (1 + MvPolynomial.X 1) ^ n := by
  classical
  have hrank : ∀ p : ℕ × ℕ, tutteZRank ↥(tutteTensorBideg κ n p) =
      m.choose p.1 * n.choose p.2 := fun p ↦ by
    rw [tutteZRank_congr (tutteTensorBidegEquivFinsupp κ n p), tutteZRank_finsupp]
    let eqv : {ab : (κ → Bool) × (Fin n → Bool) // tuttePairBideg ab = p} ≃
        {a : κ → Bool // #(univ.filter fun c ↦ a c = true) = p.1} ×
          {b : Fin n → Bool // #(univ.filter fun t ↦ b t = true) = p.2} :=
      { toFun := fun ⟨ab, hab⟩ ↦
          (⟨ab.1, congrArg Prod.fst hab⟩, ⟨ab.2, congrArg Prod.snd hab⟩)
        invFun := fun ⟨a, b⟩ ↦ ⟨(a.1, b.1), Prod.ext a.2 b.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_prod, card_boolFun_filter_eq,
      card_boolFun_filter_eq, hm, Fintype.card_fin]
  have hS : ∀ p : ℕ × ℕ, p ∉ range (m + 1) ×ˢ range (n + 1) →
      tutteZRank ↥(tutteTensorBideg κ n p) = 0 := fun p hp ↦ by
    rw [hrank]
    simp only [mem_product, mem_range, not_and, not_lt] at hp
    by_cases hp1 : p.1 < m + 1
    · rw [Nat.choose_eq_zero_of_lt (Nat.succ_le_of_lt (hp hp1)), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [bigradedQDim_eq_sum hS]
  simp_rw [hrank, Nat.cast_mul, map_mul]
  rw [Finset.sum_product]
  have hx : (1 + MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ m =
      ∑ i ∈ range (m + 1), MvPolynomial.C (m.choose i : ℝ) * MvPolynomial.X 0 ^ i := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hy : (1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ n =
      ∑ j ∈ range (n + 1), MvPolynomial.C (n.choose j : ℝ) * MvPolynomial.X 1 ^ j := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [hx, hy, sum_mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

end BigradedDim

end Papers.arxiv_2203_14366

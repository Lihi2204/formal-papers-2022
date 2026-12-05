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
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2203_14366.WeightedChromatic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.FinCases

/-!
# Chromatic Categorification Algebra, Graded Dimensions, and Tensor Degree Spaces

This module develops the graded algebra and weighted graded-dimension infrastructure for Section
7.1 of `arXiv:2203.14366` under standard Lean axioms (cochain groups, merge differentials,
cohomology, and `Thm:ChromaticCate` continue in `ChromaticCategorificationHomology`, and
counterexamples and Example 7.1 in `ChromaticCategorificationExamples`):

1. Rational rank `chromZRank`, univariate graded dimension `gradedQDim`, weighted graded
   dimension `gradedFQDim` with direct-sum additivity (Lemma 7.1).
2. The graded Frobenius algebra `ChromAlgM` ($M = \mathbb{Z}[x]/(x^2)$), its canonical `{1, x}`
   basis `chromAlgMBasis`, degree grading `chromAlgMDeg`, internal direct-sum decomposition,
   and `gradedQDim_chromAlgM`.
3. Tensor powers `⨂[ℤ] (_ : κ), ChromAlgM`, canonical tensor basis `chromTensorBasis`, degree-`j`
   homogeneous submodules `chromTensorDeg`, and `gradedQDim_chromTensor` ($(1 + q)^k$).

## Main declarations
- `chromZRank`, `chromZRank_def`, `chromZRank_eq_finrank`, `chromZRank_congr`,
  `chromZRank_congr_addEquiv`, `chromZRank_finsupp`, `chromZRank_directSum`, `chromZRank_prod`.
- `gradedQDim`, `gradedFQDim`, `gradedFQDim_sum`, `gradedFQDim_add`, `gradedQDim_prod`.
- `ChromAlgM`, `chromAlgMX`, `chromAlgMX_sq`, `chromAlgMBasis`, `chromAlgMBasis_mul`,
  `chromAlgMDeg`, `chromAlgMDeg_isInternal`, `gradedQDim_chromAlgM`.
- `chromTensorBasis`, `chromTensorEquivFinsupp`, `chromTensorWeight`, `chromTensorDeg`,
  `tprod_basis_mem_chromTensorDeg`, `chromTensorDegEquivFinsupp`, `gradedQDim_chromTensor`.

## Source correspondence (`main.tex`)
- `\label{Sec:CateHarmChrom}` (`L1821`--`L1966`): `ChromAlgM`, `chromAlgMDeg`, `chromZRank`,
  `gradedQDim`, `gradedFQDim`, Lemma 7.1 (`gradedFQDim_add`), `gradedQDim_chromAlgM`, and
  `gradedQDim_chromTensor`.

## Formalization notes
None in the definitions and Lemma 7.1 covered by this module; see
`Papers/arxiv-2203.14366/ChromaticCategorificationHomology.lean` and
`Papers/arxiv-2203.14366/README.md` for `\label{Thm:ChromaticCate}` (`L2104`, `L2107`) and
Example 7.1 (`L2157`).
-/

public section

namespace Papers.arxiv_2203_14366

open Finset
open scoped Graph TensorProduct DirectSum
universe u

/-! ### 1. Graded $\mathbb{Z}$-modules and $M = \mathbb{Z}[x]/(x^2)$ -/

section GradedModules

/-- Rational rank $\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} M)$ of a
$\mathbb{Z}$-module `M`. -/
noncomputable def chromZRank (M : Type*) [AddCommGroup M] [Module ℤ M] : ℕ :=
  Module.finrank ℚ (TensorProduct ℤ ℚ M)

/-- Definitional expansion of `chromZRank`. -/
theorem chromZRank_def (M : Type*) [AddCommGroup M] [Module ℤ M] :
    chromZRank M = Module.finrank ℚ (TensorProduct ℤ ℚ M) := by rfl

/-- Base-change identification `chromZRank M = Module.finrank ℤ M`. -/
theorem chromZRank_eq_finrank (M : Type*) [AddCommGroup M] [Module ℤ M] :
    chromZRank M = Module.finrank ℤ M :=
  (TensorProduct.isBaseChange ℤ M ℚ).finrank_eq

/-- Linear-equivalence invariance of `chromZRank`. -/
theorem chromZRank_congr {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (e : M ≃ₗ[ℤ] N) : chromZRank M = chromZRank N := by
  rw [chromZRank_eq_finrank, chromZRank_eq_finrank, e.finrank_eq]

/-- Additive-equivalence invariance of `chromZRank`. -/
theorem chromZRank_congr_addEquiv {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (e : M ≃+ N) : chromZRank M = chromZRank N :=
  chromZRank_congr (@AddEquiv.toIntLinearEquiv M N _ _ _ _ e)

/-- Rational rank of a finitely supported `ℤ`-module `γ →₀ ℤ` over a finite index type `γ`. -/
@[simp] theorem chromZRank_finsupp (γ : Type*) [Fintype γ] :
    chromZRank (γ →₀ ℤ) = Fintype.card γ := by
  rw [chromZRank_eq_finrank, (Finsupp.linearEquivFunOnFinite ℤ ℤ γ).finrank_eq,
    Module.finrank_pi_fintype, sum_const, card_univ, Module.finrank_self, smul_eq_mul, mul_one]

/-- Rational rank of a `Subsingleton` `ℤ`-module is `0`. -/
theorem chromZRank_eq_zero_of_subsingleton (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Subsingleton M] : chromZRank M = 0 := by
  rw [chromZRank_eq_finrank, Module.finrank_zero_of_subsingleton]

private def addHomIntLinear {A B : Type*} [AddCommGroup A] [instA : Module ℤ A]
    [AddCommGroup B] [instB : Module ℤ B] (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    rcases Subsingleton.elim instA (AddCommGroup.toIntModule A) with rfl
    rcases Subsingleton.elim instB (AddCommGroup.toIntModule B) with rfl
    exact map_zsmul f c x

@[simp] private lemma addHomIntLinear_apply {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (f : A →+ B) (x : A) : addHomIntLinear f x = f x := rfl

private lemma finite_tensorProduct_rat_chrom (M : Type*) [AddCommGroup M] [instM : Module ℤ M]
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

private noncomputable def tensorPiEquivPiTensorChrom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] :
    TensorProduct ℤ ℚ (Π i, M i) ≃ₗ[ℚ] Π i, TensorProduct ℤ ℚ (M i) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
      (addHomIntLinear (LinearMap.proj (R := ℤ) i).toAddMonoidHom))
    (∑ i : ι, (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ
      (addHomIntLinear (LinearMap.single ℤ M i).toAddMonoidHom)).comp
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
          addHomIntLinear_apply, LinearMap.toAddMonoidHom_coe, LinearMap.proj_apply,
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
theorem chromZRank_directSum {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] [∀ i, Module.Finite ℤ (M i)] :
    chromZRank (⨁ i, M i) = ∑ i, chromZRank (M i) := by
  classical
  let e : (⨁ i, M i) ≃+ (Π i, M i) :=
    { toEquiv := DFinsupp.equivFunOnFintype, map_add' := fun _ _ ↦ rfl }
  rw [show chromZRank (⨁ i, M i) = chromZRank (Π i, M i) from
    @chromZRank_congr_addEquiv (⨁ i, M i) (Π i, M i) _ (AddCommGroup.toIntModule _) _
      (AddCommGroup.toIntModule _) e]
  have h1 : TensorProduct ℤ ℚ (Π i, M i) ≃ₗ[ℚ] Π i, TensorProduct ℤ ℚ (M i) :=
    tensorPiEquivPiTensorChrom M
  have hfin : ∀ i, Module.Finite ℚ (TensorProduct ℤ ℚ (M i)) := fun i ↦
    finite_tensorProduct_rat_chrom (M i)
  rw [chromZRank_def, h1.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- Rational rank of a binary direct sum `M ⊕ N` (`M × N`) of finitely generated `ℤ`-modules
is additive (`chromZRank (M × N) = chromZRank M + chromZRank N`). -/
theorem chromZRank_prod (M N : Type*) [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M]
    [AddCommGroup N] [Module ℤ N] [Module.Finite ℤ N] :
    chromZRank (M × N) = chromZRank M + chromZRank N := by
  let fstL := addHomIntLinear (LinearMap.fst ℤ M N).toAddMonoidHom
  let sndL := addHomIntLinear (LinearMap.snd ℤ M N).toAddMonoidHom
  let inlL := addHomIntLinear (LinearMap.inl ℤ M N).toAddMonoidHom
  let inrL := addHomIntLinear (LinearMap.inr ℤ M N).toAddMonoidHom
  have h1 : TensorProduct ℤ ℚ (M × N) ≃ₗ[ℚ]
      TensorProduct ℤ ℚ M × TensorProduct ℤ ℚ N :=
    LinearEquiv.ofLinearMap
      (LinearMap.prod
        (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ fstL)
        (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ sndL))
      ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inlL).comp
          (LinearMap.fst ℚ (TensorProduct ℤ ℚ M) (TensorProduct ℤ ℚ N)) +
        (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inrL).comp
          (LinearMap.snd ℚ (TensorProduct ℤ ℚ M) (TensorProduct ℤ ℚ N)))
      (by
        refine LinearMap.ext fun z ↦ ?_
        rcases z with ⟨x, y⟩
        have hf1 : ∀ a : TensorProduct ℤ ℚ M,
            (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ fstL)
              ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inlL) a) = a := fun a ↦ by
          induction a using TensorProduct.inductionOn with
          | tmul q m => simp [TensorProduct.AlgebraTensorModule.lTensor_tmul, fstL, inlL]
          | add a b ha hb => rw [map_add, map_add, ha, hb]
        have hf2 : ∀ b : TensorProduct ℤ ℚ N,
            (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ fstL)
              ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inrL) b) = 0 := fun b ↦ by
          induction b using TensorProduct.inductionOn with
          | tmul q n => simp [TensorProduct.AlgebraTensorModule.lTensor_tmul, fstL, inrL]
          | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
        have hs1 : ∀ a : TensorProduct ℤ ℚ M,
            (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ sndL)
              ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inlL) a) = 0 := fun a ↦ by
          induction a using TensorProduct.inductionOn with
          | tmul q m => simp [TensorProduct.AlgebraTensorModule.lTensor_tmul, sndL, inlL]
          | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
        have hs2 : ∀ b : TensorProduct ℤ ℚ N,
            (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ sndL)
              ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inrL) b) = b := fun b ↦ by
          induction b using TensorProduct.inductionOn with
          | tmul q n => simp [TensorProduct.AlgebraTensorModule.lTensor_tmul, sndL, inrL]
          | add a b ha hb => rw [map_add, map_add, ha, hb]
        ext1
        · change (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ fstL)
              ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inlL) x +
                (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inrL) y) = x
          rw [map_add, hf1 x, hf2 y, add_zero]
        · change (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ sndL)
              ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inlL) x +
                (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ inrL) y) = y
          rw [map_add, hs1 x, hs2 y, zero_add])
      (by
        refine LinearMap.ext fun z ↦ ?_
        induction z using TensorProduct.inductionOn with
        | tmul q p =>
          rcases p with ⟨m, n⟩
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply,
            Function.prod, LinearMap.id_apply, TensorProduct.AlgebraTensorModule.lTensor_tmul,
            addHomIntLinear_apply, LinearMap.toAddMonoidHom_coe, LinearMap.fst_apply,
            LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply,
            fstL, sndL, inlL, inrL]
          rw [← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add]
        | add a b ha hb =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at ha hb ⊢
          rw [ha, hb])
  have := finite_tensorProduct_rat_chrom M
  have := finite_tensorProduct_rat_chrom N
  rw [chromZRank_def, h1.finrank_eq, Module.finrank_prod]
  rfl

/-- Univariate graded dimension $q\mathrm{dim}(\mathcal{N}) = \sum_i \mathrm{rank}(N_i) q^i$. -/
noncomputable def gradedQDim (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] :
    Polynomial ℝ :=
  ∑ᶠ i : ℕ, Polynomial.C (chromZRank (M i) : ℝ) * Polynomial.X ^ i

/-- Definitional expansion of `gradedQDim`. -/
theorem gradedQDim_def (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] :
    gradedQDim M = ∑ᶠ i : ℕ, Polynomial.C (chromZRank (M i) : ℝ) * Polynomial.X ^ i := by rfl

/-- Reduction of `gradedQDim` to a finite sum when rank support lies in `S : Finset ℕ`. -/
theorem gradedQDim_eq_sum {M : ℕ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)]
    {S : Finset ℕ} (hS : ∀ i, i ∉ S → chromZRank (M i) = 0) :
    gradedQDim M = ∑ i ∈ S, Polynomial.C (chromZRank (M i) : ℝ) * Polynomial.X ^ i := by
  rw [gradedQDim_def]
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  by_contra hiS
  simp [Function.mem_support, hS i hiS] at hi

/-- Weighted graded dimension $fq\mathrm{dim}$ of an indexed family of graded
$\mathbb{Z}$-modules with scalar weights `w : ι → ℝ`. -/
noncomputable def gradedFQDim {ι : Type*} [Fintype ι] (M : ι → ℕ → Type*)
    [∀ a i, AddCommGroup (M a i)] [∀ a i, Module ℤ (M a i)] (w : ι → ℝ) : Polynomial ℝ :=
  ∑ᶠ i : ℕ, Polynomial.C (∑ a : ι, w a * (chromZRank (M a i) : ℝ)) * Polynomial.X ^ i

/-- Definitional expansion of `gradedFQDim`. -/
theorem gradedFQDim_def {ι : Type*} [Fintype ι] (M : ι → ℕ → Type*)
    [∀ a i, AddCommGroup (M a i)] [∀ a i, Module ℤ (M a i)] (w : ι → ℝ) :
    gradedFQDim M w =
      ∑ᶠ i : ℕ, Polynomial.C (∑ a : ι, w a * (chromZRank (M a i) : ℝ)) * Polynomial.X ^ i := by
  rfl

/-- When all components of `M` have rank support inside a common `Finset ℕ`, `gradedFQDim`
equals the `w`-weighted sum of component `gradedQDim`s. -/
theorem gradedFQDim_sum {ι : Type*} [Fintype ι] (M : ι → ℕ → Type*)
    [∀ a i, AddCommGroup (M a i)] [∀ a i, Module ℤ (M a i)] (w : ι → ℝ)
    {S : Finset ℕ} (hS : ∀ a i, i ∉ S → chromZRank (M a i) = 0) :
    gradedFQDim M w = ∑ a : ι, Polynomial.C (w a) * gradedQDim (M a) := by
  rw [gradedFQDim_def, finsum_eq_sum_of_support_subset (s := S) _ fun i hi ↦ ?_]
  · simp_rw [map_sum, map_mul, sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [gradedQDim_eq_sum (hS a), mul_sum]
  · by_contra hiS
    have hz : (∑ a : ι, w a * (chromZRank (M a i) : ℝ)) = 0 :=
      sum_eq_zero fun a _ ↦ by simp [hS a i hiS]
    have hcz : Polynomial.C (∑ a : ι, w a * (chromZRank (M a i) : ℝ)) = (0 : Polynomial ℝ) := by
      rw [hz, map_zero]
    rw [Function.mem_support, hcz, zero_mul] at hi
    exact hi rfl

/-- Additivity of `gradedFQDim` on direct sums of finitely generated graded `ℤ`-modules
(Lemma 7.1, `L1930`--`L1952`). -/
theorem gradedFQDim_add (G H : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℤ (G i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℤ (H i)] (wG wH : ℝ) {S : Finset ℕ}
    (hG : ∀ i, i ∉ S → chromZRank (G i) = 0) (hH : ∀ i, i ∉ S → chromZRank (H i) = 0) :
    (∑ᶠ i : ℕ, Polynomial.C (wG * (chromZRank (G i) : ℝ) + wH * (chromZRank (H i) : ℝ)) *
        Polynomial.X ^ i) =
      Polynomial.C wG * gradedQDim G + Polynomial.C wH * gradedQDim H := by
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun i hi ↦ ?_]
  · simp_rw [map_add, map_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [gradedQDim_eq_sum hG, gradedQDim_eq_sum hH]
  · by_contra hiS
    have hcz : Polynomial.C (wG * (chromZRank (G i) : ℝ) + wH * (chromZRank (H i) : ℝ)) =
        (0 : Polynomial ℝ) := by simp [hG i hiS, hH i hiS]
    rw [Function.mem_support, hcz, zero_mul] at hi
    exact hi rfl

/-- When two graded modules have the same `f`-weight `w`, `qdim` of their degreewise direct
sum `G_i × H_i` equals `qdim G + qdim H`. -/
theorem gradedQDim_prod (G H : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℤ (G i)]
    [∀ i, Module.Finite ℤ (G i)] [∀ i, AddCommGroup (H i)] [∀ i, Module ℤ (H i)]
    [∀ i, Module.Finite ℤ (H i)] {S : Finset ℕ}
    (hG : ∀ i, i ∉ S → chromZRank (G i) = 0) (hH : ∀ i, i ∉ S → chromZRank (H i) = 0) :
    gradedQDim (fun i ↦ G i × H i) = gradedQDim G + gradedQDim H := by
  rw [gradedQDim_eq_sum (S := S) fun i hi ↦ by
      rw [chromZRank_prod, hG i hi, hH i hi],
    gradedQDim_eq_sum hG, gradedQDim_eq_sum hH, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [chromZRank_prod, Nat.cast_add, map_add, add_mul]

/-- The graded Frobenius algebra $M = \mathbb{Z}[x]/(x^2)$ ($\deg 1 = 0$, $\deg x = 1$). -/
abbrev ChromAlgM : Type := AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℤ)

/-- Distinguished degree-`1` generator $x \in M = \mathbb{Z}[x]/(x^2)$. -/
noncomputable def chromAlgMX : ChromAlgM := AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial ℤ)

@[simp] theorem chromAlgMX_sq : chromAlgMX ^ 2 = 0 := by
  have h := AdjoinRoot.isRoot_root (Polynomial.X ^ 2 : Polynomial ℤ)
  simpa [chromAlgMX] using h

private def boolEquivFinTwoChrom : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical `ℤ`-basis `{1, x}` of `ChromAlgM` indexed by `Bool` (`false ↦ 1`, `true ↦ x`). -/
noncomputable def chromAlgMBasis : Module.Basis Bool ℤ ChromAlgM :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ℤ) 2)).basis.reindex
    ((finCongr (by simp [AdjoinRoot.powerBasis'_dim])).trans boolEquivFinTwoChrom.symm)

@[simp] theorem chromAlgMBasis_false : chromAlgMBasis false = 1 := by
  rw [chromAlgMBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm]
  simp only [boolEquivFinTwoChrom, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
    finCongr_symm, finCongr_apply, PowerBasis.basis_eq_pow, Fin.val_cast, Fin.val_zero, pow_zero]

@[simp] theorem chromAlgMBasis_true : chromAlgMBasis true = chromAlgMX := by
  rw [chromAlgMBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm]
  simp only [boolEquivFinTwoChrom, Equiv.coe_fn_mk, ↓reduceIte, finCongr_symm,
    finCongr_apply, PowerBasis.basis_eq_pow, Fin.val_cast, Fin.val_one, pow_one,
    AdjoinRoot.powerBasis'_gen, chromAlgMX]

/-- Multiplication rule for the canonical basis `{1, x}` of `ChromAlgM`. -/
@[simp] theorem chromAlgMBasis_mul (b₁ b₂ : Bool) :
    chromAlgMBasis b₁ * chromAlgMBasis b₂ =
      if b₁ && b₂ then 0 else chromAlgMBasis (b₁ || b₂) := by
  cases b₁ <;> cases b₂ <;> simp [← sq]

/-- Degree-`j` homogeneous submodule of `ChromAlgM` (`0 ↦ span {1}`, `1 ↦ span {x}`, `_ ↦ ⊥`). -/
noncomputable def chromAlgMDeg (j : ℕ) : Submodule ℤ ChromAlgM :=
  if j = 0 then Submodule.span ℤ {1}
  else if j = 1 then Submodule.span ℤ {chromAlgMX}
  else ⊥

/-- Definitional expansion of `chromAlgMDeg`. -/
theorem chromAlgMDeg_def (j : ℕ) :
    chromAlgMDeg j =
      if j = 0 then Submodule.span ℤ {1}
      else if j = 1 then Submodule.span ℤ {chromAlgMX}
      else ⊥ := by rfl

private noncomputable def spanChromBasisSingleton {M : Type*} [AddCommGroup M] [Module ℤ M]
    {ι : Type*} (B : Module.Basis ι ℤ M) (i : ι) :
    Submodule.span ℤ ({B i} : Set M) ≃+ ℤ where
  toFun x := B.repr x.1 i
  invFun r := ⟨LinearMap.toSpanSingleton ℤ M (B i) r, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
    simp [← hr]
  right_inv r := by simp
  map_add' x y := by simp

/-- `ChromAlgM` decomposes as the internal direct sum of `chromAlgMDeg`. -/
theorem chromAlgMDeg_isInternal : DirectSum.IsInternal chromAlgMDeg := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro p
    rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨hp, hsup⟩ := Submodule.mem_inf.mp hx
    by_cases hp0 : p = 0
    · subst hp0
      simp only [chromAlgMDeg, ↓reduceIte, Submodule.mem_span_singleton] at hp
      obtain ⟨r, rfl⟩ := hp
      have hsub : (⨆ q ≠ (0 : ℕ), chromAlgMDeg q) ≤ Submodule.span ℤ {chromAlgMX} := by
        refine iSup₂_le fun q hq ↦ ?_
        by_cases hq1 : q = 1
        · subst hq1; simp [chromAlgMDeg]
        · simp [chromAlgMDeg, hq, hq1]
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hsub hsup)
      have hr : r • chromAlgMBasis false + (-s) • chromAlgMBasis true = 0 := by simp [hs]
      have h0 := Fintype.linearIndependent_iff.mp chromAlgMBasis.linearIndependent
        (fun b ↦ if b then -s else r) (by simpa [Fintype.sum_bool, add_comm] using hr) false
      simp at h0
      simp [h0]
    · by_cases hp1 : p = 1
      · subst hp1
        simp only [chromAlgMDeg, one_ne_zero, ↓reduceIte, Submodule.mem_span_singleton] at hp
        obtain ⟨r, rfl⟩ := hp
        have hsub : (⨆ q ≠ (1 : ℕ), chromAlgMDeg q) ≤ Submodule.span ℤ {1} := by
          refine iSup₂_le fun q hq ↦ ?_
          by_cases hq0 : q = 0
          · subst hq0; simp [chromAlgMDeg]
          · simp [chromAlgMDeg, hq, hq0]
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hsub hsup)
        have hr : (-s) • chromAlgMBasis false + r • chromAlgMBasis true = 0 := by simp [hs]
        have h0 := Fintype.linearIndependent_iff.mp chromAlgMBasis.linearIndependent
          (fun b ↦ if b then r else -s) (by simpa [Fintype.sum_bool, add_comm] using hr) true
        simp at h0
        simp [h0]
      · simp only [chromAlgMDeg, hp0, ↓reduceIte, hp1, Submodule.mem_bot] at hp
        exact hp ▸ rfl
  · rw [eq_top_iff]
    intro a _
    have ha : a = (chromAlgMBasis.repr a false) • (1 : ChromAlgM) +
        (chromAlgMBasis.repr a true) • chromAlgMX := by
      have h := chromAlgMBasis.sum_repr a
      rw [Fintype.sum_bool, add_comm] at h
      simpa using h.symm
    rw [ha]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mem_iSup_of_mem 0 ?_
      simp only [chromAlgMDeg, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · refine Submodule.mem_iSup_of_mem 1 ?_
      simp only [chromAlgMDeg, one_ne_zero, ↓reduceIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Graded dimension $q\mathrm{dim}(M) = 1 + q$ for `M = ℤ[x]/(x^2)`. -/
theorem gradedQDim_chromAlgM :
    gradedQDim (fun j ↦ ↥(chromAlgMDeg j)) = 1 + Polynomial.X := by
  have hrank : ∀ j : ℕ, chromZRank ↥(chromAlgMDeg j) = if j = 0 ∨ j = 1 then 1 else 0 :=
    fun j ↦ by
      by_cases hj0 : j = 0
      · subst hj0
        have heq : chromAlgMDeg 0 = Submodule.span ℤ {chromAlgMBasis false} := by
          simp [chromAlgMDeg]
        have he : ↥(chromAlgMDeg 0) ≃+ ℤ :=
          (LinearEquiv.ofEq _ _ heq).toAddEquiv.trans
            (spanChromBasisSingleton chromAlgMBasis false)
        rw [chromZRank_congr_addEquiv he, chromZRank_eq_finrank, Module.finrank_self]; simp
      · by_cases hj1 : j = 1
        · subst hj1
          have heq : chromAlgMDeg 1 = Submodule.span ℤ {chromAlgMBasis true} := by
            simp [chromAlgMDeg]
          have he : ↥(chromAlgMDeg 1) ≃+ ℤ :=
            (LinearEquiv.ofEq _ _ heq).toAddEquiv.trans
              (spanChromBasisSingleton chromAlgMBasis true)
          rw [chromZRank_congr_addEquiv he, chromZRank_eq_finrank, Module.finrank_self]; simp
        · have hbot : chromAlgMDeg j = ⊥ := by simp [chromAlgMDeg, hj0, hj1]
          have : Subsingleton ↥(chromAlgMDeg j) := by rw [hbot]; infer_instance
          rw [chromZRank_eq_zero_of_subsingleton]; simp [hj0, hj1]
  rw [gradedQDim_eq_sum (S := {0, 1}) fun j hj ↦ by rw [hrank]; simp at hj; simp [hj],
    sum_pair (by decide), hrank 0, hrank 1]
  simp

/-- Canonical `ℤ`-basis of $M^{\otimes \kappa}$ indexed by `κ → Bool`. -/
noncomputable def chromTensorBasis (κ : Type*) [Finite κ] :
    Module.Basis (κ → Bool) ℤ (⨂[ℤ] (_ : κ), ChromAlgM) :=
  Basis.piTensorProduct fun _ : κ ↦ chromAlgMBasis

/-- Canonical `ℤ`-linear isomorphism `⨂[ℤ] (_ : κ), ChromAlgM ≃ₗ[ℤ] ((κ → Bool) →₀ ℤ)`. -/
noncomputable def chromTensorEquivFinsupp (κ : Type*) [Finite κ] :
    (⨂[ℤ] (_ : κ), ChromAlgM) ≃ₗ[ℤ] ((κ → Bool) →₀ ℤ) :=
  (chromTensorBasis κ).repr

@[simp] theorem chromTensorEquivFinsupp_symm_single (κ : Type*) [Finite κ] (a : κ → Bool) :
    (chromTensorEquivFinsupp κ).symm (Finsupp.single a 1) = ⨂ₜ[ℤ] c, chromAlgMBasis (a c) := by
  simp [chromTensorEquivFinsupp, chromTensorBasis]

/-- Degree `#{c | a c = true}` of a basis tensor `⨂ₜ c, chromAlgMBasis (a c)`. -/
def chromTensorWeight {κ : Type*} [Fintype κ] (a : κ → Bool) : ℕ :=
  #(univ.filter fun c ↦ a c = true)

/-- Definitional expansion of `chromTensorWeight`. -/
theorem chromTensorWeight_def {κ : Type*} [Fintype κ] (a : κ → Bool) :
    chromTensorWeight a = #(univ.filter fun c ↦ a c = true) := by rfl

/-- Degree-`j` homogeneous submodule of $M^{\otimes \kappa}$. -/
noncomputable def chromTensorDeg (κ : Type*) [Fintype κ] (j : ℕ) :
    Submodule ℤ (⨂[ℤ] (_ : κ), ChromAlgM) :=
  (Finsupp.supported ℤ ℤ {a : κ → Bool | chromTensorWeight a = j}).comap
    (chromTensorEquivFinsupp κ).toLinearMap

/-- Definitional expansion of `chromTensorDeg`. -/
theorem chromTensorDeg_def (κ : Type*) [Fintype κ] (j : ℕ) :
    chromTensorDeg κ j =
      (Finsupp.supported ℤ ℤ {a : κ → Bool | chromTensorWeight a = j}).comap
        (chromTensorEquivFinsupp κ).toLinearMap := by rfl

/-- Characterization of membership in `chromTensorDeg κ j`. -/
theorem mem_chromTensorDeg_iff {κ : Type*} [Fintype κ] {j : ℕ}
    {x : ⨂[ℤ] (_ : κ), ChromAlgM} :
    x ∈ chromTensorDeg κ j ↔
      ∀ a : κ → Bool, chromTensorWeight a ≠ j → (chromTensorEquivFinsupp κ x) a = 0 := by
  change (chromTensorEquivFinsupp κ x) ∈
      Finsupp.supported ℤ ℤ {a : κ → Bool | chromTensorWeight a = j} ↔ _
  rw [Finsupp.mem_supported']
  rfl

/-- A basis tensor `⨂ₜ c, chromAlgMBasis (a c)` is in `chromTensorDeg κ (chromTensorWeight a)`. -/
theorem tprod_basis_mem_chromTensorDeg {κ : Type*} [Fintype κ] (a : κ → Bool) :
    (⨂ₜ[ℤ] c, chromAlgMBasis (a c)) ∈ chromTensorDeg κ (chromTensorWeight a) := by
  rw [mem_chromTensorDeg_iff, ← chromTensorEquivFinsupp_symm_single,
    LinearEquiv.apply_symm_apply]
  intro b hne
  exact Finsupp.single_eq_of_ne (fun h ↦ hne (h ▸ rfl))

/-- Canonical `ℤ`-linear equivalence between `chromTensorDeg κ j` and the free `ℤ`-module on
degree-`j` basis tensors. -/
noncomputable def chromTensorDegEquivFinsupp (κ : Type*) [Fintype κ] (j : ℕ) :
    chromTensorDeg κ j ≃ₗ[ℤ] ({a : κ → Bool // chromTensorWeight a = j} →₀ ℤ) :=
  (LinearEquiv.ofSubmodule' (chromTensorEquivFinsupp κ) _).trans
    (Finsupp.supportedEquivFinsupp _)

instance instModuleFiniteChromTensorDeg (κ : Type*) [Fintype κ] (j : ℕ) :
    Module.Finite ℤ ↥(chromTensorDeg κ j) :=
  Module.Finite.equiv (chromTensorDegEquivFinsupp κ j).symm

private lemma card_boolFun_chromWeight_eq (κ : Type*) [Fintype κ] [DecidableEq κ] (j : ℕ) :
    Fintype.card {a : κ → Bool // chromTensorWeight a = j} = (Fintype.card κ).choose j := by
  let eqv : {a : κ → Bool // chromTensorWeight a = j} ≃ {S : Finset κ // #S = j} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨univ.filter fun c ↦ a c = true, ha⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨fun c ↦ decide (c ∈ S), by
        simpa [chromTensorWeight, Finset.ext_iff] using hS⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext <| funext fun c ↦ by simp
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext <| by ext c; simp }
  rw [Fintype.card_congr eqv, Fintype.card_subtype]
  have hf : (univ.filter fun S : Finset κ ↦ #S = j) = univ.powersetCard j := by
    ext S; simp [mem_powersetCard]
  rw [hf, card_powersetCard, card_univ]

/-- Graded dimension $q\mathrm{dim}(M^{\otimes \kappa}) = (1 + q)^k$ whenever $|\kappa| = k$. -/
theorem gradedQDim_chromTensor (κ : Type*) [Fintype κ] {k : ℕ} (hk : Fintype.card κ = k) :
    gradedQDim (fun j ↦ ↥(chromTensorDeg κ j)) = (1 + Polynomial.X) ^ k := by
  classical
  have hrank : ∀ j : ℕ, chromZRank ↥(chromTensorDeg κ j) = k.choose j := fun j ↦ by
    rw [chromZRank_congr (chromTensorDegEquivFinsupp κ j), chromZRank_finsupp,
      card_boolFun_chromWeight_eq, hk]
  have hS : ∀ j : ℕ, j ∉ range (k + 1) → chromZRank ↥(chromTensorDeg κ j) = 0 := fun j hj ↦ by
    rw [hrank]
    simp only [mem_range, not_lt] at hj
    exact Nat.choose_eq_zero_of_lt hj
  rw [gradedQDim_eq_sum hS]
  simp_rw [hrank]
  rw [add_comm (1 : Polynomial ℝ) Polynomial.X, add_pow]
  refine sum_congr rfl fun j _ ↦ by simp [mul_comm]

end GradedModules

end Papers.arxiv_2203_14366

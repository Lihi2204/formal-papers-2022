module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Brochard, "Independent sequences
   and freeness criteria", arXiv:2204.07006, https://arxiv.org/abs/2204.07006, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.001. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Colon
public import Papers.arxiv_2204_07006.Defs
public import TauCeti.RingTheory.KoszulComplex.Basic

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Nakayama
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Koszul Characterization of Independent Sequences and Homotopy Lifting

Characterization of $M$-independent sequences via the Koszul complex $K(x, M) = K(x) \otimes_A M$,
Koszul self-duality, pseudo-homotopy lifting modulo $J_x M$, and chain-homotopy replacement of
chain maps out of $K(x)$, formalized in Lean under standard Lean axioms following Section 3
(Proposition 3.1 and Corollaries 3.2–3.3) of Sylvain Brochard, *Independent sequences and freeness
criteria* (`arXiv:2204.07006`).

## Main declarations

* `Papers.arxiv_2204_07006.submoduleColon`,
  `Papers.arxiv_2204_07006.koszulModuleDifferential`,
  `Papers.arxiv_2204_07006.koszulModuleComplex`: the colon submodule $(N :_M I)$ and the
  Koszul complex $K(x) \otimes_A M$ of a sequence `x : Fin n → A` with coefficients in `M`.
* `Papers.arxiv_2204_07006.comap_koszulModuleDifferential_smul_range_le`,
  `Papers.arxiv_2204_07006.ker_koszulModuleDifferential_le_of_isIndependentSeq`,
  `Papers.arxiv_2204_07006.isIndependentSeq_of_ker_koszulModuleDifferential_zero_le`,
  `Papers.arxiv_2204_07006.isIndependentSeq_iff_ker_koszulModuleDifferential_zero_le`,
  `Papers.arxiv_2204_07006.isIndependentSeq_iff_forall_ker_koszulModuleDifferential_le`:
  characterization of $M$-independence in terms of the kernels and preimages of the Koszul
  differentials $d_\ell^{x, M}$.
* `Papers.arxiv_2204_07006.exists_linearMap_sub_comp_mem_smul_of_comp_koszulDifferential`,
  `Papers.arxiv_2204_07006.exists_homotopy_koszulComplex_values_mem_smul`: pseudo-homotopy
  lifting modulo $J_x M$ via Koszul self-duality and chain-homotopy replacement of chain maps
  $K(x) \to M_\bullet$ whose degree-$n$ component lands in $J_x M_n$.

## Source correspondence

* Proposition 3.1 (, `balanced.tex:352–399`):
  `comap_koszulModuleDifferential_smul_range_le`,
  `ker_koszulModuleDifferential_le_of_isIndependentSeq`,
  `isIndependentSeq_of_ker_koszulModuleDifferential_zero_le`,
  `isIndependentSeq_iff_ker_koszulModuleDifferential_zero_le`,
  `isIndependentSeq_iff_forall_ker_koszulModuleDifferential_le`.
* Corollary 3.2 (, `balanced.tex:401–432`):
  `exists_linearMap_sub_comp_mem_smul_of_comp_koszulDifferential`.
* Corollary 3.3 (, `balanced.tex:434–441`):
  `exists_homotopy_koszulComplex_values_mem_smul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07006

open CategoryTheory CliffordAlgebra IsLocalRing Pointwise TensorProduct

/-! ### 1. Colon submodules and the Koszul complex with module coefficients -/

section Carriers

universe u v

variable {A : Type u} [CommRing A]

/-- For a submodule `N` of an `A`-module `M` and an ideal `I` of `A`, `submoduleColon N I` is the
submodule `(N :_M I) = {m ∈ M | ∀ a ∈ I, a • m ∈ N}`. -/
def submoduleColon {M : Type v} [AddCommGroup M] [Module A M]
    (N : Submodule A M) (I : Ideal A) : Submodule A M where
  carrier := {m : M | ∀ a ∈ I, a • m ∈ N}
  add_mem' hm₁ hm₂ a ha := by rw [smul_add]; exact N.add_mem (hm₁ a ha) (hm₂ a ha)
  zero_mem' a _ := by rw [smul_zero]; exact N.zero_mem
  smul_mem' r m hm a ha := by rw [smul_comm]; exact N.smul_mem r (hm a ha)

/-- Carrier set of `submoduleColon N I`. -/
theorem submoduleColon_def {M : Type v} [AddCommGroup M] [Module A M]
    (N : Submodule A M) (I : Ideal A) :
    (submoduleColon N I : Set M) = {m : M | ∀ a ∈ I, a • m ∈ N} := by rfl

@[simp, grind =]
theorem mem_submoduleColon_iff {M : Type v} [AddCommGroup M] [Module A M]
    {N : Submodule A M} {I : Ideal A} {m : M} :
    m ∈ submoduleColon N I ↔ ∀ a ∈ I, a • m ∈ N := by rfl

/-- `submoduleColon N I` is the preimage under `N.mkQ` of the `I`-torsion submodule of `M ⧸ N`. -/
theorem submoduleColon_eq_comap_torsionBySet {M : Type v} [AddCommGroup M] [Module A M]
    (N : Submodule A M) (I : Ideal A) :
    submoduleColon N I = (Submodule.torsionBySet A (M ⧸ N) I).comap N.mkQ := by
  ext m
  simp only [mem_submoduleColon_iff, Submodule.mem_comap, Submodule.mem_torsionBySet_iff]
  refine ⟨fun hm ⟨a, ha⟩ ↦ ?_, fun hm a ha ↦ ?_⟩
  · change a • N.mkQ m = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hm a ha
  · have h : a • N.mkQ m = 0 := hm ⟨a, ha⟩
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h

@[simp]
theorem submoduleColon_bot {M : Type v} [AddCommGroup M] [Module A M] (I : Ideal A) :
    submoduleColon (⊥ : Submodule A M) I = Submodule.torsionBySet A M I := by
  ext m
  simp [Submodule.mem_torsionBySet_iff]

@[simp]
theorem submoduleColon_ideal (J I : Ideal A) :
    submoduleColon (J : Submodule A A) I = J.colon (I : Set A) := by
  ext a
  simp [Submodule.mem_colon, smul_eq_mul, mul_comm]

/-- For an `A`-module `M` and a sequence `x : Fin n → A`, `koszulModuleDifferential M x k` is the
degree-`(k + 1)` Koszul differential `d_{k + 1}^{x, M} : ⋀^{k + 1}(A^n) ⊗_A M →ₗ[A] ⋀^k(A^n) ⊗_A M`
obtained by tensoring `TauCeti.koszulDifferential (Fintype.linearCombination A x) k` with `M`. -/
noncomputable def koszulModuleDifferential (M : Type v) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (k : ℕ) :
    (⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M →ₗ[A] (⋀[A]^k (Fin n → A)) ⊗[A] M :=
  (TauCeti.koszulDifferential (Fintype.linearCombination A x) k).rTensor M

/-- Definitional expansion of `koszulModuleDifferential`. -/
theorem koszulModuleDifferential_def (M : Type v) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (k : ℕ) :
    koszulModuleDifferential M x k =
      (TauCeti.koszulDifferential (Fintype.linearCombination A x) k).rTensor M := by rfl

@[simp]
theorem koszulModuleDifferential_tmul (M : Type v) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (k : ℕ) (z : ⋀[A]^(k + 1) (Fin n → A)) (m : M) :
    koszulModuleDifferential M x k (z ⊗ₜ[A] m) =
      TauCeti.koszulDifferential (Fintype.linearCombination A x) k z ⊗ₜ[A] m := by rfl

@[simp]
theorem koszulModuleDifferential_comp_koszulModuleDifferential (M : Type v)
    [AddCommGroup M] [Module A M] {n : ℕ} (x : Fin n → A) (k : ℕ) :
    koszulModuleDifferential M x k ∘ₗ koszulModuleDifferential M x (k + 1) = 0 := by
  rw [koszulModuleDifferential_def, koszulModuleDifferential_def, ← LinearMap.rTensor_comp,
    TauCeti.koszulDifferential_comp_koszulDifferential, LinearMap.rTensor_zero]

@[simp]
theorem koszulModuleDifferential_koszulModuleDifferential (M : Type v)
    [AddCommGroup M] [Module A M] {n : ℕ} (x : Fin n → A) (k : ℕ)
    (z : (⋀[A]^(k + 2) (Fin n → A)) ⊗[A] M) :
    koszulModuleDifferential M x k (koszulModuleDifferential M x (k + 1) z) = 0 :=
  LinearMap.congr_fun (koszulModuleDifferential_comp_koszulModuleDifferential M x k) z

/-- The Koszul chain complex `K(x, M) = K(x) ⊗_A M` of a sequence `x : Fin n → A` with
coefficients in an `A`-module `M`, as an `ℕ`-indexed chain complex in `ModuleCat A`. -/
@[expose] noncomputable def koszulModuleComplex (M : Type v) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) : ChainComplex (ModuleCat.{max u v} A) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of A ((⋀[A]^k (Fin n → A)) ⊗[A] M))
    (fun k ↦ ModuleCat.ofHom (koszulModuleDifferential M x k))
    fun k ↦ ModuleCat.hom_ext (koszulModuleDifferential_comp_koszulModuleDifferential M x k)

@[simp]
theorem koszulModuleComplex_X (M : Type v) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (k : ℕ) :
    (koszulModuleComplex M x).X k = ModuleCat.of A ((⋀[A]^k (Fin n → A)) ⊗[A] M) :=
  rfl

theorem koszulModuleComplex_d (M : Type v) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (k : ℕ) :
    (koszulModuleComplex M x).d (k + 1) k = ModuleCat.ofHom (koszulModuleDifferential M x k) := by
  simp [koszulModuleComplex]

/-- Evaluation of the differential of `koszulModuleComplex M x` in degree `k + 1`. -/
theorem koszulModuleComplex_d_apply (M : Type v) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (k : ℕ) (z : (⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M) :
    ((koszulModuleComplex M x).d (k + 1) k).hom z = koszulModuleDifferential M x k z :=
  congr($(koszulModuleComplex_d M x k).hom z)

end Carriers

/-! ### 2. Exterior-power basis coordinates and Koszul characterization -/

section KoszulCharacterization

variable {A : Type*} [CommRing A]

/-- Decomposition of elements of `(Ideal.span (Set.range x)) • N` as `∑ i, x i • b i` with
`b i ∈ N`. -/
private theorem mem_span_range_smul_iff_exists {M : Type*} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (N : Submodule A M) (z : M) :
    z ∈ Ideal.span (Set.range x) • N ↔ ∃ b : Fin n → M, (∀ i, b i ∈ N) ∧ ∑ i, x i • b i = z := by
  constructor
  · intro hz
    refine Submodule.smul_induction_on hz (fun r hr y hy ↦ ?_) ?_
    · obtain ⟨c, rfl⟩ : r ∈ LinearMap.range (Fintype.linearCombination A x) := by
        rwa [Fintype.range_linearCombination]
      refine ⟨fun i ↦ c i • y, fun i ↦ N.smul_mem (c i) hy, ?_⟩
      simp only [Fintype.linearCombination_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_eq_mul, mul_comm, ← smul_smul]
    · rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
      exact ⟨b₁ + b₂, fun i ↦ N.add_mem (hb₁ i) (hb₂ i),
        by simp [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩
  · rintro ⟨b, hb, rfl⟩
    exact sum_mem fun i _ ↦ Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) (hb i)

/-- Helper: finite sums commute with `⊗ₜ[A]` in the left argument. -/
private theorem finset_sum_tmul {ι P M : Type*} [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (s : Finset ι) (f : ι → P) (m : M) :
    ∑ i ∈ s, f i ⊗ₜ[A] m = (∑ i ∈ s, f i) ⊗ₜ[A] m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_tmul, ih]

/-- Coordinate equivalence `(P ⊗[A] M) ≃ₗ[A] (ι → M)` attached to a finite `A`-basis of `P`. -/
private noncomputable def basisTensorEquiv {ι P M : Type*} [Fintype ι]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M] (b : Module.Basis ι A P) :
    (P ⊗[A] M) ≃ₗ[A] (ι → M) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ (TensorProduct.lid A M).toLinearMap ∘ₗ (b.coord i).rTensor M)
    (∑ i : ι, TensorProduct.mk A P M (b i) ∘ₗ LinearMap.proj i)
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      classical
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply])
    (TensorProduct.ext' fun p m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
        LinearMap.proj_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.mk_apply, LinearMap.id_apply]
      have hstep : ∀ i : ι, b i ⊗ₜ[A] (b.repr p i • m) = (b.repr p i • b i) ⊗ₜ[A] m :=
        fun i ↦ (smul_tmul (b.repr p i) (b i) m).symm
      simp_rw [hstep]
      rw [finset_sum_tmul]
      exact congrArg (· ⊗ₜ[A] m) (b.sum_repr p))

private theorem basisTensorEquiv_tmul {ι P M : Type*} [Fintype ι]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (b : Module.Basis ι A P) (p : P) (m : M) (i : ι) :
    basisTensorEquiv b (p ⊗ₜ[A] m) i = b.repr p i • m := by
  simp [basisTensorEquiv]

private theorem basisTensorEquiv_symm_apply {ι P M : Type*} [Fintype ι]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (b : Module.Basis ι A P) (v : ι → M) :
    (basisTensorEquiv b).symm v = ∑ i : ι, b i ⊗ₜ[A] v i := by
  simp [basisTensorEquiv, LinearMap.sum_apply]

private theorem mem_smul_range_lTensor_subtype_iff {ι P M : Type*} [Fintype ι]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (b : Module.Basis ι A P) (I : Ideal A) (N : Submodule A M) (z : P ⊗[A] M) :
    z ∈ I • LinearMap.range (N.subtype.lTensor P) ↔
      ∀ i : ι, basisTensorEquiv b z i ∈ I • N := by
  constructor
  · intro hz i
    refine Submodule.smul_induction_on hz (fun a ha w hw ↦ ?_)
      (fun u v hu hv ↦ by rw [map_add, Pi.add_apply]; exact add_mem hu hv)
    obtain ⟨w₀, rfl⟩ := hw
    rw [map_smul, Pi.smul_apply]
    refine Submodule.smul_mem_smul ha ?_
    refine TensorProduct.inductionOn w₀ (fun p y ↦ ?_) (fun u v hu hv ↦ ?_)
    · simpa [basisTensorEquiv_tmul] using N.smul_mem (b.repr p i) y.2
    · rw [map_add, map_add, Pi.add_apply]
      exact N.add_mem hu hv
  · intro hz
    rw [← (basisTensorEquiv b).symm_apply_apply z, basisTensorEquiv_symm_apply]
    refine sum_mem fun i _ ↦ ?_
    refine Submodule.smul_induction_on (hz i) (fun a ha y hy ↦ ?_)
      (fun u v hu hv ↦ by rw [tmul_add]; exact add_mem hu hv)
    rw [tmul_smul]
    exact Submodule.smul_mem_smul ha ⟨b i ⊗ₜ[A] ⟨y, hy⟩, rfl⟩

private theorem mem_range_lTensor_subtype_iff {ι P M : Type*} [Fintype ι]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (b : Module.Basis ι A P) (N : Submodule A M) (z : P ⊗[A] M) :
    z ∈ LinearMap.range (N.subtype.lTensor P) ↔ ∀ i : ι, basisTensorEquiv b z i ∈ N := by
  simpa only [← Ideal.one_eq_top, one_smul] using mem_smul_range_lTensor_subtype_iff b ⊤ N z

private theorem mem_smul_top_tensor_iff {ι P M : Type*} [Fintype ι]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (b : Module.Basis ι A P) (I : Ideal A) (z : P ⊗[A] M) :
    z ∈ I • (⊤ : Submodule A (P ⊗[A] M)) ↔
      ∀ i : ι, basisTensorEquiv b z i ∈ I • (⊤ : Submodule A M) := by
  have hrange : LinearMap.range ((⊤ : Submodule A M).subtype.lTensor P) = ⊤ := by
    rw [← top_le_iff]
    intro w _
    exact TensorProduct.inductionOn w (fun p m ↦ ⟨p ⊗ₜ[A] ⟨m, trivial⟩, rfl⟩)
      (fun _ _ hu hv ↦ add_mem hu hv)
  simpa only [hrange] using mem_smul_range_lTensor_subtype_iff b I ⊤ z

/-- Coordinate representation in `ExteriorAlgebra` agrees with the `exteriorPower` basis
representation in matching degree. -/
private theorem exteriorAlgebra_repr_coe {I P : Type*} [LinearOrder I] [Finite I]
    [AddCommGroup P] [Module A P] (b : Module.Basis I A P) {k : ℕ}
    (z : ⋀[A]^k P) (t : Set.powersetCard I k) :
    b.ExteriorAlgebra.repr (z : ExteriorAlgebra A P) t.1 = (b.exteriorPower k).repr z t := by
  let _ : Fintype I := Fintype.ofFinite I
  change b.ExteriorAlgebra.coord t.1 (z : ExteriorAlgebra A P) = _
  conv_lhs => rw [← (b.exteriorPower k).sum_repr z]
  simp only [Submodule.coe_sum, Submodule.coe_smul, ← ExteriorAlgebra.basis_eq_coe_basis,
    map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_boole]
  rw [Finset.sum_eq_single t]
  · simp
  · intro u _ hut
    exact ite_eq_right_iff.mpr fun hval ↦ (hut (Subtype.ext hval)).elim
  · intro ht
    exact (ht (Finset.mem_univ t)).elim

/-- Decomposition of `Fintype.linearCombination A x` in the standard dual basis. -/
private theorem linearCombination_eq_sum_coord {n : ℕ} (x : Fin n → A) :
    Fintype.linearCombination A x = ∑ j : Fin n, x j • (Pi.basisFun A (Fin n)).coord j := by
  refine LinearMap.ext fun v ↦ ?_
  rw [Fintype.linearCombination_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change v j * x j = x j * ((Pi.basisFun A (Fin n)).repr v j)
  rw [Pi.basisFun_repr, mul_comm]

/-- Decomposition of `koszulDifferential (Fintype.linearCombination A x) k` along the standard
coordinate contractions. -/
private theorem koszulDifferential_linearCombination_eq_sum {n : ℕ} (x : Fin n → A) (k : ℕ) :
    TauCeti.koszulDifferential (Fintype.linearCombination A x) k =
      ∑ j : Fin n, x j • TauCeti.koszulDifferential ((Pi.basisFun A (Fin n)).coord j) k := by
  refine LinearMap.ext fun z ↦ Subtype.ext ?_
  simp [TauCeti.coe_koszulDifferential_apply, linearCombination_eq_sum_coord x, map_sum, map_smul]

/-- Coordinate matrix entry of `koszulDifferential (b.coord j) k` in the exterior-power basis. -/
private theorem repr_koszulDifferential_coord {n k : ℕ} (j : Fin n)
    (s : Set.powersetCard (Fin n) (k + 1)) (t : Set.powersetCard (Fin n) k) :
    ((Pi.basisFun A (Fin n)).exteriorPower k).repr
        (TauCeti.koszulDifferential ((Pi.basisFun A (Fin n)).coord j) k
          ((Pi.basisFun A (Fin n)).exteriorPower (k + 1) s)) t =
      if j ∈ s.1 ∧ s.1.erase j = t.1 then
        (TauCeti.ExteriorAlgebra.basisEraseSign j s.1 : ℤ) • (1 : A)
      else 0 := by
  rw [← exteriorAlgebra_repr_coe (Pi.basisFun A (Fin n)), TauCeti.coe_koszulDifferential_apply,
    ← ExteriorAlgebra.basis_eq_coe_basis, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  by_cases hj : j ∈ s.1
  · simp only [hj, ↓reduceIte, true_and, Units.smul_def, map_zsmul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp [hj]

/-- Helper constructing the `(k + 1)`-subset obtained by inserting `j ∉ t.1` into `t`. -/
private def insertPowersetCard {I : Type*} [DecidableEq I] {k : ℕ}
    (t : Set.powersetCard I k) (j : I) (hj : j ∉ t.1) : Set.powersetCard I (k + 1) :=
  Set.powersetCard.ofCard (s := insert j t.1)
    (by rw [Finset.card_insert_of_notMem hj, (t.2 : t.1.card = k)])

@[simp]
private theorem val_insertPowersetCard {I : Type*} [DecidableEq I] {k : ℕ}
    (t : Set.powersetCard I k) (j : I) (hj : j ∉ t.1) :
    (insertPowersetCard t j hj).1 = insert j t.1 :=
  rfl

/-- Explicit coordinate formula for `koszulModuleDifferential M x k` in the standard
exterior-power basis indexed by `Set.powersetCard (Fin n) (k + 1)`. -/
private theorem basisTensorEquiv_koszulModuleDifferential_apply {M : Type*} [AddCommGroup M]
    [Module A M] {n k : ℕ} (x : Fin n → A)
    (z : (⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M) (t : Set.powersetCard (Fin n) k) :
    basisTensorEquiv ((Pi.basisFun A (Fin n)).exteriorPower k)
        (koszulModuleDifferential M x k z) t =
      ∑ j : Fin n, x j •
        (if hj : j ∉ t.1 then
          (TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t.1) : ℤ) •
            basisTensorEquiv ((Pi.basisFun A (Fin n)).exteriorPower (k + 1)) z
              (insertPowersetCard t j hj)
        else 0) := by
  let b := Pi.basisFun A (Fin n)
  let f_k : (⋀[A]^k (Fin n → A)) ⊗[A] M →ₗ[A] (Set.powersetCard (Fin n) k → M) :=
    (basisTensorEquiv (M := M) (b.exteriorPower k)).toLinearMap
  let e_succ := basisTensorEquiv (M := M) (b.exteriorPower (k + 1))
  set v := e_succ z
  have hz_eq : z = ∑ u : Set.powersetCard (Fin n) (k + 1), b.exteriorPower (k + 1) u ⊗ₜ[A] v u := by
    rw [← basisTensorEquiv_symm_apply]
    exact (e_succ.symm_apply_apply z).symm
  have hterm : ∀ u : Set.powersetCard (Fin n) (k + 1),
      f_k (koszulModuleDifferential M x k (b.exteriorPower (k + 1) u ⊗ₜ[A] v u)) t =
        ∑ j : Fin n, x j •
          (if j ∈ u.1 ∧ u.1.erase j = t.1 then
            (TauCeti.ExteriorAlgebra.basisEraseSign j u.1 : ℤ) • v u
          else 0) := fun u ↦ by
    rw [koszulModuleDifferential_tmul, koszulDifferential_linearCombination_eq_sum,
      LinearMap.sum_apply, ← finset_sum_tmul, map_sum f_k, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change basisTensorEquiv (b.exteriorPower k)
      ((x j • TauCeti.koszulDifferential (b.coord j) k (b.exteriorPower (k + 1) u)) ⊗ₜ[A] v u) t = _
    rw [basisTensorEquiv_tmul, map_smul, Finsupp.smul_apply, repr_koszulDifferential_coord]
    by_cases hcond : j ∈ u.1 ∧ u.1.erase j = t.1
    · rw [ite_eq_left hcond, ite_eq_left hcond, smul_assoc, smul_assoc, one_smul]
    · rw [ite_eq_right hcond, ite_eq_right hcond, smul_zero, zero_smul, smul_zero]
  change f_k (koszulModuleDifferential M x k z) t = _
  calc f_k (koszulModuleDifferential M x k z) t
    _ = ∑ u : Set.powersetCard (Fin n) (k + 1),
          f_k (koszulModuleDifferential M x k (b.exteriorPower (k + 1) u ⊗ₜ[A] v u)) t := by
        conv_lhs => rw [hz_eq]
        rw [map_sum (koszulModuleDifferential M x k), map_sum f_k, Finset.sum_apply]
    _ = ∑ j : Fin n, x j •
          (if hj : j ∉ t.1 then
            (TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t.1) : ℤ) •
              v (insertPowersetCard t j hj)
          else 0) := by
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.smul_sum]
        congr 1
        by_cases hj : j ∉ t.1
        · rw [dite_eq_left hj]
          let s₀ : Set.powersetCard (Fin n) (k + 1) := insertPowersetCard t j hj
          rw [Finset.sum_eq_single s₀]
          · have hcond : j ∈ s₀.1 ∧ s₀.1.erase j = t.1 :=
              ⟨Finset.mem_insert_self j t.1, Finset.erase_insert hj⟩
            rw [ite_eq_left hcond]
            rfl
          · intro u _ hus₀
            have hnot : ¬ (j ∈ u.1 ∧ u.1.erase j = t.1) := by
              rintro ⟨hju, her⟩
              exact hus₀ (Subtype.ext (by simp [s₀, ← her, Finset.insert_erase hju]))
            rw [ite_eq_right hnot]
          · intro hs₀
            exact (hs₀ (Finset.mem_univ s₀)).elim
        · rw [dite_eq_right hj]
          push Not at hj
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          have hnot : ¬ (j ∈ u.1 ∧ u.1.erase j = t.1) := by
            rintro ⟨-, her⟩
            exact Finset.notMem_erase j u.1 (her.symm ▸ hj)
          rw [ite_eq_right hnot]

/-- If `x` is $M$-independent, then for every submodule `N ≤ M` and every `k : ℕ`
(corresponding to degree `ℓ = k + 1`), the preimage under `koszulModuleDifferential M x k` of
`J_x • K_k(x, N)` lies in `K_{k + 1}(x, N) ⊔ J_x • K_{k + 1}(x, M)`. -/
theorem comap_koszulModuleDifferential_smul_range_le {M : Type*} [AddCommGroup M] [Module A M]
    {n : ℕ} {x : Fin n → A} (hx : IsIndependentSeq M x) (N : Submodule A M) (k : ℕ) :
    ((Ideal.span (Set.range x) •
        LinearMap.range (N.subtype.lTensor (⋀[A]^k (Fin n → A)))).comap
      (koszulModuleDifferential M x k)) ≤
      LinearMap.range (N.subtype.lTensor (⋀[A]^(k + 1) (Fin n → A))) ⊔
        Ideal.span (Set.range x) • (⊤ : Submodule A ((⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M)) := by
  set Jx := Ideal.span (Set.range x)
  let b := Pi.basisFun A (Fin n)
  intro z hz
  rw [Submodule.mem_comap, mem_smul_range_lTensor_subtype_iff (b.exteriorPower k)] at hz
  set v := basisTensorEquiv (b.exteriorPower (k + 1)) z
  have hv_mem : ∀ s : Set.powersetCard (Fin n) (k + 1), v s ∈ N ⊔ Jx • ⊤ := by
    intro s
    have hs_card : s.1.card = k + 1 := s.2
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hs_card]; exact Nat.succ_pos k)
    let t : Set.powersetCard (Fin n) k :=
      Set.powersetCard.ofCard (by rw [Finset.card_erase_of_mem hj₀, hs_card]; rfl)
    have hzt := hz t
    rw [basisTensorEquiv_koszulModuleDifferential_apply] at hzt
    obtain ⟨y, hyN, hsum⟩ := (mem_span_range_smul_iff_exists x N _).mp hzt
    let w : Fin n → M := fun j ↦
      if hj : j ∉ t.1 then
        (TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t.1) : ℤ) •
          v (insertPowersetCard t j hj)
      else 0
    have hrel : ∑ j : Fin n, x j • (w j - y j) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hsum.symm
    have hwj₀_mem : w j₀ ∈ N ⊔ Jx • ⊤ := by
      have hsub := isIndependentSeq_iff.mp hx (fun j ↦ w j - y j) hrel j₀
      simpa only [add_sub_cancel] using
        Submodule.mem_sup.mpr ⟨y j₀, hyN j₀, w j₀ - y j₀, hsub, rfl⟩
    have hj₀_not : j₀ ∉ t.1 := Finset.notMem_erase j₀ s.1
    have hs_eq : insertPowersetCard t j₀ hj₀_not = s :=
      Subtype.ext (Finset.insert_erase hj₀)
    have hwj₀_eq : w j₀ = (TauCeti.ExteriorAlgebra.basisEraseSign j₀ s.1 : ℤ) • v s := by
      dsimp only [w]
      rw [dite_eq_left hj₀_not, hs_eq]
      change (TauCeti.ExteriorAlgebra.basisEraseSign j₀ (insert j₀ (s.1.erase j₀)) : ℤ) • v s = _
      rw [Finset.insert_erase hj₀]
    rw [hwj₀_eq] at hwj₀_mem
    have hmem2 := zsmul_mem hwj₀_mem (TauCeti.ExteriorAlgebra.basisEraseSign j₀ s.1 : ℤ)
    have hsq : (TauCeti.ExteriorAlgebra.basisEraseSign j₀ s.1 : ℤ) *
        (TauCeti.ExteriorAlgebra.basisEraseSign j₀ s.1 : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [smul_smul, hsq, one_smul] at hmem2
    exact hmem2
  have hv_ex : ∀ s, ∃ a ∈ N, ∃ c ∈ Jx • (⊤ : Submodule A M), a + c = v s :=
    fun s ↦ Submodule.mem_sup.mp (hv_mem s)
  choose vN hvN vJ hvJ hv_eq using hv_ex
  have hz_split : z = (basisTensorEquiv (b.exteriorPower (k + 1))).symm vN +
      (basisTensorEquiv (b.exteriorPower (k + 1))).symm vJ := by
    have hv_fun : v = vN + vJ := funext fun s ↦ (hv_eq s).symm
    rw [← map_add, ← hv_fun, (basisTensorEquiv (b.exteriorPower (k + 1))).symm_apply_apply]
  rw [hz_split]
  exact Submodule.mem_sup.mpr
    ⟨_, (mem_range_lTensor_subtype_iff (b.exteriorPower (k + 1)) N _).mpr (by simp [hvN]),
      _, (mem_smul_top_tensor_iff (b.exteriorPower (k + 1)) Jx _).mpr (by simp [hvJ]), rfl⟩

/-- If `x` is $M$-independent, then `ker (koszulModuleDifferential M x k) ≤ J_x • K_{k + 1}(x, M)`
for every `k : ℕ`. -/
theorem ker_koszulModuleDifferential_le_of_isIndependentSeq {M : Type*} [AddCommGroup M]
    [Module A M] {n : ℕ} {x : Fin n → A} (hx : IsIndependentSeq M x) (k : ℕ) :
    LinearMap.ker (koszulModuleDifferential M x k) ≤
      Ideal.span (Set.range x) • (⊤ : Submodule A ((⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M)) := by
  have h := comap_koszulModuleDifferential_smul_range_le hx (⊥ : Submodule A M) k
  have hbot0 : LinearMap.range ((⊥ : Submodule A M).subtype.lTensor (⋀[A]^k (Fin n → A))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    exact TensorProduct.inductionOn w
      (fun p y ↦ by simp [Submodule.eq_zero_of_bot_submodule y])
      (fun _ _ hu hv ↦ by simp [hu, hv])
  have hbot1 :
      LinearMap.range ((⊥ : Submodule A M).subtype.lTensor (⋀[A]^(k + 1) (Fin n → A))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    exact TensorProduct.inductionOn w
      (fun p y ↦ by simp [Submodule.eq_zero_of_bot_submodule y])
      (fun _ _ hu hv ↦ by simp [hu, hv])
  rw [hbot0, hbot1, Submodule.smul_bot, bot_sup_eq] at h
  exact h

/-- Conversely, if `ker (koszulModuleDifferential M x 0) ≤ J_x • K_1(x, M)`, then `x` is
$M$-independent. -/
theorem isIndependentSeq_of_ker_koszulModuleDifferential_zero_le {M : Type*} [AddCommGroup M]
    [Module A M] {n : ℕ} {x : Fin n → A}
    (hker : LinearMap.ker (koszulModuleDifferential M x 0) ≤
      Ideal.span (Set.range x) • (⊤ : Submodule A ((⋀[A]^1 (Fin n → A)) ⊗[A] M))) :
    IsIndependentSeq M x := by
  rw [isIndependentSeq_iff]
  intro m hm i
  let z : (⋀[A]^1 (Fin n → A)) ⊗[A] M :=
    ∑ j : Fin n, (exteriorPower.oneEquiv A (Fin n → A)).symm (Pi.single j 1) ⊗ₜ[A] m j
  have hz_ker : z ∈ LinearMap.ker (koszulModuleDifferential M x 0) := by
    rw [LinearMap.mem_ker]
    dsimp only [z]
    rw [map_sum]
    have hstep : ∀ j : Fin n,
        koszulModuleDifferential M x 0
            ((exteriorPower.oneEquiv A (Fin n → A)).symm (Pi.single j 1) ⊗ₜ[A] m j) =
          (exteriorPower.zeroEquiv A (Fin n → A)).symm 1 ⊗ₜ[A] (x j • m j) := fun j ↦ by
      rw [koszulModuleDifferential_tmul, TauCeti.koszulDifferential_zero_oneEquiv_symm,
        Fintype.linearCombination_apply_single, one_smul, smul_tmul]
    simp_rw [hstep]
    rw [← tmul_sum, hm, tmul_zero]
  let πi : (⋀[A]^1 (Fin n → A)) ⊗[A] M →ₗ[A] M :=
    (TensorProduct.lid A M).toLinearMap ∘ₗ
      (LinearMap.proj i ∘ₗ (exteriorPower.oneEquiv A (Fin n → A)).toLinearMap).rTensor M
  have hπz : πi z = m i := by
    classical
    simp [πi, z, map_sum, Pi.single_apply]
  have hmem := Submodule.mem_map_of_mem (f := πi) (hker hz_ker)
  rw [hπz, Submodule.map_smul''] at hmem
  exact Submodule.smul_mono le_rfl le_top hmem

/-- A sequence `x` is $M$-independent if and only if
`ker (koszulModuleDifferential M x 0) ≤ J_x • K_1(x, M)`. -/
theorem isIndependentSeq_iff_ker_koszulModuleDifferential_zero_le {M : Type*} [AddCommGroup M]
    [Module A M] {n : ℕ} (x : Fin n → A) :
    IsIndependentSeq M x ↔
      LinearMap.ker (koszulModuleDifferential M x 0) ≤
        Ideal.span (Set.range x) • (⊤ : Submodule A ((⋀[A]^1 (Fin n → A)) ⊗[A] M)) :=
  ⟨fun hx ↦ ker_koszulModuleDifferential_le_of_isIndependentSeq hx 0,
    isIndependentSeq_of_ker_koszulModuleDifferential_zero_le⟩

/-- A sequence `x` is $M$-independent if and only if
`ker (koszulModuleDifferential M x k) ≤ J_x • K_{k + 1}(x, M)` for every `k : ℕ`. -/
theorem isIndependentSeq_iff_forall_ker_koszulModuleDifferential_le {M : Type*} [AddCommGroup M]
    [Module A M] {n : ℕ} (x : Fin n → A) :
    IsIndependentSeq M x ↔
      ∀ k : ℕ, LinearMap.ker (koszulModuleDifferential M x k) ≤
        Ideal.span (Set.range x) • (⊤ : Submodule A ((⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M)) :=
  ⟨ker_koszulModuleDifferential_le_of_isIndependentSeq,
    fun h ↦ isIndependentSeq_of_ker_koszulModuleDifferential_zero_le (h 0)⟩

end KoszulCharacterization

/-! ### 3. Koszul self-duality, pseudo-homotopies, and chain homotopies -/

section Homotopies

variable {A : Type*} [CommRing A]

/-- Linear map `M →ₗ[A] (P →ₗ[A] M)` sending `m` to `z ↦ α z • m`. -/
private def smulRightLinear {P M : Type*} [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (α : P →ₗ[A] A) : M →ₗ[A] (P →ₗ[A] M) where
  toFun m := LinearMap.smulRight α m
  map_add' m₁ m₂ := LinearMap.ext fun z ↦ smul_add (α z) m₁ m₂
  map_smul' r m := LinearMap.ext fun z ↦ (smul_comm r (α z) m).symm

/-- For a finite-free module with basis `b : Module.Basis ι A P`, an `A`-linear map `ψ : P →ₗ[A] M`
lies in `I • ⊤` if and only if `ψ z ∈ I • ⊤` for every `z : P`. -/
private theorem mem_smul_top_linearMap_iff_of_basis {ι P M : Type*} [Finite ι]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (b : Module.Basis ι A P) (I : Ideal A) (ψ : P →ₗ[A] M) :
    ψ ∈ I • (⊤ : Submodule A (P →ₗ[A] M)) ↔
      ∀ z : P, ψ z ∈ I • (⊤ : Submodule A M) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hψ z
    refine Submodule.smul_induction_on hψ (fun a ha θ _ ↦ ?_)
      (fun u v hu hv ↦ by rw [LinearMap.add_apply]; exact add_mem hu hv)
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro hψ
    have hdecomp : ψ = ∑ i : ι, smulRightLinear (b.coord i) (ψ (b i)) := by
      refine LinearMap.ext fun z ↦ ?_
      rw [LinearMap.sum_apply]
      change ψ z = ∑ i : ι, b.repr z i • ψ (b i)
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul ψ (b.repr z i) (b i)
    rw [hdecomp]
    refine sum_mem fun i _ ↦ ?_
    have hmem := Submodule.mem_map_of_mem (f := smulRightLinear (b.coord i)) (hψ (b i))
    rw [Submodule.map_smul''] at hmem
    exact Submodule.smul_mono le_rfl le_top hmem

/-- An `A`-linear map out of `⋀[A]^k (Fin n → A)` lies in `I • ⊤` if and only if all of its values
lie in `I • ⊤`. -/
theorem mem_smul_top_exteriorPower_linearMap_iff {M : Type*} [AddCommGroup M] [Module A M]
    {n k : ℕ} (I : Ideal A) (ψ : ⋀[A]^k (Fin n → A) →ₗ[A] M) :
    ψ ∈ I • (⊤ : Submodule A (⋀[A]^k (Fin n → A) →ₗ[A] M)) ↔
      ∀ z : ⋀[A]^k (Fin n → A), ψ z ∈ I • (⊤ : Submodule A M) :=
  mem_smul_top_linearMap_iff_of_basis ((Pi.basisFun A (Fin n)).exteriorPower k) I ψ

/-- Every Koszul differential `d_x k` of `x : Fin n → A` takes values in `J_x • ⊤`. -/
private theorem koszulDifferential_mem_smul_top {n k : ℕ} (x : Fin n → A)
    (z : ⋀[A]^(k + 1) (Fin n → A)) :
    TauCeti.koszulDifferential (Fintype.linearCombination A x) k z ∈
      Ideal.span (Set.range x) • (⊤ : Submodule A (⋀[A]^k (Fin n → A))) := by
  rw [koszulDifferential_linearCombination_eq_sum, LinearMap.sum_apply]
  exact sum_mem fun j _ ↦
    Submodule.smul_mem_smul (Ideal.subset_span ⟨j, rfl⟩) Submodule.mem_top

/-- Complement bijection `Set.powersetCard (Fin n) p ≃ Set.powersetCard (Fin n) q` when
`p + q = n`. -/
private def complPowersetCard {p q n : ℕ} (hpq : p + q = n) :
    Set.powersetCard (Fin n) p ≃ Set.powersetCard (Fin n) q where
  toFun s := Set.powersetCard.ofCard (s := s.1ᶜ)
    (by
      have hs : s.1.card = p := s.2
      rw [Finset.card_compl, Fintype.card_fin, hs]
      omega)
  invFun u := Set.powersetCard.ofCard (s := u.1ᶜ)
    (by
      have hu : u.1.card = q := u.2
      rw [Finset.card_compl, Fintype.card_fin, hu]
      omega)
  left_inv s := Subtype.ext (compl_compl s.1)
  right_inv u := Subtype.ext (compl_compl u.1)

/-- Sign `(-1)^(∑_{a ∈ u} a)` used in Koszul self-duality on `Fin n`. -/
private def koszulDualitySign {n : ℕ} (u : Finset (Fin n)) : ℤˣ :=
  (-1 : ℤˣ) ^ (∑ a ∈ u, (a : ℕ))

/-- Sign compatibility between Koszul contraction and complementation on `Fin n`. -/
private theorem koszulDualitySign_mul_basisEraseSign {n : ℕ} (t : Finset (Fin n)) (j : Fin n)
    (hj : j ∉ t) :
    koszulDualitySign t * TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t) =
      koszulDualitySign (insert j t) * TauCeti.ExteriorAlgebra.basisEraseSign j (tᶜ) := by
  have hduality : koszulDualitySign (insert j t) = (-1 : ℤˣ) ^ (j : ℕ) * koszulDualitySign t := by
    simp only [koszulDualitySign, Finset.sum_insert hj, pow_add]
  have hfilt_ins : (insert j t).filter (fun a ↦ a < j) = t.filter (fun a ↦ a < j) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨ha, hlt⟩ ↦ ⟨ha.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨ha, hlt⟩ ↦ ⟨Or.inr ha, hlt⟩⟩
  have hpart : (t.filter (fun a ↦ a < j)).card + (tᶜ.filter (fun a ↦ a < j)).card = (j : ℕ) := by
    have hunion : t.filter (fun a ↦ a < j) ∪ tᶜ.filter (fun a ↦ a < j) = Finset.Iio j := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iio]
      tauto
    have hdisj : Disjoint (t.filter (fun a ↦ a < j)) (tᶜ.filter (fun a ↦ a < j)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Fin.card_Iio]
  rw [hduality, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilt_ins, ← hpart,
    pow_add]
  set s₁ := (-1 : ℤˣ) ^ (t.filter (fun a ↦ a < j)).card
  set s₂ := (-1 : ℤˣ) ^ (tᶜ.filter (fun a ↦ a < j)).card
  have hsq : s₂ * s₂ = 1 := Int.units_mul_self s₂
  calc koszulDualitySign t * s₁
    _ = s₁ * (s₂ * s₂) * koszulDualitySign t := by rw [hsq, mul_one, mul_comm]
    _ = s₁ * s₂ * koszulDualitySign t * s₂ := by ac_rfl

/-- Koszul self-duality isomorphism `Hom_A(⋀^p(A^n), M) ≃ₗ[A] ⋀^q(A^n) ⊗_A M` for `p + q = n`. -/
private noncomputable def koszulDualEquiv (M : Type*) [AddCommGroup M] [Module A M]
    {p q n : ℕ} (hpq : p + q = n) :
    (⋀[A]^p (Fin n → A) →ₗ[A] M) ≃ₗ[A] ((⋀[A]^q (Fin n → A)) ⊗[A] M) :=
  let b := Pi.basisFun A (Fin n)
  let cEquiv : (Set.powersetCard (Fin n) p → M) ≃ₗ[A] (Set.powersetCard (Fin n) q → M) :=
    LinearEquiv.ofLinearMap
      { toFun := fun w u ↦ (koszulDualitySign ((complPowersetCard hpq).symm u).1 : ℤ) •
            w ((complPowersetCard hpq).symm u)
        map_add' := fun w₁ w₂ ↦ funext fun u ↦ smul_add _ _ _
        map_smul' := fun r w ↦ funext fun u ↦ (smul_comm r _ _).symm }
      { toFun := fun v s ↦ (koszulDualitySign s.1 : ℤ) • v (complPowersetCard hpq s)
        map_add' := fun v₁ v₂ ↦ funext fun s ↦ smul_add _ _ _
        map_smul' := fun r v ↦ funext fun s ↦ (smul_comm r _ _).symm }
      (LinearMap.ext fun v ↦ funext fun u ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.apply_symm_apply, LinearMap.id_apply]
        have hsq : (koszulDualitySign ((complPowersetCard hpq).symm u).1 : ℤ) *
            (koszulDualitySign ((complPowersetCard hpq).symm u).1 : ℤ) = 1 := by
          rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
        rw [smul_smul, hsq, one_smul])
      (LinearMap.ext fun w ↦ funext fun s ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.symm_apply_apply, LinearMap.id_apply]
        have hsq : (koszulDualitySign s.1 : ℤ) * (koszulDualitySign s.1 : ℤ) = 1 := by
          rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
        rw [smul_smul, hsq, one_smul])
  (((b.exteriorPower p).constr A).symm.trans cEquiv).trans
    (basisTensorEquiv (b.exteriorPower q)).symm

private theorem basisTensorEquiv_koszulDualEquiv_apply {M : Type*} [AddCommGroup M] [Module A M]
    {p q n : ℕ} (hpq : p + q = n) (φ : ⋀[A]^p (Fin n → A) →ₗ[A] M)
    (u : Set.powersetCard (Fin n) q) :
    basisTensorEquiv ((Pi.basisFun A (Fin n)).exteriorPower q) (koszulDualEquiv M hpq φ) u =
      (koszulDualitySign ((complPowersetCard hpq).symm u).1 : ℤ) •
        φ ((Pi.basisFun A (Fin n)).exteriorPower p ((complPowersetCard hpq).symm u)) := by
  simp [koszulDualEquiv, Module.Basis.constr_symm_apply]

/-- Koszul self-duality intertwines precomposition with `koszulDifferential` and
`koszulModuleDifferential`. -/
private theorem koszulModuleDifferential_koszulDualEquiv {M : Type*} [AddCommGroup M] [Module A M]
    {k m n : ℕ} (hkm1 : k + (m + 1) = n) (hkm2 : (k + 1) + m = n) (x : Fin n → A)
    (φ : ⋀[A]^k (Fin n → A) →ₗ[A] M) :
    koszulModuleDifferential M x m (koszulDualEquiv M hkm1 φ) =
      koszulDualEquiv M hkm2
        (φ ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination A x) k) := by
  let b := Pi.basisFun A (Fin n)
  apply (basisTensorEquiv (b.exteriorPower m)).injective
  ext u
  rw [basisTensorEquiv_koszulModuleDifferential_apply, basisTensorEquiv_koszulDualEquiv_apply]
  set s : Set.powersetCard (Fin n) (k + 1) := (complPowersetCard hkm2).symm u
  have hs_val : s.1 = u.1ᶜ := rfl
  have hφ_ds : φ (TauCeti.koszulDifferential (Fintype.linearCombination A x) k
      (b.exteriorPower (k + 1) s)) =
      ∑ j : Fin n, x j •
        (if hj : j ∈ s.1 then
          (TauCeti.ExteriorAlgebra.basisEraseSign j s.1 : ℤ) •
            φ (b.exteriorPower k (Set.powersetCard.ofCard
              (by
                have hs_c : s.1.card = k + 1 := s.2
                rw [Finset.card_erase_of_mem hj, hs_c]
                rfl)))
        else 0) := by
    rw [koszulDifferential_linearCombination_eq_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul]
    congr 1
    conv_lhs =>
      rw [← (b.exteriorPower k).sum_repr
        (TauCeti.koszulDifferential (b.coord j) k (b.exteriorPower (k + 1) s))]
    rw [map_sum]
    by_cases hj : j ∈ s.1
    · rw [dite_eq_left hj]
      let t₀ : Set.powersetCard (Fin n) k := Set.powersetCard.ofCard
        (by have hs_c : s.1.card = k + 1 := s.2; rw [Finset.card_erase_of_mem hj, hs_c]; rfl)
      rw [Finset.sum_eq_single t₀]
      · rw [map_smul, repr_koszulDifferential_coord, ite_eq_left ⟨hj, rfl⟩, smul_assoc, one_smul]
      · intro t _ htt₀
        have hnot : ¬ (j ∈ s.1 ∧ s.1.erase j = t.1) := by
          rintro ⟨-, her⟩
          exact htt₀ (Subtype.ext her.symm)
        rw [repr_koszulDifferential_coord, ite_eq_right hnot, zero_smul, map_zero]
      · intro ht₀
        exact (ht₀ (Finset.mem_univ t₀)).elim
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ¬ (j ∈ s.1 ∧ s.1.erase j = t.1) := fun h ↦ hj h.1
      rw [repr_koszulDifferential_coord, ite_eq_right hnot, zero_smul, map_zero]
  rw [LinearMap.comp_apply, hφ_ds, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm (koszulDualitySign s.1 : ℤ) (x j)]
  congr 1
  by_cases hj : j ∉ u.1
  · have hjs : j ∈ s.1 := by rw [hs_val]; exact Finset.mem_compl.mpr hj
    rw [dite_eq_left hj, dite_eq_left hjs, basisTensorEquiv_koszulDualEquiv_apply]
    let t₀ : Set.powersetCard (Fin n) k := Set.powersetCard.ofCard
      (by have hs_c : s.1.card = k + 1 := s.2; rw [Finset.card_erase_of_mem hjs, hs_c]; rfl)
    have ht₀_val : t₀.1 = s.1.erase j := rfl
    have hcomp_eq : (complPowersetCard hkm1).symm (insertPowersetCard u j hj) = t₀ := by
      apply Subtype.ext
      change (insert j u.1)ᶜ = s.1.erase j
      rw [hs_val]
      ext a
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [hcomp_eq, smul_smul, smul_smul]
    congr 1
    have hjt₀ : j ∉ t₀.1 := Finset.notMem_erase j s.1
    have hins : insert j t₀.1 = s.1 := Finset.insert_erase hjs
    have htc : t₀.1ᶜ = insert j u.1 := by
      rw [ht₀_val, hs_val]
      ext a
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hsign := koszulDualitySign_mul_basisEraseSign t₀.1 j hjt₀
    rw [hins, htc] at hsign
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    set b₁ := TauCeti.ExteriorAlgebra.basisEraseSign j s.1
    set b₂ := TauCeti.ExteriorAlgebra.basisEraseSign j (insert j u.1)
    calc b₂ * koszulDualitySign t₀.1
      _ = koszulDualitySign t₀.1 * b₂ := mul_comm _ _
      _ = (koszulDualitySign t₀.1 * b₁) * b₁ * b₂ := by
          rw [mul_assoc (koszulDualitySign t₀.1), Int.units_mul_self, mul_one]
      _ = koszulDualitySign s.1 * b₁ * (b₂ * b₂) := by
          rw [hsign]
          ac_rfl
      _ = koszulDualitySign s.1 * b₁ := by
          rw [Int.units_mul_self, mul_one]
  · have hjs : ¬ j ∈ s.1 := by rw [hs_val, Finset.mem_compl]; exact hj
    rw [dite_eq_right hj, dite_eq_right hjs, smul_zero]

/-- Pseudo-homotopy lifting modulo `J_x M`: if `x : Fin n → A` is $M$-independent, `k + 1 ≤ n`,
`f : N →ₗ[A] M`, `φ : ⋀^k(A^n) →ₗ[A] M`, and `μ ∈ J_x • Hom_A(⋀^{k + 1}(A^n), N)` satisfy
`φ ∘ₗ d_x k = f ∘ₗ μ`, then there exists `h : ⋀^k(A^n) →ₗ[A] N` such that
`φ - f ∘ₗ h ∈ J_x • Hom_A(⋀^k(A^n), M)` (equivalently `∀ z, φ z - f (h z) ∈ J_x • ⊤`). -/
theorem exists_linearMap_sub_comp_mem_smul_of_comp_koszulDifferential
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {n k : ℕ} (hk : k + 1 ≤ n) {x : Fin n → A} (hx : IsIndependentSeq M x)
    (f : N →ₗ[A] M) (φ : ⋀[A]^k (Fin n → A) →ₗ[A] M)
    (μ : ⋀[A]^(k + 1) (Fin n → A) →ₗ[A] N)
    (hμ : μ ∈ Ideal.span (Set.range x) • (⊤ : Submodule A (⋀[A]^(k + 1) (Fin n → A) →ₗ[A] N)))
    (hcomm : φ ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination A x) k = f ∘ₗ μ) :
    ∃ h : ⋀[A]^k (Fin n → A) →ₗ[A] N,
      φ - f ∘ₗ h ∈ Ideal.span (Set.range x) • (⊤ : Submodule A (⋀[A]^k (Fin n → A) →ₗ[A] M)) ∧
        ∀ z : ⋀[A]^k (Fin n → A),
          φ z - f (h z) ∈ Ideal.span (Set.range x) • (⊤ : Submodule A M) := by
  set Jx := Ideal.span (Set.range x)
  let b := Pi.basisFun A (Fin n)
  let m : ℕ := n - (k + 1)
  have hkm1 : k + (m + 1) = n := by omega
  have hkm2 : (k + 1) + m = n := by omega
  let N' : Submodule A M := LinearMap.range f
  have hμ_val : ∀ z, f (μ z) ∈ Jx • N' := by
    intro z
    have hz := (mem_smul_top_exteriorPower_linearMap_iff Jx μ).mp hμ z
    have hmap := Submodule.mem_map_of_mem (f := f) hz
    rw [Submodule.map_smul'', Submodule.map_top] at hmap
    exact hmap
  have hdual_mem : koszulModuleDifferential M x m (koszulDualEquiv M hkm1 φ) ∈
      Jx • LinearMap.range (N'.subtype.lTensor (⋀[A]^m (Fin n → A))) := by
    rw [koszulModuleDifferential_koszulDualEquiv hkm1 hkm2, hcomm,
      mem_smul_range_lTensor_subtype_iff (b.exteriorPower m)]
    intro u
    rw [basisTensorEquiv_koszulDualEquiv_apply]
    exact zsmul_mem (hμ_val _) _
  have hpre := comap_koszulModuleDifferential_smul_range_le hx N' m hdual_mem
  obtain ⟨zN, hzN, zJ, hzJ, hsum⟩ := Submodule.mem_sup.mp hpre
  rw [mem_range_lTensor_subtype_iff (b.exteriorPower (m + 1))] at hzN
  rw [mem_smul_top_tensor_iff (b.exteriorPower (m + 1))] at hzJ
  let g : ⋀[A]^k (Fin n → A) →ₗ[A] M := (koszulDualEquiv M hkm1).symm zN
  let ρ : ⋀[A]^k (Fin n → A) →ₗ[A] M := (koszulDualEquiv M hkm1).symm zJ
  have hφ_split : φ = g + ρ := by
    apply (koszulDualEquiv M hkm1).injective
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hsum]
  have hg_mem : ∀ t : Set.powersetCard (Fin n) k, g (b.exteriorPower k t) ∈ N' := by
    intro t
    have ht := hzN (complPowersetCard hkm1 t)
    have heq := basisTensorEquiv_koszulDualEquiv_apply hkm1 g (complPowersetCard hkm1 t)
    rw [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] at heq
    rw [heq] at ht
    have ht2 := zsmul_mem ht (koszulDualitySign t.1 : ℤ)
    have hsq : (koszulDualitySign t.1 : ℤ) * (koszulDualitySign t.1 : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [smul_smul, hsq, one_smul] at ht2
    exact ht2
  have hρ_mem : ∀ t : Set.powersetCard (Fin n) k,
      ρ (b.exteriorPower k t) ∈ Jx • (⊤ : Submodule A M) := by
    intro t
    have ht := hzJ (complPowersetCard hkm1 t)
    have heq := basisTensorEquiv_koszulDualEquiv_apply hkm1 ρ (complPowersetCard hkm1 t)
    rw [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] at heq
    rw [heq] at ht
    have ht2 := zsmul_mem ht (koszulDualitySign t.1 : ℤ)
    have hsq : (koszulDualitySign t.1 : ℤ) * (koszulDualitySign t.1 : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [smul_smul, hsq, one_smul] at ht2
    exact ht2
  choose c hc using hg_mem
  let h : ⋀[A]^k (Fin n → A) →ₗ[A] N := (b.exteriorPower k).constr A c
  have hfh : f ∘ₗ h = g := by
    refine (b.exteriorPower k).ext fun t ↦ ?_
    rw [LinearMap.comp_apply, Module.Basis.constr_basis (b.exteriorPower k) A c t, hc t]
  have hsub_eq : φ - f ∘ₗ h = ρ := by rw [hφ_split, hfh, add_sub_cancel_left]
  have hρ_all : ∀ z : ⋀[A]^k (Fin n → A), ρ z ∈ Jx • (⊤ : Submodule A M) := by
    intro z
    rw [← (b.exteriorPower k).sum_repr z, map_sum]
    exact sum_mem fun t _ ↦ by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hρ_mem t)
  refine ⟨h, ?_, fun z ↦ ?_⟩
  · rw [hsub_eq, mem_smul_top_exteriorPower_linearMap_iff]
    exact hρ_all
  · change (φ - f ∘ₗ h) z ∈ Jx • ⊤
    rw [hsub_eq]
    exact hρ_all z

/-- Dependent function update at a single `ℕ` index. -/
private def updateDep {F : ℕ → Type*} (h : ∀ k, F k) (i : ℕ) (v : F i) (k : ℕ) : F k :=
  if hki : k = i then hki ▸ v else h k

private theorem updateDep_self {F : ℕ → Type*} (h : ∀ k, F k) (i : ℕ) (v : F i) :
    updateDep h i v i = v := by
  simp [updateDep]

private theorem updateDep_of_ne {F : ℕ → Type*} (h : ∀ k, F k) {i k : ℕ} (v : F i) (hne : k ≠ i) :
    updateDep h i v k = h k :=
  dite_eq_right hne

/-- Universe-polymorphic chain-homotopy replacement for linear maps out of the Koszul complex
`K(x)` into an arbitrary `ℕ`-indexed chain complex of `A`-modules `(C, dC)`. -/
private theorem exists_chainHomotopy_koszul_values_mem_smul
    {C : ℕ → Type*} [∀ ℓ, AddCommGroup (C ℓ)] [∀ ℓ, Module A (C ℓ)]
    (dC : ∀ k, C (k + 1) →ₗ[A] C k) (hdC : ∀ k, dC k ∘ₗ dC (k + 1) = 0)
    {n : ℕ} {x : Fin n → A} (hind : ∀ ℓ, IsIndependentSeq (C ℓ) x)
    (φ : ∀ ℓ, ⋀[A]^ℓ (Fin n → A) →ₗ[A] C ℓ)
    (hφ : ∀ k, dC k ∘ₗ φ (k + 1) =
      φ k ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination A x) k)
    (hφn : ∀ z, φ n z ∈ Ideal.span (Set.range x) • (⊤ : Submodule A (C n))) :
    ∃ (ψ : ∀ ℓ, ⋀[A]^ℓ (Fin n → A) →ₗ[A] C ℓ)
      (h : ∀ k, ⋀[A]^k (Fin n → A) →ₗ[A] C (k + 1)),
      (∀ k, dC k ∘ₗ ψ (k + 1) =
        ψ k ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination A x) k) ∧
      φ 0 - ψ 0 = dC 0 ∘ₗ h 0 ∧
      (∀ k, φ (k + 1) - ψ (k + 1) =
        dC (k + 1) ∘ₗ h (k + 1) +
          h k ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination A x) k) ∧
      (∀ ℓ z, ψ ℓ z ∈ Ideal.span (Set.range x) • (⊤ : Submodule A (C ℓ))) := by
  set Jx := Ideal.span (Set.range x)
  let dx := fun k ↦ TauCeti.koszulDifferential (Fintype.linearCombination A x) k
  have hind_step : ∀ r : ℕ,
      ∃ h : ∀ k, ⋀[A]^k (Fin n → A) →ₗ[A] C (k + 1),
        (∀ k, n ≤ k → h k = 0) ∧
        (∀ k, n - r ≤ k → k ≤ n → ∀ z, (φ k - dC k ∘ₗ h k) z ∈ Jx • (⊤ : Submodule A (C k))) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun k hle1 hle2 z ↦ ?_⟩
      have hkn : k = n := by omega
      subst hkn
      simpa using hφn z
    | succ r ih =>
      obtain ⟨h, h_hi, h_lo⟩ := ih
      by_cases hrn : n ≤ r
      · refine ⟨h, h_hi, fun k hle1 hle2 z ↦ h_lo k (by omega) hle2 z⟩
      · push Not at hrn
        let i : ℕ := n - (r + 1)
        have hi_succ : i + 1 = n - r := by omega
        have hi_le : i + 1 ≤ n := by omega
        let μ : ⋀[A]^(i + 1) (Fin n → A) →ₗ[A] C (i + 1) := φ (i + 1) - dC (i + 1) ∘ₗ h (i + 1)
        have hμ_mem : μ ∈ Jx • (⊤ : Submodule A (⋀[A]^(i + 1) (Fin n → A) →ₗ[A] C (i + 1))) :=
          (mem_smul_top_exteriorPower_linearMap_iff Jx μ).mpr
            (h_lo (i + 1) (by omega) hi_le)
        have hcomm : φ i ∘ₗ dx i = dC i ∘ₗ μ := by
          dsimp only [μ, dx]
          rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, hdC i, LinearMap.zero_comp, sub_zero,
            ← hφ i]
        obtain ⟨hi, -, hhi_val⟩ :=
          exists_linearMap_sub_comp_mem_smul_of_comp_koszulDifferential hi_le (hind i)
            (dC i) (φ i) μ hμ_mem hcomm
        refine ⟨updateDep h i hi, fun k hnk ↦ ?_, fun k hle1 hle2 z ↦ ?_⟩
        · rw [updateDep_of_ne h hi (by omega)]
          exact h_hi k hnk
        · by_cases hki : k = i
          · subst hki
            rw [updateDep_self]
            exact hhi_val z
          · rw [updateDep_of_ne h hi hki]
            exact h_lo k (by omega) hle2 z
  obtain ⟨h, -, h_mem⟩ := hind_step n
  let ψ : ∀ ℓ, ⋀[A]^ℓ (Fin n → A) →ₗ[A] C ℓ := fun ℓ ↦
    match ℓ with
    | 0 => φ 0 - dC 0 ∘ₗ h 0
    | k + 1 => φ (k + 1) - (dC (k + 1) ∘ₗ h (k + 1) + h k ∘ₗ dx k)
  refine ⟨ψ, h, fun k ↦ ?_, ?_, fun k ↦ ?_, fun ℓ z ↦ ?_⟩
  · cases k with
    | zero =>
      refine LinearMap.ext fun z ↦ ?_
      change dC 0 ((φ 1 - (dC 1 ∘ₗ h 1 + h 0 ∘ₗ dx 0)) z) =
        (φ 0 - dC 0 ∘ₗ h 0) (dx 0 z)
      have h1 := LinearMap.congr_fun (hdC 0) (h 1 z)
      have h2 := LinearMap.congr_fun (hφ 0) z
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
        LinearMap.zero_apply] at h1 h2 ⊢
      rw [h1, h2]
      abel
    | succ m =>
      refine LinearMap.ext fun z ↦ ?_
      change dC (m + 1) ((φ (m + 2) - (dC (m + 2) ∘ₗ h (m + 2) + h (m + 1) ∘ₗ dx (m + 1))) z) =
        (φ (m + 1) - (dC (m + 1) ∘ₗ h (m + 1) + h m ∘ₗ dx m)) (dx (m + 1) z)
      have h1 := LinearMap.congr_fun (hdC (m + 1)) (h (m + 2) z)
      have h2 := LinearMap.congr_fun (hφ (m + 1)) z
      have h3 : dx m (dx (m + 1) z) = 0 :=
        TauCeti.koszulDifferential_koszulDifferential _ m z
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
        LinearMap.zero_apply] at h1 h2 ⊢
      rw [h1, h2, h3, map_zero]
      abel
  · dsimp only [ψ]
    abel
  · dsimp only [ψ]
    abel
  · by_cases hℓ : ℓ ≤ n
    · cases ℓ with
      | zero => exact h_mem 0 (by omega) hℓ z
      | succ k =>
        dsimp only [ψ]
        have h1 : (φ (k + 1) - dC (k + 1) ∘ₗ h (k + 1)) z ∈ Jx • (⊤ : Submodule A (C (k + 1))) :=
          h_mem (k + 1) (by omega) hℓ z
        have h2 : h k (dx k z) ∈ Jx • (⊤ : Submodule A (C (k + 1))) := by
          have hdx := Submodule.mem_map_of_mem (f := h k) (koszulDifferential_mem_smul_top x z)
          rw [Submodule.map_smul''] at hdx
          exact Submodule.smul_mono le_rfl le_top hdx
        have heq : (φ (k + 1) - (dC (k + 1) ∘ₗ h (k + 1) + h k ∘ₗ dx k)) z =
            (φ (k + 1) - dC (k + 1) ∘ₗ h (k + 1)) z - h k (dx k z) := by
          simp [sub_add_eq_sub_sub]
        rw [heq]
        exact sub_mem h1 h2
    · push Not at hℓ
      rcases subsingleton_or_nontrivial A with _ | _
      · have _ : Subsingleton (C ℓ) := Module.subsingleton A (C ℓ)
        rw [Subsingleton.elim (ψ ℓ z) 0]
        exact zero_mem _
      · have hz0 : z = 0 :=
          exteriorPower.eq_zero_of_finrank_lt ℓ (by simpa using hℓ) z
        rw [hz0, map_zero]
        exact zero_mem _

/-- If `x : Fin n → A` is `(C.X ℓ)`-independent for every degree `ℓ` of a chain complex
`C : ChainComplex (ModuleCat A) ℕ`, then any chain map `φ : K(x) ⟶ C` whose degree-`n` component
takes values in `J_x • ⊤` is chain-homotopic to a chain map `ψ : K(x) ⟶ C` taking values in
`J_x • ⊤` in every degree. -/
theorem exists_homotopy_koszulComplex_values_mem_smul {C : ChainComplex (ModuleCat A) ℕ}
    {n : ℕ} {x : Fin n → A} (hind : ∀ ℓ, IsIndependentSeq (C.X ℓ) x)
    (φ : TauCeti.koszulComplex (Fintype.linearCombination A x) ⟶ C)
    (hφn : ∀ z, (φ.f n).hom z ∈ Ideal.span (Set.range x) • (⊤ : Submodule A (C.X n))) :
    ∃ ψ : TauCeti.koszulComplex (Fintype.linearCombination A x) ⟶ C,
      Nonempty (Homotopy φ ψ) ∧
      ∀ ℓ z, (ψ.f ℓ).hom z ∈ Ideal.span (Set.range x) • (⊤ : Submodule A (C.X ℓ)) := by
  let φ_lin := Fintype.linearCombination A x
  have hKd : ∀ k, ((TauCeti.koszulComplex φ_lin).d (k + 1) k).hom =
      TauCeti.koszulDifferential φ_lin k :=
    fun k ↦ congrArg ModuleCat.Hom.hom (TauCeti.koszulComplex_d φ_lin k)
  have hdC : ∀ k, (C.d (k + 1) k).hom ∘ₗ (C.d (k + 2) (k + 1)).hom = 0 := fun k ↦ by
    have h := congrArg ModuleCat.Hom.hom (C.d_comp_d (k + 2) (k + 1) k)
    rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at h
    exact h
  have hφ_comm : ∀ k, (C.d (k + 1) k).hom ∘ₗ (φ.f (k + 1)).hom =
      (φ.f k).hom ∘ₗ TauCeti.koszulDifferential φ_lin k := fun k ↦ by
    have h := congrArg ModuleCat.Hom.hom (φ.comm (k + 1) k)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, hKd k] at h
    exact h
  obtain ⟨ψ_fun, h_fun, hψ_comm, hcomm0, hcomm_succ, hψ_mem⟩ :=
    exists_chainHomotopy_koszul_values_mem_smul
      (fun k ↦ (C.d (k + 1) k).hom) hdC hind (fun ℓ ↦ (φ.f ℓ).hom) hφ_comm hφn
  let ψ_hom : ∀ ℓ, (TauCeti.koszulComplex φ_lin).X ℓ ⟶ C.X ℓ := fun ℓ ↦ ModuleCat.ofHom (ψ_fun ℓ)
  let ψ : TauCeti.koszulComplex φ_lin ⟶ C := ChainComplex.ofHom ψ_hom fun k ↦
    ModuleCat.hom_ext <| by
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, hKd k]
      exact hψ_comm k
  let h_hom : ∀ k, (TauCeti.koszulComplex φ_lin).X k ⟶ C.X (k + 1) :=
    fun k ↦ ModuleCat.ofHom (h_fun k)
  have h0 : (φ - ψ).f 0 = h_hom 0 ≫ C.d 1 0 := ModuleCat.hom_ext <| by
    rw [HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, ModuleCat.hom_comp]
    exact hcomm0
  have hsucc : ∀ k, (φ - ψ).f (k + 1) =
      (TauCeti.koszulComplex φ_lin).d (k + 1) k ≫ h_hom k +
        h_hom (k + 1) ≫ C.d (k + 2) (k + 1) := fun k ↦
    ModuleCat.hom_ext <| by
      rw [HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, ModuleCat.hom_add,
        ModuleCat.hom_comp, ModuleCat.hom_comp, hKd k]
      exact (hcomm_succ k).trans (add_comm _ _)
  let H₀ : Homotopy (φ - ψ) 0 := Homotopy.mkChainComplex (φ - ψ) h_hom h0 hsucc
  exact ⟨ψ, ⟨Homotopy.equivSubZero.symm H₀⟩, hψ_mem⟩

end Homotopies

end Papers.arxiv_2204_07006

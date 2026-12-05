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

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2204_07006.KoszulComplex
public import TauCeti.RingTheory.FittingIdeal.Basic

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Linkage of Independent Sequences and Fitting Ideals via the Koszul Complex

Descent of $M$-independence along $J_x \le J_u$, submodule and ideal linkage under $x = u W$,
computation of $\mathrm{Fit}_{A / J_x}(J_u / J_x)$, non-membership $\det W \notin J_x$ with
$\mu_A(J_u) = \mu_A(J_x) = n$, and failure of descent for strong independence in $k[X] / (X^8)$,
formalized under standard Lean axioms following Theorem 1.1, Theorem 3.4, and Remark 3.6 of
Sylvain Brochard, *Independent sequences and freeness criteria* (`arXiv:2204.07006`).

## Main declarations

* `IsIndependentSeq.of_span_le`, `IsIndependentSeq.of_vecMul`, `IsIndependentSeq.of_mulVec`: 3.4(1).
* `submoduleColon_smul_eq_sup_det`, `submoduleColon_smul_sup_det_eq_smul`,
  `annihilator_quotient_comap_smul_eq_annihilator_quotient_sup_det`,
  `annihilator_quotient_comap_sup_det_eq_annihilator_quotient_smul`: Theorem 3.4(2).
* `isIndependentSeq_ring_of_annihilator_quotient_eq`,
  `isIndependentSeq_ring_of_span_le_of_annihilator_quotient_eq`,
  `colon_eq_sup_det_of_annihilator_quotient_eq`, `colon_sup_det_eq_of_annihilator_quotient_eq`,
  `annihilator_quotient_sup_det_eq_of_annihilator_quotient_eq`,
  `annihilator_quotient_smul_eq_of_annihilator_quotient_eq`,
  `fittingIdeal_quotient_comap_zero_eq_span_det`: Theorem 3.4(3).
* `det_notMem_span_of_isIndependentSeq`, `spanFinrank_eq_of_isIndependentSeq_of_span_le`,
  `koszulLinkage_mulVec`: Theorem 3.4(4) and Theorem 1.1.
* `isStronglyIndependentSeq_pow_four_mod_pow_eight`, `isIndependentSeq_pow_three_mod_pow_eight`,
  `not_isStronglyIndependentSeq_pow_three_mod_pow_eight`: Remark 3.6.
-/

public section
namespace Papers.arxiv_2204_07006
open CliffordAlgebra Pointwise TensorProduct
open scoped Matrix

/-! ### 1. Exterior-power coordinate and Koszul chain-homotopy helpers -/

section KoszulHelpers
variable {A : Type*} [CommRing A]

private theorem map_mem_smul_top {P Q : Type*} [AddCommGroup P] [Module A P] [AddCommGroup Q]
    [Module A Q] (f : P →ₗ[A] Q) {I J : Ideal A} (hle : I ≤ J)
    {z : P} (hz : z ∈ I • (⊤ : Submodule A P)) : f z ∈ J • (⊤ : Submodule A Q) := by
  have hm := Submodule.mem_map_of_mem (f := f) hz
  rw [Submodule.map_smul''] at hm; exact Submodule.smul_mono hle le_top hm
private theorem mem_span_range_smul_iff_exists {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → A) (N : Submodule A M) (z : M) :
    z ∈ Ideal.span (Set.range x) • N ↔ ∃ b : Fin n → M, (∀ i, b i ∈ N) ∧ ∑ i, x i • b i = z := by
  refine ⟨fun hz ↦ Submodule.smul_induction_on hz (fun r hr y hy ↦ ?_) ?_, fun ⟨b, hb, h⟩ ↦
    h ▸ sum_mem fun i _ ↦ Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self i)) (hb i)⟩
  · obtain ⟨c, rfl⟩ : r ∈ LinearMap.range (Fintype.linearCombination A x) := by
      rwa [Fintype.range_linearCombination]
    refine ⟨fun i ↦ c i • y, fun i ↦ N.smul_mem (c i) hy, ?_⟩
    simp only [Fintype.linearCombination_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_eq_mul, mul_comm, ← smul_smul]
  · rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    exact ⟨b₁ + b₂, fun i ↦ N.add_mem (hb₁ i) (hb₂ i),
      by simp [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩
private noncomputable def basisTensorEquiv {ι P M : Type*} [Fintype ι] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (b : Module.Basis ι A P) : (P ⊗[A] M) ≃ₗ[A] (ι → M) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ (TensorProduct.lid A M).toLinearMap ∘ₗ (b.coord i).rTensor M)
    (∑ i : ι, TensorProduct.mk A P M (b i) ∘ₗ LinearMap.proj i)
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      classical simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply])
    (TensorProduct.ext' fun p m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
        LinearMap.proj_apply, LinearMap.rTensor_tmul, Module.Basis.coord_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.mk_apply, LinearMap.id_apply]
      simp_rw [← smul_tmul, ← TensorProduct.sum_tmul]; exact congrArg (· ⊗ₜ[A] m) (b.sum_repr p))
private theorem basisTensorEquiv_tmul {ι P M : Type*} [Fintype ι] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (b : Module.Basis ι A P) (p : P) (m : M) (i : ι) :
    basisTensorEquiv b (p ⊗ₜ[A] m) i = b.repr p i • m := by simp [basisTensorEquiv]
private theorem mem_smul_top_tensor_iff {ι P M : Type*} [Fintype ι] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (b : Module.Basis ι A P) (I : Ideal A) (z : P ⊗[A] M) :
    z ∈ I • (⊤ : Submodule A (P ⊗[A] M)) ↔
      ∀ i : ι, basisTensorEquiv b z i ∈ I • (⊤ : Submodule A M) := by
  refine ⟨fun hz i ↦ map_mem_smul_top
    (LinearMap.proj i ∘ₗ (basisTensorEquiv (M := M) b).toLinearMap) le_rfl hz, fun hz ↦ ?_⟩
  have hsymm : (basisTensorEquiv b).symm (basisTensorEquiv b z) =
      ∑ i : ι, b i ⊗ₜ[A] basisTensorEquiv b z i := by simp [basisTensorEquiv, LinearMap.sum_apply]
  rw [← (basisTensorEquiv b).symm_apply_apply z, hsymm]
  exact sum_mem fun i _ ↦ Submodule.smul_induction_on (hz i)
    (fun a ha y _ ↦ by rw [tmul_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
    (fun _ _ hu hv ↦ by rw [tmul_add]; exact add_mem hu hv)
private theorem isIndependentSeq_exteriorPower_tensor {M : Type*} [AddCommGroup M] [Module A M]
    {n : ℕ} {x : Fin n → A} (hx : IsIndependentSeq M x) (ℓ : ℕ) :
    IsIndependentSeq ((⋀[A]^ℓ (Fin n → A)) ⊗[A] M) x := by
  rw [isIndependentSeq_congr (basisTensorEquiv ((Pi.basisFun A (Fin n)).exteriorPower ℓ)) x,
    isIndependentSeq_iff]; intro v hv j
  choose c _ hc using fun s ↦ (mem_span_range_smul_iff_exists x ⊤ (v j s)).mp
    (isIndependentSeq_iff.mp hx (fun k ↦ v k s) (by simpa [Finset.sum_apply] using congrFun hv s) j)
  exact (mem_span_range_smul_iff_exists x ⊤ (v j)).mpr ⟨fun k s ↦ c s k, fun _ ↦ Submodule.mem_top,
    funext fun s ↦ by simpa [Finset.sum_apply] using hc s⟩
private theorem koszulDifferential_linearCombination_eq_sum {n : ℕ} (x : Fin n → A) (k : ℕ) :
    TauCeti.koszulDifferential (Fintype.linearCombination A x) k =
      ∑ j : Fin n, x j • TauCeti.koszulDifferential ((Pi.basisFun A (Fin n)).coord j) k := by
  have hlin : Fintype.linearCombination A x =
      ∑ j : Fin n, x j • (Pi.basisFun A (Fin n)).coord j := LinearMap.ext fun v ↦ by
    rw [Fintype.linearCombination_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v j * x j = x j * ((Pi.basisFun A (Fin n)).repr v j); rw [Pi.basisFun_repr, mul_comm]
  exact LinearMap.ext fun z ↦ Subtype.ext <| by
    simp [TauCeti.coe_koszulDifferential_apply, hlin, map_sum, map_smul]
private theorem koszulModuleDifferential_mem_smul_top {M : Type*} [AddCommGroup M] [Module A M]
    {n k : ℕ} (u : Fin n → A) (z : (⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M) :
    koszulModuleDifferential M u k z ∈
      Ideal.span (Set.range u) • (⊤ : Submodule A ((⋀[A]^k (Fin n → A)) ⊗[A] M)) := by
  refine TensorProduct.inductionOn z (fun w m ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
  rw [koszulModuleDifferential_tmul, koszulDifferential_linearCombination_eq_sum,
    LinearMap.sum_apply, TensorProduct.sum_tmul]
  exact sum_mem fun j _ ↦ by
    rw [LinearMap.smul_apply, ← smul_tmul']
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self j)) Submodule.mem_top
private theorem linearCombination_comp_mulVecLin {n : ℕ} {x u : Fin n → A}
    {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W) :
    Fintype.linearCombination A u ∘ₗ W.mulVecLin = Fintype.linearCombination A x :=
  LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Fintype.linearCombination_apply, hW,
      Matrix.vecMul, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem span_range_le_of_vecMul {n : ℕ} {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u) := by
  rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; rw [hW, Matrix.vecMul, dotProduct]
  exact sum_mem fun i _ ↦
    Ideal.mul_mem_right _ (Ideal.span (Set.range u)) (Ideal.subset_span (Set.mem_range_self i))
private theorem exists_vecMul_eq_of_span_le {n : ℕ} {x u : Fin n → A}
    (hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u)) :
    ∃ W : Matrix (Fin n) (Fin n) A, x = u ᵥ* W := by
  choose col hcol using fun j ↦ show x j ∈ LinearMap.range (Fintype.linearCombination A u) by
    rw [Fintype.range_linearCombination, Ideal.submodule_span_eq]
    exact hle (Ideal.subset_span (Set.mem_range_self j))
  refine ⟨Matrix.of fun i j ↦ col j i, funext fun j ↦ ?_⟩
  simpa [Matrix.vecMul, dotProduct, Fintype.linearCombination_apply, mul_comm] using (hcol j).symm
private theorem exteriorPower_map_zero_apply {P : Type*} [AddCommGroup P] [Module A P]
    (f : P →ₗ[A] P) (z : ⋀[A]^0 P) : exteriorPower.map 0 f z = z :=
  (exteriorPower.zeroEquiv A P).injective <|
    LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) z
private theorem exteriorPower_map_top_mulVecLin {n : ℕ} (W : Matrix (Fin n) (Fin n) A)
    (z : ⋀[A]^n (Fin n → A)) : exteriorPower.map n W.mulVecLin z = W.det • z := by
  have h := LinearMap.congr_fun
    (Module.Basis.map_exteriorPower_top_eq_det_smul (Pi.basisFun A (Fin n)) W.mulVecLin) z
  have hdet : LinearMap.det W.mulVecLin = W.det := LinearMap.det_toLin' W
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, hdet] using h
private theorem proj_mem_smul_of_koszul_chainMap {C : ℕ → Type*} [∀ ℓ, AddCommGroup (C ℓ)]
    [∀ ℓ, Module A (C ℓ)] (dC : ∀ k, C (k + 1) →ₗ[A] C k) (hdC : ∀ k, dC k ∘ₗ dC (k + 1) = 0)
    {n : ℕ} {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W)
    (hind : ∀ ℓ, IsIndependentSeq (C ℓ) x) (ψ : ∀ ℓ, ⋀[A]^ℓ (Fin n → A) →ₗ[A] C ℓ)
    (hψ : ∀ k, dC k ∘ₗ ψ (k + 1) =
      ψ k ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination A u) k)
    (hψn : ∀ z, ψ n (exteriorPower.map n W.mulVecLin z) ∈
      Ideal.span (Set.range x) • (⊤ : Submodule A (C n)))
    (hdC0 : ∀ y, dC 0 y ∈ Ideal.span (Set.range u) • (⊤ : Submodule A (C 0)))
    {Q : Type*} [AddCommGroup Q] [Module A Q] (π : C 0 →ₗ[A] Q) :
    π (ψ 0 (exteriorPower.ιMulti A 0 Fin.elim0)) ∈
      Ideal.span (Set.range u) • (⊤ : Submodule A Q) := by
  set Jx := Ideal.span (Set.range x)
  let dx := fun k ↦ TauCeti.koszulDifferential (Fintype.linearCombination A x) k
  let φ : ∀ ℓ, ⋀[A]^ℓ (Fin n → A) →ₗ[A] C ℓ := fun ℓ ↦ ψ ℓ ∘ₗ exteriorPower.map ℓ W.mulVecLin
  have hφ : ∀ k, dC k ∘ₗ φ (k + 1) = φ k ∘ₗ dx k := fun k ↦ by
    dsimp only [φ, dx]; rw [← LinearMap.comp_assoc, hψ k, LinearMap.comp_assoc,
      TauCeti.koszulDifferential_comp_map _ (linearCombination_comp_mulVecLin hW) k,
      ← LinearMap.comp_assoc]
  have hstep : ∀ r k, k + r = n → ∃ hk : ⋀[A]^k (Fin n → A) →ₗ[A] C (k + 1),
      ∀ z, (φ k - dC k ∘ₗ hk) z ∈ Jx • (⊤ : Submodule A (C k)) := by
    intro r; induction r with
    | zero => intro k hk; obtain rfl : k = n := by omega
              exact ⟨0, fun z ↦ by simpa [φ] using hψn z⟩
    | succ r ih =>
      intro k hk; obtain ⟨hprev, hhprev⟩ := ih (k + 1) (by omega)
      let μ := φ (k + 1) - dC (k + 1) ∘ₗ hprev
      have hcomm : φ k ∘ₗ dx k = dC k ∘ₗ μ := LinearMap.ext fun z ↦ by
        have h1 := LinearMap.congr_fun (hφ k) z; have h2 := LinearMap.congr_fun (hdC k) (hprev z)
        simp only [μ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply,
          map_sub] at h1 h2 ⊢
        rw [h1, h2, sub_zero]
      obtain ⟨hi, -, hhi⟩ := exists_linearMap_sub_comp_mem_smul_of_comp_koszulDifferential
        (by omega : k + 1 ≤ n) (hind k) (dC k) (φ k) μ
        ((mem_smul_top_exteriorPower_linearMap_iff Jx μ).mpr hhprev) hcomm
      exact ⟨hi, hhi⟩
  obtain ⟨h₀, hh₀⟩ := hstep n 0 (Nat.zero_add n)
  let e₀ : ⋀[A]^0 (Fin n → A) := exteriorPower.ιMulti A 0 Fin.elim0
  have hdiff := map_mem_smul_top π (span_range_le_of_vecMul hW) (hh₀ e₀)
  rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, LinearMap.comp_apply,
    exteriorPower_map_zero_apply] at hdiff
  simpa only [sub_add_cancel] using add_mem hdiff (map_mem_smul_top π le_rfl (hdC0 (h₀ e₀)))
end KoszulHelpers

/-! ### 2. Descent of M-independence along ideal inclusions (Theorem 3.4(1)) -/

section Descent
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}

private noncomputable def koszulWedgeCocycle (μ : Fin n → M) (ℓ : ℕ) :
    ⋀[A]^ℓ (Fin n → A) →ₗ[A] (⋀[A]^(ℓ + 1) (Fin n → A)) ⊗[A] M :=
  ((-1 : ℤ) ^ ℓ) • ∑ i : Fin n, (TensorProduct.mk A (⋀[A]^(ℓ + 1) (Fin n → A)) M).flip (μ i) ∘ₗ
    TauCeti.ExteriorAlgebra.wedgeLeft (Pi.single i (1 : A)) ℓ
private theorem koszulWedgeCocycle_apply (μ : Fin n → M) (ℓ : ℕ) (z : ⋀[A]^ℓ (Fin n → A)) :
    koszulWedgeCocycle μ ℓ z = ((-1 : ℤ) ^ ℓ) • ∑ i : Fin n,
      TauCeti.ExteriorAlgebra.wedgeLeft (Pi.single i (1 : A)) ℓ z ⊗ₜ[A] μ i := by
  simp [koszulWedgeCocycle, LinearMap.sum_apply]
private theorem koszulModuleDifferential_comp_koszulWedgeCocycle {u : Fin n → A} {μ : Fin n → M}
    (hμ : ∑ i : Fin n, u i • μ i = 0) (k : ℕ) :
    koszulModuleDifferential M u (k + 1) ∘ₗ koszulWedgeCocycle μ (k + 1) =
      koszulWedgeCocycle μ k ∘ₗ TauCeti.koszulDifferential (Fintype.linearCombination A u) k := by
  refine LinearMap.ext fun z ↦ sub_eq_zero.mp ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, koszulWedgeCocycle_apply,
    koszulWedgeCocycle_apply, map_zsmul, map_sum]
  simp only [koszulModuleDifferential_tmul]
  rw [show (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) by rw [pow_succ, mul_neg, mul_one],
    neg_zsmul, sub_eq_neg_add, ← neg_add, neg_eq_zero, ← zsmul_add, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      TauCeti.ExteriorAlgebra.wedgeLeft (Pi.single i (1 : A)) k
          (TauCeti.koszulDifferential (Fintype.linearCombination A u) k z) ⊗ₜ[A] μ i +
        TauCeti.koszulDifferential (Fintype.linearCombination A u) (k + 1)
          (TauCeti.ExteriorAlgebra.wedgeLeft (Pi.single i (1 : A)) (k + 1) z) ⊗ₜ[A] μ i =
        z ⊗ₜ[A] (u i • μ i) := fun i ↦ by
    have hw := LinearMap.congr_fun (TauCeti.wedgeLeft_comp_koszulDifferential_add
      (Fintype.linearCombination A u) (Pi.single i (1 : A)) k) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Fintype.linearCombination_apply_single, one_smul] at hw
    rw [← add_tmul, hw, smul_tmul]
  simp_rw [hterm, ← TensorProduct.tmul_sum, hμ, tmul_zero, smul_zero]

/-- **Theorem 3.4(1)** (row-matrix form): if `x = u ᵥ* W` and `x` is $M$-independent, then `u` is
$M$-independent. -/
theorem IsIndependentSeq.of_vecMul {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x) : IsIndependentSeq M u := by
  rw [isIndependentSeq_iff]; intro μ hμ j
  let πj : (⋀[A]^1 (Fin n → A)) ⊗[A] M →ₗ[A] M := (TensorProduct.lid A M).toLinearMap ∘ₗ
    (LinearMap.proj j ∘ₗ (exteriorPower.oneEquiv A (Fin n → A)).toLinearMap).rTensor M
  have hmem := proj_mem_smul_of_koszul_chainMap
    (C := fun ℓ ↦ (⋀[A]^(ℓ + 1) (Fin n → A)) ⊗[A] M) (fun k ↦ koszulModuleDifferential M u (k + 1))
    (fun k ↦ koszulModuleDifferential_comp_koszulModuleDifferential M u (k + 1))
    hW (fun ℓ ↦ isIndependentSeq_exteriorPower_tensor hx (ℓ + 1)) (koszulWedgeCocycle μ)
    (koszulModuleDifferential_comp_koszulWedgeCocycle hμ)
    (fun z ↦ by
      rcases subsingleton_or_nontrivial A with _ | _
      · have _ : Subsingleton ((⋀[A]^(n + 1) (Fin n → A)) ⊗[A] M) := Module.subsingleton A _
        rw [Subsingleton.elim (koszulWedgeCocycle μ n _) 0]; exact zero_mem _
      · have hzero : ∀ w : ⋀[A]^(n + 1) (Fin n → A), w = 0 :=
          exteriorPower.eq_zero_of_finrank_lt (n + 1) (by simp)
        rw [koszulWedgeCocycle_apply]; simp [hzero])
    (koszulModuleDifferential_mem_smul_top u) πj
  have hπ : πj (koszulWedgeCocycle μ 0 (exteriorPower.ιMulti A 0 Fin.elim0)) = μ j := by
    rw [koszulWedgeCocycle_apply, pow_zero, one_smul, map_sum]
    have hterm : ∀ i : Fin n, πj (TauCeti.ExteriorAlgebra.wedgeLeft (Pi.single i (1 : A)) 0
        (exteriorPower.ιMulti A 0 Fin.elim0) ⊗ₜ[A] μ i) =
        ((Pi.single i (1 : A) : Fin n → A) j) • μ i := fun i ↦ by
      dsimp only [πj]; rw [TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, LinearMap.comp_apply]
      simp only [LinearEquiv.coe_coe, LinearMap.proj_apply, TensorProduct.lid_tmul]
      rw [exteriorPower.oneEquiv_ιMulti, Fin.cons_zero]
    simp_rw [hterm]; classical simp [Pi.single_apply]
  rwa [hπ] at hmem

/-- **Theorem 3.4(1)**: if `J_x ≤ J_u` and `x` is $M$-independent, then `u` is $M$-independent. -/
theorem IsIndependentSeq.of_span_le {x u : Fin n → A}
    (hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u)) (hx : IsIndependentSeq M x) :
    IsIndependentSeq M u := by
  obtain ⟨W, hW⟩ := exists_vecMul_eq_of_span_le hle; exact hx.of_vecMul hW

/-- **Theorem 3.4(1)** (column-matrix form): if `x = W *ᵥ u` and `x` is $M$-independent, then `u`
is $M$-independent. -/
theorem IsIndependentSeq.of_mulVec {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = W *ᵥ u) (hx : IsIndependentSeq M x) : IsIndependentSeq M u :=
  hx.of_vecMul (W := W.transpose) <| by
    ext i; simp [hW, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
end Descent

/-! ### 3. Module linkage and quotient annihilator equalities (Theorem 3.4(2)) -/

section SubmoduleLinkage
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}

private theorem det_mul_mem_span_of_vecMul {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) {a : A} (ha : a ∈ Ideal.span (Set.range u)) :
    W.det * a ∈ Ideal.span (Set.range x) := by
  have hadj : x ᵥ* W.adjugate = W.det • u := by
    rw [hW, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hgen : ∀ k : Fin n, W.det * u k ∈ Ideal.span (Set.range x) := fun k ↦ by
    have hk := (congrFun hadj k).symm
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at hk
    exact hk ▸ sum_mem fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))
  refine Submodule.span_induction (fun b ⟨k, hk⟩ ↦ hk ▸ hgen k) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂) (fun r b _ hb ↦ ?_) ha
  rw [smul_eq_mul, ← mul_assoc, mul_comm W.det r, mul_assoc]; exact Ideal.mul_mem_left _ r hb
private theorem span_det_smul_mem_of_vecMul {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) {r a : A} (hr : r ∈ Ideal.span {W.det}) (ha : a ∈ Ideal.span (Set.range u))
    (y : M) : (r * a) • y ∈ Ideal.span (Set.range x) • (⊤ : Submodule A M) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr; rw [mul_assoc]
  exact Submodule.smul_mem_smul (Ideal.mul_mem_left _ c (det_mul_mem_span_of_vecMul hW ha))
    Submodule.mem_top
private theorem koszulDifferential_coord_basis {k : ℕ} (j : Fin n)
    (I : Set.powersetCard (Fin n) (k + 1)) :
    TauCeti.koszulDifferential ((Pi.basisFun A (Fin n)).coord j) k
        ((Pi.basisFun A (Fin n)).exteriorPower (k + 1) I) =
      if hj : j ∈ I.1 then
        TauCeti.ExteriorAlgebra.basisEraseSign j I.1 • (Pi.basisFun A (Fin n)).exteriorPower k
          (Set.powersetCard.ofCard (s := I.1.erase j)
            (by rw [Finset.card_erase_of_mem hj, I.2]; rfl))
      else 0 := by
  apply Subtype.ext; rw [TauCeti.coe_koszulDifferential_apply,
    ← ExteriorAlgebra.basis_eq_coe_basis, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs with hj
  · rw [Units.smul_def, Units.smul_def, Submodule.coe_smul_of_tower,
      ← ExteriorAlgebra.basis_eq_coe_basis]; rfl
  · rfl

/-- **Theorem 3.4(2), second colon equality**: `(J_x M :_M (J_x + (Δ))) = J_u M` where
`x = u ᵥ* W` and `Δ = W.det`. -/
theorem submoduleColon_smul_sup_det_eq_smul {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x) :
    submoduleColon (Ideal.span (Set.range x) • (⊤ : Submodule A M))
        (Ideal.span (Set.range x) ⊔ Ideal.span {W.det}) =
      Ideal.span (Set.range u) • (⊤ : Submodule A M) := by
  apply le_antisymm
  · intro m hm
    have hΔm : W.det • m ∈ Ideal.span (Set.range x) • (⊤ : Submodule A M) :=
      mem_submoduleColon_iff.mp hm W.det (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    let π₀ : (⋀[A]^0 (Fin n → A)) ⊗[A] M →ₗ[A] M := (TensorProduct.lid A M).toLinearMap ∘ₗ
      (exteriorPower.zeroEquiv A (Fin n → A)).toLinearMap.rTensor M
    have hmem := proj_mem_smul_of_koszul_chainMap
      (C := fun ℓ ↦ (⋀[A]^ℓ (Fin n → A)) ⊗[A] M) (koszulModuleDifferential M u)
      (koszulModuleDifferential_comp_koszulModuleDifferential M u)
      hW (isIndependentSeq_exteriorPower_tensor hx)
      (fun ℓ ↦ (TensorProduct.mk A (⋀[A]^ℓ (Fin n → A)) M).flip m)
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp)
      (fun z ↦ by
        rw [LinearMap.flip_apply, TensorProduct.mk_apply, exteriorPower_map_top_mulVecLin,
          smul_tmul]
        exact map_mem_smul_top (TensorProduct.mk A _ M z) le_rfl hΔm)
      (koszulModuleDifferential_mem_smul_top u) π₀
    simpa [π₀, exteriorPower.zeroEquiv_ιMulti] using hmem
  · intro m hm; rw [mem_submoduleColon_iff]; intro r hr
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := Submodule.mem_sup.mp hr
    rw [add_smul]; refine add_mem (Submodule.smul_mem_smul hr₁ Submodule.mem_top) ?_
    exact Submodule.smul_induction_on hm
      (fun a ha y _ ↦ by rw [smul_smul]; exact span_det_smul_mem_of_vecMul hW hr₂ ha y)
      (fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact add_mem h₁ h₂)

/-- **Theorem 3.4(2), first colon equality**: `(J_x M :_M J_u) = (J_x + (Δ)) M` where
`x = u ᵥ* W` and `Δ = W.det`. -/
theorem submoduleColon_smul_eq_sup_det {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x) :
    submoduleColon (Ideal.span (Set.range x) • (⊤ : Submodule A M)) (Ideal.span (Set.range u)) =
      (Ideal.span (Set.range x) ⊔ Ideal.span {W.det}) • (⊤ : Submodule A M) := by
  set Jx := Ideal.span (Set.range x); let b := Pi.basisFun A (Fin n)
  let du := fun k ↦ TauCeti.koszulDifferential (Fintype.linearCombination A u) k
  let dx := fun k ↦ TauCeti.koszulDifferential (Fintype.linearCombination A x) k
  apply le_antisymm
  · intro m hm
    have hum : ∀ i : Fin n, u i • m ∈ Jx • (⊤ : Submodule A M) := fun i ↦
      mem_submoduleColon_iff.mp hm (u i) (Ideal.subset_span (Set.mem_range_self i))
    have hind : ∀ ℓ ≤ n, ∃ f : ⋀[A]^ℓ (Fin n → A) →ₗ[A] (⋀[A]^ℓ (Fin n → A)) ⊗[A] M,
        (∀ z, f (du ℓ z) ∈ Jx • (⊤ : Submodule A ((⋀[A]^ℓ (Fin n → A)) ⊗[A] M))) ∧
        (∀ w, f (exteriorPower.map ℓ W.mulVecLin w) - w ⊗ₜ[A] m ∈
          Jx • (⊤ : Submodule A ((⋀[A]^ℓ (Fin n → A)) ⊗[A] M))) := by
      intro ℓ; induction ℓ with
      | zero =>
        refine fun _ ↦ ⟨(TensorProduct.mk A (⋀[A]^0 (Fin n → A)) M).flip m, fun z ↦ ?_, fun w ↦ ?_⟩
        · dsimp only [du]; rw [LinearMap.flip_apply, TensorProduct.mk_apply,
            koszulDifferential_linearCombination_eq_sum u 0, LinearMap.sum_apply,
            TensorProduct.sum_tmul]
          refine sum_mem fun i _ ↦ ?_; rw [LinearMap.smul_apply, smul_tmul]
          exact map_mem_smul_top (TensorProduct.mk A (⋀[A]^0 (Fin n → A)) M _) le_rfl (hum i)
        · rw [LinearMap.flip_apply, TensorProduct.mk_apply, exteriorPower_map_zero_apply, sub_self]
          exact zero_mem _
      | succ k ih =>
        intro hk1; obtain ⟨fk, hfk_A, hfk_B⟩ := ih (by omega)
        obtain ⟨μ, -, hμ_sum⟩ := (mem_span_range_smul_iff_exists x ⊤ (fk ∘ₗ du k)).mp
          ((mem_smul_top_exteriorPower_linearMap_iff Jx _).mpr hfk_A)
        let ek := (basisTensorEquiv (M := M) (b.exteriorPower k)).toLinearMap
        let ek1 := (basisTensorEquiv (M := M) (b.exteriorPower (k + 1))).toLinearMap
        have hne : ∀ J : Set.powersetCard (Fin n) (k + 1), J.1.Nonempty := fun J ↦
          Finset.card_pos.mp (J.2.symm ▸ Nat.succ_pos k)
        let eraseMin : Set.powersetCard (Fin n) (k + 1) → Set.powersetCard (Fin n) k := fun J ↦
          Set.powersetCard.ofCard (s := J.1.erase (J.1.min' (hne J)))
            (by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), J.2]; rfl)
        let fk1 : ⋀[A]^(k + 1) (Fin n → A) →ₗ[A] (⋀[A]^(k + 1) (Fin n → A)) ⊗[A] M :=
          (basisTensorEquiv (M := M) (b.exteriorPower (k + 1))).symm.toLinearMap ∘ₗ
            LinearMap.pi fun J ↦ LinearMap.proj (eraseMin J) ∘ₗ ek ∘ₗ μ (J.1.min' (hne J))
        have hfk1_coord : ∀ z J, ek1 (fk1 z) J = ek (μ (J.1.min' (hne J)) z) (eraseMin J) :=
          fun _ _ ↦ by simp [fk1, ek1]
        refine ⟨fk1, fun z ↦ ?_, fun w ↦ ?_⟩
        · rw [mem_smul_top_tensor_iff (b.exteriorPower (k + 1))]; intro J
          change ek1 (fk1 (du (k + 1) z)) J ∈ Jx • ⊤; rw [hfk1_coord]
          have hrel : ∑ i : Fin n, x i • (μ i (du (k + 1) z)) = 0 := by
            simpa [LinearMap.sum_apply, du, TauCeti.koszulDifferential_koszulDifferential] using
              LinearMap.congr_fun hμ_sum (du (k + 1) z)
          exact (mem_smul_top_tensor_iff (b.exteriorPower k) Jx _).mp
            (isIndependentSeq_iff.mp (isIndependentSeq_exteriorPower_tensor hx k) _ hrel
              (J.1.min' (hne J))) (eraseMin J)
        · have hbasis : ∀ I : Set.powersetCard (Fin n) (k + 1),
              fk1 (exteriorPower.map (k + 1) W.mulVecLin (b.exteriorPower (k + 1) I)) -
                b.exteriorPower (k + 1) I ⊗ₜ[A] m ∈ Jx • ⊤ := fun I ↦ by
            rw [mem_smul_top_tensor_iff (b.exteriorPower (k + 1))]; intro J
            let j₀ := J.1.min' (hne J); let t := eraseMin J
            let wI := exteriorPower.map (k + 1) W.mulVecLin (b.exteriorPower (k + 1) I)
            let zc := fun i ↦ TauCeti.koszulDifferential (b.coord i) k (b.exteriorPower (k + 1) I)
            let rc := fun i ↦ fk (exteriorPower.map k W.mulVecLin (zc i)) - zc i ⊗ₜ[A] m
            have hsum_eq : ∑ i : Fin n, x i • (ek (μ i wI) t) =
                ∑ i : Fin n, x i • (ek (zc i ⊗ₜ[A] m) t + ek (rc i) t) := by
              have h1 := LinearMap.congr_fun hμ_sum wI
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply] at h1
              have h2 : du k wI =
                  exteriorPower.map k W.mulVecLin (dx k (b.exteriorPower (k + 1) I)) := by
                simpa only [du, dx, linearCombination_comp_mulVecLin hW] using
                  TauCeti.koszulDifferential_map (Fintype.linearCombination A u) W.mulVecLin k
                    (b.exteriorPower (k + 1) I)
              have hdx : dx k (b.exteriorPower (k + 1) I) = ∑ i : Fin n, x i • zc i := by
                dsimp only [dx, zc, b]
                simp [koszulDifferential_linearCombination_eq_sum, LinearMap.sum_apply]
              have h3 : fk (du k wI) = ∑ i : Fin n, x i • (zc i ⊗ₜ[A] m + rc i) := by
                rw [h2, hdx, map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [map_smul, map_smul]; congr 1; dsimp only [rc]; abel
              simpa [map_sum ek, map_smul ek, Finset.sum_apply] using
                congrFun (congrArg ek (h1.trans h3)) t
            have hrel : ∑ i : Fin n,
                x i • (ek (μ i wI) t - ek (zc i ⊗ₜ[A] m) t - ek (rc i) t) = 0 := by
              simp_rw [smul_sub, Finset.sum_sub_distrib, sub_sub, ← Finset.sum_add_distrib,
                ← smul_add, hsum_eq, sub_self]
            have hj₀_mem : ek (μ j₀ wI) t - ek (zc j₀ ⊗ₜ[A] m) t - ek (rc j₀) t ∈ Jx • ⊤ :=
              isIndependentSeq_iff.mp hx _ hrel j₀
            have hrc_mem : ek (rc j₀) t ∈ Jx • ⊤ :=
              (mem_smul_top_tensor_iff (b.exteriorPower k) Jx _).mp (hfk_B (zc j₀)) t
            have hsub_mem : ek (μ j₀ wI) t - ek (zc j₀ ⊗ₜ[A] m) t ∈ Jx • (⊤ : Submodule A M) := by
              simpa only [sub_add_cancel] using add_mem hj₀_mem hrc_mem
            have hdiag : ek (zc j₀ ⊗ₜ[A] m) t = ek1 (b.exteriorPower (k + 1) I ⊗ₜ[A] m) J := by
              change basisTensorEquiv (b.exteriorPower k) (zc j₀ ⊗ₜ[A] m) t =
                basisTensorEquiv (b.exteriorPower (k + 1)) (b.exteriorPower (k + 1) I ⊗ₜ[A] m) J
              rw [basisTensorEquiv_tmul, basisTensorEquiv_tmul, Module.Basis.repr_self,
                Finsupp.single_apply]; dsimp only [zc, b]; rw [koszulDifferential_coord_basis]
              have hj₀J : j₀ ∈ J.1 := Finset.min'_mem J.1 (hne J)
              by_cases hjI : j₀ ∈ I.1
              · rw [dite_eq_left hjI, Units.smul_def, map_zsmul, Finsupp.smul_apply,
                  Module.Basis.repr_self, Finsupp.single_apply, smul_assoc]
                have hIJ_iff : Set.powersetCard.ofCard (s := I.1.erase j₀)
                    (by rw [Finset.card_erase_of_mem hjI, I.2]; rfl) = t ↔ I = J := by
                  refine ⟨fun h ↦ Subtype.ext ?_, fun hIJ ↦ Subtype.ext (by subst hIJ; rfl)⟩
                  have her : I.1.erase j₀ = J.1.erase j₀ := congrArg Subtype.val h
                  rw [← Finset.insert_erase hjI, her, Finset.insert_erase hj₀J]
                by_cases hIJ : I = J
                · rw [ite_eq_left (hIJ_iff.mpr hIJ), ite_eq_left hIJ, one_smul]; subst hIJ
                  have hsign : TauCeti.ExteriorAlgebra.basisEraseSign j₀ I.1 = 1 := by
                    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
                      Finset.filter_eq_empty_iff.mpr fun a ha ↦
                        not_lt_of_ge (Finset.min'_le I.1 a ha), Finset.card_empty, pow_zero]
                  rw [hsign, Units.val_one, one_smul]
                · rw [ite_eq_right (mt hIJ_iff.mp hIJ), ite_eq_right hIJ, zero_smul, smul_zero]
              · rw [dite_eq_right hjI, map_zero, Finsupp.zero_apply,
                  ite_eq_right (fun hIJ : I = J ↦ hjI (hIJ ▸ hj₀J))]
            change ek1 (fk1 wI - b.exteriorPower (k + 1) I ⊗ₜ[A] m) J ∈ Jx • ⊤
            rw [map_sub ek1, Pi.sub_apply, ← hdiag, hfk1_coord]; exact hsub_mem
          rw [← (b.exteriorPower (k + 1)).sum_repr w, map_sum, map_sum, TensorProduct.sum_tmul,
            ← Finset.sum_sub_distrib]
          refine sum_mem fun I _ ↦ ?_; rw [map_smul, map_smul, ← smul_tmul', ← smul_sub]
          exact Submodule.smul_mem _ _ (hbasis I)
    obtain ⟨fn, -, hfn_B⟩ := hind n le_rfl
    let univ_n := Set.powersetCard.ofCard (s := (Finset.univ : Finset (Fin n))) (Fintype.card_fin n)
    let e_top := (b.exteriorPower n) univ_n
    let en := (basisTensorEquiv (M := M) (b.exteriorPower n)).toLinearMap
    have hcoord : en (fn (exteriorPower.map n W.mulVecLin e_top) - e_top ⊗ₜ[A] m) univ_n ∈ Jx • ⊤ :=
      (mem_smul_top_tensor_iff (b.exteriorPower n) Jx _).mp (hfn_B e_top) univ_n
    rw [exteriorPower_map_top_mulVecLin, map_sub en, map_smul fn, map_smul en, Pi.sub_apply,
      Pi.smul_apply] at hcoord
    have he_top : en (e_top ⊗ₜ[A] m) univ_n = m := by
      change basisTensorEquiv (b.exteriorPower n) (e_top ⊗ₜ[A] m) univ_n = m
      rw [basisTensorEquiv_tmul, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    rw [he_top] at hcoord
    have hdet_mem : W.det • en (fn e_top) univ_n ∈
        (Jx ⊔ Ideal.span {W.det}) • (⊤ : Submodule A M) :=
      Submodule.smul_mem_smul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        Submodule.mem_top
    simpa only [sub_sub_cancel] using sub_mem hdet_mem (Submodule.smul_mono_left le_sup_left hcoord)
  · rw [Submodule.sup_smul, sup_le_iff]
    refine ⟨fun m hm ↦ mem_submoduleColon_iff.mpr fun a _ ↦ Submodule.smul_mem _ a hm, ?_⟩
    intro m hm; rw [mem_submoduleColon_iff]; intro a ha
    exact Submodule.smul_induction_on hm
      (fun r hr y _ ↦ by rw [smul_smul, mul_comm]; exact span_det_smul_mem_of_vecMul hW hr ha y)
      (fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact add_mem h₁ h₂)
private theorem annihilator_quotient_comap_smul_eq (N : Submodule A M) (I : Ideal A) :
    Module.annihilator A (↥(I • (⊤ : Submodule A M)) ⧸ N.comap (I • (⊤ : Submodule A M)).subtype) =
      Module.annihilator A (M ⧸ submoduleColon N I) := by
  ext r; rw [Module.mem_annihilator, Module.mem_annihilator]; refine ⟨fun hr q ↦ ?_, fun hr q ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_submoduleColon_iff]
    intro a ha; rw [smul_comm]
    have h0 := hr (Submodule.Quotient.mk ⟨a • m, Submodule.smul_mem_smul ha Submodule.mem_top⟩)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; change r • y ∈ N
    refine Submodule.smul_induction_on hy (fun a ha m _ ↦ ?_)
      (fun _ _ hu hv ↦ by rw [smul_add]; exact N.add_mem hu hv)
    have hm := hr (Submodule.Quotient.mk m)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_submoduleColon_iff] at hm
    rw [smul_comm]; exact hm a ha

/-- **Theorem 3.4(2), first annihilator equality**:
`Ann_A(J_u M / J_x M) = Ann_A(M / (J_x + (Δ)) M)`. -/
theorem annihilator_quotient_comap_smul_eq_annihilator_quotient_sup_det {x u : Fin n → A}
    {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x) :
    Module.annihilator A (↥(Ideal.span (Set.range u) • (⊤ : Submodule A M)) ⧸
        (Ideal.span (Set.range x) • (⊤ : Submodule A M)).comap
          (Ideal.span (Set.range u) • (⊤ : Submodule A M)).subtype) =
      Module.annihilator A
        (M ⧸ ((Ideal.span (Set.range x) ⊔ Ideal.span {W.det}) • (⊤ : Submodule A M))) := by
  rw [annihilator_quotient_comap_smul_eq, submoduleColon_smul_eq_sup_det hW hx]

/-- **Theorem 3.4(2), second annihilator equality**:
`Ann_A((J_x + (Δ)) M / J_x M) = Ann_A(M / J_u M)`. -/
theorem annihilator_quotient_comap_sup_det_eq_annihilator_quotient_smul {x u : Fin n → A}
    {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x) :
    Module.annihilator A (↥((Ideal.span (Set.range x) ⊔ Ideal.span {W.det}) • (⊤ : Submodule A M)) ⧸
        (Ideal.span (Set.range x) • (⊤ : Submodule A M)).comap
          ((Ideal.span (Set.range x) ⊔ Ideal.span {W.det}) • (⊤ : Submodule A M)).subtype) =
      Module.annihilator A (M ⧸ (Ideal.span (Set.range u) • (⊤ : Submodule A M))) := by
  rw [annihilator_quotient_comap_smul_eq, submoduleColon_smul_sup_det_eq_smul hW hx]
end SubmoduleLinkage

/-! ### 4. Faithful quotient case and initial Fitting ideal (Theorem 3.4(3)) -/

section FaithfulQuotient
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}

/-- Canonical `(A ⧸ I)`-module structure on `(J : Submodule A A) ⧸ Submodule.comap J.subtype I`. -/
scoped instance instModuleQuotientComapIdeal (I J : Ideal A) :
    Module (A ⧸ I) ((J : Submodule A A) ⧸ Submodule.comap (J : Submodule A A).subtype I) where
  smul := Quotient.lift₂ (fun r y ↦ Submodule.Quotient.mk (r • y)) fun r₁ y₁ r₂ y₂ hr hy ↦ by
    apply (Submodule.Quotient.eq _).mpr
    have hrI : r₁ - r₂ ∈ I := (Submodule.Quotient.eq I).mp (Quotient.sound hr)
    have hyI : (y₁ - y₂ : A) ∈ I :=
      Submodule.mem_comap.mp ((Submodule.Quotient.eq _).mp (Quotient.sound hy))
    have hsplit : (r₁ • y₁ - r₂ • y₂ : A) = (r₁ - r₂) * y₁.1 + r₂ * (y₁.1 - y₂.1) := by
      simp [smul_eq_mul]; ring
    change (r₁ • y₁ - r₂ • y₂ : A) ∈ I
    exact hsplit ▸ add_mem (Ideal.mul_mem_right _ _ hrI) (Ideal.mul_mem_left _ _ hyI)
  one_smul q := Quotient.inductionOn' q fun y ↦ congrArg Submodule.Quotient.mk (one_smul A y)
  mul_smul r s q := Quotient.inductionOn₃' r s q fun a b y ↦
    congrArg Submodule.Quotient.mk (mul_smul a b y)
  smul_zero r := Quotient.inductionOn' r fun a ↦ congrArg Submodule.Quotient.mk (smul_zero a)
  smul_add r q₁ q₂ := Quotient.inductionOn₃' r q₁ q₂ fun a y₁ y₂ ↦
    congrArg Submodule.Quotient.mk (smul_add a y₁ y₂)
  add_smul r s q := Quotient.inductionOn₃' r s q fun a b y ↦
    congrArg Submodule.Quotient.mk (add_smul a b y)
  zero_smul q := Quotient.inductionOn' q fun y ↦ congrArg Submodule.Quotient.mk (zero_smul A y)
private noncomputable def quotientComapIdealEquivMap (I J : Ideal A) :
    ((J : Submodule A A) ⧸ Submodule.comap (J : Submodule A A).subtype I) ≃ₗ[A ⧸ I]
      ↥(J.map (Ideal.Quotient.mk I)) := by
  let f₀ : ((J : Submodule A A) ⧸ Submodule.comap (J : Submodule A A).subtype I) →ₗ[A ⧸ I]
      ↥(J.map (Ideal.Quotient.mk I)) :=
    { toFun := Quotient.lift (fun y : J ↦ ⟨Ideal.Quotient.mk I y.1, Ideal.mem_map_of_mem _ y.2⟩)
        fun y₁ y₂ hy ↦ Subtype.ext <| Ideal.Quotient.eq.mpr
          (Submodule.mem_comap.mp ((Submodule.Quotient.eq _).mp (Quotient.sound hy)))
      map_add' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl
      map_smul' := fun r q ↦ Quotient.inductionOn₂' r q fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective f₀ ⟨fun q₁ q₂ hq ↦ ?_, fun z ↦ ?_⟩
  · refine Quotient.inductionOn₂' q₁ q₂ (fun _ _ h ↦ ?_) hq
    exact (Submodule.Quotient.eq _).mpr (Ideal.Quotient.eq.mp (congrArg Subtype.val h))
  · have hle : J.map (Ideal.Quotient.mk I) ≤
        (LinearMap.range f₀).map (J.map (Ideal.Quotient.mk I)).subtype := by
      rw [Ideal.map_le_iff_le_comap]; intro b hb
      exact ⟨f₀ (Submodule.Quotient.mk ⟨b, hb⟩), ⟨Submodule.Quotient.mk ⟨b, hb⟩, rfl⟩, rfl⟩
    obtain ⟨_, ⟨q, rfl⟩, hqz⟩ := hle z.2; exact ⟨q, Subtype.ext hqz⟩
private theorem finite_map_quotient_span_range (I : Ideal A) (u : Fin n → A) :
    Module.Finite (A ⧸ I) ↥((Ideal.span (Set.range u)).map (Ideal.Quotient.mk I)) :=
  Module.Finite.iff_fg.mpr <| Ideal.map_span (Ideal.Quotient.mk I) (Set.range u) ▸
    Submodule.fg_span ((Set.finite_range u).image _)
scoped instance instFiniteQuotientComapSpanRange (I : Ideal A) (u : Fin n → A) :
    Module.Finite (A ⧸ I) (((Ideal.span (Set.range u) : Ideal A) : Submodule A A) ⧸
      Submodule.comap ((Ideal.span (Set.range u) : Ideal A) : Submodule A A).subtype I) := by
  have _ := finite_map_quotient_span_range I u
  exact Module.Finite.equiv (quotientComapIdealEquivMap I (Ideal.span (Set.range u))).symm

/-- **Theorem 3.4(3), $A$-independence of `x`**: if `x` is $M$-independent and
`Ann_A(M / J_x M) = J_x`, then `x` is $A$-independent. -/
theorem isIndependentSeq_ring_of_annihilator_quotient_eq {x : Fin n → A} (hx : IsIndependentSeq M x)
    (hann : Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x)) : IsIndependentSeq A x := by
  set Jx := Ideal.span (Set.range x); rw [isIndependentSeq_iff]; intro b hb i
  have hb_ann : b i ∈ Module.annihilator A (M ⧸ (Jx • (⊤ : Submodule A M))) := by
    rw [Module.mem_annihilator, Submodule.Quotient.forall]; intro m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hrel : ∑ j : Fin n, x j • (b j • m) = 0 := by
      simp_rw [← smul_assoc, ← Finset.sum_smul]
      change (∑ j : Fin n, x j • b j) • m = 0; rw [hb, zero_smul]
    exact isIndependentSeq_iff.mp hx (fun j ↦ b j • m) hrel i
  rw [hann] at hb_ann; simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hb_ann

/-- **Theorem 3.4(3), $A$-independence of `u`**: if `J_x ≤ J_u`, `x` is $M$-independent, and
`Ann_A(M / J_x M) = J_x`, then `u` is $A$-independent. -/
theorem isIndependentSeq_ring_of_span_le_of_annihilator_quotient_eq {x u : Fin n → A}
    (hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u)) (hx : IsIndependentSeq M x)
    (hann : Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x)) : IsIndependentSeq A u :=
  (isIndependentSeq_ring_of_annihilator_quotient_eq hx hann).of_span_le hle

/-- **Theorem 3.4(3), first ideal colon equality**: `(J_x : J_u) = J_x + (Δ)`. -/
theorem colon_eq_sup_det_of_annihilator_quotient_eq {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x)
    (hann : Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x)) :
    (Ideal.span (Set.range x)).colon (Ideal.span (Set.range u) : Set A) =
      Ideal.span (Set.range x) ⊔ Ideal.span {W.det} := by
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using submoduleColon_smul_eq_sup_det (M := A) hW
    (isIndependentSeq_ring_of_annihilator_quotient_eq hx hann)

/-- **Theorem 3.4(3), second ideal colon equality**: `(J_x : (J_x + (Δ))) = J_u`. -/
theorem colon_sup_det_eq_of_annihilator_quotient_eq {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x)
    (hann : Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x)) :
    (Ideal.span (Set.range x)).colon
        ((Ideal.span (Set.range x) ⊔ Ideal.span {W.det} : Ideal A) : Set A) =
      Ideal.span (Set.range u) := by
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using submoduleColon_smul_sup_det_eq_smul (M := A) hW
    (isIndependentSeq_ring_of_annihilator_quotient_eq hx hann)
private theorem annihilator_quotient_eq_of_submoduleColon_eq {Jx K K' : Ideal A}
    (hann : Module.annihilator A (M ⧸ (Jx • (⊤ : Submodule A M))) = Jx)
    (hcolM : submoduleColon (Jx • (⊤ : Submodule A M)) K' = K • (⊤ : Submodule A M))
    (hcolA : Jx.colon (K' : Set A) = K) :
    Module.annihilator A (M ⧸ (K • (⊤ : Submodule A M))) = K := by
  apply le_antisymm
  · intro r hr; rw [← hcolA, Submodule.mem_colon]; intro a ha
    rw [smul_eq_mul, mul_comm, ← hann, Module.mem_annihilator, Submodule.Quotient.forall]; intro m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mul_smul]
    have hrm : r • m ∈ submoduleColon (Jx • (⊤ : Submodule A M)) K' := by
      rw [hcolM, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp hr (Submodule.Quotient.mk m)
    exact mem_submoduleColon_iff.mp hrm a ha
  · intro r hr; rw [Module.mem_annihilator, Submodule.Quotient.forall]; intro m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- **Theorem 3.4(3), first quotient annihilator**: `Ann_A(M / (J_x + (Δ)) M) = J_x + (Δ)`. -/
theorem annihilator_quotient_sup_det_eq_of_annihilator_quotient_eq {x u : Fin n → A}
    {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x)
    (hann : Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x)) :
    Module.annihilator A
        (M ⧸ ((Ideal.span (Set.range x) ⊔ Ideal.span {W.det}) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x) ⊔ Ideal.span {W.det} :=
  annihilator_quotient_eq_of_submoduleColon_eq hann (submoduleColon_smul_eq_sup_det hW hx)
    (colon_eq_sup_det_of_annihilator_quotient_eq hW hx hann)

/-- **Theorem 3.4(3), second quotient annihilator**: `Ann_A(M / J_u M) = J_u`. -/
theorem annihilator_quotient_smul_eq_of_annihilator_quotient_eq {x u : Fin n → A}
    {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x)
    (hann : Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x)) :
    Module.annihilator A (M ⧸ (Ideal.span (Set.range u) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range u) :=
  annihilator_quotient_eq_of_submoduleColon_eq hann (submoduleColon_smul_sup_det_eq_smul hW hx)
    (colon_sup_det_eq_of_annihilator_quotient_eq hW hx hann)

/-- **Theorem 3.4(3), initial Fitting ideal**: `Fit_{A / J_x}(J_u / J_x) = (Δ̄)`. -/
theorem fittingIdeal_quotient_comap_zero_eq_span_det {x u : Fin n → A}
    {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x)
    (hann : Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x)) :
    TauCeti.fittingIdeal (A ⧸ Ideal.span (Set.range x))
        (((Ideal.span (Set.range u) : Ideal A) : Submodule A A) ⧸
          Submodule.comap ((Ideal.span (Set.range u) : Ideal A) : Submodule A A).subtype
            (Ideal.span (Set.range x))) 0 =
      Ideal.span {Ideal.Quotient.mk (Ideal.span (Set.range x)) W.det} := by
  have _ := finite_map_quotient_span_range (Ideal.span (Set.range x)) u
  rw [TauCeti.fittingIdeal_congr
    (quotientComapIdealEquivMap (Ideal.span (Set.range x)) (Ideal.span (Set.range u))) 0]
  nontriviality (A ⧸ Ideal.span (Set.range x))
  set Jx := Ideal.span (Set.range x); set Ju := Ideal.span (Set.range u)
  let π := Ideal.Quotient.mk Jx; let Q := Ju.map π
  let Φ : (Fin n → A ⧸ Jx) →ₗ[A ⧸ Jx] ↥Q :=
    (Fintype.linearCombination (A ⧸ Jx) (π ∘ u)).codRestrict Q fun v ↦ by
      rw [Fintype.linearCombination_apply]
      exact sum_mem fun i _ ↦
        Q.smul_mem (v i) (Ideal.mem_map_of_mem π (Ideal.subset_span (Set.mem_range_self i)))
  have hΦ_surj : Function.Surjective Φ := fun ⟨y, hy⟩ ↦ by
    have hmap : Q = Ideal.span (Set.range (π ∘ u)) := by
      dsimp only [Q, Ju]; rw [Ideal.map_span, Set.range_comp]
    rw [hmap, ← Ideal.submodule_span_eq, ← Fintype.range_linearCombination] at hy
    obtain ⟨v, rfl⟩ := hy; exact ⟨v, rfl⟩
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ_surj 0, Module.finrank_fin_fun, Nat.sub_zero,
    Submodule.minorsIdeal_eq_span_det (Pi.basisFun (A ⧸ Jx) (Fin n))]
  have hdet_vec : ∀ M' : Matrix (Fin n) (Fin n) A,
      (Pi.basisFun (A ⧸ Jx) (Fin n)).det (fun j i ↦ π (M' i j)) = π M'.det := fun M' ↦ by
    have hmat : (Pi.basisFun (A ⧸ Jx) (Fin n)).toMatrix (fun j i ↦ π (M' i j)) = π.mapMatrix M' :=
      Matrix.ext fun i j ↦ by simp [Module.Basis.toMatrix_apply]
    rw [Module.Basis.det_apply, hmat, RingHom.map_det]
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨v, hv, rfl⟩
    choose col hcol using fun j i ↦ Ideal.Quotient.mk_surjective (v j i)
    let W' : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ col j i
    have hv_eq : v = fun j i ↦ π (W' i j) := funext fun j ↦ funext fun i ↦ (hcol j i).symm
    rw [hv_eq, hdet_vec W']
    have hspan_le : Ideal.span (Set.range (u ᵥ* W')) ≤ Jx := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; have hj := congrArg Subtype.val (hv j)
      simp only [Φ, LinearMap.codRestrict_apply, Fintype.linearCombination_apply,
        Function.comp_apply, Submodule.coe_zero, smul_eq_mul, hv_eq] at hj
      exact Ideal.Quotient.eq_zero_iff_mem.mp <| by
        simpa [Matrix.vecMul, dotProduct, mul_comm] using hj
    have hdet_colon : W'.det ∈ Jx.colon (Ju : Set A) := Submodule.mem_colon.mpr fun a ha ↦ by
      simpa [smul_eq_mul, mul_comm] using hspan_le (det_mul_mem_span_of_vecMul rfl ha)
    rw [colon_eq_sup_det_of_annihilator_quotient_eq hW hx hann] at hdet_colon
    obtain ⟨b, hb, c, hc, hsum⟩ := Submodule.mem_sup.mp hdet_colon
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    rw [SetLike.mem_coe, ← hsum, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine Ideal.subset_span ⟨fun j i ↦ π (W i j), fun j ↦ ?_, hdet_vec W⟩
    rw [LinearMap.mem_ker]; ext
    simp only [Φ, LinearMap.codRestrict_apply, Fintype.linearCombination_apply,
      Function.comp_apply, Submodule.coe_zero, smul_eq_mul]
    have hπx : π (x j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
    rw [hW] at hπx; simpa [Matrix.vecMul, dotProduct, mul_comm] using hπx
end FaithfulQuotient

/-! ### 5. Non-membership Δ ∉ J_x, minimal generator counts, and Theorem 1.1 -/

section NondegeneracyAndIntro
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}

/-- **Theorem 3.4(4), determinant non-membership**: if `M` is nontrivial, `x = u ᵥ* W`, `x` is
$M$-independent, and (a) `J_u` is nilpotent, (b) `M` is finitely generated and `J_u ≤ Jac(A)`, or
(c) `Ann_A(M / J_x M) = J_x` and `J_u ≠ ⊤`, then `W.det ∉ J_x`. -/
theorem det_notMem_span_of_isIndependentSeq [Nontrivial M] {x u : Fin n → A}
    {W : Matrix (Fin n) (Fin n) A} (hW : x = u ᵥ* W) (hx : IsIndependentSeq M x)
    (hcond : IsNilpotent (Ideal.span (Set.range u)) ∨
      (Module.Finite A M ∧ Ideal.span (Set.range u) ≤ Ideal.jacobson ⊥) ∨
      (Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
          Ideal.span (Set.range x) ∧ Ideal.span (Set.range u) ≠ ⊤)) :
    W.det ∉ Ideal.span (Set.range x) := by
  set Jx := Ideal.span (Set.range x); set Ju := Ideal.span (Set.range u); intro hdet
  have hsup : Jx ⊔ Ideal.span {W.det} = Jx :=
    sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hdet))
  have hJuM_top : Ju • (⊤ : Submodule A M) = ⊤ := by
    rw [← submoduleColon_smul_sup_det_eq_smul hW hx, hsup, eq_top_iff]
    exact fun m _ ↦ mem_submoduleColon_iff.mpr fun a ha ↦
      Submodule.smul_mem_smul ha Submodule.mem_top
  rcases hcond with ⟨k, hk⟩ | ⟨hfin, hjac⟩ | ⟨hann, hne⟩
  · have hpow : ∀ m : ℕ, (Ju ^ m) • (⊤ : Submodule A M) = ⊤ := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [pow_succ, Submodule.mul_smul, hJuM_top, ih]
    have hbot := hpow k
    rw [hk, Ideal.zero_eq_bot, Submodule.bot_smul] at hbot; exact top_ne_bot hbot.symm
  · rw [Ideal.jacobson_bot] at hjac
    exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson Ju (⊤ : Submodule A M)
      (@Module.Finite.fg_top A M _ _ _ hfin) hJuM_top.symm.le hjac)
  · have hann_u := annihilator_quotient_smul_eq_of_annihilator_quotient_eq hW hx hann
    have _ : Subsingleton (M ⧸ (Ju • (⊤ : Submodule A M))) :=
      Submodule.Quotient.subsingleton_iff.mpr hJuM_top
    rw [Module.annihilator_eq_top_iff.mpr inferInstance] at hann_u; exact hne hann_u.symm
private theorem spanFinrank_eq_of_not_exists_det_zero {x v : Fin n → A}
    (hxv : Ideal.span (Set.range x) ≤ Ideal.span (Set.range v))
    (hno : ∀ (u' : Fin n → A) (W' : Matrix (Fin n) (Fin n) A),
      Ideal.span (Set.range u') = Ideal.span (Set.range v) → x = u' ᵥ* W' → W'.det ≠ 0) :
    (Ideal.span (Set.range v)).spanFinrank = n := by
  have hle_n : (Ideal.span (Set.range v)).spanFinrank ≤ n := by
    rw [← Ideal.submodule_span_eq, show Set.range v = v '' Set.univ from Set.image_univ.symm]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.finite_univ (α := Fin n))).trans (by simp))
  set Jv := Ideal.span (Set.range v)
  by_contra hne_n; have hlt : Jv.spanFinrank < n := lt_of_le_of_ne hle_n hne_n
  obtain ⟨g, hg⟩ := exists_minimal_generating_tuple (Submodule.fg_span (Set.finite_range v))
  change Ideal.span (Set.range g) = Jv at hg
  let u' : Fin n → A := fun i ↦ if hi : (i : ℕ) < Jv.spanFinrank then g ⟨i, hi⟩ else 0
  have hu'_span : Ideal.span (Set.range u') = Jv := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; dsimp only [u']; split_ifs with hi
      · exact hg ▸ Ideal.subset_span (Set.mem_range_self (⟨i, hi⟩ : Fin Jv.spanFinrank))
      · exact Jv.zero_mem
    · rw [← hg, Ideal.span_le]; rintro _ ⟨j, rfl⟩; have hj : (j : ℕ) < n := j.2.trans hlt
      exact (dite_eq_left j.2 : u' ⟨j, hj⟩ = g j) ▸
        Ideal.subset_span (Set.mem_range_self (⟨j, hj⟩ : Fin n))
  obtain ⟨W₀, hW₀⟩ := exists_vecMul_eq_of_span_le (hu'_span.symm ▸ hxv)
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hlt) Nat.one_pos⟩
  have hu'_last : u' i_last = 0 := dite_eq_right (by dsimp [i_last]; omega)
  let W' : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ if i = i_last then 0 else W₀ i j
  have hW' : x = u' ᵥ* W' := funext fun j ↦ by
    rw [hW₀]; simp only [Matrix.vecMul, dotProduct, W', Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hi; · subst hi; simp [hu'_last]
      · rfl
  exact hno u' W' hu'_span hW' (Matrix.det_eq_zero_of_row_eq_zero i_last fun j ↦ by simp [W'])

/-- **Theorem 3.4(4), generator counts**: `J_u.spanFinrank = n` and `J_x.spanFinrank = n`. -/
theorem spanFinrank_eq_of_isIndependentSeq_of_span_le [Nontrivial M] {x u : Fin n → A}
    (hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u)) (hx : IsIndependentSeq M x)
    (hcond : IsNilpotent (Ideal.span (Set.range u)) ∨
      (Module.Finite A M ∧ Ideal.span (Set.range u) ≤ Ideal.jacobson ⊥) ∨
      (Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
          Ideal.span (Set.range x) ∧ Ideal.span (Set.range u) ≠ ⊤)) :
    (Ideal.span (Set.range u)).spanFinrank = n ∧ (Ideal.span (Set.range x)).spanFinrank = n := by
  refine ⟨spanFinrank_eq_of_not_exists_det_zero hle fun u' W' hu' hW' h0 ↦
      det_notMem_span_of_isIndependentSeq hW' hx (by rwa [hu']) (h0 ▸ zero_mem _),
    spanFinrank_eq_of_not_exists_det_zero le_rfl fun u' W' hu' hW' h0 ↦
      det_notMem_span_of_isIndependentSeq hW' hx ?_ (h0 ▸ zero_mem _)⟩
  rw [hu']; rcases hcond with ⟨k, hk⟩ | ⟨hfin, hjac⟩ | ⟨hann, hne⟩
  · refine Or.inl ⟨k, ?_⟩; rw [Ideal.zero_eq_bot] at hk ⊢
    exact eq_bot_iff.mpr ((Ideal.pow_right_mono hle k).trans hk.le)
  · exact Or.inr (Or.inl ⟨hfin, hle.trans hjac⟩)
  · exact Or.inr (Or.inr ⟨hann, fun htop ↦ hne (top_le_iff.mp (htop ▸ hle))⟩)

/-- **Theorem 1.1**: if `x` is $M$-independent and `x = W *ᵥ u`, then `u` is
$M$-independent, `(J_x M : J_u) = (J_x + (det W)) M`, `(J_x M : (J_x + (det W))) = J_u M`, and if
`M` is nontrivial and finitely generated with `J_u ≤ Jac(A)`, then `W.det ∉ J_x`. -/
theorem koszulLinkage_mulVec {x u : Fin n → A} {W : Matrix (Fin n) (Fin n) A}
    (hW : x = W *ᵥ u) (hx : IsIndependentSeq M x) :
    let Jx := Ideal.span (Set.range x); let Ju := Ideal.span (Set.range u)
    IsIndependentSeq M u ∧
      submoduleColon (Jx • (⊤ : Submodule A M)) Ju = (Jx ⊔ Ideal.span {W.det}) • ⊤ ∧
      submoduleColon (Jx • (⊤ : Submodule A M)) (Jx ⊔ Ideal.span {W.det}) = Ju • ⊤ ∧
      (∀ [Nontrivial M] [Module.Finite A M], Ju ≤ Ideal.jacobson ⊥ → W.det ∉ Jx) := by
  have hWt : x = u ᵥ* W.transpose := by
    ext i; simp [hW, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  refine ⟨hx.of_vecMul hWt, ?_, ?_, fun hjac ↦ ?_⟩
  · simpa [Matrix.det_transpose] using submoduleColon_smul_eq_sup_det hWt hx
  · simpa [Matrix.det_transpose] using submoduleColon_smul_sup_det_eq_smul hWt hx
  · have hnot := det_notMem_span_of_isIndependentSeq hWt hx (Or.inr (Or.inl ⟨inferInstance, hjac⟩))
    rwa [Matrix.det_transpose] at hnot
end NondegeneracyAndIntro

/-! ### 6. Counterexample to descent of strong independence in k[X] / (X^8) (Remark 3.6) -/

section RemarkModPowEight
variable {k : Type*} [Field k]
variable (k) in
private noncomputable abbrev resX : Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8} :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) Polynomial.X
private theorem mk_mem_span_pow_iff_dvd {m : ℕ} (hm : m ≤ 8) (P : Polynomial k) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) P ∈
        Ideal.span {resX k ^ m} ↔ Polynomial.X ^ m ∣ P := by
  rw [← map_pow, Ideal.mem_span_singleton']
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨Q, hQ⟩ ↦ ⟨Ideal.Quotient.mk _ Q, by rw [hQ, map_mul, mul_comm]⟩⟩
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  simpa [sub_sub_cancel] using
    dvd_sub (dvd_mul_left (Polynomial.X ^ m) Q) (dvd_trans (pow_dvd_pow _ hm) hq)
private theorem pow_mul_mk_eq_zero_iff_dvd {m : ℕ} (hm : m ≤ 8) (P : Polynomial k) :
    resX k ^ m * Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) P = 0 ↔
      Polynomial.X ^ (8 - m) ∣ P := by
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hpow : (Polynomial.X : Polynomial k) ^ 8 = Polynomial.X ^ m * Polynomial.X ^ (8 - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hpow]; exact mul_dvd_mul_iff_left (pow_ne_zero m Polynomial.X_ne_zero)
private theorem pow_resX_ne_zero {m : ℕ} (hm : m < 8) : resX k ^ m ≠ 0 := fun h0 ↦ by
  have hdvd : (Polynomial.X : Polynomial k) ^ (8 - m) ∣ 1 :=
    (pow_mul_mk_eq_zero_iff_dvd hm.le 1).mp (by rw [map_one, mul_one, h0])
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one, Polynomial.natDegree_one] at hdeg
  omega
private local instance instNontrivialModXPowEight :
    Nontrivial (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) :=
  nontrivial_of_ne 1 0 (by simpa using pow_resX_ne_zero (k := k) (m := 0) (by omega))
private local instance instIsLocalRingModXPowEight :
    IsLocalRing (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) := by
  let π := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 8})
  have hnil : ∀ Q : Polynomial k, Q.coeff 0 = 0 → IsNilpotent (π Q) := fun Q hQ0 ↦ by
    obtain ⟨R, rfl⟩ := Polynomial.X_dvd_iff.mpr hQ0
    exact ⟨8, by rw [map_mul, mul_pow, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases hc : P.coeff 0 = 0
  · exact Or.inr (hnil P hc).isUnit_one_sub
  · have hunit : IsUnit (1 - π (1 - Polynomial.C (P.coeff 0)⁻¹ * P)) :=
      (hnil _ (by simp [hc])).isUnit_one_sub
    rw [map_sub, map_one, map_mul, sub_sub_cancel] at hunit
    exact Or.inl (isUnit_of_mul_isUnit_right hunit)
private theorem span_range_singleton_vec
    (y : Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) :
    Ideal.span (Set.range ![y]) = Ideal.span {y} := by congr 1; ext a; simp
private theorem isIndependentSeq_pow_four_aux :
    IsIndependentSeq (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8})
      ![resX k ^ 4] := by
  rw [isIndependentSeq_iff, span_range_singleton_vec]; intro m hm i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, smul_eq_mul] at hm
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (m 0); rw [← hP] at hm ⊢
  have hmem := (mk_mem_span_pow_iff_dvd (by omega : 4 ≤ 8) P).mpr
    ((pow_mul_mk_eq_zero_iff_dvd (by omega : 4 ≤ 8) P).mp hm)
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hmem

/-- **Remark 3.6(a)**: in `A = k[X] ⧸ (X^8)`, `(x^4)` is strongly $A$-independent. -/
theorem isStronglyIndependentSeq_pow_four_mod_pow_eight :
    let A := Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8}
    let x : A := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) Polynomial.X
    IsStronglyIndependentSeq A ![x ^ 4] := by
  change IsStronglyIndependentSeq _ ![resX k ^ 4]
  rw [isStronglyIndependentSeq_iff, isStronglyIndependentIdeal_iff, span_range_singleton_vec]
  intro i hi; by_cases hi1 : i = 1
  · subst hi1
    have hfin : (Ideal.span {resX k ^ 4}).spanFinrank = 1 :=
      Submodule.spanFinrank_singleton (pow_resX_ne_zero (by omega : 4 < 8))
    rw [pow_one, relationSubmodule_eq_of_span_eq _ (span_range_singleton_vec _) hfin,
      relationSubmoduleOfSeq_le_iff]
    intro m hm j; have hmem := isIndependentSeq_iff.mp isIndependentSeq_pow_four_aux m hm j
    rwa [span_range_singleton_vec] at hmem
  · have hpow_bot : Ideal.span {resX k ^ 4} ^ i = ⊥ := by
      rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_eq_bot]
      have hsplit : resX k ^ (4 * i) = resX k ^ 8 * resX k ^ (4 * i - 8) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : 8 ≤ 4 * i)]
      have hx8 : resX k ^ 8 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
      rw [hsplit, hx8, zero_mul]
    rw [hpow_bot, relationSubmodule_bot]; exact bot_le

/-- **Remark 3.6(b)**: in `A = k[X] ⧸ (X^8)`, `(x^3)` is $A$-independent. -/
theorem isIndependentSeq_pow_three_mod_pow_eight :
    let A := Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8}
    let x : A := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) Polynomial.X
    IsIndependentSeq A ![x ^ 3] := by
  change IsIndependentSeq _ ![resX k ^ 3]; refine isIndependentSeq_pow_four_aux.of_span_le ?_
  rw [span_range_singleton_vec, span_range_singleton_vec, Ideal.span_le, Set.singleton_subset_iff,
    show resX k ^ 4 = resX k ^ 3 * resX k by ring]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- **Remark 3.6(c)**: in `A = k[X] ⧸ (X^8)`, `(x^3)` is **not** strongly $A$-independent. -/
theorem not_isStronglyIndependentSeq_pow_three_mod_pow_eight :
    let A := Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 8}
    let x : A := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ 8}) Polynomial.X
    ¬ IsStronglyIndependentSeq A ![x ^ 3] := by
  change ¬ IsStronglyIndependentSeq _ ![resX k ^ 3]; intro hstrong
  rw [isStronglyIndependentSeq_iff, isStronglyIndependentIdeal_iff,
    span_range_singleton_vec] at hstrong
  have hfin6 : (Ideal.span {resX k ^ (3 * 2)}).spanFinrank = 1 :=
    Submodule.spanFinrank_singleton (pow_resX_ne_zero (by omega : 3 * 2 < 8))
  have h2 := hstrong 2 (by omega)
  rw [Ideal.span_singleton_pow, ← pow_mul,
    relationSubmodule_eq_of_span_eq _ (span_range_singleton_vec _) hfin6,
    relationSubmoduleOfSeq_le_iff] at h2
  have hrel : ∑ idx : Fin 1, ![resX k ^ (3 * 2)] idx • (fun _ ↦ resX k ^ 2) idx = 0 := by
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, smul_eq_mul,
      show resX k ^ (3 * 2) * resX k ^ 2 = resX k ^ 8 by ring]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hx2_mem := h2 (fun _ ↦ resX k ^ 2) hrel 0
  have hx2_ideal : Ideal.Quotient.mk _ (Polynomial.X ^ 2) ∈ Ideal.span {resX k ^ 3} := by
    rw [map_pow]; simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hx2_mem
  have hdvd := (mk_mem_span_pow_iff_dvd (by omega : 3 ≤ 8) (Polynomial.X ^ 2)).mp hx2_ideal
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero 2 Polynomial.X_ne_zero)
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hdeg; omega
end RemarkModPowEight
end Papers.arxiv_2204_07006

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

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.Flat

import PaperLib.RingTheory.LocalRing.Cotangent
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import TauCeti.RingTheory.Ideal.Cotangent.Span
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.LocalRing.Module

/-!
# Independent Sequences, Relation Submodules, and Permanence

Definitions and foundational properties of $M$-independent and strongly $M$-independent sequences
and ideals over commutative rings and Noetherian local rings, formalized in Lean under standard
Lean axioms following Section 2 of Sylvain Brochard, *Independent sequences and freeness criteria*
(`arXiv:2204.07006`).

## Main declarations

* `Papers.arxiv_2204_07006.IsIndependentSeq`, `Papers.arxiv_2204_07006.indepSurjection`,
  `Papers.arxiv_2204_07006.isIndependentSeq_iff_bijective_indepSurjection`: Lech–Hanes
  $M$-independence of a sequence and its characterization via the conormal surjection
  $(M / I M)^n \to I M / I^2 M$.
* `Papers.arxiv_2204_07006.relationSubmoduleOfSeq`,
  `Papers.arxiv_2204_07006.relationSubmodule`,
  `Papers.arxiv_2204_07006.IsIndependentIdeal`: the relation submodule $R_I(M)$, its
  independence of the minimal generating system of $I$, and $M$-independence of ideals and
  conormal freeness (`isIndependentSeq_ring_iff_free_cotangent`,
  `spanFinrank_eq_of_isIndependentSeq`).
* `Papers.arxiv_2204_07006.IsStronglyIndependentIdeal`,
  `Papers.arxiv_2204_07006.IsStronglyIndependentSeq`: strong $M$-independence of ideals and
  sequences and permanence along ring morphisms (`isIndependentSeq_algebraMap_comp_iff`,
  `isStronglyIndependentSeq_algebraMap_comp_iff`, `isIndependentSeq_comp_ringHom_iff`,
  `isStronglyIndependentSeq_comp_ringHom_iff`).

## Source correspondence

* Definition 2.1 and conormal/cotangent characterizations:
  `IsIndependentSeq`, `indepSurjection`, `isIndependentSeq_iff_bijective_indepSurjection`,
  `isIndependentSeq_ring_iff_free_cotangent`.
* Definition 2.2 and minimal-generator invariance: `relationSubmodule`,
  `relationSubmodule_eq_of_span_eq`, `IsIndependentIdeal`, `spanFinrank_eq_of_isIndependentSeq`.
* Definition 2.3: `IsStronglyIndependentIdeal`,
  `IsStronglyIndependentSeq`.
* Proposition 2.4: `isIndependentSeq_algebraMap_comp_iff`,
  `isStronglyIndependentSeq_algebraMap_comp_iff`, `isIndependentSeq_comp_ringHom_iff`,
  `isStronglyIndependentSeq_comp_ringHom_iff`.
* Remark 2.9: `isIndependentSeq_and_smul_eq_of_quotient_sq` (1), `isIndependentSeq_append_iff`
  (2a), `IsIndependentSeq.of_quotient_of_span_le` (2b).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07006

open IsLocalRing Pointwise TensorProduct
open scoped Matrix

/-! ### 1. M-independent sequences and the conormal surjection -/

section IndependentSeq

variable {A : Type*} [CommRing A]

/-- A finite sequence `x : Fin n → A` in a commutative ring `A` is $M$-independent if every
relation `∑ i, x i • m i = 0` in `M` has all coefficients `m i` in `(x₁, …, xₙ) M`. -/
def IsIndependentSeq (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ} (x : Fin n → A) : Prop :=
  ∀ m : Fin n → M, ∑ i, x i • m i = 0 →
    ∀ i, m i ∈ Ideal.span (Set.range x) • (⊤ : Submodule A M)

/-- Definitional expansion of `IsIndependentSeq`. -/
theorem isIndependentSeq_def (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → A) :
    IsIndependentSeq M x =
      (∀ m : Fin n → M, ∑ i, x i • m i = 0 →
        ∀ i, m i ∈ Ideal.span (Set.range x) • (⊤ : Submodule A M)) := by rfl

/-- Equivalence unfolding `IsIndependentSeq M x` to the linear-relation condition. -/
@[simp, grind =]
theorem isIndependentSeq_iff {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    {x : Fin n → A} :
    IsIndependentSeq M x ↔
      ∀ m : Fin n → M, ∑ i, x i • m i = 0 →
        ∀ i, m i ∈ Ideal.span (Set.range x) • (⊤ : Submodule A M) := by rfl

/-- Every empty sequence `x : Fin 0 → A` is $M$-independent. -/
theorem isIndependentSeq_zero (M : Type*) [AddCommGroup M] [Module A M] (x : Fin 0 → A) :
    IsIndependentSeq M x :=
  fun _ _ i ↦ Fin.elim0 i

/-- Over a subsingleton module `M`, every sequence `x : Fin n → A` is $M$-independent. -/
theorem IsIndependentSeq.of_subsingleton (M : Type*) [AddCommGroup M] [Module A M]
    [Subsingleton M] {n : ℕ} (x : Fin n → A) : IsIndependentSeq M x :=
  fun m _ i ↦ Subsingleton.elim (m i) 0 ▸ zero_mem _

/-- Reindexing a sequence along an equivalence `e : Fin m ≃ Fin n` preserves $M$-independence. -/
theorem isIndependentSeq_comp_equiv_iff {M : Type*} [AddCommGroup M] [Module A M] {m n : ℕ}
    (e : Fin m ≃ Fin n) (x : Fin n → A) :
    IsIndependentSeq M (x ∘ e) ↔ IsIndependentSeq M x := by
  have hrange : Set.range (x ∘ e) = Set.range x := by
    ext a; simp [e.surjective.exists]
  constructor
  · intro h v hv i
    have hsum : ∑ j : Fin m, (x ∘ e) j • v (e j) = 0 := by
      simpa only [Function.comp_apply] using (Equiv.sum_comp e fun k ↦ x k • v k).trans hv
    have hi := h (v ∘ e) hsum (e.symm i)
    simpa [hrange] using hi
  · intro h v hv j
    have hsum : ∑ i : Fin n, x i • v (e.symm i) = 0 := by
      rw [← Equiv.sum_comp e fun i ↦ x i • v (e.symm i)]
      simpa using hv
    have hj := h (v ∘ e.symm) hsum (e j)
    simpa [hrange] using hj

private theorem isIndependentSeq_of_linearEquiv {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) {n : ℕ} {x : Fin n → A}
    (h : IsIndependentSeq M x) : IsIndependentSeq N x := by
  intro v hv i
  have hsum : ∑ j, x j • e.symm (v j) = 0 := by
    simpa [map_sum, map_smul] using congrArg e.symm hv
  have hi := Submodule.mem_map_of_mem (f := e.toLinearMap) (h (fun j ↦ e.symm (v j)) hsum i)
  simpa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] using hi

/-- Transfer of $M$-independence across an `A`-linear equivalence `M ≃ₗ[A] N`. -/
theorem isIndependentSeq_congr {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) {n : ℕ} (x : Fin n → A) :
    IsIndependentSeq M x ↔ IsIndependentSeq N x :=
  ⟨isIndependentSeq_of_linearEquiv e, isIndependentSeq_of_linearEquiv e.symm⟩

/-- Decomposition of elements of `(Ideal.span (Set.range x)) • N` as `∑ i, x i • b i` with
`b i ∈ N`. -/
private theorem mem_span_range_smul_iff_exists_fun {M : Type*} [AddCommGroup M] [Module A M]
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

private theorem mk_mem_smul_top_iff {M : Type*} [AddCommGroup M] [Module A M] (I K : Ideal A)
    (z : M) :
    (Submodule.Quotient.mk z : M ⧸ (K • (⊤ : Submodule A M))) ∈
      I • (⊤ : Submodule A (M ⧸ (K • (⊤ : Submodule A M)))) ↔
    z ∈ I • (⊤ : Submodule A M) ⊔ K • (⊤ : Submodule A M) := by
  have htop : (⊤ : Submodule A (M ⧸ (K • (⊤ : Submodule A M)))) =
      Submodule.map (K • (⊤ : Submodule A M)).mkQ ⊤ := by
    rw [Submodule.map_top, Submodule.range_mkQ]
  rw [htop, ← Submodule.map_smul'', Submodule.mem_map]
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · simpa only [add_sub_cancel] using
      Submodule.mem_sup.mpr ⟨w, hw, z - w, (Submodule.Quotient.eq _).mp hwz.symm, rfl⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨u, hu, by simpa [Submodule.Quotient.mk_eq_zero] using hv⟩

/-- For a sequence `x : Fin n → A` generating `I = Ideal.span (Set.range x)` and an `A`-module `M`,
the natural `A`-linear surjection `(M ⧸ I M)^n →ₗ[A] (I M) ⧸ (I^2 M)` sending `(m̄₁, …, m̄ₙ)` to the
class of `∑ i, x i • m i`. -/
noncomputable def indepSurjection (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → A) :
    (Fin n → (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M)))) →ₗ[A]
      (↥(Ideal.span (Set.range x) • (⊤ : Submodule A M)) ⧸
        (((Ideal.span (Set.range x) ^ 2) • (⊤ : Submodule A M)).comap
          (Ideal.span (Set.range x) • (⊤ : Submodule A M)).subtype)) :=
  ∑ i : Fin n,
    (Submodule.liftQ (Ideal.span (Set.range x) • (⊤ : Submodule A M))
      ((((Ideal.span (Set.range x) ^ 2) • (⊤ : Submodule A M)).comap
          (Ideal.span (Set.range x) • (⊤ : Submodule A M)).subtype).mkQ ∘ₗ
        (LinearMap.lsmul A M (x i)).codRestrict (Ideal.span (Set.range x) • (⊤ : Submodule A M))
          (fun m ↦ Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top))
      (fun m hm ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        change x i • m ∈ (Ideal.span (Set.range x) ^ 2) • (⊤ : Submodule A M)
        rw [pow_two, Submodule.mul_smul]
        exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) hm)) ∘ₗ
    LinearMap.proj i

/-- Evaluation of `indepSurjection M x` on a tuple of residue classes `fun i ↦ m i`. -/
theorem indepSurjection_apply_mk {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → A) (m : Fin n → M) :
    indepSurjection M x (fun i ↦ Submodule.Quotient.mk (m i)) =
      (((Ideal.span (Set.range x) ^ 2) • (⊤ : Submodule A M)).comap
        (Ideal.span (Set.range x) • (⊤ : Submodule A M)).subtype).mkQ
        ⟨∑ i, x i • m i, sum_mem fun i _ ↦
          Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top⟩ := by
  simp only [indepSurjection, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.liftQ_apply, ← map_sum]
  exact congrArg _ (Subtype.ext ((Submodule.coe_sum _ _ _).trans rfl))

/-- `indepSurjection M x` is always surjective. -/
theorem indepSurjection_surjective (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → A) : Function.Surjective (indepSurjection M x) := fun q ↦ by
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨m, -, rfl⟩ := (mem_span_range_smul_iff_exists_fun x ⊤ y).mp hy
  exact ⟨fun i ↦ Submodule.Quotient.mk (m i), indepSurjection_apply_mk x m⟩

/-- A sequence `x : Fin n → A` is $M$-independent if and only if the natural map
`indepSurjection M x : (M ⧸ I M)^n → (I M) ⧸ (I^2 M)` is bijective. -/
theorem isIndependentSeq_iff_bijective_indepSurjection {M : Type*} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) :
    IsIndependentSeq M x ↔ Function.Bijective (indepSurjection M x) := by
  set I := Ideal.span (Set.range x)
  constructor
  · intro hx
    refine ⟨(LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun q hq ↦ ?_),
      indepSurjection_surjective M x⟩
    choose m hm using fun i ↦ Submodule.Quotient.mk_surjective _ (q i)
    have hq_eq : q = fun i ↦ Submodule.Quotient.mk (m i) := funext fun i ↦ (hm i).symm
    rw [LinearMap.mem_ker, hq_eq, indepSurjection_apply_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
    change ∑ i, x i • m i ∈ (I ^ 2) • (⊤ : Submodule A M) at hq
    rw [pow_two, Submodule.mul_smul] at hq
    obtain ⟨b, hb, hsum⟩ := (mem_span_range_smul_iff_exists_fun x (I • ⊤) _).mp hq
    have hsub := hx (fun i ↦ m i - b i)
      (by simp_rw [smul_sub, Finset.sum_sub_distrib, hsum, sub_self])
    rw [hq_eq]; ext i; rw [Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
    simpa only [sub_add_cancel] using add_mem (hsub i) (hb i)
  · rintro ⟨hinj, -⟩ m hm i
    have hq : indepSurjection M x (fun j ↦ Submodule.Quotient.mk (m j)) = 0 := by
      rw [indepSurjection_apply_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap]
      change ∑ j, x j • m j ∈ (I ^ 2) • (⊤ : Submodule A M); rw [hm]; exact zero_mem _
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun (hinj (hq.trans (map_zero _).symm)) i)

/-- Append characterization of $M$-independence: for `x : Fin m → A` and `y : Fin n → A`, the
concatenated sequence `Fin.append x y` is $M$-independent if and only if `x` is
$(M \⧸ J_y M)$-independent and `y` is $(M \⧸ J_x M)$-independent. -/
theorem isIndependentSeq_append_iff {M : Type*} [AddCommGroup M] [Module A M] {m n : ℕ}
    (x : Fin m → A) (y : Fin n → A) :
    IsIndependentSeq M (Fin.append x y) ↔
      IsIndependentSeq (M ⧸ (Ideal.span (Set.range y) • (⊤ : Submodule A M))) x ∧
        IsIndependentSeq (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) y := by
  set Jx := Ideal.span (Set.range x)
  set Jy := Ideal.span (Set.range y)
  have hspan : Ideal.span (Set.range (Fin.append x y)) = Jx ⊔ Jy := by
    rw [← Ideal.span_union]; congr 1; ext a; constructor
    · rintro ⟨k, rfl⟩
      exact Fin.addCases (fun i ↦ Or.inl ⟨i, by simp⟩) (fun j ↦ Or.inr ⟨j, by simp⟩) k
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd n i, by simp⟩
      · exact ⟨Fin.natAdd m j, by simp⟩
  have hsmul_sup : (Jx ⊔ Jy) • (⊤ : Submodule A M) = Jx • ⊤ ⊔ Jy • ⊤ := Submodule.sup_smul Jx Jy ⊤
  refine ⟨fun hxy ↦ ⟨fun q hq i ↦ ?_, fun q hq j ↦ ?_⟩, fun ⟨hx, hy⟩ w hw k ↦ ?_⟩
  · choose u hu using fun j ↦ Submodule.Quotient.mk_surjective _ (q j)
    have hq_eq : q = fun j ↦ Submodule.Quotient.mk (u j) := funext fun j ↦ (hu j).symm
    rw [hq_eq] at hq ⊢
    have hmem : ∑ j, x j • u j ∈ Jy • (⊤ : Submodule A M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hq]
      change (Jy • (⊤ : Submodule A M)).mkQ (∑ j, x j • u j) = _; simp [map_sum, map_smul]
    obtain ⟨v, -, hv⟩ := (mem_span_range_smul_iff_exists_fun y ⊤ _).mp hmem
    have hrel : ∑ k : Fin (m + n), Fin.append x y k • Fin.append u (-v) k = 0 := by
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, smul_neg,
        Finset.sum_neg_distrib, hv]
    have hi := hxy (Fin.append u (-v)) hrel (Fin.castAdd n i)
    rw [Fin.append_left, hspan, hsmul_sup] at hi
    exact (mk_mem_smul_top_iff Jx Jy (u i)).mpr hi
  · choose v hv using fun k ↦ Submodule.Quotient.mk_surjective _ (q k)
    have hq_eq : q = fun k ↦ Submodule.Quotient.mk (v k) := funext fun k ↦ (hv k).symm
    rw [hq_eq] at hq ⊢
    have hmem : ∑ k, y k • v k ∈ Jx • (⊤ : Submodule A M) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hq]
      change (Jx • (⊤ : Submodule A M)).mkQ (∑ k, y k • v k) = _; simp [map_sum, map_smul]
    obtain ⟨u, -, hu⟩ := (mem_span_range_smul_iff_exists_fun x ⊤ _).mp hmem
    have hrel : ∑ k : Fin (m + n), Fin.append x y k • Fin.append (-u) v k = 0 := by
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, smul_neg,
        Finset.sum_neg_distrib, hu]
    have hj := hxy (Fin.append (-u) v) hrel (Fin.natAdd m j)
    rw [Fin.append_right, hspan, hsmul_sup, sup_comm] at hj
    exact (mk_mem_smul_top_iff Jy Jx (v j)).mpr hj
  · rw [hspan, hsmul_sup]
    let u : Fin m → M := fun i ↦ w (Fin.castAdd n i)
    let v : Fin n → M := fun j ↦ w (Fin.natAdd m j)
    have hsum : ∑ i, x i • u i + ∑ j, y j • v j = 0 := by
      simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, u, v] using hw
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hqi : ∑ i', x i' • (Submodule.Quotient.mk (u i') :
          M ⧸ (Jy • (⊤ : Submodule A M))) = 0 := by
        change ∑ i', x i' • (Jy • (⊤ : Submodule A M)).mkQ (u i') = 0
        simp_rw [← map_smul, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          eq_neg_of_add_eq_zero_left hsum]
        exact neg_mem (sum_mem fun j _ ↦
          Submodule.smul_mem_smul (Ideal.subset_span ⟨j, rfl⟩) Submodule.mem_top)
      exact (mk_mem_smul_top_iff Jx Jy (u i)).mp (hx _ hqi i)
    · have hqj : ∑ j', y j' • (Submodule.Quotient.mk (v j') :
          M ⧸ (Jx • (⊤ : Submodule A M))) = 0 := by
        change ∑ j', y j' • (Jx • (⊤ : Submodule A M)).mkQ (v j') = 0
        simp_rw [← map_smul, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          eq_neg_of_add_eq_zero_right hsum]
        exact neg_mem (sum_mem fun i _ ↦
          Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top)
      rw [sup_comm]
      exact (mk_mem_smul_top_iff Jy Jx (v j)).mp (hy _ hqj j)

/-- Descent of $M$-independence from a quotient: if `J_x ≤ J_y` and `y` is
$(M \⧸ J_x M)$-independent, then `y` is $M$-independent. -/
theorem IsIndependentSeq.of_quotient_of_span_le {M : Type*} [AddCommGroup M] [Module A M]
    {m n : ℕ} {x : Fin m → A} {y : Fin n → A}
    (hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range y))
    (hy : IsIndependentSeq (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) y) :
    IsIndependentSeq M y := by
  set Jx := Ideal.span (Set.range x)
  intro v hv j
  have hq : ∑ k, y k • (Submodule.Quotient.mk (v k) : M ⧸ (Jx • (⊤ : Submodule A M))) = 0 := by
    change ∑ k, y k • (Jx • (⊤ : Submodule A M)).mkQ (v k) = 0
    simp_rw [← map_smul, ← map_sum, hv, map_zero]
  have hsup : Ideal.span (Set.range y) • (⊤ : Submodule A M) ⊔ Jx • ⊤ =
      Ideal.span (Set.range y) • ⊤ := sup_eq_left.mpr (Submodule.smul_mono_left hle)
  exact hsup ▸ (mk_mem_smul_top_iff (Ideal.span (Set.range y)) Jx (v j)).mp (hy _ hq j)

/-- Lifting $M$-independence from $M \⧸ I^2 M$ via Nakayama's lemma: if `I ≤ Ring.jacobson A`,
`I M` is finitely generated over `A`, and `x : Fin (n + 1) → A` is a nonempty sequence in `I` that
is $(M \⧸ I^2 M)$-independent, then `x` is $M$-independent and `I M = (x₁, …, x_{n+1}) M`. -/
theorem isIndependentSeq_and_smul_eq_of_quotient_sq {M : Type*} [AddCommGroup M] [Module A M]
    {I : Ideal A} (hI : I ≤ Ring.jacobson A) (hfg : (I • (⊤ : Submodule A M)).FG)
    {n : ℕ} {x : Fin (n + 1) → A} (hxI : ∀ i, x i ∈ I)
    (hx : IsIndependentSeq (M ⧸ ((I ^ 2) • (⊤ : Submodule A M))) x) :
    IsIndependentSeq M x ∧ I • (⊤ : Submodule A M) = Ideal.span (Set.range x) • ⊤ := by
  set J := Ideal.span (Set.range x)
  have hJI : J ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hxI)
  have hle : I • (⊤ : Submodule A M) ≤ J • (⊤ : Submodule A M) ⊔ I • (I • (⊤ : Submodule A M)) := by
    intro m hm
    let q : Fin (n + 1) → M ⧸ ((I ^ 2) • (⊤ : Submodule A M)) :=
      Fin.cons (Submodule.Quotient.mk m) 0
    have hq_sum : ∑ i, x i • q i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [q, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
        add_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, pow_two,
        Submodule.mul_smul]
      exact Submodule.smul_mem_smul (hxI 0) hm
    simpa only [pow_two, Submodule.mul_smul] using
      (mk_mem_smul_top_iff J (I ^ 2) m).mp (hx q hq_sum 0)
  have heq : I • (⊤ : Submodule A M) = J • ⊤ :=
    le_antisymm (Submodule.le_of_le_smul_of_le_jacobson hfg hI hle) (Submodule.smul_mono_left hJI)
  refine ⟨fun v hv i ↦ ?_, heq⟩
  have hq : ∑ j, x j • (Submodule.Quotient.mk (v j) : M ⧸ ((I ^ 2) • (⊤ : Submodule A M))) = 0 := by
    change ∑ j, x j • ((I ^ 2) • (⊤ : Submodule A M)).mkQ (v j) = 0
    simp_rw [← map_smul, ← map_sum, hv, map_zero]
  have hI2_le : (I ^ 2) • (⊤ : Submodule A M) ≤ J • ⊤ := by
    rw [pow_two, Submodule.mul_smul, heq]
    exact Submodule.smul_le.mpr fun r _ _ hw ↦ Submodule.smul_mem _ r hw
  exact (sup_eq_left.mpr hI2_le : J • (⊤ : Submodule A M) ⊔ (I ^ 2) • ⊤ = J • ⊤) ▸
    (mk_mem_smul_top_iff J (I ^ 2) (v i)).mp (hx _ hq i)

end IndependentSeq

/-! ### 2. Relation submodules and M-independent ideals over Noetherian local rings -/

section RelationSubmodule

variable {A : Type*} [CommRing A]

/-- For a sequence `x : Fin n → A` and an `A`-module `M`, `relationSubmoduleOfSeq M x` is the
`A`-submodule of `M` generated by the entries `m i` of all relations `∑ j, x j • m j = 0`. -/
def relationSubmoduleOfSeq (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ} (x : Fin n → A) :
    Submodule A M :=
  Submodule.span A {w : M | ∃ (m : Fin n → M) (i : Fin n), ∑ j, x j • m j = 0 ∧ m i = w}

/-- Definitional expansion of `relationSubmoduleOfSeq`. -/
theorem relationSubmoduleOfSeq_def (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → A) :
    relationSubmoduleOfSeq M x =
      Submodule.span A {w : M | ∃ (m : Fin n → M) (i : Fin n), ∑ j, x j • m j = 0 ∧ m i = w} := by
  rfl

/-- Inclusion of `relationSubmoduleOfSeq M x` in a submodule `N` holds iff every relation
`∑ j, x j • m j = 0` has all entries `m i ∈ N`. -/
@[simp, grind =]
theorem relationSubmoduleOfSeq_le_iff {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    {x : Fin n → A} {N : Submodule A M} :
    relationSubmoduleOfSeq M x ≤ N ↔
      ∀ (m : Fin n → M), ∑ j, x j • m j = 0 → ∀ i, m i ∈ N := by
  rw [relationSubmoduleOfSeq_def, Submodule.span_le]
  exact ⟨fun h m hm i ↦ h ⟨m, i, hm, rfl⟩, fun h _ ⟨_, _, hm, hw⟩ ↦ hw ▸ h _ hm _⟩

/-- A sequence `x : Fin n → A` is $M$-independent iff `relationSubmoduleOfSeq M x ≤ J_x • ⊤`. -/
theorem isIndependentSeq_iff_relationSubmoduleOfSeq_le {M : Type*} [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) :
    IsIndependentSeq M x ↔
      relationSubmoduleOfSeq M x ≤ Ideal.span (Set.range x) • (⊤ : Submodule A M) :=
  relationSubmoduleOfSeq_le_iff.symm

/-- `relationSubmoduleOfSeq` for an empty sequence `Fin 0 → A` is `⊥`. -/
@[simp]
theorem relationSubmoduleOfSeq_zero (M : Type*) [AddCommGroup M] [Module A M] (x : Fin 0 → A) :
    relationSubmoduleOfSeq M x = ⊥ :=
  eq_bot_iff.mpr (relationSubmoduleOfSeq_le_iff.mpr fun _ _ i ↦ Fin.elim0 i)

/-- Reindexing `x` by an equivalence `e : Fin m ≃ Fin n` preserves `relationSubmoduleOfSeq`. -/
theorem relationSubmoduleOfSeq_comp_equiv (M : Type*) [AddCommGroup M] [Module A M] {m n : ℕ}
    (e : Fin m ≃ Fin n) (x : Fin n → A) :
    relationSubmoduleOfSeq M (x ∘ e) = relationSubmoduleOfSeq M x := by
  apply le_antisymm <;> rw [relationSubmoduleOfSeq_le_iff] <;> intro v hv i
  · have hsum : ∑ k, x k • v (e.symm k) = 0 := by
      rw [← Equiv.sum_comp e fun k ↦ x k • v (e.symm k)]; simpa using hv
    exact Submodule.subset_span ⟨v ∘ e.symm, e i, hsum, by simp⟩
  · have hsum : ∑ j, (x ∘ e) j • v (e j) = 0 := by
      simpa only [Function.comp_apply] using (Equiv.sum_comp e fun k ↦ x k • v k).trans hv
    exact Submodule.subset_span ⟨v ∘ e, e.symm i, hsum, by simp⟩

/-- Multiplying a sequence `x` on the right by an invertible matrix `V` (`IsUnit V.det`) preserves
`relationSubmoduleOfSeq M x`. -/
theorem relationSubmoduleOfSeq_vecMul_of_isUnit_det (M : Type*) [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → A) (V : Matrix (Fin n) (Fin n) A) (hV : IsUnit V.det) :
    relationSubmoduleOfSeq M (x ᵥ* V) = relationSubmoduleOfSeq M x := by
  have helper : ∀ (y : Fin n → A) (W : Matrix (Fin n) (Fin n) A), IsUnit W.det →
      relationSubmoduleOfSeq M (y ᵥ* W) ≤ relationSubmoduleOfSeq M y := by
    intro y W hW; rw [relationSubmoduleOfSeq_le_iff]; intro m hm j
    have hrel : ∑ i, y i • (∑ k, W i k • m k) = 0 := by
      calc ∑ i, y i • (∑ k, W i k • m k)
        _ = ∑ i, ∑ k, (y i * W i k) • m k := by simp_rw [Finset.smul_sum, smul_smul]
        _ = ∑ k, (∑ i, y i * W i k) • m k := by rw [Finset.sum_comm]; simp_rw [Finset.sum_smul]
        _ = ∑ k, (y ᵥ* W) k • m k := rfl
        _ = 0 := hm
    have hmj : m j = ∑ i, W⁻¹ j i • (∑ k, W i k • m k) := by
      calc m j = ∑ k, (if j = k then (1 : A) else 0) • m k := by simp
        _ = ∑ k, (W⁻¹ * W) j k • m k := by rw [Matrix.nonsing_inv_mul _ hW]; rfl
        _ = ∑ i, W⁻¹ j i • (∑ k, W i k • m k) := by
            simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
    rw [hmj]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, i, hrel, rfl⟩)
  refine le_antisymm (helper x V hV) ?_
  have hVinv : IsUnit V⁻¹.det := IsUnit.of_mul_eq_one V.det
    (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hV, Matrix.det_one])
  have hx_inv : (x ᵥ* V) ᵥ* V⁻¹ = x := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]
  simpa only [hx_inv] using helper (x ᵥ* V) V⁻¹ hVinv

/-- Invariance of $M$-independence under multiplication by an invertible matrix `V` (`IsUnit V.det`)
acting on the right of the row vector `x`, i.e. `x' j = ∑ i, x i * V i j`. -/
theorem isIndependentSeq_vecMul_of_isUnit_det {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → A) (V : Matrix (Fin n) (Fin n) A) (hV : IsUnit V.det) :
    IsIndependentSeq M (x ᵥ* V) ↔ IsIndependentSeq M x := by
  have hspan : Ideal.span (Set.range (x ᵥ* V)) = Ideal.span (Set.range x) := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; simp only [Matrix.vecMul, dotProduct]
      exact sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      have hx_inv : (x ᵥ* V) ᵥ* V⁻¹ = x := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]
      rw [← congrFun hx_inv i]; simp only [Matrix.vecMul, dotProduct]
      exact sum_mem fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [isIndependentSeq_iff_relationSubmoduleOfSeq_le,
    isIndependentSeq_iff_relationSubmoduleOfSeq_le,
    relationSubmoduleOfSeq_vecMul_of_isUnit_det M x V hV, hspan]

/-- Over a local ring `A`, a spanning tuple `x : Fin n → A` of a finitely generated ideal `I` has
minimal length `I.spanFinrank = n` if and only if the residue vectors `1 ⊗ₜ ⟨x i, _⟩` are linearly
independent over `ResidueField A` in `ResidueField A ⊗[A] I`. -/
theorem spanFinrank_eq_iff_linearIndependent_tmul [IsLocalRing A] {I : Ideal A} {n : ℕ}
    {x : Fin n → A} (hx : Ideal.span (Set.range x) = I) :
    I.spanFinrank = n ↔
      LinearIndependent (ResidueField A)
        (fun i ↦ (1 : ResidueField A) ⊗ₜ[A] (⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩ : I)) := by
  have hfg : I.FG := hx ▸ Submodule.fg_span (Set.finite_range x)
  have _ : Module.Finite A I := Module.Finite.iff_fg.mpr hfg
  let v : Fin n → I := fun i ↦ ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  have hv_top : Submodule.span A (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective I.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hx
  have hfin : I.spanFinrank = Module.finrank (ResidueField A) (ResidueField A ⊗[A] I) := by
    rw [← TensorProduct.spanFinrank_top_eq_of_residueField I hfg,
      Module.finrank_eq_spanFinrank_of_free]
  rw [hfin]
  exact IsLocalRing.finrank_residueField_tensorProduct_eq_iff_linearIndependent hv_top

/-- Over a local ring `A`, any two minimal generating tuples `x, y : Fin n → A` of the same ideal
`I` (`Ideal.span (Set.range x) = I`, `Ideal.span (Set.range y) = I`, `I.spanFinrank = n`) are
related by an invertible matrix `V` (`IsUnit V.det`) with `y = x ᵥ* V`. -/
theorem exists_isUnit_det_vecMul_eq_of_minimal_span [IsLocalRing A] {I : Ideal A} {n : ℕ}
    {x y : Fin n → A} (hx : Ideal.span (Set.range x) = I) (hy : Ideal.span (Set.range y) = I)
    (hn : I.spanFinrank = n) :
    ∃ V : Matrix (Fin n) (Fin n) A, IsUnit V.det ∧ x ᵥ* V = y := by
  have hfg : I.FG := hx ▸ Submodule.fg_span (Set.finite_range x)
  have _ : Module.Finite A I := Module.Finite.iff_fg.mpr hfg
  let vx : Fin n → I := fun i ↦ ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  let vy : Fin n → I := fun j ↦ ⟨y j, hy ▸ Ideal.subset_span ⟨j, rfl⟩⟩
  have hvx_top : Submodule.span A (Set.range vx) = ⊤ := by
    apply Submodule.map_injective_of_injective I.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]; exact hx
  have hvy_top : Submodule.span A (Set.range vy) = ⊤ := by
    apply Submodule.map_injective_of_injective I.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]; exact hy
  have hlix := (spanFinrank_eq_iff_linearIndependent_tmul hx).mp hn
  have hliy := (spanFinrank_eq_iff_linearIndependent_tmul hy).mp hn
  let bx : Module.Basis (Fin n) (ResidueField A) (ResidueField A ⊗[A] I) :=
    Module.Basis.mk hlix ((IsLocalRing.span_range_eq_top_iff_span_tmul_eq_top vx).mp hvx_top).ge
  let by_ : Module.Basis (Fin n) (ResidueField A) (ResidueField A ⊗[A] I) :=
    Module.Basis.mk hliy ((IsLocalRing.span_range_eq_top_iff_span_tmul_eq_top vy).mp hvy_top).ge
  have hmem : ∀ j, y j ∈ LinearMap.range (Fintype.linearCombination A x) := fun j ↦ by
    rw [Fintype.range_linearCombination, Ideal.submodule_span_eq, hx, ← hy]
    exact Ideal.subset_span ⟨j, rfl⟩
  choose col hcol using hmem
  let V : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ col j i
  have hVy : x ᵥ* V = y := by
    ext j
    simpa [Matrix.vecMul, dotProduct, V, Fintype.linearCombination_apply, mul_comm] using hcol j
  refine ⟨V, ?_, hVy⟩
  have hrepr : ∀ j i, bx.repr (by_ j) i = residue A (V i j) := by
    intro j i
    have hvy_eq : vy j = ∑ k, V k j • vx k := by
      ext
      have hj := (congrFun hVy j).symm
      simp only [Matrix.vecMul, dotProduct] at hj
      simpa [Submodule.coe_sum, vx, vy, mul_comm] using hj
    have hby : by_ j = ∑ k, residue A (V k j) • bx k := by
      have hby_val : by_ j = (1 : ResidueField A) ⊗ₜ[A] vy j := Module.Basis.mk_apply _ _ j
      have hbx_val : ∀ k, bx k = (1 : ResidueField A) ⊗ₜ[A] vx k :=
        fun k ↦ Module.Basis.mk_apply _ _ k
      rw [hby_val, hvy_eq, tmul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hbx_val k, ← ResidueField.algebraMap_eq, algebraMap_smul, tmul_smul]
    change bx.coord i (by_ j) = residue A (V i j)
    rw [hby, map_sum]
    simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hmat : V.map (residue A) = bx.toMatrix by_ := by
    ext i j
    simp [Module.Basis.toMatrix_apply, hrepr j i]
  have hunit_res : IsUnit (V.map (residue A)).det := by
    rw [hmat]
    exact bx.isUnit_det by_
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hunit_res
  exact isUnit_of_map_unit (residue A) V.det hunit_res

/-- Existence of a minimal generating tuple `Fin I.spanFinrank → A` for any finitely generated
ideal `I` of `A`. -/
theorem exists_minimal_generating_tuple {I : Ideal A} (hfg : I.FG) :
    ∃ x : Fin I.spanFinrank → A, Ideal.span (Set.range x) = I := by
  classical
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  let e : Fin I.spanFinrank ≃ s := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i ↦ (e i : A), ?_⟩
  have hrange : Set.range (fun i : Fin I.spanFinrank ↦ (e i : A)) = (s : Set A) := by
    ext a
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  rw [← Ideal.submodule_span_eq, hrange, hspan]

/-- Over a Noetherian ring `A`, `relationSubmodule I M` (`R_I(M)`) is the submodule of `M`
generated by the entries of all relations `∑ i, x i • m i = 0` for a minimal system of generators
`x : Fin I.spanFinrank → A` of `I`. Over a Noetherian local ring it is independent of the chosen
minimal generating system (`relationSubmodule_eq_of_span_eq`). -/
noncomputable def relationSubmodule [IsNoetherianRing A] (I : Ideal A)
    (M : Type*) [AddCommGroup M] [Module A M] : Submodule A M :=
  relationSubmoduleOfSeq M (exists_minimal_generating_tuple I.fg_of_isNoetherianRing).choose

/-- For **any** minimal generating tuple `x : Fin n → A` of `I` (`Ideal.span (Set.range x) = I`
and `I.spanFinrank = n`) over a Noetherian local ring `A`, `relationSubmodule I M` coincides with
`relationSubmoduleOfSeq M x`. -/
theorem relationSubmodule_eq_of_span_eq [IsLocalRing A] [IsNoetherianRing A] {I : Ideal A}
    (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = I) (hn : I.spanFinrank = n) :
    relationSubmodule I M = relationSubmoduleOfSeq M x := by
  let x₀ := (exists_minimal_generating_tuple I.fg_of_isNoetherianRing).choose
  have hx₀ : Ideal.span (Set.range x₀) = I :=
    (exists_minimal_generating_tuple I.fg_of_isNoetherianRing).choose_spec
  let e : Fin I.spanFinrank ≃ Fin n := finCongr hn
  have hx' : Ideal.span (Set.range (x ∘ e)) = I := by
    have hr : Set.range (x ∘ e) = Set.range x := by ext a; simp [e.surjective.exists]
    rw [hr, hx]
  obtain ⟨V, hV, hVx⟩ := exists_isUnit_det_vecMul_eq_of_minimal_span hx₀ hx' rfl
  change relationSubmoduleOfSeq M x₀ = relationSubmoduleOfSeq M x
  rw [← relationSubmoduleOfSeq_comp_equiv M e x, ← hVx,
    relationSubmoduleOfSeq_vecMul_of_isUnit_det M x₀ V hV]

/-- `relationSubmodule ⊥ M` is `⊥`. -/
@[simp]
theorem relationSubmodule_bot [IsLocalRing A] [IsNoetherianRing A] (M : Type*) [AddCommGroup M]
    [Module A M] : relationSubmodule (⊥ : Ideal A) M = ⊥ := by
  rw [relationSubmodule_eq_of_span_eq M (x := Fin.elim0) (by simp) Submodule.spanFinrank_bot,
    relationSubmoduleOfSeq_zero]

/-- `relationSubmodule ⊤ M` is `⊥` (since `⊤ = (1)` is minimally generated by `1` over a local
ring, and `1 • m = 0` forces `m = 0`). -/
@[simp]
theorem relationSubmodule_top [IsLocalRing A] [IsNoetherianRing A] (M : Type*) [AddCommGroup M]
    [Module A M] : relationSubmodule (⊤ : Ideal A) M = ⊥ := by
  have h1 : (1 : A) ≠ 0 := one_ne_zero
  have hsp : Ideal.span (Set.range (fun _ : Fin 1 ↦ (1 : A))) = (⊤ : Ideal A) := by
    rw [Set.range_const, Ideal.span_singleton_one]
  have hfin : (⊤ : Ideal A).spanFinrank = 1 := by
    rw [← Ideal.span_singleton_one, ← Ideal.submodule_span_eq]
    exact Submodule.spanFinrank_singleton h1
  rw [relationSubmodule_eq_of_span_eq M hsp hfin, eq_bot_iff, relationSubmoduleOfSeq_le_iff]
  intro m hm i
  fin_cases i
  simpa using hm

/-- An ideal `I` of a Noetherian ring `A` is $M$-independent if `R_I(M) ≤ I • ⊤`. -/
def IsIndependentIdeal [IsNoetherianRing A] (M : Type*) [AddCommGroup M]
    [Module A M] (I : Ideal A) : Prop :=
  relationSubmodule I M ≤ I • (⊤ : Submodule A M)

/-- Definitional expansion of `IsIndependentIdeal`. -/
theorem isIndependentIdeal_def [IsNoetherianRing A] (M : Type*) [AddCommGroup M]
    [Module A M] (I : Ideal A) :
    IsIndependentIdeal M I = (relationSubmodule I M ≤ I • (⊤ : Submodule A M)) := by rfl

/-- Equivalence unfolding `IsIndependentIdeal M I`. -/
@[simp, grind =]
theorem isIndependentIdeal_iff [IsNoetherianRing A] {M : Type*} [AddCommGroup M]
    [Module A M] {I : Ideal A} :
    IsIndependentIdeal M I ↔ relationSubmodule I M ≤ I • (⊤ : Submodule A M) := by rfl

/-- For a minimal generating sequence `x : Fin n → A` of `I` (`Ideal.span (Set.range x) = I` and
`I.spanFinrank = n`), `x` is $M$-independent if and only if `I` is $M$-independent. -/
theorem isIndependentSeq_iff_isIndependentIdeal_of_minimal_span [IsLocalRing A]
    [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M] {I : Ideal A} {n : ℕ}
    {x : Fin n → A} (hx : Ideal.span (Set.range x) = I) (hn : I.spanFinrank = n) :
    IsIndependentSeq M x ↔ IsIndependentIdeal M I := by
  rw [isIndependentSeq_iff_relationSubmoduleOfSeq_le, isIndependentIdeal_iff,
    relationSubmodule_eq_of_span_eq M hx hn, hx]

private theorem sum_smul_mem_maximalIdeal_smul_of_tmul [IsLocalRing A]
    {N : Type*} [AddCommGroup N] [Module A N] {ι : Type*} [Fintype ι]
    {g : ι → ResidueField A} {c : ι → A} (hc : ∀ j, residue A (c j) = g j) (v : ι → N)
    (hg : ∑ j, g j • ((1 : ResidueField A) ⊗ₜ[A] v j) = 0) :
    ∑ j, c j • v j ∈ maximalIdeal A • (⊤ : Submodule A N) := by
  let ψ₀ : A →ₗ[A] N →ₗ[A] N ⧸ maximalIdeal A • (⊤ : Submodule A N) :=
    LinearMap.mk₂ A (fun a y ↦ (maximalIdeal A • (⊤ : Submodule A N)).mkQ (a • y))
      (fun a₁ a₂ y ↦ by rw [add_smul, map_add])
      (fun r a y ↦ by rw [smul_eq_mul, mul_smul, map_smul])
      (fun a y₁ y₂ ↦ by rw [smul_add, map_add])
      (fun r a y ↦ by rw [smul_comm, map_smul])
  let ψ : ResidueField A →ₗ[A] N →ₗ[A] N ⧸ maximalIdeal A • (⊤ : Submodule A N) :=
    Submodule.liftQ (maximalIdeal A) ψ₀ (fun a ha ↦ LinearMap.ext fun y ↦ by
      change (maximalIdeal A • (⊤ : Submodule A N)).mkQ (a • y) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha Submodule.mem_top)
  have hψ_one : ∀ y : N, TensorProduct.lift ψ ((1 : ResidueField A) ⊗ₜ[A] y) =
      Submodule.Quotient.mk y := fun y ↦ by
    change (maximalIdeal A • (⊤ : Submodule A N)).mkQ ((1 : A) • y) = _; rw [one_smul]; rfl
  have he0 : TensorProduct.lift ψ (∑ j, g j • ((1 : ResidueField A) ⊗ₜ[A] v j)) = 0 := by
    rw [hg, map_zero]
  have hterm : ∀ j, TensorProduct.lift ψ (g j • ((1 : ResidueField A) ⊗ₜ[A] v j)) =
      (maximalIdeal A • (⊤ : Submodule A N)).mkQ (c j • v j) := fun j ↦ by
    rw [← hc j, ← ResidueField.algebraMap_eq, algebraMap_smul, map_smul, hψ_one]; rfl
  rw [map_sum, Finset.sum_congr rfl (fun j _ ↦ hterm j), ← map_sum, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at he0
  exact he0

/-- Over a local ring `A`, if `m₀ ∉ N` and every relation `∑ j, x j • (c j • m₀) = 0` forces
`∀ i, c i • m₀ ∈ N`, then `x : Fin n → A` is a minimal generating tuple of the ideal it generates
(`(Ideal.span (Set.range x)).spanFinrank = n`). -/
theorem spanFinrank_eq_of_notMem_maximalIdeal_smul [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {N : Submodule A M} {m₀ : M} (hm₀ : m₀ ∉ N)
    {n : ℕ} {x : Fin n → A}
    (hrel_mem : ∀ c : Fin n → A, ∑ j, x j • (c j • m₀) = 0 → ∀ i, c i • m₀ ∈ N) :
    (Ideal.span (Set.range x)).spanFinrank = n := by
  set I := Ideal.span (Set.range x)
  rw [spanFinrank_eq_iff_linearIndependent_tmul rfl, Fintype.linearIndependent_iff]
  intro g hg i
  choose c hc using fun j ↦ residue_surjective (g j)
  let vI : Fin n → I := fun j ↦ ⟨x j, Ideal.subset_span ⟨j, rfl⟩⟩
  have hsum_mem := sum_smul_mem_maximalIdeal_smul_of_tmul hc vI hg
  have hval_I : ∑ j, x j * c j ∈ I • (maximalIdeal A : Submodule A A) := by
    have := Submodule.mem_map_of_mem (f := I.subtype) hsum_mem
    rw [Ideal.smul_eq_mul, mul_comm, ← Ideal.smul_eq_mul]
    simpa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul, vI,
      mul_comm (x _)] using this
  obtain ⟨b, hb, hbc⟩ := (mem_span_range_smul_iff_exists_fun x (maximalIdeal A) _).mp hval_I
  have hrel : ∑ j, x j • ((c j - b j) • m₀) = 0 := by
    have h0 : ∑ j, x j * (c j - b j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      simpa only [smul_eq_mul] using sub_eq_zero.mpr hbc.symm
    simp_rw [smul_smul, ← Finset.sum_smul, h0, zero_smul]
  have hci : c i - b i ∈ maximalIdeal A := by
    by_contra hnot
    exact hm₀ ((Submodule.smul_mem_iff_of_isUnit _ (notMem_maximalIdeal.mp hnot)).mp
      (hrel_mem _ hrel i))
  rw [← hc i, (residue_eq_zero_iff _).mpr (by simpa using add_mem hci (hb i))]

/-- Over a local ring `A`, if `M` is a finitely generated nontrivial `A`-module and
`x : Fin n → A` is an $M$-independent sequence in `maximalIdeal A`, then `x` is a minimal system
of generators of `I = Ideal.span (Set.range x)` (`I.spanFinrank = n`). -/
theorem spanFinrank_eq_of_isIndependentSeq [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    {n : ℕ} {x : Fin n → A} (hxm : ∀ i, x i ∈ maximalIdeal A) (hx : IsIndependentSeq M x) :
    (Ideal.span (Set.range x)).spanFinrank = n := by
  have hIM : Ideal.span (Set.range x) ≤ maximalIdeal A :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M, m₀ ∉ maximalIdeal A • (⊤ : Submodule A M) := by
    by_contra! hall
    exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A)
      (⊤ : Submodule A M) Module.Finite.fg_top (fun z _ ↦ hall z)
      (ringJacobson_eq_maximalIdeal A).ge)
  exact spanFinrank_eq_of_notMem_maximalIdeal_smul hm₀ fun c hc i ↦
    Submodule.smul_mono_left hIM (hx _ hc i)

/-- Under the hypotheses of `spanFinrank_eq_of_isIndependentSeq`, over a Noetherian local ring `A`
the generated ideal `Ideal.span (Set.range x)` is $M$-independent. -/
theorem IsIndependentSeq.isIndependentIdeal [IsLocalRing A] [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    {n : ℕ} {x : Fin n → A} (hxm : ∀ i, x i ∈ maximalIdeal A) (hx : IsIndependentSeq M x) :
    IsIndependentIdeal M (Ideal.span (Set.range x)) :=
  (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span rfl
    (spanFinrank_eq_of_isIndependentSeq hxm hx)).mp hx

/-- The canonical `(A ⧸ I)`-basis of `I.Cotangent` induced by an $A$-independent generating
sequence `x : Fin n → A` of `I`. -/
noncomputable def cotangentBasisOfIndependentSeq {I : Ideal A} {n : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = I) (hindep : IsIndependentSeq A x) :
    Module.Basis (Fin n) (A ⧸ I) I.Cotangent := by
  let w : Fin n → I := fun i ↦ ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  have hspan : Submodule.span (A ⧸ I) (Set.range fun i ↦ I.toCotangent (w i)) = ⊤ := by
    rw [Ideal.span_quotient_range_toCotangent_eq_top_iff I x (fun i ↦ (w i).2), hx]
    exact le_sup_left
  have hli : LinearIndependent (A ⧸ I) (fun i ↦ I.toCotangent (w i)) := by
    rw [Ideal.linearIndependent_toCotangent_iff I w]; intro r hr i
    have hr' : ∑ j, x j • r j ∈ (Ideal.span (Set.range x) ^ 2) • (⊤ : Submodule A A) := by
      rw [hx, Ideal.smul_eq_mul, Ideal.mul_top]; simpa [smul_eq_mul, mul_comm (x _)] using hr
    rw [pow_two, Submodule.mul_smul] at hr'
    obtain ⟨b, hb, hsum⟩ := (mem_span_range_smul_iff_exists_fun x (Ideal.span (Set.range x) • ⊤)
      _).mp hr'
    have hsub := hindep (fun j ↦ r j - b j)
      (by simp_rw [smul_sub, Finset.sum_sub_distrib, hsum, sub_self]) i
    have hsubI : r i - b i ∈ I := by simpa [hx, Ideal.smul_eq_mul, Ideal.mul_top] using hsub
    have hbI : b i ∈ I := by simpa [hx, Ideal.smul_eq_mul, Ideal.mul_top] using hb i
    simpa only [sub_add_cancel] using add_mem hsubI hbI
  exact Module.Basis.mk hli hspan.ge

@[simp]
theorem cotangentBasisOfIndependentSeq_apply {I : Ideal A} {n : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = I) (hindep : IsIndependentSeq A x) (i : Fin n) :
    cotangentBasisOfIndependentSeq hx hindep i =
      I.toCotangent ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩ := by
  simp [cotangentBasisOfIndependentSeq]

/-- Over a Noetherian local ring `A`, for a minimal generating tuple `x : Fin n → A` of a proper
ideal `I ≤ maximalIdeal A`, `x` is $A$-independent if and only if the conormal module
`I.Cotangent = I ⧸ I^2` is free over `A ⧸ I`. -/
theorem isIndependentSeq_ring_iff_free_cotangent [IsLocalRing A] [IsNoetherianRing A]
    {I : Ideal A} (hI : I ≤ maximalIdeal A) {n : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = I) (hn : I.spanFinrank = n) :
    IsIndependentSeq A x ↔ Module.Free (A ⧸ I) I.Cotangent := by
  let w : Fin n → I := fun i ↦ ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  have hspan_cot : Submodule.span (A ⧸ I) (Set.range fun i ↦ I.toCotangent (w i)) = ⊤ := by
    rw [Ideal.span_quotient_range_toCotangent_eq_top_iff I x (fun i ↦ (w i).2), hx]
    exact le_sup_left
  refine ⟨fun h ↦ Module.Free.of_basis (cotangentBasisOfIndependentSeq hx h), fun hfree ↦ ?_⟩
  have _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (htop ▸ hI))
  have _ : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have _ : Module.Finite A I := Module.Finite.iff_fg.mpr I.fg_of_isNoetherianRing
  have _ : Module.Finite (A ⧸ I) I.Cotangent := by
    have _ : Module.Finite A I.Cotangent := Module.Finite.of_surjective I.toCotangent
      I.toCotangent_surjective
    exact Module.Finite.of_restrictScalars_finite A (A ⧸ I) I.Cotangent
  have hfin_cot : Module.finrank (A ⧸ I) I.Cotangent = n := by
    have hle_n : Module.finrank (A ⧸ I) I.Cotangent ≤ n := by
      rw [Module.finrank_eq_spanFinrank_of_free, ← hspan_cot, ← Set.image_univ]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.finite_univ (α := Fin n))).trans (by simp))
    let πCot : I.Cotangent →ₗ[A] I ⧸ maximalIdeal A • (⊤ : Submodule A I) :=
      Submodule.factor (Submodule.smul_mono_left hI)
    let k := A ⧸ maximalIdeal A
    let _ : Field k := Ideal.Quotient.field (maximalIdeal A)
    have hspan_A : (⊤ : Submodule A (I ⧸ maximalIdeal A • (⊤ : Submodule A I))).spanFinrank ≤
        (⊤ : Submodule A I.Cotangent).spanFinrank := by
      have hmap : Submodule.map πCot (⊤ : Submodule A I.Cotangent) = ⊤ := by
        rw [Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.factor_surjective _)]
      rw [← hmap]; exact Submodule.spanFinrank_map_le_of_fg πCot Module.Finite.fg_top
    have hspan_cot_A : (⊤ : Submodule A I.Cotangent).spanFinrank =
        Module.finrank (A ⧸ I) I.Cotangent := by
      rw [Module.finrank_eq_spanFinrank_of_free]; simp only [Submodule.spanFinrank]; congr 1
      exact Submodule.spanRank_restrictScalars_eq Ideal.Quotient.mk_surjective
        (⊤ : Submodule (A ⧸ I) I.Cotangent)
    have hspan_mI : (⊤ : Submodule A (I ⧸ maximalIdeal A • (⊤ : Submodule A I))).spanFinrank =
        n := by
      have h1 : (⊤ : Submodule A (I ⧸ maximalIdeal A • (⊤ : Submodule A I))).spanFinrank =
          (⊤ : Submodule k (I ⧸ maximalIdeal A • (⊤ : Submodule A I))).spanFinrank := by
        simp only [Submodule.spanFinrank]; congr 1
        exact Submodule.spanRank_restrictScalars_eq Ideal.Quotient.mk_surjective
          (⊤ : Submodule k (I ⧸ maximalIdeal A • (⊤ : Submodule A I)))
      rw [h1, ← Module.finrank_eq_spanFinrank_of_free,
        ← spanFinrank_eq_finrank_quotient I I.fg_of_isNoetherianRing, hn]
    omega
  have hli : LinearIndependent (A ⧸ I) (fun i ↦ I.toCotangent (w i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_cot.ge
      (by rw [Fintype.card_fin, hfin_cot])
  intro m hm i
  have hr : ∑ j, m j * (w j : A) ∈ I ^ 2 := by
    rw [show ∑ j, m j * (w j : A) = ∑ j, x j • m j from
      Finset.sum_congr rfl fun j _ ↦ mul_comm (m j) (x j), hm]
    exact zero_mem _
  simpa [hx, Ideal.smul_eq_mul, Ideal.mul_top] using
    (Ideal.linearIndependent_toCotangent_iff I w).mp hli m hr i

end RelationSubmodule

/-! ### 3. Strongly M-independent ideals and sequences and permanence under morphisms -/

section StrongIndependence

/-- An ideal `I` of a Noetherian ring `A` is *strongly $M$-independent* if
`R_{I^i}(M) ≤ I • ⊤` for every `i ≥ 1`. -/
def IsStronglyIndependentIdeal {A : Type*} [CommRing A] [IsNoetherianRing A]
    (M : Type*) [AddCommGroup M] [Module A M] (I : Ideal A) : Prop :=
  ∀ i : ℕ, 1 ≤ i → relationSubmodule (I ^ i) M ≤ I • (⊤ : Submodule A M)

/-- Definitional expansion of `IsStronglyIndependentIdeal`. -/
theorem isStronglyIndependentIdeal_def {A : Type*} [CommRing A]
    [IsNoetherianRing A] (M : Type*) [AddCommGroup M] [Module A M] (I : Ideal A) :
    IsStronglyIndependentIdeal M I =
      (∀ i : ℕ, 1 ≤ i → relationSubmodule (I ^ i) M ≤ I • (⊤ : Submodule A M)) := by rfl

/-- Equivalence unfolding `IsStronglyIndependentIdeal`. -/
@[simp, grind =]
theorem isStronglyIndependentIdeal_iff {A : Type*} [CommRing A]
    [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M] {I : Ideal A} :
    IsStronglyIndependentIdeal M I ↔
      ∀ i : ℕ, 1 ≤ i → relationSubmodule (I ^ i) M ≤ I • (⊤ : Submodule A M) := by rfl

/-- Every strongly $M$-independent ideal is $M$-independent (taking `i = 1`). -/
theorem IsStronglyIndependentIdeal.isIndependentIdeal {A : Type*} [CommRing A]
    [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M] {I : Ideal A}
    (h : IsStronglyIndependentIdeal M I) : IsIndependentIdeal M I := by
  simpa [IsIndependentIdeal] using h 1 le_rfl

/-- A sequence `x : Fin n → A` over a Noetherian ring `A` is *strongly $M$-independent* if
the ideal `Ideal.span (Set.range x)` it generates is strongly $M$-independent. -/
def IsStronglyIndependentSeq {A : Type*} [CommRing A] [IsNoetherianRing A]
    (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ} (x : Fin n → A) : Prop :=
  IsStronglyIndependentIdeal M (Ideal.span (Set.range x))

/-- Definitional expansion of `IsStronglyIndependentSeq`. -/
theorem isStronglyIndependentSeq_def {A : Type*} [CommRing A] [IsNoetherianRing A]
    (M : Type*) [AddCommGroup M] [Module A M] {n : ℕ} (x : Fin n → A) :
    IsStronglyIndependentSeq M x =
      IsStronglyIndependentIdeal M (Ideal.span (Set.range x)) := by rfl

/-- Equivalence unfolding `IsStronglyIndependentSeq`. -/
@[simp, grind =]
theorem isStronglyIndependentSeq_iff {A : Type*} [CommRing A] [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ} {x : Fin n → A} :
    IsStronglyIndependentSeq M x ↔
      IsStronglyIndependentIdeal M (Ideal.span (Set.range x)) := by rfl

/-- When `x` is a minimal generating sequence of `Ideal.span (Set.range x)`, strong
$M$-independence of `x` implies $M$-independence of `x`. -/
theorem IsStronglyIndependentSeq.isIndependentSeq_of_spanFinrank_eq {A : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    {x : Fin n → A} (hn : (Ideal.span (Set.range x)).spanFinrank = n)
    (h : IsStronglyIndependentSeq M x) : IsIndependentSeq M x :=
  (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span rfl hn).mpr h.isIndependentIdeal

/-- Permanence of $M$-independence along an `A`-algebra map `A → B`: for a `B`-module `M` with
compatible `A`-action (`IsScalarTower A B M`), a sequence `x : Fin n → A` is $M$-independent over
`A` iff its image `algebraMap A B ∘ x` is $M$-independent over `B`. -/
theorem isIndependentSeq_algebraMap_comp_iff {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Type*) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {n : ℕ} (x : Fin n → A) :
    IsIndependentSeq (A := A) M x ↔ IsIndependentSeq (A := B) M (algebraMap A B ∘ x) := by
  have hspan : (Ideal.span (Set.range (algebraMap A B ∘ x)) • (⊤ : Submodule B M)).restrictScalars
      A = Ideal.span (Set.range x) • (⊤ : Submodule A M) := by
    have hmap : Ideal.span (Set.range (algebraMap A B ∘ x)) =
        (Ideal.span (Set.range x)).map (algebraMap A B) := by
      rw [Ideal.map_span, Set.range_comp]
    rw [hmap, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  have hmem : ∀ z : M, z ∈ Ideal.span (Set.range x) • (⊤ : Submodule A M) ↔
      z ∈ Ideal.span (Set.range (algebraMap A B ∘ x)) • (⊤ : Submodule B M) := by
    intro z
    rw [← hspan]
    rfl
  have hrel : ∀ m : Fin n → M, (∑ i, x i • m i) = ∑ i, (algebraMap A B ∘ x) i • m i :=
    fun m ↦ Finset.sum_congr rfl fun i _ ↦ (algebraMap_smul B (x i) (m i)).symm
  simp only [isIndependentSeq_iff, hrel, hmem]

/-- Along a flat local algebra `A → B` of Noetherian local rings, minimal generating tuples of any
ideal `J` of `A` push forward to minimal generating tuples of `J.map (algebraMap A B)` of the same
cardinality (`(J.map (algebraMap A B)).spanFinrank = J.spanFinrank`). -/
theorem spanFinrank_map_eq_of_flat_localAlgebra {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] (J : Ideal A) :
    (J.map (algebraMap A B)).spanFinrank = J.spanFinrank := by
  let _ : Algebra (ResidueField A) (ResidueField B) :=
    (ResidueField.map (algebraMap A B)).toAlgebra
  let _ : Module (ResidueField A) (ResidueField B) := Algebra.toModule
  have _ : IsScalarTower A (ResidueField A) (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ResidueField.map_residue (algebraMap A B) a).symm
  have h1 : (J.map (algebraMap A B)).spanFinrank =
      Module.finrank (ResidueField B) (ResidueField B ⊗[B] J.map (algebraMap A B)) := by
    rw [← TensorProduct.spanFinrank_top_eq_of_residueField _
      (J.map (algebraMap A B)).fg_of_isNoetherianRing, Module.finrank_eq_spanFinrank_of_free]
  have h2 : Module.finrank (ResidueField B) (ResidueField B ⊗[B] J.map (algebraMap A B)) =
      Module.finrank (ResidueField B) (ResidueField B ⊗[A] J) :=
    Ideal.finrank_tensor_map_of_flat (R := A) (S := B) (F := ResidueField B) J
  have h3 : Module.finrank (ResidueField B) (ResidueField B ⊗[A] J) =
      Module.finrank (ResidueField A) (ResidueField A ⊗[A] J) := by
    have _ : Module.Finite A J := Module.Finite.iff_fg.mpr J.fg_of_isNoetherianRing
    let e := (AlgebraTensorModule.cancelBaseChange A (ResidueField A) (ResidueField B)
      (ResidueField B) J).symm
    rw [e.finrank_eq, Module.finrank_baseChange]
  have h4 : Module.finrank (ResidueField A) (ResidueField A ⊗[A] J) = J.spanFinrank := by
    rw [← TensorProduct.spanFinrank_top_eq_of_residueField _ J.fg_of_isNoetherianRing,
      Module.finrank_eq_spanFinrank_of_free]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Permanence of `relationSubmodule` along a flat local algebra `A → B` of Noetherian local rings:
`(relationSubmodule (J.map (algebraMap A B)) M).restrictScalars A = relationSubmodule J M`. -/
theorem relationSubmodule_map_eq_of_flat_localAlgebra {A B : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B] (J : Ideal A)
    (M : Type*) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    (relationSubmodule (J.map (algebraMap A B)) M).restrictScalars A = relationSubmodule J M := by
  obtain ⟨y, hy⟩ := exists_minimal_generating_tuple J.fg_of_isNoetherianRing
  have hy_map : Ideal.span (Set.range (algebraMap A B ∘ y)) = J.map (algebraMap A B) := by
    rw [Set.range_comp, ← Ideal.map_span, hy]
  have hn_map : (J.map (algebraMap A B)).spanFinrank = J.spanFinrank :=
    spanFinrank_map_eq_of_flat_localAlgebra (A := A) (B := B) J
  rw [relationSubmodule_eq_of_span_eq (A := A) M hy rfl,
    relationSubmodule_eq_of_span_eq (A := B) M hy_map hn_map]
  apply le_antisymm
  · intro z hz
    change z ∈ relationSubmoduleOfSeq (A := B) M (algebraMap A B ∘ y) at hz
    rw [relationSubmoduleOfSeq_def] at hz ⊢
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ add_mem hu hv)
      (fun b w _ hw ↦ ?_) hz
    · rintro _ ⟨m, i, hm, rfl⟩
      have hm' : ∑ j, y j • m j = 0 := by
        simpa only [Function.comp_apply, algebraMap_smul B] using hm
      exact Submodule.subset_span ⟨m, i, hm', rfl⟩
    · refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [smul_add]; exact add_mem hu hv)
        (fun a w' _ hu ↦ by
          have hcomm : b • (a • w') = a • (b • w') := by
            rw [← algebraMap_smul B a w', ← algebraMap_smul B a (b • w'), smul_comm]
          rw [hcomm]
          exact Submodule.smul_mem _ a hu) hw
      rintro _ ⟨m, i, hm, rfl⟩
      refine Submodule.subset_span ⟨fun j ↦ b • m j, i, ?_, rfl⟩
      calc ∑ j, y j • (b • m j)
        _ = b • ∑ j, y j • m j := by
            simp_rw [← algebraMap_smul B (y _), smul_comm (algebraMap A B (y _)) b,
              algebraMap_smul B (y _), Finset.smul_sum]
        _ = 0 := by rw [hm, smul_zero]
  · rw [relationSubmoduleOfSeq_le_iff]
    intro m hm i
    change m i ∈ relationSubmoduleOfSeq (A := B) M (algebraMap A B ∘ y)
    have hm' : ∑ j, (algebraMap A B ∘ y) j • m j = 0 := by
      simpa only [Function.comp_apply, algebraMap_smul B] using hm
    exact Submodule.subset_span ⟨m, i, hm', rfl⟩

/-- Permanence of strong $M$-independence of ideals along a flat local algebra `A → B` of
Noetherian local rings. -/
theorem isStronglyIndependentIdeal_map_iff {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] (I : Ideal A)
    (M : Type*) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    IsStronglyIndependentIdeal (A := A) M I ↔
      IsStronglyIndependentIdeal (A := B) M (I.map (algebraMap A B)) := by
  have hsmul_I : ((I.map (algebraMap A B)) • (⊤ : Submodule B M)).restrictScalars A =
      I • (⊤ : Submodule A M) := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  simp only [isStronglyIndependentIdeal_iff]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [← Ideal.map_pow, ← hsmul_I,
    ← relationSubmodule_map_eq_of_flat_localAlgebra (A := A) (B := B) (I ^ i) M]
  exact ⟨fun h z hz ↦ h hz, fun h z hz ↦ h hz⟩

/-- Permanence of strong $M$-independence of sequences along a flat local algebra `A → B` of
Noetherian local rings. -/
theorem isStronglyIndependentSeq_algebraMap_comp_iff {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (M : Type*) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {n : ℕ} (x : Fin n → A) :
    IsStronglyIndependentSeq (A := A) M x ↔
      IsStronglyIndependentSeq (A := B) M (algebraMap A B ∘ x) := by
  have hmap : Ideal.span (Set.range (algebraMap A B ∘ x)) =
      (Ideal.span (Set.range x)).map (algebraMap A B) := by
    rw [Ideal.map_span, Set.range_comp]
  rw [isStronglyIndependentSeq_iff, isStronglyIndependentSeq_iff, hmap,
    isStronglyIndependentIdeal_map_iff (A := A) (B := B) (Ideal.span (Set.range x)) M]

/-- Ring-homomorphism form of permanence of $M$-independence. -/
theorem isIndependentSeq_comp_ringHom_iff {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (M : Type*) [AddCommGroup M] [Module A M] [Module B M]
    (hsmul : ∀ (a : A) (m : M), φ a • m = a • m) {n : ℕ} (x : Fin n → A) :
    IsIndependentSeq (A := A) M x ↔ IsIndependentSeq (A := B) M (φ ∘ x) := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul hsmul
  exact isIndependentSeq_algebraMap_comp_iff (A := A) (B := B) M x

/-- Ring-homomorphism form of permanence of strong $M$-independence along a flat local morphism. -/
theorem isStronglyIndependentSeq_comp_ringHom_iff {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (φ : A →+* B)
    [IsLocalHom φ] (hflat : φ.Flat) (M : Type*) [AddCommGroup M] [Module A M] [Module B M]
    (hsmul : ∀ (a : A) (m : M), φ a • m = a • m) {n : ℕ} (x : Fin n → A) :
    IsStronglyIndependentSeq (A := A) M x ↔ IsStronglyIndependentSeq (A := B) M (φ ∘ x) := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : Module.Flat A B := hflat
  have _ : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  have _ : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul hsmul
  exact isStronglyIndependentSeq_algebraMap_comp_iff (A := A) (B := B) M x

end StrongIndependence


end Papers.arxiv_2204_07006

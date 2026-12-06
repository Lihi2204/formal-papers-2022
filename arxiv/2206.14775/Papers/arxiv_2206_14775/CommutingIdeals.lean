module

/- Source paper attribution (adapted work):
Marat Nasrutdinov and Serge Tronin, "RSA cryptosystem for rings with commuting ideals",
arXiv:2206.14775 (v1, 2022-06-29), https://arxiv.org/abs/2206.14775 (DOI:
10.1134/S1995080222150227). Copyright (c) 2022 Marat Nasrutdinov and Serge Tronin.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors or licensors is implied.
See README.md. -/

public import PaperLib.Algebra.GraphAlgebra.AcyclicMatrix
public import PaperLib.Algebra.WeightedGraphAlgebra.IdealLattice
public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Hurwitz
public import PaperLib.RingTheory.TwoSidedIdeal.Commuting
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.OreExtension.RightCoeff

import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.RingTheory.Noetherian.Basic
import Papers.arxiv_2206_14775.LeavittPathApproximation

/-!
# Rings with Commuting Ideals and Noncommutative Examples

This module formalizes Section 2 (*Rings with commuting ideals*) of Marat Nasrutdinov and
Serge Tronin, *RSA cryptosystem for rings with commuting ideals* (`arXiv:2206.14775v1`), building
on `PaperLib.RingTheory.TwoSidedIdeal.Commuting`:

1. **Closure properties of CI-rings (Theorem 1)**: homomorphic images, finite direct products,
   matrix rings $M_n(R)$ for positive integers $n$, and idempotent corner rings $eRe$, exported
   directly in the exact paper shapes alongside the general `PaperLib` instances.
2. **Noncommutative principal ideal domains (Example 2)**: every domain `R` in which all left
   ideals and all right ideals are principal (`[IsDomain R] [IsPrincipalIdealRing R]
   [IsPrincipalIdealRing Rᵐᵒᵖ]`) has two-sided generator normalization `R * a = I = a * R`,
   two-sided ideal divisibility and cancellation, and commuting two-sided ideals
   (`isCommutingIdealRing_of_isPrincipalIdealDomain`).
3. **Hurwitz quaternions (Example 2.1)**: the canonical Hurwitz maximal quaternion order
   `_root_.HurwitzQuaternion`
   (`PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Hurwitz`), whose image under
   `HurwitzQuaternion.toRatQuaternion : HurwitzQuaternion →+* ℍ[ℚ]` consists of
   rational quaternions with coordinates all in $\mathbb{Z}$ or all halves of odd integers
   (`mem_range_hurwitzQuaternion_toRatQuaternion_iff`), proved to be a noncommutative left and
   right principal ideal domain via right norm-Euclidean division and quaternion conjugation, and
   hence a CI-ring (`instIsCommutingIdealRingHurwitzQuaternion`).
4. **Skew polynomial rings (Example 2.2)**: for any division ring `K`, `k`-algebra endomorphism
   `σ : K →ₐ[k] K`, and `σ`-derivation `δ`, `TauCeti.OreExtension σ δ` is a left principal ideal
   domain (`isPrincipalIdealRing_oreExtension`), and whenever `σ` is bijective (an automorphism)
   it is also a right principal ideal domain (`isPrincipalIdealRing_mulOpposite_oreExtension`) and
   hence a CI-ring (`isCommutingIdealRing_oreExtension_of_bijective`).
5. **Leavitt path algebras of directed graphs (Example 3)**: every unweighted Leavitt path
   algebra `Quiver.RowFiniteLeavittPathAlgebra k V` over an arbitrary directed graph `V`
   (including infinite vertex sets, infinite emitters, and cycles) and every unital
   `Quiver.LeavittPathAlgebra k V` over a finite-vertex directed graph `V` (including infinite
   emitters and cycles) over any field `k` is a CI-ring
   (`isCommutingIdealRing_rowFiniteLeavittPathAlgebra`, `isCommutingIdealRing_leavittPathAlgebra`),
   alongside concrete acyclic, cyclic, and infinite-emitter witnesses
   (`isCommutingIdealRing_orientedA2`, `isCommutingIdealRing_weightedRoseOne`,
   `isCommutingIdealRing_disjointTwoLoops`, `isCommutingIdealRing_infiniteEmitterTwoQuiver`,
   `isCommutingIdealRing_leavittPathAlgebra_infiniteEmitterTwoQuiver`).
6. **Chinese Remainder Theorem and comaximal product corollary (Theorem 2 and Corollary 1)**:
   three-way equivalence on finite tuples `Fin n → TwoSidedIdeal R` and equality of intersection
   and ordered product in CI-rings (`crt_fin_tfae`,
   `iInf_eq_finProd_of_pairwise_sup_eq_top`).

## Main declarations

* `isCommutingIdealRing_range`, `isCommutingIdealRing_finPi`,
  `isCommutingIdealRing_matrix_fin`, `isCommutingIdealRing_corner`: paper-shaped exports of
  Theorem 1.
* `exists_left_and_right_generator_of_pid`,
  `isCommutingIdealRing_of_isPrincipalIdealDomain`: noncommutative PID ideal commutativity.
* `mem_range_hurwitzQuaternion_toRatQuaternion_iff`, `hurwitzStarRingEquivOp`,
  `instIsDomainHurwitzQuaternion`, `instIsPrincipalIdealRingHurwitzQuaternion`,
  `instIsPrincipalIdealRingMulOppositeHurwitzQuaternion`,
  `instIsCommutingIdealRingHurwitzQuaternion`,
  `exists_mul_ne_comm_hurwitzQuaternion`: Hurwitz quaternions as a noncommutative PID and CI-ring.
* `isPrincipalIdealRing_oreExtension`,
  `isPrincipalIdealRing_mulOpposite_oreExtension`,
  `isCommutingIdealRing_oreExtension_of_bijective`: skew polynomial rings $K[x; \alpha, \delta]$ as
  left/right PIDs and CI-rings when $\alpha$ is an automorphism.
* `isCommutingIdealRing_rowFiniteLeavittPathAlgebra`, `leavittPathAlgebraEquivRowFinite`,
  `isCommutingIdealRing_leavittPathAlgebra`, `isCommutingIdealRing_leavittPathAlgebra_of_isAcyclic`,
  `isCommutingIdealRing_orientedA2`, `isCommutingIdealRing_weightedRoseOne`,
  `isCommutingIdealRing_disjointTwoLoops`, `isCommutingIdealRing_infiniteEmitterTwoQuiver`,
  `isCommutingIdealRing_leavittPathAlgebra_infiniteEmitterTwoQuiver`: Leavitt path algebras of
  directed graphs as CI-rings.
* `crt_fin_tfae`, `iInf_eq_finProd_of_pairwise_sup_eq_top`: Theorem 2 and Corollary 1 of
  Section 2.

## Source correspondence

In `main.tex` (`arXiv:2206.14775v1`, Section 2, lines 91–179):
* Definition 1 (lines 98–100): `Ring.IsCommutingIdealRing` (from
  `PaperLib.RingTheory.TwoSidedIdeal.Commuting`).
* Theorem 1 (lines 108–116): `Ring.isCommutingIdealRing_of_surjective`,
  `isCommutingIdealRing_range`, `isCommutingIdealRing_finPi`,
  `isCommutingIdealRing_matrix_fin`, `isCommutingIdealRing_corner`.
* Examples of CI-rings 1, 2, 2.1, 2.2, 3 (lines 130–146):
  `Ring.instIsCommutingIdealRingOfCommRing`, `isCommutingIdealRing_of_isPrincipalIdealDomain`,
  `mem_range_hurwitzQuaternion_toRatQuaternion_iff`,
  `instIsPrincipalIdealRingHurwitzQuaternion`,
  `instIsPrincipalIdealRingMulOppositeHurwitzQuaternion`,
  `instIsCommutingIdealRingHurwitzQuaternion`,
  `isPrincipalIdealRing_oreExtension`,
  `isPrincipalIdealRing_mulOpposite_oreExtension`,
  `isCommutingIdealRing_oreExtension_of_bijective`,
  `isCommutingIdealRing_rowFiniteLeavittPathAlgebra`,
  `isCommutingIdealRing_leavittPathAlgebra`.
* Theorem 2 (lines 149–156): `crt_fin_tfae` (and `TwoSidedIdeal.crt_tfae`).
* Corollary 1 (lines 160–162): `iInf_eq_finProd_of_pairwise_sup_eq_top`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2206_14775

open MulOpposite Ring TwoSidedIdeal
open scoped Quaternion

/-! ### 1. Closure properties of CI-rings (Theorem 1) -/

/-- **Theorem 1(1)** (`arXiv:2206.14775v1`): the homomorphic image `f.range` of a unital CI-ring
`R` under any ring homomorphism `f : R →+* S` is a CI-ring. -/
theorem isCommutingIdealRing_range {R S : Type*} [Ring R] [Ring S] [IsCommutingIdealRing R]
    (f : R →+* S) : IsCommutingIdealRing f.range :=
  isCommutingIdealRing_of_surjective f.rangeRestrict f.rangeRestrict_surjective

/-- **Theorem 1(2)** (`arXiv:2206.14775v1`): any finite direct product `∀ i : Fin n, R i` of
unital CI-rings is a CI-ring. -/
theorem isCommutingIdealRing_finPi {n : ℕ} (R : Fin n → Type*) [∀ i, Ring (R i)]
    [∀ i, IsCommutingIdealRing (R i)] : IsCommutingIdealRing (∀ i, R i) :=
  inferInstance

/-- **Theorem 1(3)** (`arXiv:2206.14775v1`): if `R` is a unital CI-ring, then for every positive
integer `n` (and in fact every `n : ℕ`), the `n × n` matrix ring `Matrix (Fin n) (Fin n) R` is a
CI-ring. -/
theorem isCommutingIdealRing_matrix_fin {R : Type*} [Ring R] [IsCommutingIdealRing R] (n : ℕ) :
    IsCommutingIdealRing (Matrix (Fin n) (Fin n) R) :=
  inferInstance

/-- **Theorem 1(4)** (`arXiv:2206.14775v1`): if `R` is a unital CI-ring and `e : R` is an
idempotent (`IsIdempotentElem e`), then the corner ring `eRe` (`he.Corner`) is a CI-ring. -/
theorem isCommutingIdealRing_corner {R : Type*} [Ring R] [IsCommutingIdealRing R] {e : R}
    (he : IsIdempotentElem e) : IsCommutingIdealRing he.Corner :=
  inferInstance

/-! ### 2. Noncommutative principal ideal domains are CI-rings (Example 2) -/

section NoncommutativePID

variable {R : Type*} [Ring R] [IsDomain R] [IsPrincipalIdealRing R] [IsPrincipalIdealRing Rᵐᵒᵖ]

/-- In a (not necessarily commutative) domain `R` whose left ideals and right ideals are all
principal (`[IsPrincipalIdealRing R]` and `[IsPrincipalIdealRing Rᵐᵒᵖ]`), every two-sided ideal
`I : TwoSidedIdeal R` admits a single generator `a : R` that simultaneously generates `I` as a
left ideal (`x ∈ I ↔ ∃ r, r * a = x`) and as a right ideal (`x ∈ I ↔ ∃ s, a * s = x`). -/
theorem exists_left_and_right_generator_of_pid (I : TwoSidedIdeal R) :
    ∃ a : R, (∀ x : R, x ∈ I ↔ ∃ r : R, r * a = x) ∧ (∀ x : R, x ∈ I ↔ ∃ s : R, a * s = x) := by
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I.asIdeal).principal
  have hmemL : ∀ x : R, x ∈ I ↔ ∃ r : R, r * a = x := fun x ↦ by
    change x ∈ I.asIdeal ↔ _
    rw [ha, Ideal.mem_span_singleton']
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨0, fun x ↦ by simp [hmemL], fun x ↦ by simp [hmemL]⟩
  · obtain ⟨b_op, hb_op⟩ := (IsPrincipalIdealRing.principal I.op.asIdeal).principal
    let b : R := MulOpposite.unop b_op
    have hmemR : ∀ x : R, x ∈ I ↔ ∃ s : R, b * s = x := fun x ↦ by
      have hx : MulOpposite.op x ∈ I.op.asIdeal ↔ x ∈ I := by simp
      rw [← hx, hb_op, Ideal.mem_span_singleton']
      exact ⟨fun ⟨s_op, hs⟩ ↦ ⟨MulOpposite.unop s_op, congrArg MulOpposite.unop hs⟩,
        fun ⟨s, hs⟩ ↦ ⟨MulOpposite.op s, congrArg MulOpposite.op hs⟩⟩
    have haI : a ∈ I := (hmemL a).mpr ⟨1, one_mul a⟩
    have hbI : b ∈ I := (hmemR b).mpr ⟨1, mul_one b⟩
    have hb0 : b ≠ 0 := fun hb0 ↦ by
      obtain ⟨s, hs⟩ := (hmemR a).mp haI
      rw [hb0, zero_mul] at hs
      exact ha0 hs.symm
    obtain ⟨u, hu⟩ := (hmemR a).mp haI
    obtain ⟨v, hv⟩ := (hmemL b).mp hbI
    have hvbu : v * b * u = b := by rw [_root_.mul_assoc, hu, hv]
    have hpow : ∀ k : ℕ, v ^ k * b * u ^ k = b := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          v ^ (k + 1) * b * u ^ (k + 1)
              = v ^ k * (v * b * u) * u ^ k := by
                rw [pow_succ, pow_succ']; simp only [_root_.mul_assoc]
          _ = v ^ k * b * u ^ k := by rw [hvbu]
          _ = b := ih
    have : IsNoetherianRing Rᵐᵒᵖ := PrincipalIdealRing.isNoetherianRing
    let J : ℕ →o Ideal Rᵐᵒᵖ :=
      { toFun := fun k ↦ Ideal.span {MulOpposite.op (v ^ k * b)}
        monotone' := monotone_nat_of_le_succ fun k ↦ by
          rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
          refine ⟨MulOpposite.op u, ?_⟩
          rw [← MulOpposite.op_mul]
          congr 1
          calc
            (v ^ (k + 1) * b) * u = v ^ k * (v * b * u) := by
              rw [pow_succ]; simp only [_root_.mul_assoc]
            _ = v ^ k * b := by rw [hvbu] }
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance J
    have hmem_n : MulOpposite.op (v ^ (n + 1) * b) ∈ Ideal.span {MulOpposite.op (v ^ n * b)} := by
      have heq : J n = J (n + 1) := hn (n + 1) (Nat.le_succ n)
      change MulOpposite.op (v ^ (n + 1) * b) ∈ J n
      rw [heq]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_span_singleton'] at hmem_n
    obtain ⟨w_op, hw_op⟩ := hmem_n
    let w : R := MulOpposite.unop w_op
    have hw : (v ^ n * b) * w = v ^ (n + 1) * b := congrArg MulOpposite.unop hw_op
    have hvnb_ne : v ^ n * b ≠ 0 := fun h0 ↦ hb0 (by rw [← hpow n, h0, zero_mul])
    have hwu : w * u = 1 := by
      apply mul_left_cancel₀ hvnb_ne
      calc
        (v ^ n * b) * (w * u) = ((v ^ n * b) * w) * u := (_root_.mul_assoc _ _ _).symm
        _ = (v ^ (n + 1) * b) * u := by rw [hw]
        _ = v ^ n * (v * b * u) := by rw [pow_succ]; simp only [_root_.mul_assoc]
        _ = v ^ n * b := by rw [hvbu]
        _ = (v ^ n * b) * 1 := (mul_one _).symm
    have hu_ne : u ≠ 0 := by rintro rfl; simp [mul_zero] at hwu
    have huw : u * w = 1 := by
      apply mul_right_cancel₀ hu_ne
      rw [_root_.mul_assoc, hwu, mul_one, one_mul]
    refine ⟨a, hmemL, fun x ↦ ?_⟩
    rw [hmemR]
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨w * s, ?_⟩,
      fun ⟨s, hs⟩ ↦ ⟨u * s, by rw [← _root_.mul_assoc, hu, hs]⟩⟩
    calc
      a * (w * s) = b * (u * w) * s := by rw [← hu]; simp only [_root_.mul_assoc]
      _ = b * s := by rw [huw, mul_one]
      _ = x := hs

private lemma pid_dvd_left_right {I J : TwoSidedIdeal R} (hle : I ≤ J) :
    (∃ K : TwoSidedIdeal R, I = J * K) ∧ (∃ L : TwoSidedIdeal R, I = L * J) := by
  obtain ⟨a, haL, haR⟩ := exists_left_and_right_generator_of_pid I
  obtain ⟨b, hbL, hbR⟩ := exists_left_and_right_generator_of_pid J
  have haI : a ∈ I := (haL a).mpr ⟨1, one_mul a⟩
  obtain ⟨k, hk⟩ := (hbR a).mp (hle haI)
  obtain ⟨l, hl⟩ := (hbL a).mp (hle haI)
  let K : TwoSidedIdeal R := mk' {y : R | b * y ∈ I}
    (by simp [I.zero_mem])
    (fun {x y} hx hy ↦ by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [mul_add]; exact I.add_mem hx hy)
    (fun {x} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [mul_neg]; exact I.neg_mem hx)
    (fun {r x} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hbr : b * r ∈ J := J.mul_mem_right b r ((hbL b).mpr ⟨1, one_mul b⟩)
      obtain ⟨r', hr'⟩ := (hbL (b * r)).mp hbr
      rw [← _root_.mul_assoc, ← hr', _root_.mul_assoc]
      exact I.mul_mem_left r' (b * x) hx)
    (fun {x r} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [← _root_.mul_assoc]
      exact I.mul_mem_right (b * x) r hx)
  have hJK : I = J * K := by
    apply le_antisymm
    · intro x hx
      obtain ⟨s, rfl⟩ := (haR x).mp hx
      rw [← hk, _root_.mul_assoc]
      have hbJ : b ∈ J := (hbL b).mpr ⟨1, one_mul b⟩
      have hksK : k * s ∈ K := by
        rw [mem_mk']
        change b * (k * s) ∈ I
        rw [← _root_.mul_assoc, hk]
        exact (haR (a * s)).mpr ⟨s, rfl⟩
      exact mul_mem_mul hbJ hksK
    · refine mul_le.mpr fun x hx y hy ↦ ?_
      obtain ⟨r, rfl⟩ := (hbL x).mp hx
      have hby : b * y ∈ I := (mem_mk' _ _ _ _ _ _ y).mp hy
      rw [_root_.mul_assoc]
      exact I.mul_mem_left r (b * y) hby
  let L : TwoSidedIdeal R := mk' {y : R | y * b ∈ I}
    (by simp [I.zero_mem])
    (fun {x y} hx hy ↦ by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [add_mul]; exact I.add_mem hx hy)
    (fun {x} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [neg_mul]; exact I.neg_mem hx)
    (fun {r x} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [_root_.mul_assoc]
      exact I.mul_mem_left r (x * b) hx)
    (fun {x r} hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hrb : r * b ∈ J := J.mul_mem_left r b ((hbR b).mpr ⟨1, mul_one b⟩)
      obtain ⟨r', hr'⟩ := (hbR (r * b)).mp hrb
      rw [_root_.mul_assoc, ← hr', ← _root_.mul_assoc]
      exact I.mul_mem_right (x * b) r' hx)
  have hLJ : I = L * J := by
    apply le_antisymm
    · intro x hx
      obtain ⟨r, rfl⟩ := (haL x).mp hx
      rw [← hl, ← _root_.mul_assoc]
      have hbJ : b ∈ J := (hbR b).mpr ⟨1, mul_one b⟩
      have hrlL : r * l ∈ L := by
        rw [mem_mk']
        change (r * l) * b ∈ I
        rw [_root_.mul_assoc, hl]
        exact (haL (r * a)).mpr ⟨r, rfl⟩
      exact mul_mem_mul hrlL hbJ
    · refine mul_le.mpr fun x hx y hy ↦ ?_
      obtain ⟨s, rfl⟩ := (hbR y).mp hy
      have hxb : x * b ∈ I := (mem_mk' _ _ _ _ _ _ x).mp hx
      rw [← _root_.mul_assoc]
      exact I.mul_mem_right (x * b) s hxb
  exact ⟨⟨K, hJK⟩, ⟨L, hLJ⟩⟩

private lemma pid_mul_left_cancel {A B C : TwoSidedIdeal R} (hA : A ≠ ⊥) (h : A * B = A * C) :
    B = C := by
  obtain ⟨a, haL, haR⟩ := exists_left_and_right_generator_of_pid A
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hA
    ext x
    rw [mem_bot, haL]
    exact ⟨fun ⟨_, hr⟩ ↦ by simpa using hr.symm, fun hx ↦ ⟨0, by simp [hx]⟩⟩
  have haA : a ∈ A := (haL a).mpr ⟨1, one_mul a⟩
  have hmemAB : ∀ M : TwoSidedIdeal R, ∀ z : R, z ∈ A * M ↔ ∃ m ∈ M, a * m = z := by
    intro M z
    refine ⟨fun hz ↦ ?_, fun ⟨m, hm, hmz⟩ ↦ hmz ▸ mul_mem_mul haA hm⟩
    refine mul_induction_on hz
      (fun x hx y hy ↦ ?_)
      ⟨0, M.zero_mem, mul_zero a⟩
      (fun u v ⟨m₁, hm₁, hu⟩ ⟨m₂, hm₂, hv⟩ ↦
        ⟨m₁ + m₂, M.add_mem hm₁ hm₂, by rw [mul_add, hu, hv]⟩)
      (fun u ⟨m, hm, hu⟩ ↦ ⟨-m, M.neg_mem hm, by rw [mul_neg, hu]⟩)
    obtain ⟨s, rfl⟩ := (haR x).mp hx
    exact ⟨s * y, M.mul_mem_left s y hy, (_root_.mul_assoc a s y).symm⟩
  ext x
  constructor
  · intro hx
    have hax : a * x ∈ A * C := h ▸ mul_mem_mul haA hx
    obtain ⟨c, hc, hac⟩ := (hmemAB C (a * x)).mp hax
    rwa [← mul_left_cancel₀ ha0 hac]
  · intro hx
    have hax : a * x ∈ A * B := h.symm ▸ mul_mem_mul haA hx
    obtain ⟨b, hb, hab⟩ := (hmemAB B (a * x)).mp hax
    rwa [← mul_left_cancel₀ ha0 hab]

private lemma pid_mul_right_cancel {A B C : TwoSidedIdeal R} (hA : A ≠ ⊥) (h : B * A = C * A) :
    B = C := by
  have hAop : A.op ≠ ⊥ := fun h0 ↦ hA <| opOrderIso.injective <| by simpa using h0
  have hop : A.op * B.op = A.op * C.op := by rw [← TwoSidedIdeal.op_mul, ← TwoSidedIdeal.op_mul, h]
  have : IsPrincipalIdealRing Rᵐᵒᵖᵐᵒᵖ :=
    IsPrincipalIdealRing.of_surjective (RingEquiv.opOp R).toRingHom (RingEquiv.opOp R).surjective
  exact opOrderIso.injective (pid_mul_left_cancel hAop hop)

private lemma pid_wellFounded_gt {S : Type*} [Ring S] [IsPrincipalIdealRing S] :
    WellFounded (fun A B : TwoSidedIdeal S ↦ B < A) := by
  have : IsNoetherianRing S := PrincipalIdealRing.isNoetherianRing
  have hwf : WellFoundedGT (TwoSidedIdeal S) := OrderEmbedding.wellFoundedGT
    ⟨⟨asIdeal, fun I J h ↦ by ext x; exact SetLike.ext_iff.mp h x⟩, Iff.rfl⟩
  exact hwf

private lemma pid_isMaximal_comm {M : TwoSidedIdeal R} (hM : M.IsMaximal) (I : TwoSidedIdeal R) :
    M * I = I * M := by
  have wf := pid_wellFounded_gt (S := R)
  induction I using wf.induction with
  | h I ih =>
    by_cases hI0 : I = ⊥
    · subst hI0; simp
    · by_cases hIM : I ≤ M
      · obtain ⟨⟨K, hMK⟩, _⟩ := pid_dvd_left_right hIM
        have hIK : I < K := by
          refine lt_of_le_of_ne (hMK.trans_le (mul_le_inf.trans inf_le_right)) fun heq ↦ ?_
          subst heq
          have htop : M * I = ⊤ * I := by rw [top_mul, ← hMK]
          exact hM.ne_top (pid_mul_right_cancel hI0 htop)
        have hKM : M * K = K * M := ih K hIK
        calc M * I = M * (M * K) := by rw [hMK]
          _ = M * (K * M) := by rw [hKM]
          _ = (M * K) * M := (_root_.mul_assoc M K M).symm
          _ = I * M := by rw [← hMK]
      · obtain ⟨⟨K, hIK⟩, ⟨L, hLI⟩⟩ := pid_dvd_left_right (inf_le_right : M ⊓ I ≤ I)
        have hKM : K ≤ M := (hM.isPrime.le_or_le (hIK ▸ inf_le_left)).resolve_left hIM
        have hLM : L ≤ M := (hM.isPrime.le_or_le (hLI ▸ inf_le_left)).resolve_right hIM
        have h1 : M * I ≤ I * M := by
          calc M * I ≤ M ⊓ I := mul_le_inf
            _ = I * K := hIK
            _ ≤ I * M := mul_le.mpr fun x hx y hy ↦ mul_mem_mul hx (hKM hy)
        have h2 : I * M ≤ M * I := by
          calc I * M ≤ I ⊓ M := mul_le_inf
            _ = M ⊓ I := inf_comm I M
            _ = L * I := hLI
            _ ≤ M * I := mul_le.mpr fun x hx y hy ↦ mul_mem_mul (hLM hx) hy
        exact le_antisymm h1 h2

end NoncommutativePID

/-- **Example 2** (`arXiv:2206.14775v1`, following Jacobson *The Theory of Rings*, Ch. 3): every
(not necessarily commutative) principal ideal domain `R`—an associative domain in which every left
ideal and every right ideal is principal (`[IsDomain R] [IsPrincipalIdealRing R]
[IsPrincipalIdealRing Rᵐᵒᵖ]`)—is a CI-ring. -/
theorem isCommutingIdealRing_of_isPrincipalIdealDomain (R : Type*) [Ring R] [IsDomain R]
    [IsPrincipalIdealRing R] [IsPrincipalIdealRing Rᵐᵒᵖ] :
    IsCommutingIdealRing R where
  mul_comm I J := by
    have wf := pid_wellFounded_gt (S := R)
    induction I using wf.induction with
    | h I ih =>
      by_cases hItop : I = ⊤
      · subst hItop; simp
      · by_cases hIbot : I = ⊥
        · subst hIbot; simp
        · obtain ⟨M, hM, hIM⟩ := exists_le_isMaximal hItop
          obtain ⟨⟨K, hMK⟩, _⟩ := pid_dvd_left_right hIM
          have hIK : I < K := by
            refine lt_of_le_of_ne
              (hMK.trans_le (mul_le_inf.trans inf_le_right)) fun heq ↦ ?_
            subst heq
            have htop : M * I = ⊤ * I := by rw [top_mul, ← hMK]
            exact hM.ne_top (pid_mul_right_cancel hIbot htop)
          have hKJ : K * J = J * K := ih K hIK
          calc I * J = (M * K) * J := by rw [hMK]
            _ = M * (K * J) := _root_.mul_assoc M K J
            _ = M * (J * K) := by rw [hKJ]
            _ = (M * J) * K := (_root_.mul_assoc M J K).symm
            _ = (J * M) * K := by rw [pid_isMaximal_comm hM J]
            _ = J * (M * K) := _root_.mul_assoc J M K
            _ = J * I := by rw [← hMK]

/-! ### 3. Hurwitz quaternions (Example 2.1) -/

section HurwitzQuaternions

open Quaternion

/-- Exact coordinate characterization of the image of the canonical Hurwitz maximal quaternion
order `_root_.HurwitzQuaternion` under `HurwitzQuaternion.toRatQuaternion : HurwitzQuaternion →+*
ℍ[ℚ]` (`arXiv:2206.14775v1`, Example 2.1): a rational quaternion $q \in \mathbb{H}_{\mathbb{Q}}$
belongs to `Set.range HurwitzQuaternion.toRatQuaternion` if and only if its four coordinates are
either all rational integers or all halves of odd integers. -/
theorem mem_range_hurwitzQuaternion_toRatQuaternion_iff (q : ℍ[ℚ]) :
    q ∈ Set.range HurwitzQuaternion.toRatQuaternion ↔
      (∃ a₀ a₁ a₂ a₃ : ℤ, q = ⟨a₀, a₁, a₂, a₃⟩) ∨
        (∃ a₀ a₁ a₂ a₃ : ℤ,
          q = ⟨(2 * a₀ + 1 : ℚ) / 2, (2 * a₁ + 1 : ℚ) / 2,
            (2 * a₂ + 1 : ℚ) / 2, (2 * a₃ + 1 : ℚ) / 2⟩) := by
  constructor
  · rintro ⟨x, rfl⟩
    rcases (by omega : x.d % 2 = 0 ∨ x.d % 2 = 1) with heven | hodd
    · left
      have hxd : x.d = 2 * (x.d / 2) := by omega
      have hxdQ : (x.d : ℚ) = 2 * ((x.d / 2 : ℤ) : ℚ) := by exact_mod_cast hxd
      refine ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2, ?_⟩
      ext <;>
        simp only [HurwitzQuaternion.re_toRatQuaternion, HurwitzQuaternion.imI_toRatQuaternion,
          HurwitzQuaternion.imJ_toRatQuaternion, HurwitzQuaternion.imK_toRatQuaternion] <;>
        push_cast <;> rw [hxdQ] <;> ring
    · right
      have hxd : x.d = 2 * (x.d / 2) + 1 := by omega
      have hxdQ : (x.d : ℚ) = 2 * ((x.d / 2 : ℤ) : ℚ) + 1 := by exact_mod_cast hxd
      refine ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2, ?_⟩
      ext <;>
        simp only [HurwitzQuaternion.re_toRatQuaternion, HurwitzQuaternion.imI_toRatQuaternion,
          HurwitzQuaternion.imJ_toRatQuaternion, HurwitzQuaternion.imK_toRatQuaternion] <;>
        push_cast <;> rw [hxdQ] <;> ring
  · rintro (⟨a₀, a₁, a₂, a₃, rfl⟩ | ⟨a₀, a₁, a₂, a₃, rfl⟩)
    · refine ⟨⟨a₀ - a₃, a₁ - a₃, a₂ - a₃, 2 * a₃⟩, ?_⟩
      ext <;>
        simp only [HurwitzQuaternion.re_toRatQuaternion, HurwitzQuaternion.imI_toRatQuaternion,
          HurwitzQuaternion.imJ_toRatQuaternion, HurwitzQuaternion.imK_toRatQuaternion] <;>
        push_cast <;> ring
    · refine ⟨⟨a₀ - a₃, a₁ - a₃, a₂ - a₃, 2 * a₃ + 1⟩, ?_⟩
      ext <;>
        simp only [HurwitzQuaternion.re_toRatQuaternion, HurwitzQuaternion.imI_toRatQuaternion,
          HurwitzQuaternion.imJ_toRatQuaternion, HurwitzQuaternion.imK_toRatQuaternion] <;>
        push_cast <;> ring

/-- The canonical Hurwitz quaternion order `HurwitzQuaternion` is a domain (no zero divisors). -/
scoped instance instIsDomainHurwitzQuaternion : IsDomain HurwitzQuaternion where
  mul_left_cancel_of_ne_zero ha := fun _ _ h ↦ HurwitzQuaternion.toRatQuaternion_injective <|
    mul_left_cancel₀ ((map_ne_zero_iff _ HurwitzQuaternion.toRatQuaternion_injective).mpr ha)
      (by simpa only [map_mul] using congrArg HurwitzQuaternion.toRatQuaternion h)
  mul_right_cancel_of_ne_zero hb := fun _ _ h ↦ HurwitzQuaternion.toRatQuaternion_injective <|
    mul_right_cancel₀ ((map_ne_zero_iff _ HurwitzQuaternion.toRatQuaternion_injective).mpr hb)
      (by simpa only [map_mul] using congrArg HurwitzQuaternion.toRatQuaternion h)

/-- Every left ideal of the canonical Hurwitz quaternion order `HurwitzQuaternion` is principal. -/
scoped instance instIsPrincipalIdealRingHurwitzQuaternion :
    IsPrincipalIdealRing HurwitzQuaternion where
  principal I := by
    classical
    by_cases hI : ∀ x ∈ I, x = 0
    · refine ⟨0, ?_⟩
      ext x
      simp only [Submodule.mem_span_singleton, smul_eq_mul, mul_zero]
      exact ⟨fun hx ↦ ⟨0, (hI x hx).symm⟩, fun ⟨_, hx⟩ ↦ hx ▸ I.zero_mem⟩
    · push Not at hI
      let P : ℕ → Prop := fun n ↦ ∃ b ∈ I, b ≠ 0 ∧ b.normSq = (n : ℤ)
      have hP : ∃ n : ℕ, P n := by
        obtain ⟨b₀, hb₀I, hb₀0⟩ := hI
        have hnn := HurwitzQuaternion.normSq_nonneg b₀
        refine ⟨b₀.normSq.toNat, b₀, hb₀I, hb₀0, ?_⟩
        exact (Int.toNat_of_nonneg hnn).symm
      let n := Nat.find hP
      obtain ⟨b, hbI, hb0, hbn⟩ := Nat.find_spec hP
      refine ⟨b, ?_⟩
      ext a
      rw [Ideal.mem_span_singleton']
      refine ⟨fun haI ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ I.mul_mem_left q hbI⟩
      obtain ⟨q, hq_lt⟩ := HurwitzQuaternion.exists_normSq_sub_mul_lt a hb0
      let r : HurwitzQuaternion := a - q * b
      have hrI : r ∈ I := I.sub_mem haI (I.mul_mem_left q hbI)
      have hr_nn : 0 ≤ r.normSq := HurwitzQuaternion.normSq_nonneg r
      have hr_nat : r.normSq.toNat < n := by
        have h1 : (r.normSq.toNat : ℤ) < (n : ℤ) := by
          rw [Int.toNat_of_nonneg hr_nn, ← hbn]
          exact hq_lt
        exact_mod_cast h1
      have hr0 : r = 0 := by
        by_contra hr_ne
        exact Nat.find_min hP hr_nat ⟨r, hrI, hr_ne, (Int.toNat_of_nonneg hr_nn).symm⟩
      exact ⟨q, (sub_eq_zero.mp hr0).symm⟩

/-- Quaternion conjugation induces a canonical ring isomorphism between `HurwitzQuaternion` and
its opposite ring `HurwitzQuaternionᵐᵒᵖ`. -/
@[expose] def hurwitzStarRingEquivOp : HurwitzQuaternion ≃+* HurwitzQuaternionᵐᵒᵖ where
  toFun x := op (star x)
  invFun x_op := star x_op.unop
  left_inv := star_star
  right_inv x_op := unop_injective (star_star x_op.unop)
  map_mul' x y := unop_injective (star_mul x y)
  map_add' x y := unop_injective (star_add x y)

/-- Evaluation of `(hurwitzStarRingEquivOp x).unop` as `star x`. -/
@[simp, grind =]
theorem unop_hurwitzStarRingEquivOp_apply (x : HurwitzQuaternion) :
    (hurwitzStarRingEquivOp x).unop = star x := rfl

/-- Evaluation of `hurwitzStarRingEquivOp.symm x_op` as `star x_op.unop`. -/
@[simp, grind =]
theorem hurwitzStarRingEquivOp_symm_apply (x_op : HurwitzQuaternionᵐᵒᵖ) :
    hurwitzStarRingEquivOp.symm x_op = star x_op.unop := rfl

/-- Every right ideal of `HurwitzQuaternion` is principal. -/
scoped instance instIsPrincipalIdealRingMulOppositeHurwitzQuaternion :
    IsPrincipalIdealRing HurwitzQuaternionᵐᵒᵖ :=
  let _ := instIsPrincipalIdealRingHurwitzQuaternion
  IsPrincipalIdealRing.of_surjective hurwitzStarRingEquivOp.toRingHom
    hurwitzStarRingEquivOp.surjective

/-- **Example 2.1** (`arXiv:2206.14775v1`): the ring of Hurwitz quaternions `HurwitzQuaternion`
is a CI-ring. -/
scoped instance instIsCommutingIdealRingHurwitzQuaternion :
    IsCommutingIdealRing HurwitzQuaternion :=
  let _ := instIsDomainHurwitzQuaternion
  let _ := instIsPrincipalIdealRingHurwitzQuaternion
  let _ := instIsPrincipalIdealRingMulOppositeHurwitzQuaternion
  isCommutingIdealRing_of_isPrincipalIdealDomain HurwitzQuaternion

/-- The ring of Hurwitz quaternions is genuinely noncommutative ($i j \ne j i$). -/
theorem exists_mul_ne_comm_hurwitzQuaternion :
    ∃ x y : HurwitzQuaternion, x * y ≠ y * x := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ ?_⟩
  have hd := congrArg HurwitzQuaternion.d h
  simp at hd

end HurwitzQuaternions

/-! ### 4. Skew polynomial rings over division rings (Example 2.2) -/

section SkewPolynomialPID

open TauCeti

variable {k K : Type*} [CommRing k] [DivisionRing K] [Algebra k K]
  {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

private lemma natDegree_neg_eq (p : OreExtension σ δ) : (-p).natDegree = p.natDegree := by
  apply le_antisymm
  · refine OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
    rw [OreExtension.coeff_neg, OreExtension.coeff_eq_zero_of_natDegree_lt hi, neg_zero]
  · refine OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
    have h := OreExtension.coeff_eq_zero_of_natDegree_lt (p := -p) hi
    rwa [OreExtension.coeff_neg, neg_eq_zero] at h

private lemma ore_left_div_mod (a b : OreExtension σ δ) (hb : b ≠ 0) :
    ∃ q r : OreExtension σ δ, a = q * b + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) := by
  open OreExtension in
  have hσ_inj : Function.Injective σ := σ.toRingHom.injective
  suffices ∀ d : ℕ, ∀ a : OreExtension σ δ, a.natDegree ≤ d →
      ∃ q r : OreExtension σ δ, a = q * b + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) from
    this a.natDegree a le_rfl
  intro d
  refine Nat.strong_induction_on d fun d ih a had ↦ ?_
  by_cases ha0 : a = 0
  · subst ha0; exact ⟨0, 0, by simp, Or.inl rfl⟩
  · by_cases hlt : a.natDegree < b.natDegree
    · exact ⟨0, a, by simp, Or.inr hlt⟩
    · push Not at hlt
      let m : ℕ := a.natDegree - b.natDegree
      have hm_add : m + b.natDegree = a.natDegree := Nat.sub_add_cancel hlt
      let sb : K := (σ : K → K)^[m] b.leadingCoeff
      have hsb_ne : sb ≠ 0 := fun h0 ↦
        hb (OreExtension.leadingCoeff_eq_zero.mp ((hσ_inj.iterate m).eq_iff.mp
          (h0.trans (iterate_map_zero σ m).symm)))
      let c : K := a.leadingCoeff * sb⁻¹
      let t : OreExtension σ δ := OreExtension.monomial m c
      let a' : OreExtension σ δ := a - t * b
      have ht_deg : (t * b).natDegree ≤ a.natDegree := by
        calc (t * b).natDegree ≤ t.natDegree + b.natDegree := OreExtension.natDegree_mul_le t b
          _ ≤ m + b.natDegree := Nat.add_le_add_right (OreExtension.natDegree_monomial_le m c) _
          _ = a.natDegree := hm_add
      have ha'_le : a'.natDegree ≤ a.natDegree := by
        rw [show a' = a + -(t * b) from sub_eq_add_neg a (t * b)]
        exact (OreExtension.natDegree_add_le a (-(t * b))).trans
          (max_le le_rfl ((natDegree_neg_eq _).trans_le ht_deg))
      have ha'_top : OreExtension.coeff a' a.natDegree = 0 := by
        rw [OreExtension.coeff_sub, ← OreExtension.leadingCoeff_def]
        have hmul : OreExtension.coeff (t * b) (m + b.natDegree) =
            OreExtension.coeff t m * (σ : K → K)^[m] (OreExtension.coeff b b.natDegree) :=
          OreExtension.coeff_mul_add_eq_of_natDegree_le
            (OreExtension.natDegree_monomial_le m c) le_rfl
        rw [hm_add] at hmul
        rw [hmul, OreExtension.coeff_monomial, ite_eq_left rfl, ← OreExtension.leadingCoeff_def]
        change a.leadingCoeff - (a.leadingCoeff * sb⁻¹) * sb = 0
        rw [_root_.mul_assoc, inv_mul_cancel₀ hsb_ne, mul_one, sub_self]
      by_cases ha'0 : a' = 0
      · exact ⟨t, 0, by rw [add_zero]; exact sub_eq_zero.mp ha'0, Or.inl rfl⟩
      · have ha'_lt : a'.natDegree < a.natDegree := by
          refine lt_of_le_of_ne ha'_le fun heq ↦ ?_
          have hlc : a'.leadingCoeff = 0 := by rw [OreExtension.leadingCoeff_def, heq, ha'_top]
          exact ha'0 (OreExtension.leadingCoeff_eq_zero.mp hlc)
        obtain ⟨q', r, hq'r, hr_deg⟩ := ih a'.natDegree (lt_of_lt_of_le ha'_lt had) a' le_rfl
        refine ⟨t + q', r, ?_, hr_deg⟩
        calc a = t * b + a' := (add_sub_cancel _ _).symm
          _ = t * b + (q' * b + r) := by rw [hq'r]
          _ = (t + q') * b + r := by rw [add_mul, add_assoc]

private lemma ore_right_div_mod (hσ : Function.Bijective σ) (a b : OreExtension σ δ)
    (hb : b ≠ 0) :
    ∃ q r : OreExtension σ δ, a = b * q + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) := by
  suffices ∀ d : ℕ, ∀ a : OreExtension σ δ, a.natDegree ≤ d →
      ∃ q r : OreExtension σ δ, a = b * q + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) from
    this a.natDegree a le_rfl
  intro d
  refine Nat.strong_induction_on d fun d ih a had ↦ ?_
  by_cases ha0 : a = 0
  · subst ha0; exact ⟨0, 0, by simp, Or.inl rfl⟩
  · by_cases hlt : a.natDegree < b.natDegree
    · exact ⟨0, a, by simp, Or.inr hlt⟩
    · push Not at hlt
      let m : ℕ := a.natDegree - b.natDegree
      have hm_add : b.natDegree + m = a.natDegree := by omega
      have hblc_ne : b.leadingCoeff ≠ 0 := OreExtension.leadingCoeff_eq_zero.not.mpr hb
      obtain ⟨c, hc⟩ := (hσ.2.iterate b.natDegree) (b.leadingCoeff⁻¹ * a.leadingCoeff)
      let t : OreExtension σ δ := OreExtension.monomial m c
      let a' : OreExtension σ δ := a - b * t
      have ht_deg : (b * t).natDegree ≤ a.natDegree := by
        calc (b * t).natDegree ≤ b.natDegree + t.natDegree := OreExtension.natDegree_mul_le b t
          _ ≤ b.natDegree + m := Nat.add_le_add_left (OreExtension.natDegree_monomial_le m c) _
          _ = a.natDegree := hm_add
      have ha'_le : a'.natDegree ≤ a.natDegree := by
        rw [show a' = a + -(b * t) from sub_eq_add_neg a (b * t)]
        exact (OreExtension.natDegree_add_le a (-(b * t))).trans
          (max_le le_rfl ((natDegree_neg_eq _).trans_le ht_deg))
      have ha'_top : OreExtension.coeff a' a.natDegree = 0 := by
        rw [OreExtension.coeff_sub, ← OreExtension.leadingCoeff_def]
        have hmul : OreExtension.coeff (b * t) (b.natDegree + m) =
            OreExtension.coeff b b.natDegree * (σ : K → K)^[b.natDegree] (OreExtension.coeff t m) :=
          OreExtension.coeff_mul_add_eq_of_natDegree_le
            le_rfl (OreExtension.natDegree_monomial_le m c)
        rw [hm_add] at hmul
        rw [hmul, OreExtension.coeff_monomial, ite_eq_left rfl, ← OreExtension.leadingCoeff_def, hc]
        rw [← _root_.mul_assoc, mul_inv_cancel₀ hblc_ne, one_mul, sub_self]
      by_cases ha'0 : a' = 0
      · exact ⟨t, 0, by rw [add_zero]; exact sub_eq_zero.mp ha'0, Or.inl rfl⟩
      · have ha'_lt : a'.natDegree < a.natDegree := by
          refine lt_of_le_of_ne ha'_le fun heq ↦ ?_
          have hlc : a'.leadingCoeff = 0 := by rw [OreExtension.leadingCoeff_def, heq, ha'_top]
          exact ha'0 (OreExtension.leadingCoeff_eq_zero.mp hlc)
        obtain ⟨q', r, hq'r, hr_deg⟩ := ih a'.natDegree (lt_of_lt_of_le ha'_lt had) a' le_rfl
        refine ⟨t + q', r, ?_, hr_deg⟩
        calc a = b * t + a' := (add_sub_cancel _ _).symm
          _ = b * t + (b * q' + r) := by rw [hq'r]
          _ = b * (t + q') + r := by rw [mul_add, add_assoc]

/-- Over a division ring `K`, every left ideal of a skew polynomial ring `OreExtension σ δ` is
principal. -/
theorem isPrincipalIdealRing_oreExtension : IsPrincipalIdealRing (OreExtension σ δ) where
  principal I := by
    classical
    by_cases hI : ∀ x ∈ I, x = 0
    · refine ⟨0, ?_⟩
      ext x
      simp only [Submodule.mem_span_singleton, smul_eq_mul, mul_zero]
      exact ⟨fun hx ↦ ⟨0, (hI x hx).symm⟩, fun ⟨_, hx⟩ ↦ hx ▸ I.zero_mem⟩
    · push Not at hI
      let P : ℕ → Prop := fun n ↦ ∃ b ∈ I, b ≠ 0 ∧ b.natDegree = n
      have hP : ∃ n : ℕ, P n := let ⟨b₀, hb₀I, hb₀0⟩ := hI; ⟨b₀.natDegree, b₀, hb₀I, hb₀0, rfl⟩
      obtain ⟨b, hbI, hb0, hbn⟩ := Nat.find_spec hP
      refine ⟨b, ?_⟩
      ext a
      rw [Ideal.mem_span_singleton']
      refine ⟨fun haI ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ I.mul_mem_left q hbI⟩
      obtain ⟨q, r, haqr, hr⟩ := ore_left_div_mod a b hb0
      have hrI : r ∈ I := by
        have hr_eq : r = a - q * b := eq_sub_of_add_eq' haqr.symm
        exact hr_eq ▸ I.sub_mem haI (I.mul_mem_left q hbI)
      rcases hr with rfl | hr_lt
      · exact ⟨q, by simpa using haqr.symm⟩
      · rw [hbn] at hr_lt
        have hr0 : r = 0 := by
          by_contra hr_ne
          exact Nat.find_min hP hr_lt ⟨r, hrI, hr_ne, rfl⟩
        exact ⟨q, by simpa [hr0] using haqr.symm⟩

/-- **Example 2.2** (`arXiv:2206.14775v1`, citing Cohn [Theorem 1.3.2]): when $\sigma$ is an
automorphism (`Function.Bijective σ`) of a division ring $K$, every right ideal of the skew
polynomial ring $K[x; \sigma, \delta]$ (`OreExtension σ δ`) is also principal. -/
theorem isPrincipalIdealRing_mulOpposite_oreExtension (hσ : Function.Bijective σ) :
    IsPrincipalIdealRing (OreExtension σ δ)ᵐᵒᵖ where
  principal I := by
    classical
    by_cases hI : ∀ x ∈ I, x = 0
    · refine ⟨0, ?_⟩
      ext x
      simp only [Submodule.mem_span_singleton, smul_eq_mul, mul_zero]
      exact ⟨fun hx ↦ ⟨0, (hI x hx).symm⟩, fun ⟨_, hx⟩ ↦ hx ▸ I.zero_mem⟩
    · push Not at hI
      let P : ℕ → Prop := fun n ↦ ∃ b_op ∈ I, b_op ≠ 0 ∧ (unop b_op).natDegree = n
      have hP : ∃ n : ℕ, P n :=
        let ⟨b₀, hb₀I, hb₀0⟩ := hI; ⟨(unop b₀).natDegree, b₀, hb₀I, hb₀0, rfl⟩
      obtain ⟨b_op, hbI, hb0, hbn⟩ := Nat.find_spec hP
      let b : OreExtension σ δ := unop b_op
      have hb_ne : b ≠ 0 := fun h ↦ hb0 (unop_injective h)
      refine ⟨b_op, ?_⟩
      ext a_op
      rw [Ideal.mem_span_singleton']
      refine ⟨fun haI ↦ ?_, fun ⟨q_op, hq⟩ ↦ hq ▸ I.mul_mem_left q_op hbI⟩
      obtain ⟨q, r, haqr, hr⟩ := ore_right_div_mod hσ (unop a_op) b hb_ne
      have hrI : op r ∈ I := by
        have hr_eq : op r = a_op - op q * b_op := by
          apply unop_injective
          change r = unop a_op - b * q
          exact eq_sub_of_add_eq' haqr.symm
        exact hr_eq ▸ I.sub_mem haI (I.mul_mem_left (op q) hbI)
      rcases hr with rfl | hr_lt
      · refine ⟨op q, unop_injective ?_⟩
        simpa [b] using haqr.symm
      · rw [hbn] at hr_lt
        have hr0 : r = 0 := by
          by_contra hr_ne
          exact Nat.find_min hP hr_lt ⟨op r, hrI, fun h0 ↦ hr_ne (congrArg unop h0), rfl⟩
        refine ⟨op q, unop_injective ?_⟩
        simpa [b, hr0] using haqr.symm

/-- **Example 2.2** (`arXiv:2206.14775v1`): for any division ring $K$, automorphism
$\sigma : K \to K$ (`Function.Bijective σ`), and $\sigma$-derivation $\delta$, the skew polynomial
ring $K[x; \sigma, \delta]$ (`OreExtension σ δ`) is a principal ideal domain and hence a
CI-ring. -/
theorem isCommutingIdealRing_oreExtension_of_bijective (hσ : Function.Bijective σ) :
    IsCommutingIdealRing (OreExtension σ δ) := by
  have : IsPrincipalIdealRing (OreExtension σ δ) := isPrincipalIdealRing_oreExtension
  have : IsDomain (OreExtension σ δ) := OreExtension.isDomain hσ.1
  have : IsPrincipalIdealRing (OreExtension σ δ)ᵐᵒᵖ :=
    isPrincipalIdealRing_mulOpposite_oreExtension hσ
  exact isCommutingIdealRing_of_isPrincipalIdealDomain (OreExtension σ δ)

end SkewPolynomialPID

/-! ### 5. Leavitt path algebras of directed graphs (Example 3) -/

section LeavittPathAlgebras

open Quiver

private noncomputable def rowFiniteOne (k : Type*) [CommRing k] (V : Type*) [Quiver V]
    [Fintype V] : RowFiniteLeavittPathAlgebra k V :=
  RowFiniteLeavittPathAlgebra.finsetVertexSum Finset.univ

private lemma rowFiniteOne_mul_finsetVertexSum {k : Type*} [CommRing k] {V : Type*} [Quiver V]
    [Fintype V] (F : Finset V) :
    rowFiniteOne k V * RowFiniteLeavittPathAlgebra.finsetVertexSum F =
      RowFiniteLeavittPathAlgebra.finsetVertexSum F := by
  rw [rowFiniteOne, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.sum_mul,
    RowFiniteLeavittPathAlgebra.finsetVertexSum_def,
    ← Finset.sum_subset (Finset.subset_univ F)]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single u]
    · exact RowFiniteLeavittPathAlgebra.vertex_mul_self u
    · intro v _ hvu
      exact RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne hvu.symm
    · intro hnot
      exact False.elim (hnot hu)
  · intro u _ huF
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    exact RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne (fun huv ↦ huF (huv ▸ hv))

private lemma finsetVertexSum_mul_rowFiniteOne {k : Type*} [CommRing k] {V : Type*} [Quiver V]
    [Fintype V] (F : Finset V) :
    RowFiniteLeavittPathAlgebra.finsetVertexSum F * rowFiniteOne k V =
      RowFiniteLeavittPathAlgebra.finsetVertexSum F := by
  rw [rowFiniteOne, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.sum_mul,
    RowFiniteLeavittPathAlgebra.finsetVertexSum_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single u]
  · exact RowFiniteLeavittPathAlgebra.vertex_mul_self u
  · intro v _ hvu
    exact RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne hvu.symm
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ u))

private lemma rowFiniteOne_mul {k : Type*} [CommRing k] {V : Type*} [Quiver V] [Fintype V]
    (x : RowFiniteLeavittPathAlgebra k V) : rowFiniteOne k V * x = x := by
  obtain ⟨F, hFx, _⟩ :=
    RowFiniteLeavittPathAlgebra.exists_finsetVertexSum_mul_eq (k := k) (V := V) x
  calc rowFiniteOne k V * x
    _ = rowFiniteOne k V * (RowFiniteLeavittPathAlgebra.finsetVertexSum F * x) := by rw [hFx]
    _ = (rowFiniteOne k V * RowFiniteLeavittPathAlgebra.finsetVertexSum F) * x :=
        (_root_.mul_assoc _ _ _).symm
    _ = RowFiniteLeavittPathAlgebra.finsetVertexSum F * x := by
        rw [rowFiniteOne_mul_finsetVertexSum]
    _ = x := hFx

private lemma mul_rowFiniteOne {k : Type*} [CommRing k] {V : Type*} [Quiver V] [Fintype V]
    (x : RowFiniteLeavittPathAlgebra k V) : x * rowFiniteOne k V = x := by
  obtain ⟨F, _, hxF⟩ :=
    RowFiniteLeavittPathAlgebra.exists_finsetVertexSum_mul_eq (k := k) (V := V) x
  calc x * rowFiniteOne k V
    _ = (x * RowFiniteLeavittPathAlgebra.finsetVertexSum F) * rowFiniteOne k V := by rw [hxF]
    _ = x * (RowFiniteLeavittPathAlgebra.finsetVertexSum F * rowFiniteOne k V) :=
        _root_.mul_assoc _ _ _
    _ = x * RowFiniteLeavittPathAlgebra.finsetVertexSum F := by
        rw [finsetVertexSum_mul_rowFiniteOne]
    _ = x := hxF

@[instance_reducible]
private noncomputable def rowFiniteRing (k : Type*) [CommRing k] (V : Type*) [Quiver V]
    [Fintype V] : Ring (RowFiniteLeavittPathAlgebra k V) :=
  { (inferInstance : NonUnitalRing (RowFiniteLeavittPathAlgebra k V)) with
    one := rowFiniteOne k V
    one_mul := rowFiniteOne_mul
    mul_one := mul_rowFiniteOne
    natCast := fun n ↦ (n : k) • rowFiniteOne k V
    natCast_zero := by simp
    natCast_succ := fun n ↦ by
      rw [Nat.cast_succ, add_smul, one_smul]
      rfl
    intCast := fun z ↦ (z : k) • rowFiniteOne k V
    intCast_ofNat := fun n ↦ by simp; rfl
    intCast_negSucc := fun n ↦ by
      rw [Int.cast_negSucc]
      exact neg_smul _ _ }

/-- **Example 3** (`arXiv:2206.14775v1`, citing Rangaswamy [Theorem 4.2]): for any field `k` and
any directed graph `V` (including infinite vertex sets, infinite emitters, and directed cycles),
the Leavitt path algebra `RowFiniteLeavittPathAlgebra k V` is a CI-ring. -/
theorem isCommutingIdealRing_rowFiniteLeavittPathAlgebra (k : Type*) [Field k]
    {V : Type*} [Quiver V] :
    IsCommutingIdealRing (RowFiniteLeavittPathAlgebra k V) :=
  ⟨rowFiniteLeavittPathAlgebra_twoSidedIdeal_mul_comm k⟩

/-- Canonical `k`-algebra isomorphism between `LeavittPathAlgebra k V` (Ara–Moreno–Pardo edge
orientation) and `RowFiniteLeavittPathAlgebra k V` (Abrams–Aranda Pino edge orientation) for any
quiver `V` with finite vertex set over a commutative ring `k`. -/
noncomputable def leavittPathAlgebraEquivRowFinite (k : Type*) [CommRing k]
    (V : Type*) [Quiver V] [Finite V] :
    LeavittPathAlgebra k V ≃ₙₐ[k] RowFiniteLeavittPathAlgebra k V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Ring (RowFiniteLeavittPathAlgebra k V) := rowFiniteRing k V
  let _ : Algebra k (RowFiniteLeavittPathAlgebra k V) :=
    Algebra.ofModule'
      (fun c x ↦ by rw [smul_mul_assoc, one_mul])
      (fun c x ↦ by rw [mul_smul_comm, mul_one])
  have hck : IsUnitalCuntzKriegerFamily
      (RowFiniteLeavittPathAlgebra.vertex (k := k) (V := V))
      (fun ⦃a b⦄ e ↦ RowFiniteLeavittPathAlgebra.ghost (k := k) e)
      (fun ⦃a b⦄ e ↦ RowFiniteLeavittPathAlgebra.arrow (k := k) e) := by
    rw [isUnitalCuntzKriegerFamily_iff_sum]
    refine ⟨⟨fun u ↦ RowFiniteLeavittPathAlgebra.vertex_mul_self u,
      fun h ↦ RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne h,
      fun e ↦ ⟨RowFiniteLeavittPathAlgebra.vertex_mul_ghost e,
        RowFiniteLeavittPathAlgebra.ghost_mul_vertex e,
        RowFiniteLeavittPathAlgebra.vertex_mul_arrow e,
        RowFiniteLeavittPathAlgebra.arrow_mul_vertex e⟩,
      fun e ↦ RowFiniteLeavittPathAlgebra.ghost_mul_arrow_self e,
      fun e f h ↦ RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne h,
      fun u hu ↦ ?_⟩, ?_⟩
    · have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
      let _ := Fintype.ofFinite (Star u)
      rw [finsum_eq_sum_of_fintype, ← RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost hu]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x
      simp
    · exact (RowFiniteLeavittPathAlgebra.finsetVertexSum_def (k := k) Finset.univ).symm
  let fwd : LeavittPathAlgebra k V →ₐ[k] RowFiniteLeavittPathAlgebra k V :=
    LeavittPathAlgebra.liftAlgHom k
      (RowFiniteLeavittPathAlgebra.vertex (k := k) (V := V))
      (fun ⦃a b⦄ e ↦ RowFiniteLeavittPathAlgebra.ghost (k := k) e)
      (fun ⦃a b⦄ e ↦ RowFiniteLeavittPathAlgebra.arrow (k := k) e) hck
  let bwd : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] LeavittPathAlgebra k V :=
    RowFiniteLeavittPathAlgebra.lift
      (LeavittPathAlgebra.vertex k (V := V))
      (fun ⦃a b⦄ e ↦ LeavittPathAlgebra.ghostArrow k e)
      (fun ⦃a b⦄ e ↦ LeavittPathAlgebra.arrow k e)
      (fun u ↦ LeavittPathAlgebra.vertex_mul_self k u)
      (fun _ _ h ↦ LeavittPathAlgebra.vertex_mul_of_ne k h)
      (fun _ _ e ↦ LeavittPathAlgebra.vertex_mul_ghostArrow k e)
      (fun _ _ e ↦ LeavittPathAlgebra.ghostArrow_mul_vertex k e)
      (fun _ _ e ↦ LeavittPathAlgebra.vertex_mul_arrow k e)
      (fun _ _ e ↦ LeavittPathAlgebra.arrow_mul_vertex k e)
      (fun _ _ e ↦ LeavittPathAlgebra.arrow_mul_ghostArrow_self k e)
      (fun _ x y h ↦ LeavittPathAlgebra.arrow_mul_ghostArrow_of_star_ne k x.2 y.2 h)
      (fun u hu ↦ by
        have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
        let _ := Fintype.ofFinite (Star u)
        rw [LeavittPathAlgebra.vertex_eq_finsum_star k hu, finsum_eq_sum_of_fintype]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp)
  refine
    { fwd.toNonUnitalAlgHom with
      invFun := bwd
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_ }
  · let bwdAlg : RowFiniteLeavittPathAlgebra k V →ₐ[k] LeavittPathAlgebra k V :=
      { bwd with
        map_one' := by
          change bwd (rowFiniteOne k V) = 1
          rw [rowFiniteOne, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, map_sum]
          simp only [bwd, RowFiniteLeavittPathAlgebra.lift_vertex]
          exact (LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one
        commutes' := fun c ↦ by
          change bwd (c • rowFiniteOne k V) = algebraMap k (LeavittPathAlgebra k V) c
          rw [map_smul, Algebra.algebraMap_eq_smul_one]
          congr 1
          change bwd (rowFiniteOne k V) = 1
          rw [rowFiniteOne, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, map_sum]
          simp only [bwd, RowFiniteLeavittPathAlgebra.lift_vertex]
          exact (LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one }
    have hcomp : bwdAlg.comp fwd = AlgHom.id k (LeavittPathAlgebra k V) := by
      ext u
      · simp [bwdAlg, fwd, bwd]
      · simp [bwdAlg, fwd, bwd]
      · simp [bwdAlg, fwd, bwd]
    exact DFunLike.congr_fun hcomp x
  · have hcomp : fwd.toNonUnitalAlgHom.comp bwd =
        NonUnitalAlgHom.id k (RowFiniteLeavittPathAlgebra k V) := by
      ext u
      · change fwd (bwd (RowFiniteLeavittPathAlgebra.vertex u)) =
          RowFiniteLeavittPathAlgebra.vertex u
        simp [fwd, bwd]
      · change fwd (bwd (RowFiniteLeavittPathAlgebra.arrow _)) =
          RowFiniteLeavittPathAlgebra.arrow _
        simp [fwd, bwd]
      · change fwd (bwd (RowFiniteLeavittPathAlgebra.ghost _)) =
          RowFiniteLeavittPathAlgebra.ghost _
        simp [fwd, bwd]
    exact DFunLike.congr_fun hcomp y

/-- **Example 3** (`arXiv:2206.14775v1`, citing Rangaswamy [Theorem 4.2]): for any field `k` and
any finite-vertex directed graph `V` (including infinite emitters and directed cycles), the
Leavitt path algebra `LeavittPathAlgebra k V` is a CI-ring. -/
theorem isCommutingIdealRing_leavittPathAlgebra (k : Type*) [Field k]
    {V : Type*} [Quiver V] [Finite V] :
    IsCommutingIdealRing (LeavittPathAlgebra k V) := by
  have _ : IsCommutingIdealRing (RowFiniteLeavittPathAlgebra k V) :=
    isCommutingIdealRing_rowFiniteLeavittPathAlgebra k
  exact (isCommutingIdealRing_iff_of_ringEquiv
    (leavittPathAlgebraEquivRowFinite k V).toRingEquiv).mpr inferInstance

/-- Finite acyclic specialization of Example 3 over any commutative ring `k` via
`LeavittPathAlgebra.acyclicMatrixAlgEquiv`. -/
theorem isCommutingIdealRing_leavittPathAlgebra_of_isAcyclic (k : Type*) [CommRing k]
    {V : Type*} [Quiver V] [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) :
    IsCommutingIdealRing (LeavittPathAlgebra k V) := by
  let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Fintype (LeavittPathAlgebra.SinkEndingPath s) :=
    fun s ↦ @Fintype.ofFinite _ (LeavittPathAlgebra.finite_sinkEndingPath hacyc s)
  let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s},
      DecidableEq (LeavittPathAlgebra.SinkEndingPath s) :=
    fun s ↦ Classical.decEq (LeavittPathAlgebra.SinkEndingPath s)
  exact (isCommutingIdealRing_iff_of_ringEquiv
    (LeavittPathAlgebra.acyclicMatrixAlgEquiv k hacyc).toRingEquiv).mpr inferInstance

/-- Concrete noncommutative acyclic Leavitt path algebra CI-ring witness on
`Quiver.OrientedA2`. -/
theorem isCommutingIdealRing_orientedA2 (k : Type*) [CommRing k] :
    IsCommutingIdealRing (LeavittPathAlgebra k OrientedA2) :=
  (isCommutingIdealRing_iff_of_ringEquiv
    (LeavittPathAlgebra.orientedA2AlgEquiv k).toRingEquiv).mpr inferInstance

/-- Concrete cyclic Leavitt path algebra CI-ring witness on the 1-loop rose quiver
`Quiver.WeightedRoseQuiver 1` over a field `k`. -/
theorem isCommutingIdealRing_weightedRoseOne (k : Type*) [Field k] :
    IsCommutingIdealRing (RowFiniteLeavittPathAlgebra k (WeightedRoseQuiver 1)) :=
  isCommutingIdealRing_rowFiniteLeavittPathAlgebra k

/-- Concrete cyclic Leavitt path algebra CI-ring witness on the disjoint two-loops quiver
`Quiver.DisjointTwoLoopsQuiver` over a field `k`. -/
theorem isCommutingIdealRing_disjointTwoLoops (k : Type*) [Field k] :
    IsCommutingIdealRing (RowFiniteLeavittPathAlgebra k DisjointTwoLoopsQuiver) :=
  isCommutingIdealRing_rowFiniteLeavittPathAlgebra k

/-- Concrete non-row-finite infinite-emitter Leavitt path algebra CI-ring witness on
`Quiver.InfiniteEmitterTwoQuiver` over a field `k`. -/
theorem isCommutingIdealRing_infiniteEmitterTwoQuiver (k : Type*) [Field k] :
    IsCommutingIdealRing (RowFiniteLeavittPathAlgebra k InfiniteEmitterTwoQuiver) :=
  isCommutingIdealRing_rowFiniteLeavittPathAlgebra k

section InfiniteEmitterWitness

local instance instFiniteInfiniteEmitterTwoQuiver : Finite InfiniteEmitterTwoQuiver :=
  inferInstanceAs (Finite Bool)

/-- Concrete non-row-finite infinite-emitter unital Leavitt path algebra CI-ring witness on
`Quiver.InfiniteEmitterTwoQuiver` over a field `k`. -/
theorem isCommutingIdealRing_leavittPathAlgebra_infiniteEmitterTwoQuiver (k : Type*) [Field k] :
    IsCommutingIdealRing (LeavittPathAlgebra k InfiniteEmitterTwoQuiver) :=
  isCommutingIdealRing_leavittPathAlgebra k

end InfiniteEmitterWitness

end LeavittPathAlgebras

/-! ### 6. Chinese Remainder Theorem and comaximal product corollary (Theorem 2 & Corollary 1) -/

/-- **Theorem 2** (`arXiv:2206.14775v1`, citing Faith [Theorem 18.30]): for finitely many
two-sided ideals $A_1, \dots, A_n$ of an arbitrary unital associative ring $R$, bijectivity of the
canonical map $R / \bigcap_{i=1}^n A_i \to \prod_{i=1}^n R / A_i$, solvability of every finite
system of congruences $x \equiv x_i \pmod{A_i}$, and pairwise comaximality $A_i + A_j = R$ ($i \ne
j$) are equivalent. -/
theorem crt_fin_tfae {R : Type*} [Ring R] {n : ℕ} (A : Fin n → TwoSidedIdeal R) :
    List.TFAE
      [ Function.Bijective (quotientToPi A)
      , ∀ x : Fin n → R, ∃ r : R, ∀ i, r - x i ∈ A i
      , Pairwise fun i j ↦ A i ⊔ A j = ⊤ ] := by
  have h4 := crt_tfae A
  tfae_have 1 ↔ 2 := h4.out 1 3
  tfae_have 2 ↔ 3 := h4.out 3 4
  tfae_finish

/-- **Corollary 1** (`arXiv:2206.14775v1`): in a unital CI-ring $R$, for any finite tuple
$A_1, \dots, A_n$ of pairwise comaximal two-sided ideals, the intersection equals the ordered
product: $\bigcap_{i=1}^n A_i = \prod_{i=1}^n A_i$. -/
theorem iInf_eq_finProd_of_pairwise_sup_eq_top {R : Type*} [Ring R] [IsCommutingIdealRing R]
    {n : ℕ} (A : Fin n → TwoSidedIdeal R) (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    (⨅ i, A i) = (List.ofFn A).prod :=
  (finProd_eq_iInf_of_pairwise_sup_eq_top A hA).symm

end Papers.arxiv_2206_14775

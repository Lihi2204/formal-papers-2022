module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Interval valued
   $(\alpha,\beta)$-fuzzy hyperideals in Krasner $(m,n)$-hyperrings", arXiv:2208.14190 (v1),
   https://arxiv.org/abs/2208.14190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import PaperLib.Algebra.Hyperstructure.KrasnerMNLift
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2208_14190.KrasnerHyperring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Canonical Bridges and Concrete Models for Krasner $(m, n)$-Hyperrings

Non-degenerate instances and bridges on canonical `Hyperstructure.KrasnerMNHyperring` and
`Hyperstructure.CommKrasnerMNHyperring`:

1. **Commutative ring and binary Krasner hyperring bridges**: `DiscreteKrasnerMN` (equipping any
   `CommRing R` with `Hyperstructure.CommKrasnerMNHyperring m n (DiscreteKrasnerMN R)` for
   `2 ≤ m, 2 ≤ n` via `Hyperstructure.CommKrasnerMNHyperring.ofCommRing` and a canonical `(2, 2)`
   instance), `commKrasnerHyperideal_isHyperidealMN`, `discreteKrasnerMN_ideal_isHyperidealMN`, and
   `exists_discreteKrasnerMN_witnesses` across `ℝ, ℤ, ZMod 2, ZMod 3, ZMod 4`.
2. **Arbitrary-arity zero-multiplication models**: `ZeroMulKrasnerMN` for any `AddCommGroup R`
   and `2 ≤ m, 2 ≤ n`, together with `exists_zeroMulKrasnerMN_witnesses`.
3. **Concrete $4$-element Krasner $(2, 4)$-hyperring** (`main.tex`,
   Example 4.4, lines 456–477): `Ex44Elem`, `Ex44Elem.ex44Add`, `Ex44Elem.ex44Mul`,
   `Ex44Elem.instKrasnerMNHyperring`, and `Ex44Elem.isHyperidealMN_ex44_pair`.
-/

public section

namespace Papers.arxiv_2208_14190

open Hyperstructure

/-! ### Section 1: Commutative Ring and Binary Krasner Hyperring Bridges -/

section RingAndBinaryBridges

/-- Paper-local wrapper equipping a commutative ring `R` with canonical Krasner
$(m, n)$-hyperring structures without introducing orphan instances on `R` or `DiscreteHyper R`. -/
@[ext]
structure DiscreteKrasnerMN (R : Type*) where
  /-- Underlying ring element. -/
  val : R
  deriving DecidableEq

namespace DiscreteKrasnerMN

/-- Unwrapping `DiscreteKrasnerMN.mk` recovers the underlying value. -/
@[simp] theorem val_mk {R : Type*} (x : R) : (⟨x⟩ : DiscreteKrasnerMN R).val = x := rfl

/-- Wrapping `x.val` recovers `x`. -/
@[simp] theorem mk_val {R : Type*} (x : DiscreteKrasnerMN R) : ⟨x.val⟩ = x := rfl

instance instNontrivial {R : Type*} [Nontrivial R] : Nontrivial (DiscreteKrasnerMN R) :=
  ⟨let ⟨a, b, hab⟩ := exists_pair_ne R; ⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

instance instCommRing {R : Type*} [CommRing R] : CommRing (DiscreteKrasnerMN R) :=
  (Equiv.mk val mk (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)).commRing

/-- Underlying value of `0 : DiscreteKrasnerMN R`. -/
@[simp] theorem zero_val {R : Type*} [CommRing R] : (0 : DiscreteKrasnerMN R).val = 0 := rfl

/-- Underlying value of `1 : DiscreteKrasnerMN R`. -/
@[simp] theorem one_val {R : Type*} [CommRing R] : (1 : DiscreteKrasnerMN R).val = 1 := rfl

/-- Underlying value of `-x` in `DiscreteKrasnerMN R`. -/
@[simp] theorem neg_val {R : Type*} [CommRing R] (x : DiscreteKrasnerMN R) :
    (-x).val = -x.val := rfl

/-- Underlying value of `x + y` in `DiscreteKrasnerMN R`. -/
@[simp] theorem add_val {R : Type*} [CommRing R] (x y : DiscreteKrasnerMN R) :
    (x + y).val = x.val + y.val := rfl

/-- Underlying value of `x * y` in `DiscreteKrasnerMN R`. -/
@[simp] theorem mul_val {R : Type*} [CommRing R] (x y : DiscreteKrasnerMN R) :
    (x * y).val = x.val * y.val := rfl

/-- Wrapping `0 : R` gives `0 : DiscreteKrasnerMN R`. -/
@[simp] theorem mk_zero {R : Type*} [CommRing R] : (⟨0⟩ : DiscreteKrasnerMN R) = 0 := rfl

/-- Wrapping `1 : R` gives `1 : DiscreteKrasnerMN R`. -/
@[simp] theorem mk_one {R : Type*} [CommRing R] : (⟨1⟩ : DiscreteKrasnerMN R) = 1 := rfl

/-- Wrapping `-x` gives `-⟨x⟩` in `DiscreteKrasnerMN R`. -/
@[simp] theorem mk_neg {R : Type*} [CommRing R] (x : R) :
    (⟨-x⟩ : DiscreteKrasnerMN R) = -⟨x⟩ := rfl

/-- Canonical commutative Krasner `(m, n)`-hyperring structure on `DiscreteKrasnerMN R` for any
`2 ≤ m` and `2 ≤ n` via `CommKrasnerMNHyperring.ofCommRing`. -/
@[instance_reducible]
def commKrasnerMNHyperring (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (R : Type*) [CommRing R] :
    CommKrasnerMNHyperring m n (DiscreteKrasnerMN R) :=
  CommKrasnerMNHyperring.ofCommRing m n hm hn (DiscreteKrasnerMN R)

/-- Canonical `(2, 2)`-Krasner hyperring instance on `DiscreteKrasnerMN R`. -/
instance instCommKrasnerMNHyperring22 {R : Type*} [CommRing R] :
    CommKrasnerMNHyperring 2 2 (DiscreteKrasnerMN R) :=
  commKrasnerMNHyperring 2 2 le_rfl le_rfl R

/-- Evaluation of binary hyperaddition in `DiscreteKrasnerMN R`. -/
theorem hadd_eq {R : Type*} [CommRing R] (v : Fin 2 → DiscreteKrasnerMN R) :
    CanonicalMAryHypergroup.hadd v = {v 0 + v 1} := by
  change @CanonicalMAryHypergroup.hadd 2 (DiscreteKrasnerMN R)
    (CommKrasnerMNHyperring.ofCommRing 2 2 le_rfl le_rfl
      (DiscreteKrasnerMN R)).toCanonicalMAryHypergroup v = {v 0 + v 1}
  rw [CommKrasnerMNHyperring.ofCommRing_hadd, Fin.sum_univ_two]

/-- Evaluation of binary multiplication in `DiscreteKrasnerMN R`. -/
theorem hmul_eq {R : Type*} [CommRing R] (v : Fin 2 → DiscreteKrasnerMN R) :
    KrasnerMNHyperring.hmul 2 v = v 0 * v 1 := by
  change @KrasnerMNHyperring.hmul 2 2 (DiscreteKrasnerMN R)
    (CommKrasnerMNHyperring.ofCommRing 2 2 le_rfl le_rfl
      (DiscreteKrasnerMN R)).toKrasnerMNHyperring v = v 0 * v 1
  rw [CommKrasnerMNHyperring.ofCommRing_hmul, Fin.prod_univ_two]

end DiscreteKrasnerMN

/-- Any two-sided binary `Hyperstructure.Hyperideal I` of a commutative Krasner hyperring `R`
satisfies `IsHyperidealMN` with respect to
`CommKrasnerMNHyperring.ofCommKrasnerHyperring m n hm hn R`. -/
theorem commKrasnerHyperideal_isHyperidealMN {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {R : Type*} [CommKrasnerHyperring R] (I : _root_.Hyperideal R) :
    let _ := CommKrasnerMNHyperring.ofCommKrasnerHyperring m n hm hn R
    IsHyperidealMN (m := m) (n := n) (I : Set R) := by
  let _ := CommKrasnerMNHyperring.ofCommKrasnerHyperring m n hm hn R
  rw [isHyperidealMN_iff]
  refine ⟨⟨(0 : R), ?_⟩, fun v hv z hz ↦ ?_, fun b hb ↦ ?_, fun i v hv ↦ ?_⟩
  · rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero]; exact I.zero_mem
  · rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hadd] at hz
    exact I.haddList_subset (fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hx; exact hv j) hz
  · rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_neg]; exact I.neg_mem hb
  · rw [CommKrasnerMNHyperring.ofCommKrasnerHyperring_hmul,
      ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
    exact I.mul_right_mem _ hv

/-- Every ring ideal `I : Ideal R` induces a hyperideal `{x : DiscreteKrasnerMN R | x.val ∈ I}`
in `DiscreteKrasnerMN R` for all `2 ≤ m`, `2 ≤ n`. -/
theorem discreteKrasnerMN_ideal_isHyperidealMN {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {R : Type*} [CommRing R] (I : Ideal R) :
    let _ := DiscreteKrasnerMN.commKrasnerMNHyperring m n hm hn R
    IsHyperidealMN (m := m) (n := n) {x : DiscreteKrasnerMN R | x.val ∈ I} := by
  let _ := DiscreteKrasnerMN.commKrasnerMNHyperring m n hm hn R
  rw [isHyperidealMN_iff]
  refine ⟨⟨(0 : DiscreteKrasnerMN R), ?_⟩, fun v hv z hz ↦ ?_, fun b hb ↦ ?_, fun i v hv ↦ ?_⟩
  · rw [CommKrasnerMNHyperring.ofCommRing_zero]; exact I.zero_mem
  · rw [CommKrasnerMNHyperring.ofCommRing_hadd, Set.mem_singleton_iff] at hz; subst hz
    exact Finset.sum_induction v (fun y : DiscreteKrasnerMN R ↦ y.val ∈ I)
      (fun _ _ ha hb ↦ I.add_mem ha hb) I.zero_mem fun i _ ↦ hv i
  · rw [CommKrasnerMNHyperring.ofCommRing_neg]; exact I.neg_mem hb
  · rw [CommKrasnerMNHyperring.ofCommRing_hmul]
    change (∏ k : Fin n, v k).val ∈ I
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i), DiscreteKrasnerMN.mul_val]
    exact I.mul_mem_right _ hv

/-- Existence of nontrivial discrete Krasner `(2, 2)`-hyperrings across characteristics
`0, 2, 3, 4`, together with arbitrary-arity `(m, n)` discrete Krasner hyperrings for all
`2 ≤ m`, `2 ≤ n` via `CommKrasnerMNHyperring.ofCommRing`. -/
theorem exists_discreteKrasnerMN_witnesses :
    (∃ (R₁ R₂ R₃ R₄ R₅ : Type),
      Nontrivial R₁ ∧ Nontrivial R₂ ∧ Nontrivial R₃ ∧ Nontrivial R₄ ∧ Nontrivial R₅ ∧
      Nonempty (KrasnerMNHyperring 2 2 R₁) ∧ Nonempty (KrasnerMNHyperring 2 2 R₂) ∧
      Nonempty (KrasnerMNHyperring 2 2 R₃) ∧ Nonempty (KrasnerMNHyperring 2 2 R₄) ∧
      Nonempty (KrasnerMNHyperring 2 2 R₅)) ∧
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      Nonempty (KrasnerMNHyperring m n (DiscreteKrasnerMN ℝ)) ∧
      Nonempty (KrasnerMNHyperring m n (DiscreteKrasnerMN ℤ)) ∧
      Nonempty (KrasnerMNHyperring m n (DiscreteKrasnerMN (ZMod 2))) ∧
      Nonempty (KrasnerMNHyperring m n (DiscreteKrasnerMN (ZMod 3))) ∧
      Nonempty (KrasnerMNHyperring m n (DiscreteKrasnerMN (ZMod 4)))) :=
  ⟨⟨DiscreteKrasnerMN ℝ, DiscreteKrasnerMN ℤ, DiscreteKrasnerMN (ZMod 2),
      DiscreteKrasnerMN (ZMod 3), DiscreteKrasnerMN (ZMod 4),
      inferInstance, inferInstance,
      ⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg DiscreteKrasnerMN.val h) (by decide)⟩,
      ⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg DiscreteKrasnerMN.val h) (by decide)⟩,
      ⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg DiscreteKrasnerMN.val h) (by decide)⟩,
      ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩,
    fun m n hm hn ↦
      ⟨⟨(DiscreteKrasnerMN.commKrasnerMNHyperring m n hm hn ℝ).toKrasnerMNHyperring⟩,
       ⟨(DiscreteKrasnerMN.commKrasnerMNHyperring m n hm hn ℤ).toKrasnerMNHyperring⟩,
       ⟨(DiscreteKrasnerMN.commKrasnerMNHyperring m n hm hn (ZMod 2)).toKrasnerMNHyperring⟩,
       ⟨(DiscreteKrasnerMN.commKrasnerMNHyperring m n hm hn (ZMod 3)).toKrasnerMNHyperring⟩,
       ⟨(DiscreteKrasnerMN.commKrasnerMNHyperring m n hm hn (ZMod 4)).toKrasnerMNHyperring⟩⟩⟩

end RingAndBinaryBridges

/-! ### Section 2: Arbitrary-Arity Zero-Multiplication Models -/

section ZeroMulConstruction

private lemma ofFn_slice_decomp {m : ℕ} (hm : 2 ≤ m) {α : Type*} (x : Fin (2 * m - 1) → α)
    (i : Fin m) :
    (List.ofFn x).take i.1 ++ List.ofFn (fun r : Fin m ↦ x ⟨i.1 + r.1, by omega⟩) ++
        (List.ofFn x).drop (i.1 + m) = List.ofFn x := by
  have hlen₁ : ((List.ofFn x).take i.1).length = i.1 := by simp; omega
  have hlen₁₂ : ((List.ofFn x).take i.1 ++
      List.ofFn (fun r : Fin m ↦ x ⟨i.1 + r.1, by omega⟩)).length = i.1 + m := by simp [hlen₁]
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn]
  by_cases hk₂ : k < i.1 + m
  · rw [List.getElem_append_left (by omega)]
    by_cases hk₁ : k < i.1
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
    · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      congr 1; exact Fin.ext (by dsimp; omega)
  · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
    congr 1; exact Fin.ext (by dsimp; omega)

private lemma ofFn_slice_outer {m : ℕ} (hm : 2 ≤ m) {α : Type*} (x : Fin (2 * m - 1) → α)
    (i : Fin m) (y : α) :
    List.ofFn (fun k : Fin m ↦
      if k.1 < i.1 then x ⟨k.1, by omega⟩
      else if k.1 = i.1 then y else x ⟨k.1 + m - 1, by omega⟩) =
      (List.ofFn x).take i.1 ++ [y] ++ (List.ofFn x).drop (i.1 + m) := by
  have hlen₁ : ((List.ofFn x).take i.1).length = i.1 := by simp; omega
  have hlen₁₂ : ((List.ofFn x).take i.1 ++ [y]).length = i.1 + 1 := by simp [hlen₁]
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn]
  by_cases hk₁ : k < i.1
  · simp only [hk₁, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take, List.getElem_ofFn]
  · by_cases hkeq : k = i.1
    · simp only [hkeq, ↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]; simp [hlen₁]
    · simp only [hk₁, hkeq, ↓reduceIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma list_sum_ofFn {A : Type*} [AddCommMonoid A] {k : ℕ} (f : Fin k → A) :
    (List.ofFn f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private lemma sum_mulSliceApply {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : 2 ≤ m)
    (x : Fin (2 * m - 1) → A) (i : Fin m) :
    mulSliceApply (fun a : Fin m → A ↦ ∑ k : Fin m, a k) x i = ∑ k : Fin (2 * m - 1), x k := by
  rw [mulSliceApply_def, ← list_sum_ofFn, ofFn_slice_outer hm, ← list_sum_ofFn,
    List.sum_append, List.sum_append, List.sum_singleton,
    ← List.sum_append, ← List.sum_append, ofFn_slice_decomp hm, list_sum_ofFn]

private lemma sum_singlePad_zero {R : Type*} {m : ℕ} [AddCommGroup R] (hm : 1 ≤ m) (a : R) :
    ∑ k : Fin m, singlePad (m := m) (0 : R) a k = a := by
  have hsplit : ∀ k : Fin m,
      singlePad (m := m) (0 : R) a k = if k = ⟨0, by omega⟩ then a else 0 := fun k ↦ by
    simp only [singlePad_apply, Fin.ext_iff]
  simp_rw [hsplit, Finset.sum_ite_eq', Finset.mem_univ]; simp

private lemma sum_pairPad_zero {R : Type*} {m : ℕ} [AddCommGroup R] (hm : 2 ≤ m) (a b : R) :
    ∑ k : Fin m, pairPad (m := m) (0 : R) a b k = a + b := by
  have hsplit : ∀ k : Fin m,
      pairPad (m := m) (0 : R) a b k =
        (if k = ⟨0, by omega⟩ then a else 0) + (if k = ⟨1, by omega⟩ then b else 0) := by
    intro k; simp only [pairPad_apply, Fin.ext_iff]; split_ifs <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- Any additive commutative group `R` carries a canonical zero-multiplication Krasner
`(m, n)`-hyperring structure `Hyperstructure.KrasnerMNHyperring m n R` for all `2 ≤ m`, `2 ≤ n`. -/
@[instance_reducible]
def ZeroMulKrasnerMN (R : Type*) (m n : ℕ) [AddCommGroup R] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    KrasnerMNHyperring m n R where
  zero := 0
  neg := Neg.neg
  two_le := hm
  hadd x := {∑ i : Fin m, x i}
  hadd_nonempty x := Set.singleton_nonempty _
  hadd_comm x σ := by congr 1; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  hadd_assoc x i j := by
    have hslice : ∀ p : Fin m,
        sliceApply (fun u : Fin m → R ↦ {∑ k : Fin m, u k}) x p =
          {∑ k : Fin (2 * m - 1), x k} := fun p ↦ by
      rw [sliceApply_def, Set.biUnion_singleton]
      congr 1
      exact (mulSliceApply_def (fun u : Fin m → R ↦ ∑ k : Fin m, u k) x p).symm.trans
        (sum_mulSliceApply hm x p)
    rw [hslice i, hslice j]
  hadd_zero a := by congr 1; exact sum_singlePad_zero (by omega) a
  zero_mem_hadd_neg a := by simp only [Set.mem_singleton_iff]; rw [sum_pairPad_zero hm]; abel
  neg_unique a b hab := by
    simp only [Set.mem_singleton_iff] at hab
    rw [sum_pairPad_zero hm] at hab
    exact eq_neg_of_add_eq_zero_right hab.symm
  hadd_rev a x i ha := by
    simp only [Set.mem_singleton_iff] at ha ⊢
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase i, Function.update (fun j ↦ -(x j)) i a k =
        -(∑ k ∈ Finset.univ.erase i, x k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hk) a (fun j ↦ -(x j))
    rw [herase, ha, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]; abel
  two_le_mul := hn
  hmul _ := 0
  hmul_assoc _ _ _ := by rw [mulSliceApply_def, mulSliceApply_def]
  hmul_hadd _ _ _ := by
    simp only [Set.image_singleton]; congr 1
    exact (Finset.sum_const_zero (s := (Finset.univ : Finset (Fin m))) (M := R)).symm
  hmul_zero _ _ _ := rfl

/-- Zero in `ZeroMulKrasnerMN` agrees with `0` in `R`. -/
@[simp] theorem ZeroMulKrasnerMN_zero {R : Type*} {m n : ℕ} [instR : AddCommGroup R]
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    @OfNat.ofNat R 0 (@Zero.toOfNat0 R (ZeroMulKrasnerMN R m n hm hn).toZero) =
      @OfNat.ofNat R 0 (@Zero.toOfNat0 R instR.toZero) := by rfl

/-- Negation in `ZeroMulKrasnerMN` agrees with `-x` in `R`. -/
@[simp] theorem ZeroMulKrasnerMN_neg {R : Type*} {m n : ℕ} [instR : AddCommGroup R]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (x : R) :
    @Neg.neg R (ZeroMulKrasnerMN R m n hm hn).toNeg x = @Neg.neg R instR.toNeg x := by rfl

/-- Evaluation of `m`-ary hyperaddition in `ZeroMulKrasnerMN`. -/
@[simp] theorem ZeroMulKrasnerMN_hadd {R : Type*} {m n : ℕ} [AddCommGroup R]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (x : Fin m → R) :
    @CanonicalMAryHypergroup.hadd m R (ZeroMulKrasnerMN R m n hm hn).toCanonicalMAryHypergroup x =
      {∑ i : Fin m, x i} := by rfl

/-- Evaluation of `n`-ary multiplication in `ZeroMulKrasnerMN`. -/
@[simp] theorem ZeroMulKrasnerMN_hmul {R : Type*} {m n : ℕ} [AddCommGroup R]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (a : Fin n → R) :
    @KrasnerMNHyperring.hmul m n R (ZeroMulKrasnerMN R m n hm hn) a = 0 := by rfl

/-- Witness constructing arbitrary-arity `(m, n)` Krasner hyperrings via `ZeroMulKrasnerMN` on
`ZMod 3`, `ZMod 4`, `ℤ × ZMod 2`, and `ℤ`. -/
theorem exists_zeroMulKrasnerMN_witnesses :
    Nonempty (KrasnerMNHyperring 3 4 (ZMod 3)) ∧
      Nonempty (KrasnerMNHyperring 4 3 (ZMod 4)) ∧
      Nonempty (KrasnerMNHyperring 4 5 (ℤ × ZMod 2)) ∧
      (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nonempty (KrasnerMNHyperring m n ℤ)) :=
  ⟨⟨ZeroMulKrasnerMN (ZMod 3) 3 4 (by decide) (by decide)⟩,
    ⟨ZeroMulKrasnerMN (ZMod 4) 4 3 (by decide) (by decide)⟩,
    ⟨ZeroMulKrasnerMN (ℤ × ZMod 2) 4 5 (by decide) (by decide)⟩,
    fun m n hm hn ↦ ⟨ZeroMulKrasnerMN ℤ m n hm hn⟩⟩

end ZeroMulConstruction

/-! ### Section 3: Concrete $4$-Element Krasner $(2, 4)$-Hyperring -/

section Ex44Model

/-- Carrier `{0, 1, 2, 3}` of the $4$-element Krasner $(2, 4)$-hyperring. -/
inductive Ex44Elem
  | e0 | e1 | e2 | e3
  deriving DecidableEq, Repr

namespace Ex44Elem

/-- Finite enumeration instance for `Ex44Elem`. -/
instance instFintype : Fintype Ex44Elem where
  elems := {.e0, .e1, .e2, .e3}
  complete x := by cases x <;> simp

/-- Scalar additive identity `0 = e0` on `Ex44Elem`. -/
instance instZero : Zero Ex44Elem := ⟨.e0⟩

/-- Additive negation `-x = x` on `Ex44Elem`. -/
instance instNeg : Neg Ex44Elem := ⟨id⟩

/-- Boolean predicate picking out the subset `B = {2, 3} ⊆ Ex44Elem`. -/
@[expose] def isB : Ex44Elem → Bool
  | .e2 | .e3 => true
  | .e0 | .e1 => false

/-- The $2$-ary hyperaddition table `⊕` on `Ex44Elem` (with `A = {0, 1}` and `B = {2, 3}`). -/
@[expose] def ex44Add : Ex44Elem → Ex44Elem → Set Ex44Elem
  | .e0, y => {y}
  | x, .e0 => {x}
  | .e1, .e1 => {.e0, .e1}
  | .e1, .e2 => {.e3}
  | .e1, .e3 => {.e2, .e3}
  | .e2, .e1 => {.e3}
  | .e2, .e2 => {.e0}
  | .e2, .e3 => {.e1}
  | .e3, .e1 => {.e2, .e3}
  | .e3, .e2 => {.e1}
  | .e3, .e3 => {.e0, .e1}

/-- The $4$-ary multiplication on `Ex44Elem`, returning `2` when all inputs lie in `B` and `0`
otherwise. -/
@[expose] def ex44Mul (v : Fin 4 → Ex44Elem) : Ex44Elem :=
  if isB (v 0) && isB (v 1) && isB (v 2) && isB (v 3) then .e2 else .e0

private def addBool : Ex44Elem → Ex44Elem → Ex44Elem → Bool
  | .e0, y, z => decide (z = y)
  | x, .e0, z => decide (z = x)
  | .e1, .e1, z => decide (z = .e0 ∨ z = .e1)
  | .e1, .e2, z => decide (z = .e3)
  | .e1, .e3, z => decide (z = .e2 ∨ z = .e3)
  | .e2, .e1, z => decide (z = .e3)
  | .e2, .e2, z => decide (z = .e0)
  | .e2, .e3, z => decide (z = .e1)
  | .e3, .e1, z => decide (z = .e2 ∨ z = .e3)
  | .e3, .e2, z => decide (z = .e1)
  | .e3, .e3, z => decide (z = .e0 ∨ z = .e1)

private def mulBool (b₀ b₁ b₂ b₃ : Bool) : Ex44Elem :=
  if b₀ && b₁ && b₂ && b₃ then .e2 else .e0

private lemma isB_mulBool (b₀ b₁ b₂ b₃ : Bool) :
    isB (mulBool b₀ b₁ b₂ b₃) = (b₀ && b₁ && b₂ && b₃) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

private lemma mem_ex44Add_iff (x y z : Ex44Elem) : z ∈ ex44Add x y ↔ addBool x y z = true := by
  cases x <;> cases y <;> cases z <;> simp [ex44Add, addBool]

private lemma ex44Add_nonempty (a b : Ex44Elem) : (ex44Add a b).Nonempty := by
  cases a <;> cases b
  all_goals first
    | exact ⟨.e0, (mem_ex44Add_iff _ _ _).mpr (by decide)⟩
    | exact ⟨.e1, (mem_ex44Add_iff _ _ _).mpr (by decide)⟩
    | exact ⟨.e2, (mem_ex44Add_iff _ _ _).mpr (by decide)⟩
    | exact ⟨.e3, (mem_ex44Add_iff _ _ _).mpr (by decide)⟩

private lemma ex44Add_comm_bool (a b z : Ex44Elem) : addBool a b z = addBool b a z := by
  revert a b z; decide

private lemma ex44Add_assoc_all (a b c z : Ex44Elem) :
    (∃ y : Ex44Elem, addBool a b y = true ∧ addBool y c z = true) ↔
      (∃ y : Ex44Elem, addBool b c y = true ∧ addBool a y z = true) := by
  revert a b c z; decide

private lemma ex44Add_rev_all (a b c : Ex44Elem) :
    addBool a b c = true → addBool c b a = true ∧ addBool a c b = true := by
  revert a b c; decide

private lemma forall_fin4_iff {P : Fin 4 → Prop} :
    (∀ k : Fin 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ k ↦ by fin_cases k <;> assumption⟩

private lemma ex44Mul_eq_e2_iff (v : Fin 4 → Ex44Elem) :
    ex44Mul v = .e2 ↔ ∀ k : Fin 4, isB (v k) = true := by
  simp only [ex44Mul, Bool.and_eq_true, forall_fin4_iff, and_assoc]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hc ↦ (nomatch hc), fun hk ↦ absurd hk h⟩

private lemma ex44Mul_eq_e0_of_not (v : Fin 4 → Ex44Elem) (h : ¬ ∀ k : Fin 4, isB (v k) = true) :
    ex44Mul v = .e0 := by
  simp only [ex44Mul]
  have h4 : ¬ (isB (v 0) && isB (v 1) && isB (v 2) && isB (v 3)) = true := by
    simpa only [Bool.and_eq_true, forall_fin4_iff, and_assoc] using h
  simp only [h4, Bool.false_eq_true, ↓reduceIte]

private lemma mulBool_assoc_bool (b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool) :
    mulBool (b₀ && b₁ && b₂ && b₃) b₄ b₅ b₆ = mulBool b₀ (b₁ && b₂ && b₃ && b₄) b₅ b₆ ∧
      mulBool b₀ (b₁ && b₂ && b₃ && b₄) b₅ b₆ = mulBool b₀ b₁ (b₂ && b₃ && b₄ && b₅) b₆ ∧
      mulBool b₀ b₁ (b₂ && b₃ && b₄ && b₅) b₆ = mulBool b₀ b₁ b₂ (b₃ && b₄ && b₅ && b₆) := by
  revert b₀ b₁ b₂ b₃ b₄ b₅ b₆; decide

private lemma mulSliceApply_ex44Mul (v : Fin 7 → Ex44Elem) (i : Fin 4) :
    mulSliceApply ex44Mul v i =
      mulBool (isB (v ⟨0, by omega⟩) && isB (v ⟨1, by omega⟩) &&
        isB (v ⟨2, by omega⟩) && isB (v ⟨3, by omega⟩))
        (isB (v ⟨4, by omega⟩)) (isB (v ⟨5, by omega⟩)) (isB (v ⟨6, by omega⟩)) := by
  rw [mulSliceApply_def]
  have h := mulBool_assoc_bool (isB (v ⟨0, by omega⟩)) (isB (v ⟨1, by omega⟩))
    (isB (v ⟨2, by omega⟩)) (isB (v ⟨3, by omega⟩)) (isB (v ⟨4, by omega⟩))
    (isB (v ⟨5, by omega⟩)) (isB (v ⟨6, by omega⟩))
  have hex : ∀ u : Fin 4 → Ex44Elem,
      ex44Mul u = mulBool (isB (u 0)) (isB (u 1)) (isB (u 2)) (isB (u 3)) := fun _ ↦ rfl
  have h0 : (0 : Fin 4).1 = 0 := rfl
  have h1 : (1 : Fin 4).1 = 1 := rfl
  have h2 : (2 : Fin 4).1 = 2 := rfl
  have h3 : (3 : Fin 4).1 = 3 := rfl
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp only [hex, h0, h1, h2, h3, isB_mulBool, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub,
      one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
  · exact h.1.symm
  · exact (h.1.trans h.2.1).symm
  · exact (h.1.trans (h.2.1.trans h.2.2)).symm

private lemma ex44_phi_distrib (a b : Ex44Elem) :
    (fun y ↦ if isB y = true then Ex44Elem.e2 else .e0) '' ex44Add a b =
      ex44Add (if isB a = true then .e2 else .e0) (if isB b = true then .e2 else .e0) := by
  ext z; simp only [Set.mem_image, mem_ex44Add_iff]; revert a b z; decide

/-- The $4$-element structure `(Ex44Elem, ex44Add, ex44Mul)` is a canonical Krasner
$(2, 4)$-hyperring. -/
instance instKrasnerMNHyperring : KrasnerMNHyperring 2 4 Ex44Elem where
  zero := 0
  neg := Neg.neg
  two_le := le_rfl
  hadd v := ex44Add (v 0) (v 1)
  hadd_nonempty v := by exact ex44Add_nonempty (v 0) (v 1)
  hadd_comm x σ := by
    ext z; simp only [Function.comp_apply, mem_ex44Add_iff]
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, σ 0 = a := ⟨σ 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, σ 1 = b := ⟨σ 1, rfl⟩
    rw [ha, hb]; rw [ha, hb] at hne
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · rfl
    · change addBool (x 1) (x 0) z = true ↔ addBool (x 0) (x 1) z = true
      rw [ex44Add_comm_bool (x 1) (x 0) z]
    · exact absurd rfl hne
  hadd_assoc x i j := by
    ext z; simp only [mem_sliceApply, mem_ex44Add_iff]
    fin_cases i <;> fin_cases j <;> dsimp only
    · rfl
    · exact ex44Add_assoc_all (x 0) (x 1) (x 2) z
    · exact (ex44Add_assoc_all (x 0) (x 1) (x 2) z).symm
    · rfl
  hadd_zero a := by
    ext z
    simp only [singlePad_apply, Fin.val_zero, Fin.val_one, one_ne_zero,
      mem_ex44Add_iff, Set.mem_singleton_iff]
    cases a <;> cases z <;> decide
  zero_mem_hadd_neg a := by
    simp only [pairPad_apply, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    change (.e0 : Ex44Elem) ∈ ex44Add a a; cases a <;> simp [ex44Add]
  neg_unique a b hab := by
    simp only [pairPad_apply, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] at hab
    change (.e0 : Ex44Elem) ∈ ex44Add a b at hab
    rw [mem_ex44Add_iff] at hab; change b = a; revert a b hab; decide
  hadd_rev a x i ha := by
    rw [mem_ex44Add_iff] at ha
    have hr := ex44Add_rev_all (x 0) (x 1) a ha
    fin_cases i <;> dsimp only
    · exact (mem_ex44Add_iff _ _ _).mpr hr.1
    · exact (mem_ex44Add_iff _ _ _).mpr hr.2
  two_le_mul := by decide
  hmul := ex44Mul
  hmul_assoc x i j := by rw [mulSliceApply_ex44Mul x i, mulSliceApply_ex44Mul x j]
  hmul_hadd a i x := by
    change (fun y ↦ ex44Mul (Function.update a i y)) '' ex44Add (x 0) (x 1) =
      ex44Add (ex44Mul (Function.update a i (x 0))) (ex44Mul (Function.update a i (x 1)))
    by_cases hother : ∀ j : Fin 4, j ≠ i → isB (a j) = true
    · have heq : ∀ y : Ex44Elem,
          ex44Mul (Function.update a i y) = if isB y = true then .e2 else .e0 := by
        intro y
        by_cases hy : isB y = true
        · simp only [hy]; refine (ex44Mul_eq_e2_iff _).mpr fun j ↦ ?_
          by_cases hji : j = i
          · subst hji; simpa using hy
          · rw [Function.update_of_ne hji]; exact hother j hji
        · simp only [hy]; refine ex44Mul_eq_e0_of_not _ fun hall ↦ hy ?_
          simpa using hall i
      simp only [heq]; exact ex44_phi_distrib (x 0) (x 1)
    · push Not at hother
      rcases hother with ⟨j, hji, hj⟩
      have heq0 : ∀ y : Ex44Elem, ex44Mul (Function.update a i y) = .e0 := fun y ↦
        ex44Mul_eq_e0_of_not _ fun hall ↦ by
          have := hall j; rw [Function.update_of_ne hji] at this; exact hj this
      simp only [heq0]
      rw [Set.Nonempty.image_const (ex44Add_nonempty (x 0) (x 1))]; rfl
  hmul_zero a i hi := by
    exact ex44Mul_eq_e0_of_not _ fun hall ↦ by
      have h := hall i; change a i = .e0 at hi; rw [hi] at h; exact Bool.false_ne_true h

/-- Scalar zero on `Ex44Elem` is `.e0`. -/
@[simp] theorem zero_eq : (0 : Ex44Elem) = .e0 := rfl

/-- Additive negation on `Ex44Elem` is the identity. -/
@[simp] theorem neg_eq (x : Ex44Elem) : -x = x := rfl

/-- Evaluation of $2$-ary hyperaddition in `Ex44Elem`. -/
@[simp] theorem hadd_eq (v : Fin 2 → Ex44Elem) :
    CanonicalMAryHypergroup.hadd v = ex44Add (v 0) (v 1) := by rfl

/-- Evaluation of $4$-ary multiplication in `Ex44Elem`. -/
@[simp] theorem hmul_eq (v : Fin 4 → Ex44Elem) :
    KrasnerMNHyperring.hmul 2 v = ex44Mul v := by rfl

/-- Left identity law for `ex44Add` at `.e0`. -/
@[simp] theorem ex44Add_e0_left (y : Ex44Elem) : ex44Add .e0 y = {y} := rfl

/-- Right identity law for `ex44Add` at `.e0`. -/
@[simp] theorem ex44Add_e0_right (x : Ex44Elem) : ex44Add x .e0 = {x} := by cases x <;> rfl

/-- `ex44Add .e1 .e1 = {.e0, .e1}` exhibits genuine multivalued hyperaddition in `Ex44Elem`. -/
theorem ex44Add_one_one : ex44Add .e1 .e1 = {.e0, .e1} := rfl

/-- `ex44Mul (fun _ ↦ .e3) = .e2` witnesses nontrivial $4$-ary multiplication in `Ex44Elem`. -/
theorem ex44Mul_three : ex44Mul (fun _ ↦ .e3) = .e2 := rfl

/-- The subset `{.e0, .e1}` is a proper nontrivial hyperideal of `Ex44Elem`. -/
theorem isHyperidealMN_ex44_pair :
    IsHyperidealMN (m := 2) (n := 4) ({.e0, .e1} : Set Ex44Elem) := by
  rw [isHyperidealMN_iff]
  refine ⟨⟨.e0, Set.mem_insert _ _⟩, fun v hv z hz ↦ ?_, fun b hb ↦ hb, fun i v hv ↦ ?_⟩
  · have h0 : v 0 = .e0 ∨ v 0 = .e1 := hv 0
    have h1 : v 1 = .e0 ∨ v 1 = .e1 := hv 1
    rw [hadd_eq, mem_ex44Add_iff] at hz
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hz <;>
      cases z <;> simp_all [addBool]
  · rw [hmul_eq]
    have hmem : v i = .e0 ∨ v i = .e1 := hv
    have hnot : ¬ ∀ k : Fin 4, isB (v k) = true := fun hall ↦ by
      have h := hall i
      rcases hmem with h0 | h0 <;> simp [h0, isB] at h
    rw [ex44Mul_eq_e0_of_not v hnot]
    exact Set.mem_insert _ _

end Ex44Elem

end Ex44Model

end Papers.arxiv_2208_14190

end

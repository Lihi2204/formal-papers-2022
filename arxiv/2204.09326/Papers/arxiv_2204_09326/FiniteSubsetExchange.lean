module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "On
   generalisations of the Aharoni–Pouzet base exchange theorem", arXiv:2204.09326,
   https://arxiv.org/abs/2204.09326, DOI: https://doi.org/10.1112/blms.12808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Papers.arxiv_2204_09326.PartitionExchange

/-!
# Simultaneous Well-Ordering and Bijective Finite-Subset Base Exchange

This module formalizes the simultaneous well-ordering corollary and bijective finite-subset
base exchange theorem of Jankó and Joó (`arXiv:2204.09326`):

1. **Simultaneous Well-Ordering of Two Bases**: for any two bases `B₀, B₁` of a finitary matroid
   `M`, there exist enumerations `e : Set.Iio (#B₀).ord ≃ B₀` and `f : Set.Iio (#B₀).ord ≃ B₁`
   aligned on `B₀ ∩ B₁` supporting both single-element and tail-segment base exchange.
2. **Bijective Finite-Subset Base Exchange**: for any two bases `B₀, B₁` of a finitary matroid `M`,
   there exist bijections `F_k : [B₀]^k ≃ [B₁]^k` for every `k : ℕ`, and hence a bijection
   `F : [B₀]^{<ℵ₀} ≃ [B₁]^{<ℵ₀}`, such that `(B₀ \ I) ∪ F I` is a base for every finite `I ⊆ B₀`.

## Main declarations

* `Papers.arxiv_2204_09326.exists_wellOrder_exchange`: simultaneous well-ordering of two bases
  of a finitary matroid with single-element and tail-segment base exchange.
* `Papers.arxiv_2204_09326.exists_card_subset_exchange_equiv`: bijection between `k`-element
  subsets of two bases of a finitary matroid preserving base exchange.
* `Papers.arxiv_2204_09326.exists_finite_subset_exchange_equiv`: bijection between all finite
  subsets of two bases of a finitary matroid preserving base exchange.

## Source correspondence

Anchored to `Base_exchange.tex`:

* `\label{cor: WellOrder}`: `exists_wellOrder_exchange`.
* `\label{thm: ExchangeAllFin}`: `exists_card_subset_exchange_equiv`,
  `exists_finite_subset_exchange_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

universe u

open Function Matroid Set
open scoped Cardinal Matroid

section OrdinalSplitHelpers

private lemma ordinal_div_le_self (a : Ordinal.{u}) {b : Ordinal.{u}} (hb : b ≠ 0) :
    a / b ≤ a := by
  have h1 : (1 : Ordinal.{u}) ≤ b := by simpa using Order.succ_le_of_lt (pos_iff_ne_zero.2 hb)
  exact Ordinal.div_le_of_le_mul (by simpa using mul_le_mul_left h1 a)

private noncomputable def ordinalSplitEquiv {o₁ o : Ordinal.{u}} (h : o₁ < o)
    (hp : Ordinal.IsPrincipal (· + ·) o) : Set.Iio o ≃ Set.Iio o₁ ⊕ Set.Iio o :=
  { toFun := fun x ↦
      if hx : x.1 < o₁ then Sum.inl ⟨x.1, Set.mem_Iio.2 hx⟩
      else Sum.inr ⟨x.1 - o₁, Set.mem_Iio.2 ((Ordinal.sub_le_self x.1 _).trans_lt x.2)⟩
    invFun := Sum.elim (fun a ↦ ⟨a.1, Set.mem_Iio.2 (a.2.trans h)⟩)
      (fun b ↦ ⟨o₁ + b.1, Set.mem_Iio.2 (hp h b.2)⟩)
    left_inv := fun x ↦ by
      dsimp only; split_ifs with hx
      · rfl
      · exact Subtype.ext (Ordinal.add_sub_cancel_of_le (not_lt.1 hx))
    right_inv := fun s ↦ by
      rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha' : a < o₁ := ha; simp [ha']
      · have hnot : ¬ o₁ + b < o₁ := not_lt.2 le_self_add
        simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]
        exact Ordinal.add_sub_cancel _ _ }

private noncomputable def finOrderIsoIio (n : ℕ) : Fin n ≃o Set.Iio (n : Ordinal.{u}) :=
  OrderIso.ofSurjective
    ⟨⟨fun k ↦ ⟨(k.1 : Ordinal.{u}), Set.mem_Iio.2 (Nat.cast_lt.2 k.2)⟩,
        fun _ _ h ↦ Fin.ext (Nat.cast_injective (congrArg Subtype.val h))⟩,
      fun {_ _} ↦ by change ((_ : ℕ) : Ordinal.{u}) ≤ _ ↔ _; exact Nat.cast_le⟩
    fun x ↦ by
      have hx : x.1 < (n : Ordinal.{u}) := x.2
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (hx.trans (Ordinal.natCast_lt_omega0 n))
      exact ⟨⟨k, Nat.cast_lt.1 (hk ▸ hx)⟩, Subtype.ext hk.symm⟩

private lemma exists_sum_equiv_strictMono_inr (κ₁ κ₂ : Cardinal.{u}) :
    ∃ φ : Set.Iio (κ₁ + κ₂).ord ≃ Set.Iio κ₁.ord ⊕ Set.Iio κ₂.ord,
      StrictMono (fun b : Set.Iio κ₂.ord ↦ φ.symm (Sum.inr b)) := by
  classical
  set κ := κ₁ + κ₂
  by_cases hκ_fin : κ < Cardinal.aleph0
  · have h₁_lt : κ₁ < Cardinal.aleph0 := (le_self_add (a := κ₁) (b := κ₂)).trans_lt hκ_fin
    have h₂_lt : κ₂ < Cardinal.aleph0 := (le_add_self (a := κ₂) (b := κ₁)).trans_lt hκ_fin
    let n₁ := κ₁.toNat; let n₂ := κ₂.toNat
    have ho₁ : κ₁.ord = (n₁ : Ordinal.{u}) := by
      rw [← Cardinal.ord_natCast, Cardinal.cast_toNat_of_lt_aleph0 h₁_lt]
    have ho₂ : κ₂.ord = (n₂ : Ordinal.{u}) := by
      rw [← Cardinal.ord_natCast, Cardinal.cast_toNat_of_lt_aleph0 h₂_lt]
    have ho : κ.ord = ((n₁ + n₂ : ℕ) : Ordinal.{u}) := by
      rw [← Cardinal.ord_natCast, Nat.cast_add, Cardinal.cast_toNat_of_lt_aleph0 h₁_lt,
        Cardinal.cast_toNat_of_lt_aleph0 h₂_lt]
    let e := (finOrderIsoIio (n₁ + n₂)).trans
      (Set.orderIsoOfEq (Set.Iio ((n₁ + n₂ : ℕ) : Ordinal.{u})) (Set.Iio κ.ord) (by rw [ho]))
    let e₁ := (finOrderIsoIio n₁).trans
      (Set.orderIsoOfEq (Set.Iio (n₁ : Ordinal.{u})) (Set.Iio κ₁.ord) (by rw [ho₁]))
    let e₂ := (finOrderIsoIio n₂).trans
      (Set.orderIsoOfEq (Set.Iio (n₂ : Ordinal.{u})) (Set.Iio κ₂.ord) (by rw [ho₂]))
    refine ⟨e.symm.toEquiv.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr e₁.toEquiv e₂.toEquiv)),
      fun a b hab ↦ e.strictMono ?_⟩
    change (Fin.natAdd n₁ (e₂.symm a)).1 < (Fin.natAdd n₁ (e₂.symm b)).1
    simpa [Fin.natAdd] using e₂.symm.strictMono hab
  · push Not at hκ_fin
    have hadd_p := Ordinal.isPrincipal_add_ord hκ_fin
    by_cases h₁ : κ₁ < κ
    · have h₂_inf : Cardinal.aleph0 ≤ κ₂ := by
        by_contra h₂lt; push Not at h₂lt
        rcases le_or_gt Cardinal.aleph0 κ₁ with h₁inf | h₁lt
        · exact h₁.not_ge (le_of_eq <| (Cardinal.add_eq_max h₁inf).trans
            (max_eq_left (h₂lt.le.trans h₁inf)))
        · exact hκ_fin.not_gt (Cardinal.add_lt_aleph0 h₁lt h₂lt)
      have h₂ : κ₂ = κ := by
        have hmax : κ = max κ₁ κ₂ := Cardinal.add_eq_max' h₂_inf
        rcases le_total κ₁ κ₂ with hle | hle
        · rw [max_eq_right hle] at hmax; exact hmax.symm
        · rw [max_eq_left hle] at hmax; exact (h₁.ne hmax.symm).elim
      let e₂ := Set.orderIsoOfEq (Set.Iio κ.ord) (Set.Iio κ₂.ord) (by rw [h₂])
      refine ⟨(ordinalSplitEquiv (Cardinal.ord_lt_ord.2 h₁) hadd_p).trans
        (Equiv.sumCongr (Equiv.refl _) e₂.toEquiv), fun _ _ hab ↦
        add_lt_add_right (show (e₂.symm _).1 < (e₂.symm _).1 from e₂.symm.strictMono hab) κ₁.ord⟩
    · have hκ₁_eq : κ₁ = κ := le_antisymm le_self_add (not_lt.1 h₁)
      by_cases h₂ : κ₂ < κ
      · let e₁ := Set.orderIsoOfEq (Set.Iio κ.ord) (Set.Iio κ₁.ord) (by rw [hκ₁_eq])
        exact ⟨((ordinalSplitEquiv (Cardinal.ord_lt_ord.2 h₂) hadd_p).trans
          (Equiv.sumComm _ _)).trans (Equiv.sumCongr e₁.toEquiv (Equiv.refl _)), fun _ _ h ↦ h⟩
      · have hκ₂_eq : κ₂ = κ := le_antisymm le_add_self (not_lt.1 h₂)
        have h2_lt_ω : (2 : Ordinal.{u}) < Ordinal.omega0.{u} := by
          simp
        have h2_lt : (2 : Ordinal.{u}) < κ.ord :=
          h2_lt_ω.trans_le (Cardinal.omega0_le_ord.2 hκ_fin)
        have h2ne : (2 : Ordinal.{u}) ≠ 0 := two_ne_zero
        have hmul2 : ∀ a : Set.Iio κ.ord, (2 : Ordinal.{u}) * a.1 < κ.ord := fun a ↦
          Ordinal.isPrincipal_mul_ord hκ_fin h2_lt a.2
        have hmul2p1 : ∀ a : Set.Iio κ.ord, (2 : Ordinal.{u}) * a.1 + 1 < κ.ord := fun a ↦
          hadd_p (hmul2 a) (one_lt_two.trans h2_lt)
        let ψ : Set.Iio κ.ord ≃ Set.Iio κ.ord ⊕ Set.Iio κ.ord :=
          { toFun := fun x ↦
              if x.1 % 2 = 0 then
                Sum.inl ⟨x.1 / 2, Set.mem_Iio.2 ((ordinal_div_le_self x.1 h2ne).trans_lt x.2)⟩
              else Sum.inr ⟨x.1 / 2, Set.mem_Iio.2 ((ordinal_div_le_self x.1 h2ne).trans_lt x.2)⟩
            invFun := Sum.elim (fun a ↦ ⟨2 * a.1, Set.mem_Iio.2 (hmul2 a)⟩)
              (fun b ↦ ⟨2 * b.1 + 1, Set.mem_Iio.2 (hmul2p1 b)⟩)
            left_inv := fun ⟨x, _⟩ ↦ by
              dsimp only; split_ifs with hmod
              · apply Subtype.ext; have h := Ordinal.div_add_mod x 2; rwa [hmod, add_zero] at h
              · apply Subtype.ext
                have hlt : x % 2 < (2 : Ordinal.{u}) := Ordinal.mod_lt x h2ne
                obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (hlt.trans h2_lt_ω)
                have hm2 : m < 2 := Nat.cast_lt.1 (hm.symm.trans_lt (hlt.trans_eq (by simp)))
                have hm0 : m ≠ 0 := fun h0 ↦ hmod (by simp [hm, h0])
                have hmod1 : x % 2 = 1 := by
                  have hm1 : m = 1 := by omega
                  simp [hm, hm1]
                have h := Ordinal.div_add_mod x 2; rwa [hmod1] at h
            right_inv := fun s ↦ by
              rcases s with ⟨a, _⟩ | ⟨b, _⟩
              · have hdiv : ((2 : Ordinal.{u}) * a) / 2 = a := by
                  have h := Ordinal.mul_add_div a h2ne 0
                  rwa [add_zero, Ordinal.div_eq_zero_of_lt two_pos, add_zero] at h
                have hmod : ((2 : Ordinal.{u}) * a) % 2 = 0 := by
                  have h := Ordinal.div_add_mod ((2 : Ordinal.{u}) * a) 2
                  rw [hdiv] at h; exact add_left_cancel (h.trans (add_zero _).symm)
                simp [hmod, hdiv]
              · have hdiv : ((2 : Ordinal.{u}) * b + 1) / 2 = b := by
                  rw [Ordinal.mul_add_div b h2ne 1, Ordinal.div_eq_zero_of_lt one_lt_two, add_zero]
                have hmod : ((2 : Ordinal.{u}) * b + 1) % 2 = 1 := by
                  have h := Ordinal.div_add_mod ((2 : Ordinal.{u}) * b + 1) 2
                  rw [hdiv] at h; exact add_left_cancel h
                simp [hmod, hdiv] }
        let e₁ := Set.orderIsoOfEq (Set.Iio κ.ord) (Set.Iio κ₁.ord) (by rw [hκ₁_eq])
        let e₂ := Set.orderIsoOfEq (Set.Iio κ.ord) (Set.Iio κ₂.ord) (by rw [hκ₂_eq])
        refine ⟨ψ.trans (Equiv.sumCongr e₁.toEquiv e₂.toEquiv), fun a b hab ↦ ?_⟩
        have h1 := add_lt_add_right one_lt_two ((2 : Ordinal.{u}) * (e₂.symm a).1)
        have h2 : (2 : Ordinal.{u}) * (e₂.symm a).1 + 2 =
            (2 : Ordinal.{u}) * ((e₂.symm a).1 + 1) := by rw [mul_add, mul_one]
        have h3 : (2 : Ordinal.{u}) * ((e₂.symm a).1 + 1) ≤ (2 : Ordinal.{u}) * (e₂.symm b).1 := by
          gcongr; exact Order.succ_le_of_lt (e₂.symm.strictMono hab)
        exact ((h1.trans_eq h2).trans_le h3).trans (lt_add_of_pos_right _ zero_lt_one)


end OrdinalSplitHelpers

section WellOrderExchange

private lemma exists_wellOrder_exchange_disjoint {α : Type u} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (hdisj : Disjoint B₀ B₁) :
    ∃ (e : Set.Iio (#B₀).ord ≃ B₀) (f : Set.Iio (#B₀).ord ≃ B₁),
      (∀ i, M.IsBase ((B₀ \ {(e i : α)}) ∪ {(f i : α)})) ∧
      (∀ i, M.IsBase ((B₀ \ (fun j ↦ (e j : α)) '' Set.Ici i) ∪
        (fun j ↦ (f j : α)) '' Set.Ici i)) := by
  classical
  let e₀ : Set.Iio (#B₀).ord ≃ B₀ := Ordinal.ToType.mk.toEquiv.trans
    (Classical.choice (Cardinal.eq.1 (by rw [Cardinal.mk_toType, Cardinal.card_ord])))
  let X : Set.Iio (#B₀).ord → Set α := fun i ↦ {(e₀ i : α)}
  have hX_disj : Pairwise (Disjoint on X) := fun _ _ hij ↦
    disjoint_singleton.2 fun h ↦ hij (e₀.injective (Subtype.ext h))
  have hX_U : (⋃ i, X i) = B₀ := by
    ext x; simp only [mem_iUnion, X, mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₀ i).2, fun hx ↦ ⟨e₀.symm ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨Y, σ, hY_disj, hY_U, hsingle, htail, _⟩ :=
    exists_partition_exchange_ordinal hB₀ hB₁ hX_disj hX_U (fun _ ↦ finite_singleton _)
  have hY_sub : ∀ i, Y i ⊆ B₁ := fun i ↦ hY_U ▸ subset_iUnion Y i
  have hY_sing : ∀ i, ∃ y : α, Y i = {y} := fun i ↦ by
    have h1 : B₀ \ ((B₀ \ X (σ i)) ∪ Y i) = {(e₀ (σ i) : α)} := by
      ext x; simp only [X, mem_sdiff, mem_union, mem_singleton_iff]; constructor
      · rintro ⟨hxB₀, hnot⟩; by_contra hne; exact hnot (Or.inl ⟨hxB₀, hne⟩)
      · rintro rfl; refine ⟨(e₀ (σ i)).2, fun h ↦ h.elim (fun h' ↦ h'.2 rfl) fun hY ↦ ?_⟩
        exact disjoint_left.1 hdisj (e₀ (σ i)).2 (hY_sub i hY)
    have h2 : ((B₀ \ X (σ i)) ∪ Y i) \ B₀ = Y i := by
      ext x; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hxB₀⟩ ↦ h.elim (fun h' ↦ (hxB₀ h'.1).elim) id,
        fun hxY ↦ ⟨Or.inr hxY, disjoint_right.1 hdisj (hY_sub i hxY)⟩⟩
    have hcard_eq : (Y i).encard = 1 := by
      have h := (hsingle i).encard_sdiff_comm hB₀; rwa [h2, h1, encard_singleton] at h
    exact encard_eq_one.1 hcard_eq
  let e : Set.Iio (#B₀).ord ≃ B₀ := σ.trans e₀
  let fval : Set.Iio (#B₀).ord → α := fun i ↦ Classical.choose (hY_sing i)
  have hY_eq : ∀ i, Y i = {fval i} := fun i ↦ Classical.choose_spec (hY_sing i)
  let f : Set.Iio (#B₀).ord ≃ B₁ :=
    Equiv.ofBijective (fun i ↦ ⟨fval i, hY_sub i (hY_eq i ▸ mem_singleton _)⟩)
      ⟨fun i j hEq ↦ by
        have hv : fval i = fval j := congrArg Subtype.val hEq
        by_contra hne
        exact disjoint_left.1 (hY_disj hne) (hY_eq i ▸ mem_singleton _)
          (hY_eq j ▸ hv ▸ mem_singleton _),
       fun ⟨y, hy⟩ ↦ by
        rw [← hY_U] at hy; obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
        rw [hY_eq i, mem_singleton_iff] at hyi; exact ⟨i, Subtype.ext hyi.symm⟩⟩
  refine ⟨e, f, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := hsingle i; rwa [show X (σ i) = {(e i : α)} from rfl, hY_eq i] at h
  · have hX_img : (⋃ j ≥ i, X (σ j)) = (fun j ↦ (e j : α)) '' Set.Ici i := by
      ext x; simp only [mem_iUnion, mem_image, mem_Ici, X, mem_singleton_iff]
      exact ⟨fun ⟨j, hji, hx⟩ ↦ ⟨j, hji, hx.symm⟩, fun ⟨j, hji, hx⟩ ↦ ⟨j, hji, hx.symm⟩⟩
    have hY_img : (⋃ j ≥ i, Y j) = (fun j ↦ (f j : α)) '' Set.Ici i := by
      ext x; simp only [mem_iUnion, mem_image, mem_Ici, hY_eq, mem_singleton_iff]
      exact ⟨fun ⟨j, hji, hx⟩ ↦ ⟨j, hji, hx.symm⟩, fun ⟨j, hji, hx⟩ ↦ ⟨j, hji, hx.symm⟩⟩
    have h := htail i; rwa [hX_img, hY_img] at h

/-- **Simultaneous Well-Ordering of Two Bases**: for any two bases `B₀, B₁` of a finitary matroid
`M`, there exist enumerations `e : Set.Iio (#B₀).ord ≃ B₀` and `f : Set.Iio (#B₀).ord ≃ B₁` that
agree on `B₀ ∩ B₁` (so `(e i : α) = (f j : α) → i = j`) and satisfy both single-element exchange
`M.IsBase ((B₀ \ {e i}) ∪ {f i})` and tail-segment exchange
`M.IsBase ((B₀ \ e '' Set.Ici i) ∪ f '' Set.Ici i)` for every `i : Set.Iio (#B₀).ord`. -/
theorem exists_wellOrder_exchange {α : Type u} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) :
    ∃ (e : Set.Iio (#B₀).ord ≃ B₀) (f : Set.Iio (#B₀).ord ≃ B₁),
      (∀ i j, (e i : α) = (f j : α) → i = j) ∧
      (∀ i, M.IsBase ((B₀ \ {(e i : α)}) ∪ {(f i : α)})) ∧
      (∀ i, M.IsBase ((B₀ \ (fun j ↦ (e j : α)) '' Set.Ici i) ∪
        (fun j ↦ (f j : α)) '' Set.Ici i)) := by
  classical
  let C : Set α := B₀ ∩ B₁; let B₀' : Set α := B₀ \ B₁; let B₁' : Set α := B₁ \ B₀
  have hC_ind : M.Indep C := hB₀.indep.subset inter_subset_left
  have hB₀'_base : (M ／ C).IsBase B₀' := hC_ind.contract_isBase_iff.2
    ⟨by rwa [show B₀' ∪ C = B₀ by
          ext x; simp only [B₀', C, mem_union, mem_sdiff, mem_inter_iff]; tauto],
      disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.2⟩
  have hB₁'_base : (M ／ C).IsBase B₁' := hC_ind.contract_isBase_iff.2
    ⟨by rwa [show B₁' ∪ C = B₁ by
          ext x; simp only [B₁', C, mem_union, mem_sdiff, mem_inter_iff]; tauto],
      disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.1⟩
  obtain ⟨e', f', hsingle', htail'⟩ := exists_wellOrder_exchange_disjoint hB₀'_base hB₁'_base
    (disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.1)
  let c : Set.Iio (#C).ord ≃ C := Ordinal.ToType.mk.toEquiv.trans
    (Classical.choice (Cardinal.eq.1 (by rw [Cardinal.mk_toType, Cardinal.card_ord])))
  have hB₀_card : #C + #B₀' = #B₀ := by
    have hdj : Disjoint C B₀' := disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
    have hU : C ∪ B₀' = B₀ := by
      ext x; simp only [C, B₀', mem_union, mem_inter_iff, mem_sdiff]; tauto
    rw [← Cardinal.mk_union_of_disjoint hdj, hU]
  obtain ⟨φ₀, hmono₀⟩ := exists_sum_equiv_strictMono_inr #C #B₀'
  let e_ord := Set.orderIsoOfEq (Set.Iio (#B₀).ord) (Set.Iio (#C + #B₀').ord) (by rw [hB₀_card])
  let φ : Set.Iio (#B₀).ord ≃ Set.Iio (#C).ord ⊕ Set.Iio (#B₀').ord := e_ord.toEquiv.trans φ₀
  let g : Set.Iio (#B₀').ord → Set.Iio (#B₀).ord := fun b ↦ φ.symm (Sum.inr b)
  have hg_mono : StrictMono g := fun _ _ hab ↦ e_ord.symm.strictMono (hmono₀ hab)
  let eC_sum : C ⊕ B₀' ≃ B₀ :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      invFun := fun x ↦ if hx : x.1 ∈ B₁ then Sum.inl ⟨x.1, x.2, hx⟩ else Sum.inr ⟨x.1, x.2, hx⟩
      left_inv := fun s ↦ by rcases s with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
      right_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl }
  let fC_sum : C ⊕ B₁' ≃ B₁ :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.2⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      invFun := fun x ↦ if hx : x.1 ∈ B₀ then Sum.inl ⟨x.1, hx, x.2⟩ else Sum.inr ⟨x.1, x.2, hx⟩
      left_inv := fun s ↦ by rcases s with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> simp [h]
      right_inv := fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl }
  let e : Set.Iio (#B₀).ord ≃ B₀ := φ.trans ((Equiv.sumCongr c e').trans eC_sum)
  let f : Set.Iio (#B₀).ord ≃ B₁ := φ.trans ((Equiv.sumCongr c f').trans fC_sum)
  have he_inl : ∀ {i a}, φ i = Sum.inl a → (e i : α) = (c a : α) := fun h ↦ by simp [e, eC_sum, h]
  have hf_inl : ∀ {i a}, φ i = Sum.inl a → (f i : α) = (c a : α) := fun h ↦ by simp [f, fC_sum, h]
  have he_inr : ∀ {i b}, φ i = Sum.inr b → (e i : α) = (e' b : α) := fun h ↦ by simp [e, eC_sum, h]
  have hf_inr : ∀ {i b}, φ i = Sum.inr b → (f i : α) = (f' b : α) := fun h ↦ by simp [f, fC_sum, h]
  refine ⟨e, f, ?_, ?_, ?_⟩
  · intro i j hEq; cases hi : φ i with
    | inl a => cases hj : φ j with
      | inl a' =>
        rw [he_inl hi, hf_inl hj] at hEq
        exact φ.injective (by rw [hi, hj, c.injective (Subtype.ext hEq)])
      | inr b' => rw [he_inl hi, hf_inr hj] at hEq; exact ((f' b').2.2 (hEq ▸ (c a).2.1)).elim
    | inr b => cases hj : φ j with
      | inl a' => rw [he_inr hi, hf_inl hj] at hEq; exact ((e' b).2.2 (hEq.symm ▸ (c a').2.2)).elim
      | inr b' => rw [he_inr hi, hf_inr hj] at hEq; exact ((e' b).2.2 (hEq.symm ▸ (f' b').2.1)).elim
  · intro i; cases hi : φ i with
    | inl a =>
      rw [he_inl hi, hf_inl hi, sdiff_union_of_subset (singleton_subset_iff.2 (c a).2.1)]; exact hB₀
    | inr b =>
      have hbase := (hC_ind.contract_isBase_iff.1 (hsingle' b)).1
      have heq : ((B₀' \ {(e' b : α)}) ∪ {(f' b : α)}) ∪ C = (B₀ \ {(e i : α)}) ∪ {(f i : α)} := by
        rw [he_inr hi, hf_inr hi]; ext x
        simp only [B₀', C, mem_union, mem_sdiff, mem_singleton_iff, mem_inter_iff]
        have hne : x = (e' b : α) → x ∉ B₁ := fun hx ↦ hx ▸ (e' b).2.2
        tauto
      rwa [heq] at hbase
  · intro i; let S : Set (Set.Iio (#B₀').ord) := {b | i ≤ g b}
    by_cases hS : S.Nonempty
    · let b₀ := wellFounded_lt.min S hS
      have hb₀_mem : i ≤ g b₀ := wellFounded_lt.min_mem S hS
      have hb₀_iff : ∀ b : Set.Iio (#B₀').ord, b₀ ≤ b ↔ i ≤ g b := fun b ↦
        ⟨fun hle ↦ hb₀_mem.trans (hg_mono.monotone hle),
          fun hib ↦ le_of_not_gt (wellFounded_lt.not_lt_min S hib)⟩
      have hbase := (hC_ind.contract_isBase_iff.1 (htail' b₀)).1
      have heq : ((B₀' \ (fun b ↦ (e' b : α)) '' Set.Ici b₀) ∪
          (fun b ↦ (f' b : α)) '' Set.Ici b₀) ∪ C =
          (B₀ \ (fun j ↦ (e j : α)) '' Set.Ici i) ∪ (fun j ↦ (f j : α)) '' Set.Ici i := by
        ext x; simp only [B₀', C, mem_union, mem_sdiff, mem_image, mem_Ici, mem_inter_iff]
        constructor
        · rintro ((⟨⟨hxB₀, hxB₁⟩, hnot⟩ | ⟨b, hb, rfl⟩) | ⟨hxB₀, hxB₁⟩)
          · refine Or.inl ⟨hxB₀, fun ⟨j, hji, hxj⟩ ↦ ?_⟩
            cases hj : φ j with
            | inl a => rw [he_inl hj] at hxj; exact hxB₁ (hxj ▸ (c a).2.2)
            | inr b =>
              rw [he_inr hj] at hxj
              exact hnot ⟨b, (hb₀_iff b).2 ((φ.injective (by simp [g, hj]) : j = g b) ▸ hji), hxj⟩
          · exact Or.inr ⟨g b, (hb₀_iff b).1 hb, hf_inr (by simp [g])⟩
          · let j := φ.symm (Sum.inl (c.symm ⟨x, hxB₀, hxB₁⟩))
            have hφj : φ j = Sum.inl (c.symm ⟨x, hxB₀, hxB₁⟩) := by simp [j]
            by_cases hji : i ≤ j
            · exact Or.inr ⟨j, hji, by rw [hf_inl hφj]; simp⟩
            · refine Or.inl ⟨hxB₀, fun ⟨j', hj'i, hxj'⟩ ↦ hji ?_⟩
              have hej : (e j : α) = x := by rw [he_inl hφj]; simp
              exact (e.injective (Subtype.ext (hxj'.trans hej.symm))) ▸ hj'i
        · rintro (⟨hxB₀, hnot⟩ | ⟨j, hji, hxj⟩)
          · by_cases hxB₁ : x ∈ B₁
            · exact Or.inr ⟨hxB₀, hxB₁⟩
            · exact Or.inl (Or.inl ⟨⟨hxB₀, hxB₁⟩, fun ⟨b, hb, hxb⟩ ↦
                hnot ⟨g b, (hb₀_iff b).1 hb, (he_inr (by simp [g])).trans hxb⟩⟩)
          · cases hj : φ j with
            | inl a => rw [hf_inl hj] at hxj; exact Or.inr (hxj ▸ (c a).2)
            | inr b =>
              rw [hf_inr hj] at hxj
              exact Or.inl (Or.inr ⟨b, (hb₀_iff b).2
                ((φ.injective (by simp [g, hj]) : j = g b) ▸ hji), hxj⟩)
      rwa [heq] at hbase
    · have hEq : (B₀ \ (fun j ↦ (e j : α)) '' Set.Ici i) ∪
          (fun j ↦ (f j : α)) '' Set.Ici i = B₀ := by
        ext x; simp only [mem_union, mem_sdiff, mem_image, mem_Ici]; constructor
        · rintro (⟨hxB₀, _⟩ | ⟨j, hji, hxj⟩)
          · exact hxB₀
          · cases hj : φ j with
            | inl a => rw [hf_inl hj] at hxj; exact hxj ▸ (c a).2.1
            | inr b => exact (hS ⟨b, show i ≤ g b from
                (φ.injective (by simp [g, hj]) : j = g b) ▸ hji⟩).elim
        · intro hxB₀; by_cases hmem : ∃ j, i ≤ j ∧ (e j : α) = x
          · obtain ⟨j, hji, hxj⟩ := hmem; cases hj : φ j with
            | inl a => exact Or.inr ⟨j, hji, by rw [hf_inl hj, ← he_inl hj, hxj]⟩
            | inr b => exact (hS ⟨b, show i ≤ g b from
                (φ.injective (by simp [g, hj]) : j = g b) ▸ hji⟩).elim
          · exact Or.inl ⟨hxB₀, hmem⟩
      rwa [hEq]

end WellOrderExchange

section FiniteSubsetExchange

private noncomputable def cardSuccSigmaEquiv {α ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    {B : Set α} (g : ι ≃ B) (k : ℕ) :
    {I : Set α // I ⊆ B ∧ I.Finite ∧ I.ncard = k + 1} ≃
      Σ a : ι,
        {I' : Set α // I' ⊆ (fun j ↦ (g j : α)) '' Set.Ioi a ∧ I'.Finite ∧ I'.ncard = k} := by
  classical
  have hg_inj : Injective (fun j : ι ↦ (g j : α)) := fun _ _ h ↦ g.injective (Subtype.ext h)
  have hS_ne : ∀ I : {I : Set α // I ⊆ B ∧ I.Finite ∧ I.ncard = k + 1},
      ({j : ι | (g j : α) ∈ I.1}).Nonempty := fun I ↦ by
    have hpos : 0 < I.1.ncard := by rw [I.2.2.2]; exact Nat.succ_pos k
    obtain ⟨x, hx⟩ := (Set.ncard_pos I.2.2.1).1 hpos
    exact ⟨g.symm ⟨x, I.2.1 hx⟩, by simpa using hx⟩
  have hnot_mem : ∀ (a : ι) (I' : Set α),
      I' ⊆ (fun j ↦ (g j : α)) '' Set.Ioi a → (g a : α) ∉ I' := fun a I' hsub hmem ↦ by
    obtain ⟨j, hj, hEq⟩ := hsub hmem; exact hj.ne' (hg_inj hEq)
  refine
    { toFun := fun I ↦
        let S : Set ι := {j : ι | (g j : α) ∈ I.1}
        let a : ι := wellFounded_lt.min S (hS_ne I)
        have ha_mem : (g a : α) ∈ I.1 := wellFounded_lt.min_mem S (hS_ne I)
        have hsub : I.1 \ {(g a : α)} ⊆ (fun j ↦ (g j : α)) '' Set.Ioi a := by
          intro x ⟨hxI, hxne⟩
          let j := g.symm ⟨x, I.2.1 hxI⟩; have hj_eq : (g j : α) = x := by simp [j]
          have hjS : j ∈ S := by simpa [S, hj_eq] using hxI
          have hale : a ≤ j := le_of_not_gt (wellFounded_lt.not_lt_min S hjS)
          exact ⟨j, lt_of_le_of_ne hale fun h ↦ hxne (mem_singleton_iff.2 (by rw [← hj_eq, ← h])),
            hj_eq⟩
        have hcard : (I.1 \ {(g a : α)}).ncard = k := by
          have := Set.ncard_sdiff_singleton_add_one ha_mem I.2.2.1; omega
        ⟨a, ⟨I.1 \ {(g a : α)}, hsub, I.2.2.1.subset sdiff_subset, hcard⟩⟩
      invFun := fun ⟨a, I'⟩ ↦
        ⟨insert (g a : α) I'.1,
          insert_subset (g a).2 (I'.2.1.trans fun _ ⟨j, _, hEq⟩ ↦ hEq ▸ (g j).2),
          I'.2.2.1.insert _, by
            rw [Set.ncard_insert_of_notMem (hnot_mem a I'.1 I'.2.1) I'.2.2.1, I'.2.2.2]⟩
      left_inv := fun I ↦ Subtype.ext <| by
        dsimp only; rw [Set.insert_sdiff_singleton]
        exact Set.insert_eq_of_mem (wellFounded_lt.min_mem {j : ι | (g j : α) ∈ I.1} (hS_ne I))
      right_inv := fun ⟨a, I'⟩ ↦ by
        let I_ins : {I : Set α // I ⊆ B ∧ I.Finite ∧ I.ncard = k + 1} :=
          ⟨insert (g a : α) I'.1,
            insert_subset (g a).2 (I'.2.1.trans fun _ ⟨j, _, h⟩ ↦ h ▸ (g j).2),
            I'.2.2.1.insert _, by rw [Set.ncard_insert_of_notMem (hnot_mem a I'.1 I'.2.1) I'.2.2.1,
              I'.2.2.2]⟩
        let S : Set ι := {j : ι | (g j : α) ∈ I_ins.1}
        have hmin_eq : wellFounded_lt.min S (hS_ne I_ins) = a := by
          refine le_antisymm (le_of_not_gt (wellFounded_lt.not_lt_min S (mem_insert _ _))) ?_
          rcases mem_insert_iff.1 (wellFounded_lt.min_mem S (hS_ne I_ins)) with hEq | hmem'
          · exact (hg_inj hEq).ge
          · obtain ⟨j, hj, hEq⟩ := I'.2.1 hmem'; exact (hg_inj hEq).symm ▸ hj.le
        have hpred : ∀ s : Set α, (s ⊆ (fun j ↦ (g j : α)) '' Set.Ioi
              (wellFounded_lt.min S (hS_ne I_ins)) ∧ s.Finite ∧ s.ncard = k) ↔
            (s ⊆ (fun j ↦ (g j : α)) '' Set.Ioi a ∧ s.Finite ∧ s.ncard = k) :=
          fun _ ↦ by rw [hmin_eq]
        refine Sigma.ext hmin_eq ((Subtype.heq_iff_coe_eq hpred).2 ?_)
        change insert (g a : α) I'.1 \ {(g (wellFounded_lt.min S (hS_ne I_ins)) : α)} = I'.1
        rw [hmin_eq]; exact Set.insert_sdiff_self_of_notMem (hnot_mem a I'.1 I'.2.1) }

private noncomputable def finiteSubsetSigmaEquiv {α : Type*} (B : Set α) :
    {I : Set α // I ⊆ B ∧ I.Finite} ≃
      Σ k : ℕ, {I : Set α // I ⊆ B ∧ I.Finite ∧ I.ncard = k} where
  toFun I := ⟨I.1.ncard, ⟨I.1, I.2.1, I.2.2, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨_, ⟨_, _, _, rfl⟩⟩; rfl

/-- **Fixed-Cardinality Finite-Subset Base Exchange**: for any two bases `B₀, B₁` of a finitary
matroid `M` and any `k : ℕ`, there exists a bijection between `k`-element subsets of `B₀` and
`k`-element subsets of `B₁` such that `(B₀ \ I) ∪ F I` is a base of `M` for every `k`-element
subset `I ⊆ B₀`. -/
theorem exists_card_subset_exchange_equiv {α : Type u} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) (k : ℕ) :
    ∃ F : {I : Set α // I ⊆ B₀ ∧ I.Finite ∧ I.ncard = k} ≃
        {J : Set α // J ⊆ B₁ ∧ J.Finite ∧ J.ncard = k},
      ∀ I, M.IsBase ((B₀ \ I.1) ∪ (F I).1) := by
  induction k generalizing M B₀ B₁ with
  | zero =>
    refine ⟨{ toFun := fun _ ↦ ⟨∅, empty_subset _, finite_empty, ncard_empty _⟩
              invFun := fun _ ↦ ⟨∅, empty_subset _, finite_empty, ncard_empty _⟩
              left_inv := fun I ↦ Subtype.ext ((Set.ncard_eq_zero I.2.2.1).1 I.2.2.2).symm
              right_inv := fun J ↦ Subtype.ext ((Set.ncard_eq_zero J.2.2.1).1 J.2.2.2).symm },
      fun I ↦ by simpa [(Set.ncard_eq_zero I.2.2.1).1 I.2.2.2] using hB₀⟩
  | succ k ih =>
    obtain ⟨e, f, halign, hsingle, htail⟩ := exists_wellOrder_exchange hB₀ hB₁
    let ι := Set.Iio (#B₀).ord
    let P : ι → Set α := fun a ↦ (fun j ↦ (e j : α)) '' Set.Iio a
    let C : ι → Set α := fun a ↦ insert (f a : α) (P a)
    let B₀_gt : ι → Set α := fun a ↦ (fun j ↦ (e j : α)) '' Set.Ioi a
    let B₁_gt : ι → Set α := fun a ↦ (fun j ↦ (f j : α)) '' Set.Ioi a
    have hC_B₀_eq : ∀ a : ι, C a ∪ B₀_gt a = (B₀ \ {(e a : α)}) ∪ {(f a : α)} := fun a ↦ by
      ext x; simp only [C, P, B₀_gt, mem_union, mem_insert_iff, mem_image, mem_Iio, mem_Ioi,
        mem_sdiff, mem_singleton_iff]; constructor
      · rintro ((rfl | ⟨j, hja, rfl⟩) | ⟨j, hja, rfl⟩)
        · exact Or.inr rfl
        · exact Or.inl ⟨(e j).2, fun h ↦ hja.ne (e.injective (Subtype.ext h))⟩
        · exact Or.inl ⟨(e j).2, fun h ↦ hja.ne' (e.injective (Subtype.ext h))⟩
      · rintro (⟨hxB₀, hxne⟩ | rfl)
        · let j := e.symm ⟨x, hxB₀⟩; have hj_eq : (e j : α) = x := by simp [j]
          rcases lt_trichotomy j a with hlt | rfl | hgt
          · exact Or.inl (Or.inr ⟨j, hlt, hj_eq⟩)
          · exact (hxne hj_eq.symm).elim
          · exact Or.inr ⟨j, hgt, hj_eq⟩
        · exact Or.inl (Or.inl rfl)
    have hC_B₀_disj : ∀ a : ι, Disjoint (B₀_gt a) (C a) := fun a ↦ disjoint_left.2 fun _ h₁ h₂ ↦ by
      rcases h₁ with ⟨j, hja, rfl⟩; rcases h₂ with hEq | ⟨j', hj'a, hEq⟩
      · exact hja.ne' (halign j a hEq)
      · exact (hj'a.trans hja).ne (e.injective (Subtype.ext hEq))
    have hC_B₁_eq : ∀ a : ι, C a ∪ B₁_gt a =
        (B₀ \ (fun j ↦ (e j : α)) '' Set.Ici a) ∪ (fun j ↦ (f j : α)) '' Set.Ici a := fun a ↦ by
      ext x; simp only [C, P, B₁_gt, mem_union, mem_insert_iff, mem_image, mem_Iio, mem_Ioi,
        mem_Ici, mem_sdiff]; constructor
      · rintro ((rfl | ⟨j, hja, rfl⟩) | ⟨j, hja, rfl⟩)
        · exact Or.inr ⟨a, le_rfl, rfl⟩
        · exact Or.inl ⟨(e j).2, fun ⟨j', hj'a, hEq⟩ ↦
            (hja.trans_le hj'a).ne (e.injective (Subtype.ext hEq.symm))⟩
        · exact Or.inr ⟨j, hja.le, rfl⟩
      · rintro (⟨hxB₀, hnot⟩ | ⟨j, hja, rfl⟩)
        · let j := e.symm ⟨x, hxB₀⟩; have hj_eq : (e j : α) = x := by simp [j]
          exact Or.inl (Or.inr ⟨j, lt_of_not_ge fun hge ↦ hnot ⟨j, hge, hj_eq⟩, hj_eq⟩)
        · rcases eq_or_lt_of_le hja with rfl | hlt
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨j, hlt, rfl⟩
    have hC_B₁_disj : ∀ a : ι, Disjoint (B₁_gt a) (C a) := fun a ↦ disjoint_left.2 fun _ h₁ h₂ ↦ by
      rcases h₁ with ⟨j, hja, rfl⟩; rcases h₂ with hEq | ⟨j', hj'a, hEq⟩
      · exact hja.ne' (f.injective (Subtype.ext hEq))
      · exact (hj'a.trans hja).ne (halign j' j hEq)
    have hC_ind : ∀ a : ι, M.Indep (C a) := fun a ↦
      (hsingle a).indep.subset ((hC_B₀_eq a) ▸ subset_union_left)
    have hstep : ∀ a : ι,
        ∃ G : {I' : Set α // I' ⊆ B₀_gt a ∧ I'.Finite ∧ I'.ncard = k} ≃
            {J' : Set α // J' ⊆ B₁_gt a ∧ J'.Finite ∧ J'.ncard = k},
          ∀ I', (M ／ C a).IsBase ((B₀_gt a \ I'.1) ∪ (G I').1) := fun a ↦
      ih ((hC_ind a).contract_isBase_iff.2 ⟨by rw [union_comm, hC_B₀_eq]; exact hsingle a,
        hC_B₀_disj a⟩) ((hC_ind a).contract_isBase_iff.2
        ⟨by rw [union_comm, hC_B₁_eq]; exact htail a, hC_B₁_disj a⟩)
    let G := fun a ↦ Classical.choose (hstep a)
    let F := (cardSuccSigmaEquiv e k).trans
      ((Equiv.sigmaCongrRight G).trans (cardSuccSigmaEquiv f k).symm)
    refine ⟨F, fun I ↦ ?_⟩
    cases hp : cardSuccSigmaEquiv e k I with
    | mk a I' =>
      have hI_val : I.1 = insert (e a : α) I'.1 :=
        congrArg Subtype.val ((cardSuccSigmaEquiv e k).symm_apply_apply I ▸ congrArg
          (cardSuccSigmaEquiv e k).symm hp.symm).symm
      have hFI_val : (F I).1 = insert (f a : α) (G a I').1 := by
        simp only [F, Equiv.trans_apply, hp, Equiv.sigmaCongrRight_apply]; rfl
      have hbase := ((hC_ind a).contract_isBase_iff.1 (Classical.choose_spec (hstep a) I')).1
      have heq : ((B₀_gt a \ I'.1) ∪ (G a I').1) ∪ C a = (B₀ \ I.1) ∪ (F I).1 := by
        rw [hI_val, hFI_val]; ext x
        simp only [C, P, B₀_gt, mem_union, mem_sdiff, mem_insert_iff, mem_image, mem_Iio, mem_Ioi]
        constructor
        · rintro ((⟨⟨j, hja, rfl⟩, hxI'⟩ | hxG) | (rfl | ⟨j, hja, rfl⟩))
          · exact Or.inl ⟨(e j).2, fun h ↦
              h.elim (fun h' ↦ hja.ne' (e.injective (Subtype.ext h'))) hxI'⟩
          · exact Or.inr (Or.inr hxG)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨(e j).2, fun h ↦ h.elim (fun h' ↦ hja.ne (e.injective (Subtype.ext h')))
              fun hxI' ↦ let ⟨_, hj'a, hEq⟩ := I'.2.1 hxI'
                (hja.trans hj'a).ne (e.injective (Subtype.ext hEq.symm))⟩
        · rintro (⟨hxB₀, hnot⟩ | (rfl | hxG))
          · let j := e.symm ⟨x, hxB₀⟩; have hj_eq : (e j : α) = x := by simp [j]
            rcases lt_trichotomy j a with hlt | rfl | hgt
            · exact Or.inr (Or.inr ⟨j, hlt, hj_eq⟩)
            · exact (hnot (Or.inl hj_eq.symm)).elim
            · exact Or.inl (Or.inl ⟨⟨j, hgt, hj_eq⟩, fun hxI' ↦ hnot (Or.inr hxI')⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr hxG)
      rwa [heq] at hbase

/-- **Bijective Finite-Subset Base Exchange**: for any two bases `B₀, B₁` of a finitary matroid
`M`, there exists a bijection `F` between all finite subsets of `B₀` and all finite subsets of `B₁`
such that `(B₀ \ I) ∪ F I` is a base of `M` for every finite subset `I ⊆ B₀`. -/
theorem exists_finite_subset_exchange_equiv {α : Type u} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁) :
    ∃ F : {I : Set α // I ⊆ B₀ ∧ I.Finite} ≃ {J : Set α // J ⊆ B₁ ∧ J.Finite},
      ∀ I, M.IsBase ((B₀ \ I.1) ∪ (F I).1) := by
  classical
  exact ⟨(finiteSubsetSigmaEquiv B₀).trans
    ((Equiv.sigmaCongrRight fun k ↦ Classical.choose (exists_card_subset_exchange_equiv hB₀ hB₁ k))
      |>.trans (finiteSubsetSigmaEquiv B₁).symm),
    fun I ↦ Classical.choose_spec (exists_card_subset_exchange_equiv hB₀ hB₁ I.1.ncard)
      ⟨I.1, I.2.1, I.2.2, rfl⟩⟩

end FiniteSubsetExchange

end Papers.arxiv_2204_09326

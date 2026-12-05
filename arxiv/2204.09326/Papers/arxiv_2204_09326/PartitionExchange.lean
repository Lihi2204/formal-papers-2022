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

import Mathlib.SetTheory.Cardinal.Ordinal
import Papers.arxiv_2204_09326.CountablePartitionExchange
import Papers.arxiv_2204_09326.SubmodelChain

/-!
# Infinite Greene–Magnanti Partition Base Exchange

This module formalizes the uncountable case and full cardinal-indexed statement of the sequential
finite-piece partition base exchange theorem together with the arbitrary-index-type infinite
Greene–Magnanti partition base exchange theorem of Jankó and Joó (`arXiv:2204.09326`).

## Main declarations

* `Papers.arxiv_2204_09326.exists_partition_exchange_ordinal`: cardinal-indexed sequential
  partition base exchange in finitary matroids, with `σ = Equiv.refl _` when `κ ≤ ℵ₀`.
* `Papers.arxiv_2204_09326.exists_partition_exchange_ordinal_reindexed`: reindexed
  cardinal-indexed variant with single-piece exchange `(B₀ \ X i) ∪ Y i` and tail exchange
  `(B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y (σ j)`.
* `Papers.arxiv_2204_09326.exists_partition_exchange`: arbitrary-index-type infinite
  Greene–Magnanti partition base exchange for finite pieces.

## Source correspondence

Anchored to `Base_exchange.tex`:

* `\label{thm: GreeneMagnantiIntro}`: `exists_partition_exchange`.
* `\label{thm: GreeneMagnanti}`: `exists_partition_exchange_ordinal`,
  `exists_partition_exchange_ordinal_reindexed`.

## Formalization Notes

In `Base_exchange.tex:491`, the
single-piece exchange set is printed as `(B₀ \ X_i) ∪ Y_i` alongside the permuted tail condition
`(B₀ \ ⋃_{i ≤ j < κ} X_{σ(j)}) ∪ ⋃_{i ≤ j < κ} Y_j`, omitting `σ` on `X_i`. That literal
mixed-indexing combination fails at `κ = ℵ₁` on an uncountable finitary matroid with disjoint bases
of cardinality `#B₀ = κ` and nonempty finite partition pieces (proved in
`Papers.arxiv_2204_09326.not_greeneMagnanti_unpermuted_single` in `Counterexample.lean`), whereas
the paper's proof at lines 568–574 establishes `(B₀ \ X_{σ(i)}) ∪ Y_i` alongside the tail condition.
Both this proof-consistent form (`exists_partition_exchange_ordinal`) and its `σ⁻¹`-reindexing
(`exists_partition_exchange_ordinal_reindexed`) are formalized here; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

universe u v

open Function Matroid Set
open scoped Cardinal Matroid

section UncountableHelpers

private lemma mk_compl_eq_of_lt {β : Type*} (hinf : Cardinal.aleph0 ≤ #β)
    {A : Set β} (hA : #A < #β) : #(Aᶜ : Set β) = #β := by
  refine le_antisymm (Cardinal.mk_subtype_le _) ?_
  by_contra hlt; push Not at hlt
  have hle : #β ≤ #A + #(Aᶜ : Set β) := by
    have : #(A ∪ Aᶜ : Set β) = #β := by rw [union_compl_self, Cardinal.mk_univ]
    exact this ▸ Cardinal.mk_union_le A Aᶜ
  exact hle.not_gt (Cardinal.add_lt_of_lt hinf hA hlt)

private noncomputable def permOfComplEquiv {β : Type*} (S T : Set β)
    (e₁ : S ≃ T) (e₂ : (Sᶜ : Set β) ≃ (Tᶜ : Set β)) : Equiv.Perm β := by
  classical
  exact (Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl T))

private lemma permOfComplEquiv_of_mem {β : Type*} {S T : Set β}
    (e₁ : S ≃ T) (e₂ : (Sᶜ : Set β) ≃ (Tᶜ : Set β)) {x : β} (hx : x ∈ S) :
    permOfComplEquiv S T e₁ e₂ x = (e₁ ⟨x, hx⟩).1 := by
  classical
  simp [permOfComplEquiv, Equiv.Set.sumCompl_symm_apply_of_mem hx]

private lemma permOfComplEquiv_of_notMem {β : Type*} {S T : Set β}
    (e₁ : S ≃ T) (e₂ : (Sᶜ : Set β) ≃ (Tᶜ : Set β)) {x : β} (hx : x ∉ S) :
    permOfComplEquiv S T e₁ e₂ x = (e₂ ⟨x, hx⟩).1 := by
  classical
  simp [permOfComplEquiv, Equiv.Set.sumCompl_symm_apply_of_notMem hx]

private lemma sdiff_step_union_eq {α : Type*} {A C B X Y : Set α}
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hX : X ⊆ C \ A) :
    (((C \ A) \ X) ∪ Y) ∪ A ∪ (B \ C) = (B \ X) ∪ Y := by
  ext x; simp only [mem_union, mem_sdiff]
  have h1 := @hAC x; have h2 := @hCB x; have h3 : x ∈ X → x ∈ C ∧ x ∉ A := @hX x; tauto

private lemma sdiff_step_tail_union_eq {α : Type*} {A C B X₁ Y₁ R : Set α}
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hX₁ : X₁ ⊆ C \ A) :
    (((C \ A) \ X₁) ∪ Y₁) ∪ A ∪ R = (B \ (X₁ ∪ (B \ C))) ∪ (Y₁ ∪ R) := by
  ext x; simp only [mem_union, mem_sdiff]
  have h1 := @hAC x; have h2 := @hCB x; have h3 : x ∈ X₁ → x ∈ C ∧ x ∉ A := @hX₁ x; tauto

private lemma iUnion_ge_eq_empty {α : Type*} {o₁ o₂ : Ordinal.{u}} {F : Set.Iio o₂ → Set α}
    {i : Set.Iio o₂} (hi : o₁ ≤ i.1) (hF : ∀ j : Set.Iio o₂, o₁ ≤ j.1 → F j = ∅) :
    (⋃ j ≥ i, F j) = ∅ := by
  ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
  intro j hji hx; rw [hF j (hi.trans hji)] at hx; exact hx

private lemma iUnion_ge_of_lt {α : Type*} {o₁ o₂ : Ordinal.{u}} (ho : o₁ < o₂)
    {F : Set.Iio o₂ → Set α} {G : Set.Iio o₁ → Set α} {i : Set.Iio o₂} (hi : i.1 < o₁)
    (hF_lt : ∀ (j : Set.Iio o₂) (hj : j.1 < o₁), F j = G ⟨j.1, hj⟩)
    (hF_ge : ∀ j : Set.Iio o₂, o₁ ≤ j.1 → F j = ∅) :
    (⋃ j ≥ i, F j) = ⋃ b ≥ (⟨i.1, hi⟩ : Set.Iio o₁), G b := by
  ext x; simp only [mem_iUnion]; constructor
  · rintro ⟨j, hji, hxj⟩; by_cases hj : j.1 < o₁
    · rw [hF_lt j hj] at hxj; exact ⟨⟨j.1, hj⟩, hji, hxj⟩
    · rw [hF_ge j (not_lt.1 hj)] at hxj; exact hxj.elim
  · rintro ⟨b, hbi, hxb⟩
    have hb : b.1 < o₁ := Set.mem_Iio.1 b.2
    refine ⟨⟨b.1, Set.mem_Iio.2 (hb.trans ho)⟩, hbi, ?_⟩
    rw [hF_lt _ hb]; exact hxb

private lemma pairwise_disjoint_dite_empty {α ι : Type*} {p : ι → Prop} [DecidablePred p]
    {F : ∀ i, p i → Set α}
    (hF : ∀ i hi j hj, i ≠ j → Disjoint (F i hi) (F j hj)) :
    Pairwise (Disjoint on fun i ↦ if hi : p i then F i hi else ∅) := fun i j hij ↦ by
  change Disjoint (if hi : p i then F i hi else ∅) (if hj : p j then F j hj else ∅)
  split_ifs with hi hj
  · exact hF i hi j hj hij
  · exact disjoint_empty _
  · exact empty_disjoint _
  · exact empty_disjoint _

private lemma exists_nonempty_index_equiv {α : Type u} {ι : Type v} {B₀ : Set α}
    {X : ι → Set α} (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀) :
    ∃ (ν : Cardinal.{u}) (e : Set.Iio ν.ord ≃ {i : ι | (X i).Nonempty}),
      ν ≤ #B₀ ∧ (⋃ j : Set.Iio ν.ord, X (e j).1) = B₀ := by
  classical
  let N₀ : Set ι := {i | (X i).Nonempty}
  let f : N₀ → α := fun i ↦ i.2.some
  have hf_inj : Injective f := fun i₁ i₂ hEq ↦ Subtype.ext <| by
    by_contra hne
    exact disjoint_left.1 (hX_disj hne) i₁.2.some_mem
      (by rw [show i₁.2.some = i₂.2.some from hEq]; exact i₂.2.some_mem)
  let R : Set α := Set.range f
  have hR_sub : R ⊆ B₀ := by rintro _ ⟨i, rfl⟩; exact hX_union ▸ mem_iUnion.2 ⟨i.1, i.2.some_mem⟩
  let e : Set.Iio (#R).ord ≃ N₀ := (Ordinal.ToType.mk.toEquiv.trans
    (Classical.choice (Cardinal.eq.1 (by rw [Cardinal.mk_toType, Cardinal.card_ord])))).trans
    (Equiv.ofInjective f hf_inj).symm
  refine ⟨#R, e, Cardinal.mk_le_mk_of_subset hR_sub, ?_⟩
  rw [← hX_union]; ext x; simp only [mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨(e j).1, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm ⟨i, ⟨x, hi⟩⟩,
    by rwa [congrArg Subtype.val (e.apply_symm_apply ⟨i, ⟨x, hi⟩⟩)]⟩⟩

private lemma ordinal_div_le_self (a : Ordinal.{u}) {b : Ordinal.{u}} (hb : b ≠ 0) :
    a / b ≤ a := by
  have h1 : (1 : Ordinal.{u}) ≤ b := by simpa using Order.succ_le_of_lt (pos_iff_ne_zero.2 hb)
  exact Ordinal.div_le_of_le_mul (by simpa using mul_le_mul_left h1 a)

private noncomputable def omegaMulAddEquiv {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 < μ) :
    Set.Iio μ.ord × ℕ ≃ Set.Iio μ.ord := by
  classical
  have hω_lt : Ordinal.omega0.{u} < μ.ord := Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.2 hμ
  have hmul_lt : ∀ α < μ.ord, ∀ n : ℕ, Ordinal.omega0.{u} * α + (n : Ordinal.{u}) < μ.ord :=
    fun α hα n ↦ Ordinal.isPrincipal_add_ord hμ.le
      (Ordinal.isPrincipal_mul_ord hμ.le hω_lt hα) ((Ordinal.natCast_lt_omega0 n).trans hω_lt)
  refine
    { toFun := fun p ↦
        ⟨Ordinal.omega0.{u} * p.1.1 + (p.2 : Ordinal.{u}),
          Set.mem_Iio.2 (hmul_lt p.1.1 (Set.mem_Iio.1 p.1.2) p.2)⟩
      invFun := fun β ↦
        ⟨⟨β.1 / Ordinal.omega0.{u},
            Set.mem_Iio.2 ((ordinal_div_le_self β.1 Ordinal.omega0_ne_zero).trans_lt
              (Set.mem_Iio.1 β.2))⟩,
          Classical.choose (Ordinal.lt_omega0.1 (Ordinal.mod_lt β.1 Ordinal.omega0_ne_zero))⟩
      left_inv := fun ⟨⟨α, hα⟩, n⟩ ↦ ?_
      right_inv := fun ⟨β, hβ⟩ ↦ ?_ }
  · have hdiv : (Ordinal.omega0.{u} * α + (n : Ordinal.{u})) / Ordinal.omega0.{u} = α := by
      rw [Ordinal.mul_add_div α Ordinal.omega0_ne_zero,
        Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero]
    have hmod : (Ordinal.omega0.{u} * α + (n : Ordinal.{u})) % Ordinal.omega0.{u} =
        (n : Ordinal.{u}) := by
      have h := Ordinal.div_add_mod (Ordinal.omega0.{u} * α + (n : Ordinal.{u})) Ordinal.omega0.{u}
      rw [hdiv] at h; exact add_left_cancel h
    exact Prod.ext (Subtype.ext hdiv) (Nat.cast_injective
      ((Classical.choose_spec (Ordinal.lt_omega0.1 (Ordinal.mod_lt
        (Ordinal.omega0.{u} * α + (n : Ordinal.{u})) Ordinal.omega0_ne_zero))).symm.trans hmod))
  · apply Subtype.ext
    change Ordinal.omega0.{u} * (β / Ordinal.omega0.{u}) +
        ((Classical.choose (Ordinal.lt_omega0.1 (Ordinal.mod_lt β Ordinal.omega0_ne_zero)) : ℕ) :
          Ordinal.{u}) = β
    rw [← Classical.choose_spec (Ordinal.lt_omega0.1 (Ordinal.mod_lt β Ordinal.omega0_ne_zero)),
      Ordinal.div_add_mod]

private lemma omega_mul_add_le_iff {α₁ α₂ : Ordinal.{u}} {n₁ n₂ : ℕ} :
    Ordinal.omega0.{u} * α₁ + (n₁ : Ordinal.{u}) ≤
      Ordinal.omega0.{u} * α₂ + (n₂ : Ordinal.{u}) ↔
      α₁ < α₂ ∨ (α₁ = α₂ ∧ n₁ ≤ n₂) := by
  have hlt_step : ∀ {a b : Ordinal.{u}} (m₁ m₂ : ℕ), a < b →
      Ordinal.omega0.{u} * a + (m₁ : Ordinal.{u}) <
        Ordinal.omega0.{u} * b + (m₂ : Ordinal.{u}) := fun {a b} m₁ _ hab ↦ by
    have h1 := add_lt_add_right (Ordinal.natCast_lt_omega0 m₁) (Ordinal.omega0.{u} * a)
    have h2 : Ordinal.omega0.{u} * a + Ordinal.omega0.{u} = Ordinal.omega0.{u} * (a + 1) := by
      rw [mul_add, mul_one]
    have h3 : Ordinal.omega0.{u} * (a + 1) ≤ Ordinal.omega0.{u} * b := by
      gcongr; exact Order.succ_le_of_lt hab
    exact (h1.trans_eq h2).trans_le (h3.trans le_self_add)
  constructor
  · intro hle; rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact Or.inl hlt
    · have hcast : (n₁ : Ordinal.{u}) ≤ (n₂ : Ordinal.{u}) := (add_le_add_iff_left _).1 hle
      exact Or.inr ⟨rfl, Nat.cast_le.1 hcast⟩
    · exact (hlt_step n₂ n₁ hgt).not_ge hle |>.elim
  · rintro (hlt | ⟨rfl, hn⟩)
    · exact (hlt_step n₁ n₂ hlt).le
    · gcongr

private lemma chain_sdiff_partition {α : Type*} {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {F : Ordinal.{u} → Set α} {B : Set α}
    (h0 : F 0 = ∅) (hU : (⋃ γ : Set.Iio o, F γ) = B)
    (hsucc : ∀ γ < o, F γ ⊆ F (Order.succ γ))
    (hlim : ∀ γ < o, Order.IsSuccLimit γ → F γ = ⋃ β : Set.Iio γ, F β) :
    Pairwise (Disjoint on fun β : Set.Iio o ↦ F (Order.succ β.1) \ F β.1) ∧
      (∀ γ < o, B \ F γ = ⋃ β : Set.Iio o, ⋃ (_ : γ ≤ β.1), (F (Order.succ β.1) \ F β.1)) ∧
      (⋃ β : Set.Iio o, F (Order.succ β.1) \ F β.1) = B := by
  have hmono : ∀ ⦃β γ : Ordinal.{u}⦄, β ≤ γ → γ < o → F β ⊆ F γ :=
    submodel_chain_mono hsucc hlim
  have hdisj : Pairwise (Disjoint on fun β : Set.Iio o ↦ F (Order.succ β.1) \ F β.1) := by
    intro β₁ β₂ hne
    change Disjoint (F (Order.succ β₁.1) \ F β₁.1) (F (Order.succ β₂.1) \ F β₂.1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact disjoint_left.2 fun _ hx₁ hx₂ ↦ hx₂.2 (hmono (Order.succ_le_of_lt hlt) β₂.2 hx₁.1)
    · exact disjoint_right.2 fun _ hx₂ hx₁ ↦ hx₁.2 (hmono (Order.succ_le_of_lt hgt) β₁.2 hx₂.1)
  have hmem_step : ∀ γ, γ < o → ∀ x ∈ F γ, ∃ β < γ, x ∈ F (Order.succ β) \ F β := by
    intro γ; refine Ordinal.limitRecOn γ ?_ ?_ ?_
    · intro _ _ hx; rw [h0] at hx; exact hx.elim
    · intro δ ih hδo x hx
      have hδlt : δ < o := (Order.lt_succ δ).trans (by rwa [Order.succ_eq_add_one])
      by_cases hxδ : x ∈ F δ
      · obtain ⟨β, hβδ, hxβ⟩ := ih hδlt x hxδ; exact ⟨β, hβδ.trans (Order.lt_succ δ), hxβ⟩
      · exact ⟨δ, Order.lt_succ δ, by rwa [Order.succ_eq_add_one], hxδ⟩
    · intro δ hlimδ ih hδo x hx
      rw [hlim δ hδo hlimδ] at hx; obtain ⟨⟨β, hβδ⟩, hxβ⟩ := mem_iUnion.1 hx
      obtain ⟨η, hηβ, hxη⟩ := ih β hβδ (hβδ.trans hδo) x hxβ
      exact ⟨η, hηβ.trans hβδ, hxη⟩
  have hU_step : (⋃ β : Set.Iio o, F (Order.succ β.1) \ F β.1) = B := by
    refine subset_antisymm (iUnion_subset fun β ↦ sdiff_subset.trans
      (hU ▸ subset_iUnion (fun γ : Set.Iio o ↦ F γ) ⟨Order.succ β.1, ho.succ_lt β.2⟩)) ?_
    intro x hxB; rw [← hU] at hxB; obtain ⟨⟨γ, hγ⟩, hxγ⟩ := mem_iUnion.1 hxB
    obtain ⟨β, hβγ, hxβ⟩ := hmem_step γ hγ x hxγ
    exact mem_iUnion.2 ⟨⟨β, hβγ.trans hγ⟩, hxβ⟩
  have hB_diff : ∀ γ < o,
      B \ F γ = ⋃ β : Set.Iio o, ⋃ (_ : γ ≤ β.1), (F (Order.succ β.1) \ F β.1) := by
    intro γ hγ; ext x; constructor
    · rintro ⟨hxB, hxγ⟩; rw [← hU_step] at hxB; obtain ⟨β, hxβ⟩ := mem_iUnion.1 hxB
      refine mem_iUnion.2 ⟨β, mem_iUnion.2 ⟨?_, hxβ⟩⟩
      by_contra hlt; push Not at hlt; exact hxγ (hmono (Order.succ_le_of_lt hlt) hγ hxβ.1)
    · intro hx; obtain ⟨β, hx⟩ := mem_iUnion.1 hx; obtain ⟨hγβ, hxβ⟩ := mem_iUnion.1 hx
      exact ⟨hU_step ▸ mem_iUnion.2 ⟨β, hxβ⟩, fun hxγ ↦ hxβ.2 (hmono hγβ β.2 hxγ)⟩
  exact ⟨hdisj, hB_diff, hU_step⟩

end UncountableHelpers

section CardinalPartitionExchange

private lemma exists_uncountable_block_decomp {α : Type u} {B₀ : Set α}
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) (hμ_le : #B₀ ≤ κ)
    {X : Set.Iio κ.ord → Set α} (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_fin : ∀ i, (X i).Finite)
    {B0_step : Set.Iio (#B₀).ord → Set α}
    (hB0_step_disj : Pairwise (Disjoint on B0_step))
    (hB0_step_card : ∀ γ, #(B0_step γ) = Cardinal.aleph0)
    (hB0_step_U : (⋃ γ, B0_step γ) = B₀)
    (halign : ∀ i, (X i).Nonempty → ∃ γ, X i ⊆ B0_step γ) :
    ∃ I_block : Set.Iio (#B₀).ord → Set (Set.Iio κ.ord),
      Nonempty ({j : Set.Iio κ.ord | (#B₀).ord ≤ j.1} ≃
        ((⋃ γ, I_block γ)ᶜ : Set (Set.Iio κ.ord))) ∧
      Pairwise (Disjoint on I_block) ∧
      (∀ γ, (⋃ i ∈ I_block γ, X i) = B0_step γ) ∧
      (∀ γ, #(I_block γ) = Cardinal.aleph0.{u + 1}) ∧
      (∀ i, i ∉ ⋃ γ, I_block γ → X i = ∅) := by
  classical
  let N₀ : Set (Set.Iio κ.ord) := {i | (X i).Nonempty}
  let I_ne : Set.Iio (#B₀).ord → Set (Set.Iio κ.ord) :=
    fun γ ↦ {i | (X i).Nonempty ∧ X i ⊆ B0_step γ}
  have hI_ne_disj : Pairwise (Disjoint on I_ne) := fun γ₁ γ₂ hne ↦ by
    change Disjoint (I_ne γ₁) (I_ne γ₂)
    exact disjoint_left.2 fun _ hi₁ hi₂ ↦ by
      obtain ⟨x, hx⟩ := hi₁.1; exact disjoint_left.1 (hB0_step_disj hne) (hi₁.2 hx) (hi₂.2 hx)
  have hI_ne_U : ∀ γ, (⋃ i ∈ I_ne γ, X i) = B0_step γ := fun γ ↦ by
    refine subset_antisymm (iUnion₂_subset fun _ hi ↦ hi.2) fun x hx ↦ ?_
    have hxB₀ : x ∈ B₀ := hB0_step_U ▸ mem_iUnion.2 ⟨γ, hx⟩
    rw [← hX_union] at hxB₀; obtain ⟨i, hxi⟩ := mem_iUnion.1 hxB₀
    obtain ⟨γ', hsub⟩ := halign i ⟨x, hxi⟩
    have hEq : γ' = γ := by
      by_contra hne; exact disjoint_left.1 (hB0_step_disj hne) (hsub hxi) hx
    exact mem_iUnion₂.2 ⟨i, ⟨⟨x, hxi⟩, hEq ▸ hsub⟩, hxi⟩
  have hI_ne_card : ∀ γ, #(I_ne γ) = Cardinal.aleph0.{u + 1} := fun γ ↦ by
    refine le_antisymm ?_ ?_
    · let f : I_ne γ → ULift.{u + 1} (B0_step γ) := fun i ↦ ⟨⟨i.2.1.some, i.2.2 i.2.1.some_mem⟩⟩
      have hf : Injective f := fun i₁ i₂ hEq ↦ Subtype.ext <| by
        have hv : i₁.2.1.some = i₂.2.1.some := congrArg (fun p ↦ p.down.1) hEq
        by_contra hne; exact disjoint_left.1 (hX_disj hne) i₁.2.1.some_mem (hv ▸ i₂.2.1.some_mem)
      calc #(I_ne γ) ≤ #(ULift.{u + 1} (B0_step γ)) := Cardinal.mk_le_of_injective hf
        _ = Cardinal.lift.{u + 1} #(B0_step γ) := Cardinal.mk_uLift _
        _ = Cardinal.lift.{u + 1} Cardinal.aleph0.{u} := by rw [hB0_step_card γ]
        _ = Cardinal.aleph0.{u + 1} := Cardinal.lift_aleph0.{u + 1, u}
    · by_contra hlt; push Not at hlt
      have hB_fin : (B0_step γ).Finite := by
        rw [← hI_ne_U γ]; exact (Cardinal.lt_aleph0_iff_set_finite.1 hlt).biUnion fun i _ ↦ hX_fin i
      exact (Cardinal.lt_aleph0_iff_set_finite.2 hB_fin).ne (hB0_step_card γ)
  have hIio_card : ∀ c : Cardinal.{u}, #(Set.Iio c.ord) = Cardinal.lift.{u + 1} c := fun c ↦ by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  rcases eq_or_lt_of_le hμ_le with hEq | hlt
  · have hE_le : #(N₀ᶜ : Set (Set.Iio κ.ord)) ≤ #(Set.Iio (#B₀).ord) :=
      (Cardinal.mk_subtype_le _).trans_eq (by rw [hEq])
    obtain ⟨injE⟩ := (Cardinal.le_def _ _).1 hE_le
    let I_block : Set.Iio (#B₀).ord → Set (Set.Iio κ.ord) :=
      fun γ ↦ I_ne γ ∪ {i | ∃ hi : i ∈ N₀ᶜ, injE ⟨i, hi⟩ = γ}
    have hU_all : (⋃ γ, I_block γ) = univ := by
      ext i; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hi : i ∈ N₀
      · obtain ⟨γ, hsub⟩ := halign i hi; exact ⟨γ, Or.inl ⟨hi, hsub⟩⟩
      · exact ⟨injE ⟨i, hi⟩, Or.inr ⟨hi, rfl⟩⟩
    have htail_empty : {j : Set.Iio κ.ord | (#B₀).ord ≤ j.1} = ∅ := by
      ext j; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; exact hEq ▸ j.2
    have hcompl_empty : ((⋃ γ, I_block γ)ᶜ : Set (Set.Iio κ.ord)) = ∅ := by rw [hU_all, compl_univ]
    refine ⟨I_block, ⟨(Set.equivOfEq htail_empty).trans (Set.equivOfEq hcompl_empty).symm⟩,
      ?_, ?_, ?_, fun i hi ↦ (hi (hU_all ▸ mem_univ i)).elim⟩
    · intro γ₁ γ₂ hne; change Disjoint (I_block γ₁) (I_block γ₂)
      refine disjoint_left.2 fun _ hi₁ hi₂ ↦ ?_
      rcases hi₁ with hi₁ | ⟨hni₁, hEq₁⟩
      · rcases hi₂ with hi₂ | ⟨hni₂, _⟩
        · exact disjoint_left.1 (hI_ne_disj hne) hi₁ hi₂
        · exact hni₂ hi₁.1
      · rcases hi₂ with hi₂ | ⟨_, hEq₂⟩
        · exact hni₁ hi₂.1
        · exact hne (hEq₁.symm.trans hEq₂)
    · intro γ; rw [← hI_ne_U γ]
      refine subset_antisymm (iUnion₂_subset fun _ hi ↦ hi.elim subset_biUnion_of_mem
        fun ⟨hni, _⟩ ↦ by rw [not_nonempty_iff_eq_empty.1 hni]; exact empty_subset _)
        (iUnion₂_subset fun _ hi ↦ subset_biUnion_of_mem (Or.inl hi))
    · intro γ
      refine le_antisymm ?_ ((hI_ne_card γ) ▸ Cardinal.mk_le_mk_of_subset subset_union_left)
      have hsub_le : #{i : Set.Iio κ.ord | ∃ hi : i ∈ N₀ᶜ, injE ⟨i, hi⟩ = γ} ≤ 1 :=
        Cardinal.le_one_iff_subsingleton.2 ⟨fun a b ↦ Subtype.ext <|
          let ⟨_, hEa⟩ := a.2; let ⟨_, hEb⟩ := b.2
          congrArg (Subtype.val : (N₀ᶜ : Set (Set.Iio κ.ord)) → _)
            (injE.injective (hEa.trans hEb.symm))⟩
      calc #(I_block γ) ≤ #(I_ne γ) + _ := Cardinal.mk_union_le _ _
        _ ≤ Cardinal.aleph0.{u + 1} + 1 := by rw [hI_ne_card γ]; gcongr
        _ = Cardinal.aleph0.{u + 1} := by simp
  · have hU_N₀ : (⋃ γ, I_ne γ) = N₀ := by
      ext i; simp only [mem_iUnion]
      exact ⟨fun ⟨_, hi⟩ ↦ hi.1, fun hi ↦ let ⟨γ, hsub⟩ := halign i hi; ⟨γ, hi, hsub⟩⟩
    have hκ_inf : Cardinal.aleph0.{u + 1} ≤ #(Set.Iio κ.ord) := by
      rw [hIio_card κ, ← Cardinal.lift_aleph0.{u + 1, u}]; exact Cardinal.lift_le.2 hκ.le
    have hN₀_lt : #N₀ < #(Set.Iio κ.ord) := by
      let f : N₀ → ULift.{u + 1} B₀ :=
        fun i ↦ ⟨⟨i.2.some, hX_union ▸ mem_iUnion.2 ⟨i.1, i.2.some_mem⟩⟩⟩
      have hf : Injective f := fun i₁ i₂ hEq ↦ Subtype.ext <| by
        have hv : i₁.2.some = i₂.2.some := congrArg (fun p ↦ p.down.1) hEq
        by_contra hne; exact disjoint_left.1 (hX_disj hne) i₁.2.some_mem (hv ▸ i₂.2.some_mem)
      calc #N₀ ≤ #(ULift.{u + 1} B₀) := Cardinal.mk_le_of_injective hf
        _ = Cardinal.lift.{u + 1} #B₀ := Cardinal.mk_uLift _
        _ < Cardinal.lift.{u + 1} κ := Cardinal.lift_lt.2 hlt
        _ = #(Set.Iio κ.ord) := (hIio_card κ).symm
    have hhead_lt : #{j : Set.Iio κ.ord | j.1 < (#B₀).ord} < #(Set.Iio κ.ord) := by
      let e : {j : Set.Iio κ.ord | j.1 < (#B₀).ord} ≃ Set.Iio (#B₀).ord :=
        { toFun := fun j ↦ ⟨j.1.1, j.2⟩
          invFun := fun a ↦ ⟨⟨a.1, a.2.trans_le (Cardinal.ord_le_ord.2 hμ_le)⟩, a.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Cardinal.mk_congr e, hIio_card #B₀, hIio_card κ]; exact Cardinal.lift_lt.2 hlt
    have htail_eq :
        {j : Set.Iio κ.ord | (#B₀).ord ≤ j.1} = ({j : Set.Iio κ.ord | j.1 < (#B₀).ord})ᶜ := by
      ext j; simp [not_lt]
    have hcard_eq : #{j : Set.Iio κ.ord | (#B₀).ord ≤ j.1} =
        #((⋃ γ, I_ne γ)ᶜ : Set (Set.Iio κ.ord)) := by
      rw [htail_eq, hU_N₀, mk_compl_eq_of_lt hκ_inf hhead_lt, mk_compl_eq_of_lt hκ_inf hN₀_lt]
    refine ⟨I_ne, Cardinal.eq.1 hcard_eq, hI_ne_disj, hI_ne_U, hI_ne_card,
      fun i hi ↦ ?_⟩
    rw [hU_N₀] at hi; exact not_nonempty_iff_eq_empty.1 hi

private lemma tail_iUnion_eq_of_omegaMulAdd {α : Type*} {κ μ : Cardinal.{u}}
    (hμ : Cardinal.aleph0 < μ)
    {e_head : ({j : Set.Iio κ.ord | j.1 < μ.ord} : Set (Set.Iio κ.ord)) ≃ Set.Iio μ.ord × ℕ}
    (he_head : ∀ j hj, (e_head ⟨j, hj⟩) = (omegaMulAddEquiv hμ).symm ⟨j.1, hj⟩)
    (F : Set.Iio κ.ord → Set α) (F_blk : Set.Iio μ.ord → ℕ → Set α)
    (F_step : Set.Iio μ.ord → Set α) (R : Set α)
    (i : Set.Iio κ.ord) (hi : i.1 < μ.ord)
    (hF_lt : ∀ j (hj : j.1 < μ.ord), F j = F_blk (e_head ⟨j, hj⟩).1 (e_head ⟨j, hj⟩).2)
    (hF_ge : ∀ j, μ.ord ≤ j.1 → F j = ∅) (hF_U : ∀ γ, (⋃ m, F_blk γ m) = F_step γ)
    (hR : R = ⋃ η : Set.Iio μ.ord, ⋃ (_ : Order.succ (e_head ⟨i, hi⟩).1.1 ≤ η.1), F_step η) :
    (⋃ j ≥ i, F j) = (⋃ m ≥ (e_head ⟨i, hi⟩).2, F_blk (e_head ⟨i, hi⟩).1 m) ∪ R := by
  let γ := (e_head ⟨i, hi⟩).1; let n := (e_head ⟨i, hi⟩).2
  have hge_iff : ∀ j : Set.Iio κ.ord, ∀ hj : j.1 < μ.ord,
      i ≤ j ↔ γ.1 < (e_head ⟨j, hj⟩).1.1 ∨
        (γ.1 = (e_head ⟨j, hj⟩).1.1 ∧ n ≤ (e_head ⟨j, hj⟩).2) := fun j hj ↦ by
    have hi_v := (congrArg Subtype.val ((omegaMulAddEquiv hμ).apply_symm_apply ⟨i.1, hi⟩)).symm
    have hj_v := (congrArg Subtype.val ((omegaMulAddEquiv hμ).apply_symm_apply ⟨j.1, hj⟩)).symm
    rw [← he_head i hi] at hi_v; rw [← he_head j hj] at hj_v
    change i.1 ≤ j.1 ↔ _; rw [hi_v, hj_v]; exact omega_mul_add_le_iff
  have hsymm_eq : ∀ δ m, e_head ⟨(e_head.symm (δ, m)).1, (e_head.symm (δ, m)).2⟩ = (δ, m) :=
    fun δ m ↦ e_head.apply_symm_apply (δ, m)
  rw [hR]; ext x; simp only [mem_iUnion, mem_union]; constructor
  · rintro ⟨j, hji, hxj⟩
    by_cases hj : j.1 < μ.ord
    · rw [hF_lt j hj] at hxj
      rcases (hge_iff j hj).1 hji with hlt | ⟨hEq, hmn⟩
      · exact Or.inr ⟨(e_head ⟨j, hj⟩).1, Order.succ_le_of_lt hlt, hF_U _ ▸ mem_iUnion.2 ⟨_, hxj⟩⟩
      · have hγ_eq : (e_head ⟨j, hj⟩).1 = γ := Subtype.ext hEq.symm
        rw [hγ_eq] at hxj; exact Or.inl ⟨(e_head ⟨j, hj⟩).2, hmn, hxj⟩
    · rw [hF_ge j (not_lt.1 hj)] at hxj; exact hxj.elim
  · rintro (⟨m, hmn, hxm⟩ | ⟨η, hη, hxη⟩)
    · let j := e_head.symm (γ, m)
      have hj_le : i ≤ j.1 := (hge_iff j.1 j.2).2 (Or.inr ⟨by simp [j, hsymm_eq],
        by simpa [j, hsymm_eq] using hmn⟩)
      refine ⟨j.1, hj_le, ?_⟩
      rw [hF_lt j.1 j.2]; simpa [j, hsymm_eq] using hxm
    · rw [← hF_U η] at hxη; obtain ⟨m, hxm⟩ := mem_iUnion.1 hxη
      let j := e_head.symm (η, m)
      have hj_le : i ≤ j.1 := (hge_iff j.1 j.2).2
        (Or.inl (by simpa [j, hsymm_eq] using (Order.lt_succ γ.1).trans_le hη))
      refine ⟨j.1, hj_le, ?_⟩
      rw [hF_lt j.1 j.2]; simpa [j, hsymm_eq] using hxm

private lemma exists_partition_exchange_uncountable {α : Type u} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) (hμ : Cardinal.aleph0 < #B₀)
    {X : Set.Iio κ.ord → Set α}
    (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_fin : ∀ i, (X i).Finite) :
    ∃ (Y : Set.Iio κ.ord → Set α) (σ : Equiv.Perm (Set.Iio κ.ord)),
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
      (∀ i, M.IsBase ((B₀ \ X (σ i)) ∪ Y i)) ∧
      (∀ i, M.IsBase ((B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y j)) := by
  classical
  have hμ_le : #B₀ ≤ κ := by
    have hB₀_eq : B₀ = ⋃ t : κ.ord.ToType, X (Ordinal.ToType.toOrd t) := by
      rw [← hX_union]; exact (Ordinal.ToType.mk.symm.surjective.iUnion_comp X).symm
    have hsup : (⨆ t : κ.ord.ToType, #(X (Ordinal.ToType.toOrd t))) ≤ Cardinal.aleph0 :=
      ciSup_le' fun _ ↦ Cardinal.le_aleph0_iff_set_countable.2 (hX_fin _).countable
    calc #B₀ ≤ #(κ.ord.ToType) * ⨆ t : κ.ord.ToType, #(X (Ordinal.ToType.toOrd t)) := by
          rw [hB₀_eq]; exact Cardinal.mk_iUnion_le _
      _ ≤ #(κ.ord.ToType) * Cardinal.aleph0 := mul_le_mul_right hsup _
      _ = κ * Cardinal.aleph0 := by rw [Cardinal.mk_toType, Cardinal.card_ord]
      _ = κ := (Cardinal.mul_eq_max hκ.le le_rfl).trans (max_eq_left hκ.le)
  have hord_le : (#B₀).ord ≤ κ.ord := Cardinal.ord_le_ord.2 hμ_le
  have hμ_lim : Order.IsSuccLimit (#B₀).ord := Cardinal.isSuccLimit_ord hμ.le
  obtain ⟨B0, B1, hB0_0, hB1_0, hB0_U, hB1_U, hB0_succ, hB1_succ, hB0_lim, hB1_lim,
      hcl, hnosplit⟩ :=
    exists_submodel_chain (fun _ hC ↦ hC.finite.countable) hB₀ hB₁ hμ hX_disj hX_union
      (fun i ↦ (hX_fin i).countable)
  have hB0_sub : ∀ γ < (#B₀).ord, B0 γ ⊆ B₀ := fun γ hγ ↦
    hB0_U ▸ subset_iUnion (fun δ : Set.Iio (#B₀).ord ↦ B0 δ) ⟨γ, hγ⟩
  have hB1_sub : ∀ γ < (#B₀).ord, B1 γ ⊆ B₁ := fun γ hγ ↦
    hB1_U ▸ subset_iUnion (fun δ : Set.Iio (#B₀).ord ↦ B1 δ) ⟨γ, hγ⟩
  let B0_step : Set.Iio (#B₀).ord → Set α := fun γ ↦ B0 (Order.succ γ.1) \ B0 γ.1
  let B1_step : Set.Iio (#B₀).ord → Set α := fun γ ↦ B1 (Order.succ γ.1) \ B1 γ.1
  obtain ⟨hB0_step_disj, hB0_tail, hB0_step_U⟩ :=
    chain_sdiff_partition hμ_lim hB0_0 hB0_U (fun γ hγ ↦ (hB0_succ γ hγ).1) hB0_lim
  obtain ⟨hB1_step_disj, hB1_tail, hB1_step_U⟩ :=
    chain_sdiff_partition hμ_lim hB1_0 hB1_U (fun γ hγ ↦ (hB1_succ γ hγ).1) hB1_lim
  change Pairwise (Disjoint on B0_step) at hB0_step_disj
  change Pairwise (Disjoint on B1_step) at hB1_step_disj
  change (⋃ β, B0_step β) = B₀ at hB0_step_U; change (⋃ β, B1_step β) = B₁ at hB1_step_U
  have halign : ∀ i, (X i).Nonempty → ∃ γ : Set.Iio (#B₀).ord, X i ⊆ B0_step γ := fun i ⟨x, hx⟩ ↦ by
    have hxB₀ : x ∈ B₀ := hX_union ▸ mem_iUnion.2 ⟨i, hx⟩
    rw [← hB0_step_U] at hxB₀; obtain ⟨γ, hxγ⟩ := mem_iUnion.1 hxB₀
    exact ⟨γ, fun y hy ↦ ⟨hnosplit (Order.succ γ.1) (hμ_lim.succ_lt γ.2) i ⟨x, hxγ.1, hx⟩ hy,
      fun hyB0 ↦ hxγ.2 (hnosplit γ.1 γ.2 i ⟨y, hyB0, hy⟩ hx)⟩⟩
  obtain ⟨I_block, ⟨e_tail⟩, hI_disj, hI_U, hI_card, hI_out_empty⟩ :=
    exists_uncountable_block_decomp hκ hμ_le hX_disj hX_union hX_fin
      hB0_step_disj (fun γ ↦ (hB0_succ γ.1 γ.2).2) hB0_step_U halign
  let e_blk : ∀ γ : Set.Iio (#B₀).ord, ℕ ≃ I_block γ := fun γ ↦
    Equiv.ulift.symm.trans (Classical.choice (Cardinal.eq.1 (by
      rw [Cardinal.mk_uLift, Cardinal.mk_denumerable, Cardinal.lift_aleph0.{u + 1, 0}, hI_card γ])))
  let S_head : Set (Set.Iio κ.ord) := {j | j.1 < (#B₀).ord}
  let e_head_Iio : S_head ≃ Set.Iio (#B₀).ord :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩, invFun := fun a ↦ ⟨⟨a.1, a.2.trans_le hord_le⟩, a.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e_head : S_head ≃ Set.Iio (#B₀).ord × ℕ := e_head_Iio.trans (omegaMulAddEquiv hμ).symm
  let e_sigma : Set.Iio (#B₀).ord × ℕ ≃ (⋃ γ, I_block γ : Set (Set.Iio κ.ord)) :=
    Equiv.ofBijective (fun p ↦ ⟨(e_blk p.1 p.2).1, mem_iUnion.2 ⟨p.1, (e_blk p.1 p.2).2⟩⟩)
      ⟨fun ⟨γ₁, n₁⟩ ⟨γ₂, n₂⟩ hEq ↦ by
        have hv : (e_blk γ₁ n₁).1 = (e_blk γ₂ n₂).1 := congrArg Subtype.val hEq
        have hγ : γ₁ = γ₂ := by
          by_contra hne; exact disjoint_left.1 (hI_disj hne) (e_blk γ₁ n₁).2 (hv ▸ (e_blk γ₂ n₂).2)
        subst hγ; exact Prod.ext rfl ((e_blk γ₁).injective (Subtype.ext hv)),
       fun ⟨i, hi⟩ ↦ by
        obtain ⟨γ, hiγ⟩ := mem_iUnion.1 hi
        exact ⟨⟨γ, (e_blk γ).symm ⟨i, hiγ⟩⟩,
          Subtype.ext (congrArg (Subtype.val : I_block γ → _) ((e_blk γ).apply_symm_apply _))⟩⟩
  have hS_head_compl : S_headᶜ = {j : Set.Iio κ.ord | (#B₀).ord ≤ j.1} := by
    ext j; simp [S_head, not_lt]
  let σ : Equiv.Perm (Set.Iio κ.ord) :=
    permOfComplEquiv S_head (⋃ γ, I_block γ) (e_head.trans e_sigma)
      ((Set.equivOfEq hS_head_compl).trans e_tail)
  have hσ_lt : ∀ j : Set.Iio κ.ord, ∀ hj : j.1 < (#B₀).ord,
      σ j = (e_blk (e_head ⟨j, hj⟩).1 (e_head ⟨j, hj⟩).2).1 := fun _ hj ↦
    permOfComplEquiv_of_mem _ _ hj
  have hσ_ge : ∀ j : Set.Iio κ.ord, (#B₀).ord ≤ j.1 → X (σ j) = ∅ := fun j hj ↦ by
    have hj' : j ∉ S_head := not_lt.2 hj
    refine hI_out_empty (σ j) ?_
    rw [permOfComplEquiv_of_notMem _ _ hj']
    exact (e_tail ((Set.equivOfEq hS_head_compl) ⟨j, hj'⟩)).2
  have hX_blk_U : ∀ γ : Set.Iio (#B₀).ord, (⋃ n : ℕ, X (e_blk γ n).1) = B0_step γ := fun γ ↦ by
    rw [← hI_U γ]; ext x; simp only [mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨(e_blk γ n).1, (e_blk γ n).2, hn⟩,
      fun ⟨i, hi, hxi⟩ ↦ ⟨(e_blk γ).symm ⟨i, hi⟩,
        by rwa [congrArg Subtype.val ((e_blk γ).apply_symm_apply ⟨i, hi⟩)]⟩⟩
  have hnat_ex : ∀ γ : Set.Iio (#B₀).ord,
      let Mγ := (M ↾ (B0 (Order.succ γ.1) ∪ B1 (Order.succ γ.1))) ／ B0 γ.1
      ∃ Yγ : ℕ → Set α,
        Pairwise (Disjoint on Yγ) ∧ (⋃ n, Yγ n) = B1_step γ ∧
        (∀ n, Mγ.IsBase ((B0_step γ \ X (e_blk γ n).1) ∪ Yγ n)) ∧
        (∀ n, Mγ.IsBase ((B0_step γ \ ⋃ m ≥ n, X (e_blk γ m).1) ∪ ⋃ m ≥ n, Yγ m)) := fun γ ↦ by
    have hsucc_lt := hμ_lim.succ_lt γ.2
    exact exists_partition_exchange_nat
      (contract_restrict_isBase_sdiff_left hB₀ hB₁ (hB0_succ γ.1 γ.2).1
        (hB0_sub _ hsucc_lt) (hB1_sub _ hsucc_lt) (hcl _ hsucc_lt))
      (contract_restrict_isBase_sdiff_right hB₀ hB₁ (hB0_succ γ.1 γ.2).1
        (hB0_sub _ hsucc_lt) (hB1_succ γ.1 γ.2).1 (hB1_sub _ hsucc_lt) (hcl γ.1 γ.2)
        (hcl _ hsucc_lt))
      (fun _ _ hmn ↦ hX_disj (fun h ↦ hmn ((e_blk γ).injective (Subtype.ext h))))
      (hX_blk_U γ) (fun _ ↦ hX_fin _)
  let Y_blk : Set.Iio (#B₀).ord → ℕ → Set α := fun γ ↦ Classical.choose (hnat_ex γ)
  have hY_blk := fun γ ↦ Classical.choose_spec (hnat_ex γ)
  let Y : Set.Iio κ.ord → Set α := fun j ↦
    if hj : j.1 < (#B₀).ord then Y_blk (e_head ⟨j, hj⟩).1 (e_head ⟨j, hj⟩).2 else ∅
  have hY_lt : ∀ (j : Set.Iio κ.ord) (hj : j.1 < (#B₀).ord),
      Y j = Y_blk (e_head ⟨j, hj⟩).1 (e_head ⟨j, hj⟩).2 := fun _ hj ↦ by simp [Y, hj]
  have hY_ge : ∀ (j : Set.Iio κ.ord), (#B₀).ord ≤ j.1 → Y j = ∅ := fun _ hj ↦ by
    simp [Y, not_lt.2 hj]
  refine ⟨Y, σ, ?_, ?_, ?_, ?_⟩
  · exact pairwise_disjoint_dite_empty fun i hi j hj hij ↦ by
      by_cases hγ : (e_head ⟨i, hi⟩).1 = (e_head ⟨j, hj⟩).1
      · rw [hγ]
        exact (hY_blk _).1 fun hn ↦ hij (congrArg Subtype.val (e_head.injective (Prod.ext hγ hn)))
      · exact (hB1_step_disj hγ).mono ((hY_blk _).2.1 ▸ subset_iUnion (Y_blk _) _)
          ((hY_blk _).2.1 ▸ subset_iUnion (Y_blk _) _)
  · rw [← hB1_step_U]; ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨j, hxj⟩; dsimp only [Y] at hxj; split_ifs at hxj with hj
      · exact ⟨(e_head ⟨j, hj⟩).1, (hY_blk _).2.1 ▸ mem_iUnion.2 ⟨_, hxj⟩⟩
      · exact hxj.elim
    · rintro ⟨γ, hxγ⟩
      rw [← (hY_blk γ).2.1] at hxγ; obtain ⟨n, hxn⟩ := mem_iUnion.1 hxγ
      let j := e_head.symm (γ, n)
      refine ⟨j.1, ?_⟩; rw [hY_lt j.1 j.2]; simpa [j] using hxn
  · intro i; by_cases hi : i.1 < (#B₀).ord
    · let γ := (e_head ⟨i, hi⟩).1; let n := (e_head ⟨i, hi⟩).2
      have hsucc_lt := hμ_lim.succ_lt γ.2
      have hglue := (isBase_union_of_contract_restrict_isBase hB₀ hB₁ (hB0_succ γ.1 γ.2).1
        (hB0_sub _ hsucc_lt) (hB1_sub _ hsucc_lt) (hcl _ hsucc_lt) ((hY_blk γ).2.2.1 n)).2.2.1
      have hXsub : X (e_blk γ n).1 ⊆ B0_step γ :=
        hX_blk_U γ ▸ subset_iUnion (fun m ↦ X (e_blk γ m).1) n
      rw [hσ_lt i hi, hY_lt i hi]
      rwa [sdiff_step_union_eq (hB0_succ γ.1 γ.2).1 (hB0_sub _ hsucc_lt) hXsub] at hglue
    · rw [hσ_ge i (not_lt.1 hi), hY_ge i (not_lt.1 hi), sdiff_empty, union_empty]; exact hB₀
  · intro i; by_cases hi : i.1 < (#B₀).ord
    · let γ := (e_head ⟨i, hi⟩).1; let n := (e_head ⟨i, hi⟩).2
      have hsucc_lt := hμ_lim.succ_lt γ.2
      have hglue := (isBase_union_of_contract_restrict_isBase hB₀ hB₁ (hB0_succ γ.1 γ.2).1
        (hB0_sub _ hsucc_lt) (hB1_sub _ hsucc_lt) (hcl _ hsucc_lt) ((hY_blk γ).2.2.2 n)).2.2.2
      have hX_tail := tail_iUnion_eq_of_omegaMulAdd hμ (fun _ _ ↦ rfl)
        (fun j ↦ X (σ j)) (fun δ m ↦ X (e_blk δ m).1) B0_step (B₀ \ B0 (Order.succ γ.1)) i hi
        (fun j hj ↦ congrArg X (hσ_lt j hj)) hσ_ge hX_blk_U (hB0_tail _ hsucc_lt)
      have hY_tail := tail_iUnion_eq_of_omegaMulAdd hμ (fun _ _ ↦ rfl)
        Y Y_blk B1_step (B₁ \ B1 (Order.succ γ.1)) i hi
        hY_lt hY_ge (fun δ ↦ (hY_blk δ).2.1) (hB1_tail _ hsucc_lt)
      have hX_tail_sub : (⋃ m ≥ n, X (e_blk γ m).1) ⊆ B0_step γ :=
        iUnion₂_subset fun m _ ↦ hX_blk_U γ ▸ subset_iUnion (fun k ↦ X (e_blk γ k).1) m
      rw [hX_tail, hY_tail]
      rwa [sdiff_step_tail_union_eq (hB0_succ γ.1 γ.2).1 (hB0_sub _ hsucc_lt) hX_tail_sub] at hglue
    · rw [iUnion_ge_eq_empty (not_lt.1 hi) hσ_ge, iUnion_ge_eq_empty (not_lt.1 hi) hY_ge,
        sdiff_empty, union_empty]; exact hB₀

/-- **Sequential Finite-Piece Partition Base Exchange**: for any two bases `B₀, B₁` of a finitary
matroid `M`, any cardinal `κ`, and a partition `B₀ = ⋃ i : Set.Iio κ.ord, X i` into finite pieces,
there exist a partition `B₁ = ⋃ i : Set.Iio κ.ord, Y i` and a permutation `σ` of `Set.Iio κ.ord`
such that `(B₀ \ X (σ i)) ∪ Y i` and `(B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y j` are bases of `M`
for every `i : Set.Iio κ.ord`. Whenever `κ ≤ ℵ₀`, `σ` is the identity permutation. -/
theorem exists_partition_exchange_ordinal {α : Type u} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {κ : Cardinal.{u}} {X : Set.Iio κ.ord → Set α}
    (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_fin : ∀ i, (X i).Finite) :
    ∃ (Y : Set.Iio κ.ord → Set α) (σ : Equiv.Perm (Set.Iio κ.ord)),
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
      (∀ i, M.IsBase ((B₀ \ X (σ i)) ∪ Y i)) ∧
      (∀ i, M.IsBase ((B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y j)) ∧
      (κ ≤ Cardinal.aleph0 → σ = Equiv.refl _) := by
  classical
  by_cases hκ : κ ≤ Cardinal.aleph0
  · obtain ⟨Y, h1, h2, h3, h4⟩ :=
      exists_partition_exchange_le_aleph0 hB₀ hB₁ hκ hX_disj hX_union hX_fin
    exact ⟨Y, Equiv.refl _, h1, h2, h3, h4, fun _ ↦ rfl⟩
  · push Not at hκ
    by_cases hμ : Cardinal.aleph0 < #B₀
    · obtain ⟨Y, σ, h1, h2, h3, h4⟩ :=
        exists_partition_exchange_uncountable hB₀ hB₁ hκ hμ hX_disj hX_union hX_fin
      exact ⟨Y, σ, h1, h2, h3, h4, fun hle ↦ (hκ.not_ge hle).elim⟩
    · push Not at hμ
      let N₀ : Set (Set.Iio κ.ord) := {i | (X i).Nonempty}
      obtain ⟨ν, eN, hν_leB₀, hX'_U⟩ := exists_nonempty_index_equiv hX_disj hX_union
      have hν_le : ν ≤ Cardinal.aleph0 := hν_leB₀.trans hμ
      have hν_lt : ν < κ := hν_le.trans_lt hκ
      have hord_lt : ν.ord < κ.ord := Cardinal.ord_lt_ord.2 hν_lt
      let S_head : Set (Set.Iio κ.ord) := {j | j.1 < ν.ord}
      let e_head : S_head ≃ Set.Iio ν.ord :=
        { toFun := fun j ↦ ⟨j.1.1, j.2⟩, invFun := fun a ↦ ⟨⟨a.1, a.2.trans hord_lt⟩, a.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hIio_card : ∀ c : Cardinal.{u}, #(Set.Iio c.ord) = Cardinal.lift.{u + 1} c := fun c ↦ by
        rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
      have hκ_inf : Cardinal.aleph0.{u + 1} ≤ #(Set.Iio κ.ord) := by
        rw [hIio_card κ, ← Cardinal.lift_aleph0.{u + 1, u}]; exact Cardinal.lift_le.2 hκ.le
      have hhead_lt : #S_head < #(Set.Iio κ.ord) := by
        rw [Cardinal.mk_congr e_head, hIio_card ν, hIio_card κ]; exact Cardinal.lift_lt.2 hν_lt
      have hN₀_lt : #N₀ < #(Set.Iio κ.ord) := by
        rw [Cardinal.mk_congr eN.symm, hIio_card ν, hIio_card κ]; exact Cardinal.lift_lt.2 hν_lt
      let eE : (S_headᶜ : Set (Set.Iio κ.ord)) ≃ (N₀ᶜ : Set (Set.Iio κ.ord)) :=
        Classical.choice (Cardinal.eq.1 (by
          rw [mk_compl_eq_of_lt hκ_inf hhead_lt, mk_compl_eq_of_lt hκ_inf hN₀_lt]))
      let σ : Equiv.Perm (Set.Iio κ.ord) := permOfComplEquiv S_head N₀ (e_head.trans eN) eE
      have hσ_lt : ∀ j : Set.Iio κ.ord, ∀ hj : j.1 < ν.ord, σ j = (eN ⟨j.1, hj⟩).1 := fun _ hj ↦
        permOfComplEquiv_of_mem _ _ hj
      have hσ_ge : ∀ j : Set.Iio κ.ord, ν.ord ≤ j.1 → X (σ j) = ∅ := fun j hj ↦ by
        have hj' : j ∉ S_head := not_lt.2 hj
        have hnot : σ j ∈ N₀ᶜ := by
          rw [permOfComplEquiv_of_notMem _ _ hj']; exact (eE ⟨j, hj'⟩).2
        exact not_nonempty_iff_eq_empty.1 hnot
      obtain ⟨Y', hY'_disj, hY'_U, hY'_single, hY'_tail⟩ :=
        exists_partition_exchange_le_aleph0 hB₀ hB₁ hν_le
          (fun _ _ hab ↦ hX_disj (fun h ↦ hab (eN.injective (Subtype.ext h)))) hX'_U
          (fun _ ↦ hX_fin _)
      let Y : Set.Iio κ.ord → Set α := fun j ↦ if hj : j.1 < ν.ord then Y' ⟨j.1, hj⟩ else ∅
      have hY_lt : ∀ (j : Set.Iio κ.ord) (hj : j.1 < ν.ord), Y j = Y' ⟨j.1, hj⟩ := fun _ hj ↦ by
        simp [Y, hj]
      have hY_ge : ∀ (j : Set.Iio κ.ord), ν.ord ≤ j.1 → Y j = ∅ := fun _ hj ↦ by
        simp [Y, not_lt.2 hj]
      refine ⟨Y, σ, pairwise_disjoint_dite_empty fun _ _ _ _ hij ↦
        hY'_disj (fun h ↦ hij (Subtype.ext (congrArg (Subtype.val : Set.Iio ν.ord → _) h))),
        ?_, ?_, ?_, fun hle ↦ (hκ.not_ge hle).elim⟩
      · rw [← hY'_U]; ext x; simp only [mem_iUnion]; constructor
        · rintro ⟨j, hxj⟩; dsimp only [Y] at hxj; split_ifs at hxj with hj
          · exact ⟨⟨j.1, hj⟩, hxj⟩
          · exact hxj.elim
        · rintro ⟨a, hxa⟩; have ha : a.1 < ν.ord := Set.mem_Iio.1 a.2
          refine ⟨⟨a.1, Set.mem_Iio.2 (ha.trans hord_lt)⟩, ?_⟩; rw [hY_lt _ ha]; exact hxa
      · intro i; by_cases hi : i.1 < ν.ord
        · rw [hσ_lt i hi, hY_lt i hi]; exact hY'_single ⟨i.1, hi⟩
        · rw [hσ_ge i (not_lt.1 hi), hY_ge i (not_lt.1 hi), sdiff_empty, union_empty]; exact hB₀
      · intro i; by_cases hi : i.1 < ν.ord
        · rw [iUnion_ge_of_lt (G := fun b : Set.Iio ν.ord ↦ X (eN b).1) hord_lt hi
              (fun j hj ↦ congrArg X (hσ_lt j hj)) hσ_ge,
            iUnion_ge_of_lt hord_lt hi hY_lt hY_ge]
          exact hY'_tail ⟨i.1, hi⟩
        · rw [iUnion_ge_eq_empty (not_lt.1 hi) hσ_ge, iUnion_ge_eq_empty (not_lt.1 hi) hY_ge,
            sdiff_empty, union_empty]; exact hB₀

/-- **Reindexed Sequential Finite-Piece Partition Base Exchange**: reindexing `Y` by `σ⁻¹` in
`exists_partition_exchange_ordinal` gives a partition `B₁ = ⋃ i : Set.Iio κ.ord, Y i` and a
permutation `σ` (equal to the identity when `κ ≤ ℵ₀`) such that `(B₀ \ X i) ∪ Y i` and
`(B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y (σ j)` are bases of `M` for every `i : Set.Iio κ.ord`. -/
theorem exists_partition_exchange_ordinal_reindexed {α : Type u} {M : Matroid α}
    [M.Finitary] {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {κ : Cardinal.{u}} {X : Set.Iio κ.ord → Set α}
    (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_fin : ∀ i, (X i).Finite) :
    ∃ (Y : Set.Iio κ.ord → Set α) (σ : Equiv.Perm (Set.Iio κ.ord)),
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
      (∀ i, M.IsBase ((B₀ \ X i) ∪ Y i)) ∧
      (∀ i, M.IsBase ((B₀ \ ⋃ j ≥ i, X (σ j)) ∪ ⋃ j ≥ i, Y (σ j))) ∧
      (κ ≤ Cardinal.aleph0 → σ = Equiv.refl _) := by
  obtain ⟨Y, σ, hdisj, hU, hsingle, htail, hid⟩ :=
    exists_partition_exchange_ordinal hB₀ hB₁ hX_disj hX_union hX_fin
  exact ⟨fun i ↦ Y (σ.symm i), σ, fun _ _ hij ↦ hdisj (fun h ↦ hij (σ.symm.injective h)),
    by rw [← hU]; exact σ.symm.surjective.iUnion_comp Y, fun i ↦ by simpa using hsingle (σ.symm i),
    fun i ↦ by simpa using htail i, hid⟩

/-- **Infinite Greene–Magnanti Partition Base Exchange**: for any two bases `B₀, B₁` of a finitary
matroid `M`, any index type `ι`, and a partition `B₀ = ⋃ i : ι, X i` into finite pieces, there
exists a partition `B₁ = ⋃ i : ι, Y i` such that `(B₀ \ X i) ∪ Y i` is a base of `M` for every
`i : ι`. -/
theorem exists_partition_exchange {α : Type u} {ι : Type v} {M : Matroid α} [M.Finitary]
    {B₀ B₁ : Set α} (hB₀ : M.IsBase B₀) (hB₁ : M.IsBase B₁)
    {X : ι → Set α} (hX_disj : Pairwise (Disjoint on X)) (hX_union : (⋃ i, X i) = B₀)
    (hX_fin : ∀ i, (X i).Finite) :
    ∃ Y : ι → Set α,
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = B₁ ∧
      ∀ i, M.IsBase ((B₀ \ X i) ∪ Y i) := by
  classical
  let N₀ : Set ι := {i | (X i).Nonempty}
  obtain ⟨κ, e, _, hX'_U⟩ := exists_nonempty_index_equiv hX_disj hX_union
  obtain ⟨Y', _, hY'_disj, hY'_U, hY'_single, _, _⟩ :=
    exists_partition_exchange_ordinal_reindexed hB₀ hB₁
      (fun _ _ hab ↦ hX_disj (fun h ↦ hab (e.injective (Subtype.ext h)))) hX'_U (fun _ ↦ hX_fin _)
  let Y : ι → Set α := fun i ↦ if hi : i ∈ N₀ then Y' (e.symm ⟨i, hi⟩) else ∅
  refine ⟨Y, pairwise_disjoint_dite_empty fun _ _ _ _ hij ↦
    hY'_disj (fun h ↦ hij (congrArg Subtype.val (e.symm.injective h))), ?_, ?_⟩
  · rw [← hY'_U]; ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨i, hxi⟩; dsimp only [Y] at hxi; split_ifs at hxi with hi
      · exact ⟨e.symm ⟨i, hi⟩, hxi⟩
      · exact hxi.elim
    · rintro ⟨j, hxj⟩; refine ⟨(e j).1, ?_⟩; dsimp only [Y]; split_ifs with hi
      · rwa [show e.symm ⟨(e j).1, hi⟩ = j from e.symm_apply_apply j]
      · exact (hi (e j).2).elim
  · intro i; dsimp only [Y]; split_ifs with hi
    · simpa using hY'_single (e.symm ⟨i, hi⟩)
    · rw [not_nonempty_iff_eq_empty.1 hi, sdiff_empty, union_empty]; exact hB₀


end CardinalPartitionExchange

end Papers.arxiv_2204_09326

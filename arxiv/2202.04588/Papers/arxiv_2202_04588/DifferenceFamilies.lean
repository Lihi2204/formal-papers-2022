module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.GroupRegularDesign
public import PaperLib.Combinatorics.BlockDesign.PartialSpreadDF
public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2202_04588.Defs

import PaperLib.GroupTheory.ElementOrderSum.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Difference Families and Super-Regular Designs (`arXiv:2202.04588v1`, Section 3)

Formalizes Section 3 of Marco Buratti and Anamari Nakić, *"Super-regular Steiner 2-designs"*
(`arXiv:2202.04588v1`), including the necessary conditions for `{k^s}`-partial-spread difference
families, the characterization of regular Steiner `2`-designs (`Theorem 3.1`), the non-abelian
constructive remark (`Remark 3.2`), necessary properties of super-regular Steiner `2`-designs
(`Proposition 3.3`) and their Sylow elementary abelian / square-free direct-product corollaries,
the additive DF characterization (`Lemma 3.4`), and the field-extension lifting lemma
(`Lemma 3.5`).

## Main declarations

- `leftZeroSubgroup`, `necessary_partial_spread_df`: `G × {0}` subgroup and Eq.
  `(\ref{necessaryspread})`.
- `thm_regular_steiner_design_modEq`, `thm_regular_steiner_design_iff`:
  characterization of `G`-regular Steiner `2`-`(v, k, 1)` designs via ordinary and partial-spread
  difference families.
- `IsNonAbelianOrdinaryDF`, `IsNonAbelianPartialSpreadDF`, `rightTranslateDevelopment`,
  `rightCosetDevelopment`, `rem_nonabelian_ordinaryDF_r1`, `rem_nonabelian_partialSpreadDF_r2`:
  `(r1)` and `(r2)` constructions for arbitrary (possibly non-abelian) groups.
- `prop_superRegular_necessary`,
  `cor_superRegular_sylow_elementaryAbelian`, `cor_superRegular_squarefree_directProduct`:
  exponent, congruence, radical equality, non-singly-evenness, and Sylow structure of
  super-regular Steiner `2`-designs.
- `lem_superRegular_iff_additiveDF`: additive partial-spread DF
  characterization.
- `lem_additive_kq_of_algebra`, `lem_additive_kq_superRegular`:
  field-extension lifting construction from `(G × F, G × {0}, k, 1)`-DFs to `(G × F_{q^n})`-
  super-regular `2-(kq^n, k, 1)` designs.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v1`):
  - Section 3 (`L365-L532`): , , ,
    , , .

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2202_04588

section LeftZeroSubgroup

/-- The subgroup `G × {0}` inside `G × H`, defined as the kernel of `AddMonoidHom.snd G H`. -/
def leftZeroSubgroup (G H : Type*) [AddGroup G] [AddGroup H] : AddSubgroup (G × H) :=
  (AddMonoidHom.snd G H).ker

/-- Definitional unfolding of `leftZeroSubgroup`. -/
lemma leftZeroSubgroup_def (G H : Type*) [AddGroup G] [AddGroup H] :
    leftZeroSubgroup G H = (AddMonoidHom.snd G H).ker := by
  rfl

/-- Membership in `leftZeroSubgroup G H`: `(g, y) ∈ G × {0} ↔ y = 0`. -/
@[simp, grind =]
lemma mem_leftZeroSubgroup_iff {G H : Type*} [AddGroup G] [AddGroup H] {x : G × H} :
    x ∈ leftZeroSubgroup G H ↔ x.2 = 0 := by
  rfl

/-- `leftZeroSubgroup G H` has cardinality `Nat.card G`. -/
lemma natCard_leftZeroSubgroup (G H : Type*) [AddGroup G] [AddGroup H] :
    Nat.card (leftZeroSubgroup G H) = Nat.card G := by
  let e : leftZeroSubgroup G H ≃ G :=
    ⟨fun x ↦ x.1.1, fun g ↦ ⟨(g, 0), rfl⟩,
     fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext rfl hx.symm), fun _ ↦ rfl⟩
  exact Nat.card_congr e

/-- If `G` is zero-sum, then `leftZeroSubgroup G H` sums to `0` in `G × H`. -/
lemma sum_leftZeroSubgroup_eq_zero {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (hG : IsZeroSumGroup G) :
    ((by classical exact ∑ x : leftZeroSubgroup G H, (x : G × H)) : G × H) = 0 := by
  classical
  let e : leftZeroSubgroup G H ≃ G :=
    ⟨fun x ↦ x.1.1, fun g ↦ ⟨(g, 0), rfl⟩,
     fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext rfl hx.symm), fun _ ↦ rfl⟩
  have hsum : (∑ x : leftZeroSubgroup G H, (x : G × H)) = ∑ g : G, (g, (0 : H)) :=
    (Fintype.sum_equiv e.symm (fun g ↦ (g, (0 : H)))
      (fun x : leftZeroSubgroup G H ↦ (x : G × H)) fun _ ↦ rfl).symm
  rw [hsum]
  have h1 : (∑ g : G, (g, (0 : H))).1 = ∑ g : G, g := map_sum (AddMonoidHom.fst G H) _ _
  have h2 : (∑ g : G, (g, (0 : H))).2 = ∑ g : G, (0 : H) := map_sum (AddMonoidHom.snd G H) _ _
  exact Prod.ext (h1.trans (isZeroSumGroup_iff.mp hG)) (h2.trans Finset.sum_const_zero)

end LeftZeroSubgroup

section RegularAndSpreadDF

/-- **Equation `(\ref{necessaryspread})`**: Necessary conditions for a simple `(v, {k^s}, k, 1)`-
partial-spread difference family (`2 ≤ k`): `k ∣ v`, `(v / k) ≡ 1 [MOD k - 1]`, `s ≡ 1 [MOD k]`,
and every `2`-torsion element of `G` belongs to some `H ∈ ℋ`. -/
theorem necessary_partial_spread_df {G : Type*} [AddCommGroup G] [Fintype G]
    {ℱ : Finset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k s v : ℕ}
    (hℱ : AddSubgroup.IsSimplePartialSpreadDF ℱ ℋ k 1)
    (hℋ : AddSubgroup.IsUniformPartialSpread ℋ k s) (hk : 2 ≤ k)
    (hv : Fintype.card G = v) :
    k ∣ v ∧ (v / k) ≡ 1 [MOD k - 1] ∧ s ≡ 1 [MOD k] ∧
      ∀ g ∈ twoTorsionSubgroup G, ∃ H ∈ ℋ, g ∈ H := by
  have hs : 1 ≤ s := by
    rw [← hℋ.card]
    exact Finset.card_pos.mpr hℱ.nonempty_spread
  have hkdv : k ∣ v := hℱ.dvd_card hℋ hs hv
  have hdvd : (k - 1) ∣ (v / k - 1) := hℱ.sub_one_dvd_div_card_sub_one hℋ hs hk hv
  have hvpos : 0 < v := hv ▸ Fintype.card_pos
  have hqpos : 1 ≤ v / k := Nat.div_pos (Nat.le_of_dvd hvpos hkdv) (by omega)
  have hmod_vk : (v / k) ≡ 1 [MOD k - 1] := by
    obtain ⟨m, hm⟩ := hdvd
    have hq : v / k = (k - 1) * m + 1 := by omega
    rw [hq, Nat.ModEq, Nat.mul_add_mod_self_left]
  have hs_mod : s ≡ 1 [MOD k] := by
    rw [Nat.ModEq, hℱ.spread_card_mod_eq_one hℋ hs hk hv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hkdv, hmod_vk, hs_mod,
    fun g hg ↦ hℱ.two_torsion_mem_biUnion (mem_twoTorsionSubgroup_iff.mp hg)⟩

/-- For `2 ≤ k`, `v ≡ 1 [MOD k * (k - 1)]` and `v ≡ k [MOD k * (k - 1)]` cannot both hold. -/
lemma not_modEq_one_and_k {v k : ℕ} (hk : 2 ≤ k) (h1 : v ≡ 1 [MOD k * (k - 1)])
    (hk' : v ≡ k [MOD k * (k - 1)]) : False := by
  have h1k : 1 ≡ k [MOD k * (k - 1)] := h1.symm.trans hk'
  rw [Nat.ModEq] at h1k
  have hk_ne : k ≠ 1 := by omega
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num at h1k
  · have hlt : k < k * (k - 1) := by
      calc
        k = k * 1 := (mul_one k).symm
        _ < k * (k - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h1lt : 1 < k * (k - 1) := by omega
    rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt] at h1k
    exact hk_ne h1k.symm

/-- **Theorem 3.1 (, parameter dichotomy)**: Any `G`-regular `(v, k, 1)`-BIBD
(`2 ≤ k`) on a finite abelian group `G` satisfies `v ≡ 1 [MOD k * (k - 1)]` or
`v ≡ k [MOD k * (k - 1)]`. -/
theorem thm_regular_steiner_design_modEq {G : Type*} [AddCommGroup G] [Fintype G] {v k : ℕ}
    (hk : 2 ≤ k) (h : ∃ ℬ : Finset (Finset G), ℬ.IsBIBD v k 1 ∧ ℬ.IsGroupRegular G) :
    v ≡ 1 [MOD k * (k - 1)] ∨ v ≡ k [MOD k * (k - 1)] := by
  classical
  rcases h with ⟨ℬ, hℬ, hreg⟩
  rcases AddSubgroup.exists_df_of_regular_steiner_design hℬ hreg hk with
    ⟨h1, _⟩ | ⟨hk', _⟩
  exacts [Or.inl h1, Or.inr hk']

/-- **Theorem 3.1**: Equivalence between `G`-regular `(v, k, 1)`-BIBDs on a
finite abelian group `G` and simple `(G, k, 1)` ordinary DFs (when `v ≡ 1 [MOD k * (k - 1)]`) or
simple `(G, {k^s}, k, 1)` partial-spread DFs (when `v ≡ k [MOD k * (k - 1)]`). -/
theorem thm_regular_steiner_design_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k : ℕ} (hv : Fintype.card G = v) (hk : 2 ≤ k) (ℬ : Finset (Finset G)) :
    (ℬ.IsBIBD v k 1 ∧ ℬ.IsGroupRegular G) ↔
      (v ≡ 1 [MOD k * (k - 1)] ∧
        ∃ ℱ : Finset (Finset G),
          AddSubgroup.IsSimpleOrdinaryDF ℱ k 1 ∧ ℬ = AddSubgroup.simpleOrdinaryDevelopment ℱ) ∨
      (v ≡ k [MOD k * (k - 1)] ∧
        ∃ (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G)) (s : ℕ),
          0 < s ∧ AddSubgroup.IsUniformPartialSpread ℋ k s ∧
            AddSubgroup.IsSimplePartialSpreadDF ℱ ℋ k 1 ∧
            ℬ = AddSubgroup.simplePartialSpreadDevelopment ℱ ℋ) := by
  classical
  constructor
  · rintro ⟨hℬ, hreg⟩
    rcases AddSubgroup.exists_df_of_regular_steiner_design hℬ hreg hk with
      ⟨h1, ℱ, hord, hdev, _⟩ | ⟨hk', ℱ, ℋ, hs, hunif, hps, hdev, _⟩
    · exact Or.inl ⟨h1, ℱ, hord, hdev⟩
    · exact Or.inr ⟨hk', ℱ, ℋ, ℋ.card, hs, hunif, hps, hdev⟩
  · rintro (⟨_, ℱ, hord, rfl⟩ | ⟨_, ℱ, ℋ, s, _, hunif, hps, rfl⟩)
    · exact ⟨hv ▸ hord.isBIBD_simpleOrdinaryDevelopment hk,
        AddSubgroup.isGroupRegular_simpleOrdinaryDevelopment ℱ⟩
    · exact ⟨hv ▸ hps.isBIBD_simplePartialSpreadDevelopment hunif hk,
        AddSubgroup.isGroupRegular_simplePartialSpreadDevelopment ℱ ℋ⟩

/-- An ordinary `(v, k, 1)`-difference family in an arbitrary (possibly non-abelian) finite
additive group `G`: every base block has size `k` and `ℱ.val.bind Finset.diffMultiset` equals
`G \ {0}`. -/
def IsNonAbelianOrdinaryDF {G : Type*} [AddGroup G] [Fintype G] (ℱ : Finset (Finset G))
    (k : ℕ) : Prop :=
  (∀ B ∈ ℱ, B.card = k) ∧
    (ℱ.val.bind Finset.diffMultiset) = (by classical exact ((Finset.univ : Finset G).erase 0).val)

/-- A partial-spread `(v, {k^s}, k, 1)`-difference family in an arbitrary (possibly non-abelian)
finite additive group `G`: `ℋ` is a uniform partial spread of type `{k^s}` with `1 ≤ s`, every
base block in `ℱ` has size `k`, and `ℱ.val.bind Finset.diffMultiset` covers `G \ ⋃ H ∈ ℋ, H`
exactly once. -/
def IsNonAbelianPartialSpreadDF {G : Type*} [AddGroup G] [Fintype G] (ℱ : Finset (Finset G))
    (ℋ : Finset (AddSubgroup G)) (k s : ℕ) : Prop :=
  AddSubgroup.IsUniformPartialSpread ℋ k s ∧ 1 ≤ s ∧ (∀ B ∈ ℱ, B.card = k) ∧
    (ℱ.val.bind Finset.diffMultiset) =
      (by classical exact (Finset.univ.filter fun g : G ↦ ∀ H ∈ ℋ, g ∉ H).val)

/-- All right translates `B.image (· + g)` of base blocks `B ∈ ℱ` in an arbitrary group `G`. -/
noncomputable def rightTranslateDevelopment {G : Type*} [AddGroup G] [Fintype G]
    (ℱ : Finset (Finset G)) : Finset (Finset G) := by
  classical
  exact ℱ.biUnion fun B ↦ Finset.univ.image fun g : G ↦ B.image (· + g)

/-- Definitional unfolding of `rightTranslateDevelopment`. -/
lemma rightTranslateDevelopment_def {G : Type*} [AddGroup G] [Fintype G]
    (ℱ : Finset (Finset G)) :
    rightTranslateDevelopment ℱ =
      (by
        classical
        exact ℱ.biUnion fun B ↦ Finset.univ.image fun g : G ↦ B.image (· + g)) := by
  rfl

/-- All right cosets `(Finset.univ.filter (· ∈ H)).image (· + g)` of subgroups `H ∈ ℋ`. -/
noncomputable def rightCosetDevelopment {G : Type*} [AddGroup G] [Fintype G]
    (ℋ : Finset (AddSubgroup G)) : Finset (Finset G) := by
  classical
  exact ℋ.biUnion fun H ↦ Finset.univ.image fun g : G ↦ (Finset.univ.filter (· ∈ H)).image (· + g)

/-- Definitional unfolding of `rightCosetDevelopment`. -/
lemma rightCosetDevelopment_def {G : Type*} [AddGroup G] [Fintype G]
    (ℋ : Finset (AddSubgroup G)) :
    rightCosetDevelopment ℋ =
      (by
        classical
        exact ℋ.biUnion fun H ↦ Finset.univ.image fun g : G ↦
          (Finset.univ.filter (· ∈ H)).image (· + g)) := by
  rfl

private lemma mem_rightTranslateDevelopment_iff {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {ℱ : Finset (Finset G)} {β : Finset G} :
    β ∈ rightTranslateDevelopment ℱ ↔ ∃ B ∈ ℱ, ∃ g : G, B.image (· + g) = β := by
  rw [rightTranslateDevelopment_def]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, hB, g, hg⟩
    exact ⟨B, hB, g, by convert hg⟩
  · rintro ⟨B, hB, g, hg⟩
    exact ⟨B, hB, g, by convert hg⟩

private lemma mem_rightCosetDevelopment_iff {G : Type*} [AddGroup G] [Fintype G]
    {ℋ : Finset (AddSubgroup G)} {β : Finset G} :
    β ∈ rightCosetDevelopment ℋ ↔ ∃ H ∈ ℋ, ∃ g : G, ∀ x : G, x ∈ β ↔ x - g ∈ H := by
  classical
  rw [rightCosetDevelopment_def]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨H, hH, g, rfl⟩
    refine ⟨H, hH, g, fun x ↦ ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, add_sub_cancel_right]; exact hy,
      fun hx ↦ ⟨x - g, hx, sub_add_cancel x g⟩⟩
  · rintro ⟨H, hH, g, h⟩
    refine ⟨H, hH, g, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ (h x).mpr (by rw [← hyx, add_sub_cancel_right]; exact hy),
      fun hx ↦ ⟨x - g, (h x).mp hx, sub_add_cancel x g⟩⟩

private lemma image_add_right_add_assoc {G : Type*} [AddGroup G] [DecidableEq G]
    (B : Finset G) (g₁ g₂ : G) :
    (B.image (· + g₁)).image (· + g₂) = B.image (· + (g₁ + g₂)) := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (add_assoc a g₁ g₂).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + g₁, ⟨a, ha, rfl⟩, add_assoc a g₁ g₂⟩

private lemma isGroupRegular_rightTranslateDevelopment {G : Type*} [AddGroup G] [Fintype G]
    (ℱ : Finset (Finset G)) : (rightTranslateDevelopment ℱ).IsGroupRegular G := by
  classical
  rw [Finset.isGroupRegular_iff]
  intro β hβ g₀
  rw [rightTranslateDevelopment_def] at hβ ⊢
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hβ ⊢
  rcases hβ with ⟨B, hB, g, rfl⟩
  refine ⟨B, hB, g + g₀, ?_⟩
  ext x
  simp [add_assoc]

private lemma isGroupRegular_rightCosetDevelopment {G : Type*} [AddGroup G] [Fintype G]
    (ℋ : Finset (AddSubgroup G)) : (rightCosetDevelopment ℋ).IsGroupRegular G := by
  classical
  rw [Finset.isGroupRegular_iff]
  intro β hβ g₀
  rw [rightCosetDevelopment_def] at hβ ⊢
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hβ ⊢
  rcases hβ with ⟨H, hH, g, rfl⟩
  refine ⟨H, hH, g + g₀, ?_⟩
  ext x
  simp [add_assoc]

private lemma image_add_inj_of_count_le_one {G : Type*} [AddGroup G] [DecidableEq G]
    {ℱ : Finset (Finset G)} (hle : ∀ d : G, (ℱ.val.bind Finset.diffMultiset).count d ≤ 1)
    {B : Finset G} (hB : B ∈ ℱ) (hBne : B.Nonempty) {g₁ g₂ : G}
    (heq : B.image (· + g₁) = B.image (· + g₂)) : g₁ = g₂ := by
  by_contra hne
  set g := g₁ - g₂
  have hg0 : g ≠ 0 := sub_ne_zero.mpr hne
  have hstab : B.image (· + g) = B := by
    have hinj := congrArg (fun S : Finset G ↦ S.image (· + (-g₂))) heq
    rw [image_add_right_add_assoc, image_add_right_add_assoc, add_neg_cancel] at hinj
    simpa [g, sub_eq_add_neg] using hinj
  rcases hBne with ⟨x, hx⟩
  have hxg : x + g ∈ B := hstab ▸ Finset.mem_image_of_mem (· + g) hx
  have hxgg : x + g + g ∈ B := hstab ▸ Finset.mem_image_of_mem (· + g) hxg
  set d := (x + g) - x
  have hd0 : d ≠ 0 := fun h0 ↦ hg0 (by
    have := sub_eq_zero.mp h0
    exact add_left_cancel (a := x) (this.trans (add_zero x).symm))
  have hd2 : (x + g + g) - (x + g) = d := by
    dsimp only [d]
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, ← add_assoc, add_assoc (x + g) g (-g),
      add_neg_cancel, add_zero]
  have hp_ne : (x + g, x) ≠ (x + g + g, x + g) := fun h ↦
    hg0 (add_left_cancel (a := x) (by simpa using (Prod.mk.inj h).2.symm))
  have hsub : ({(x + g, x), (x + g + g, x + g)} : Finset (G × G)) ⊆
      (B ×ˢ B).filter fun p ↦ p.1 - p.2 = d := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxg, hx⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxgg, hxg⟩, hd2⟩
  have hB2 : 2 ≤ B.diffMultiset.count d := by
    rw [Finset.count_diffMultiset_of_ne B hd0]
    exact (Finset.card_pair hp_ne).symm ▸ Finset.card_le_card hsub
  have hbind2 : 2 ≤ (ℱ.val.bind Finset.diffMultiset).count d := by
    rw [Multiset.count_bind]
    exact le_trans hB2 (Multiset.le_sum_of_mem
      (Multiset.mem_map_of_mem (fun A : Finset G ↦ A.diffMultiset.count d) hB))
  exact absurd (le_trans hbind2 (hle d)) (by omega)

private lemma eq_of_image_add_eq_of_count_le_one {G : Type*} [AddGroup G] [DecidableEq G]
    {ℱ : Finset (Finset G)} (hle : ∀ d : G, (ℱ.val.bind Finset.diffMultiset).count d ≤ 1)
    {B₁ B₂ : Finset G} (hB₁ : B₁ ∈ ℱ) (hB₂ : B₂ ∈ ℱ) (h2 : 2 ≤ B₁.card) {g₁ g₂ : G}
    (heq : B₁.image (· + g₁) = B₂.image (· + g₂)) : B₁ = B₂ := by
  by_contra hne
  have hB₂_eq : B₂ = B₁.image (· + (g₁ - g₂)) := by
    have hinj := congrArg (fun S : Finset G ↦ S.image (· + (-g₂))) heq
    rw [image_add_right_add_assoc, image_add_right_add_assoc, add_neg_cancel] at hinj
    simpa [sub_eq_add_neg] using hinj.symm
  have hdiff_eq : B₂.diffMultiset = B₁.diffMultiset := by
    rw [hB₂_eq, Finset.diffMultiset_image_add_right]
  have hpos : 0 < B₁.diffMultiset.card := by
    rw [Finset.card_diffMultiset]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  have hd1 : 1 ≤ B₁.diffMultiset.count d := Multiset.count_pos.mpr hd
  have hsplit : ℱ.val = B₁ ::ₘ B₂ ::ₘ (ℱ.val.erase B₁).erase B₂ := by
    rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hB₂),
      Multiset.cons_erase hB₁]
  have hbind2 : 2 ≤ (ℱ.val.bind Finset.diffMultiset).count d := by
    have hceq := congrArg (fun M : Multiset (Finset G) ↦ (M.bind Finset.diffMultiset).count d)
      hsplit
    rw [hceq, Multiset.cons_bind, Multiset.cons_bind, Multiset.count_add, Multiset.count_add,
      hdiff_eq]
    omega
  exact absurd (le_trans hbind2 (hle d)) (by omega)

private lemma card_filter_rightTranslate_pair {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ℱ : Finset (Finset G)} (hle : ∀ d : G, (ℱ.val.bind Finset.diffMultiset).count d ≤ 1)
    (hcard2 : ∀ B ∈ ℱ, 2 ≤ B.card) {a b : G} (hab : a ≠ b) :
    ((rightTranslateDevelopment ℱ).filter fun β ↦ ({a, b} : Finset G) ⊆ β).card =
      (ℱ.val.bind Finset.diffMultiset).count (a - b) := by
  have heq : (rightTranslateDevelopment ℱ).filter (fun β ↦ ({a, b} : Finset G) ⊆ β) =
      ((ℱ ×ˢ (Finset.univ : Finset G)).filter
        fun p ↦ ({a, b} : Finset G) ⊆ p.1.image (· + p.2)).image
        fun p ↦ p.1.image (· + p.2) := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_true, mem_rightTranslateDevelopment_iff]
    exact ⟨fun ⟨⟨B, hB, g, hg⟩, hsub⟩ ↦ ⟨(B, g), ⟨hB, by dsimp; rw [hg]; exact hsub⟩, hg⟩,
      fun ⟨⟨B, g⟩, ⟨hB, hsub⟩, hg⟩ ↦ ⟨⟨B, hB, g, hg⟩, by dsimp at hsub; rw [← hg]; exact hsub⟩⟩
  rw [heq, Finset.card_image_of_injOn]
  · have hprod :
        ((ℱ ×ˢ (Finset.univ : Finset G)).filter
          fun p ↦ ({a, b} : Finset G) ⊆ p.1.image (· + p.2)).card =
        ∑ B ∈ ℱ, ((Finset.univ : Finset G).filter
          fun g ↦ ({a, b} : Finset G) ⊆ B.image (· + g)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [← Finset.card_filter]
    rw [hprod, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.count_diffMultiset_of_ne B (sub_ne_zero.mpr hab)]
    refine Finset.card_bij (fun g _ ↦ (a - g, b - g)) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg
      rcases Finset.mem_image.mp (hg.2 (Finset.mem_insert_self a {b})) with ⟨x, hx, hxa⟩
      rcases Finset.mem_image.mp
        (hg.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) with ⟨y, hy, hyb⟩
      rw [Finset.mem_filter, Finset.mem_product]
      have hx' : a - g = x := by rw [← hxa]; exact add_sub_cancel_right x g
      have hy' : b - g = y := by rw [← hyb]; exact add_sub_cancel_right y g
      refine ⟨⟨hx' ▸ hx, hy' ▸ hy⟩, ?_⟩
      dsimp only
      rw [sub_eq_add_neg (a - g), sub_eq_add_neg a g, sub_eq_add_neg b g, neg_add_rev,
        neg_neg, ← add_assoc, add_assoc a (-g) g, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    · intro g₁ _ g₂ _ heq'
      exact sub_right_inj.mp (Prod.mk.inj heq').1
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      dsimp only at hp
      refine ⟨-x + a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩, ?_⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | hzb
        · refine Finset.mem_image.mpr ⟨x, hp.1.1, ?_⟩
          rw [← add_assoc, add_neg_cancel, zero_add]
        · rw [hzb]
          refine Finset.mem_image.mpr ⟨y, hp.1.2, ?_⟩
          have hinv : y - x = b - a := by
            calc
              y - x = -(x - y) := (neg_sub x y).symm
              _ = -(a - b) := congrArg Neg.neg hp.2
              _ = b - a := neg_sub a b
          calc
            y + (-x + a) = (y - x) + a := by rw [← add_assoc, ← sub_eq_add_neg]
            _ = (b - a) + a := by rw [hinv]
            _ = b := sub_add_cancel b a
      · refine Prod.ext ?_ ?_
        · calc
            a - (-x + a) = a + (-a + x) := by rw [sub_eq_add_neg, neg_add_rev, neg_neg]
            _ = x := by rw [← add_assoc, add_neg_cancel, zero_add]
        · have hsub' : b - (-x + a) = (b - a) + x := by
            rw [sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, ← sub_eq_add_neg]
          have hinv : b - a = y - x := by
            calc
              b - a = -(a - b) := (neg_sub a b).symm
              _ = -(x - y) := congrArg Neg.neg hp.2.symm
              _ = y - x := neg_sub x y
          rw [hsub', hinv, sub_add_cancel]
  · rintro ⟨B₁, g₁⟩ h₁ ⟨B₂, g₂⟩ h₂ heq'
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at h₁ h₂
    have hBeq := eq_of_image_add_eq_of_count_le_one hle h₁.1.1 h₂.1.1 (hcard2 B₁ h₁.1.1) heq'
    subst hBeq
    have hne : B₁.Nonempty := Finset.card_pos.mp (by have := hcard2 B₁ h₁.1.1; omega)
    exact Prod.ext rfl (image_add_inj_of_count_le_one hle h₁.1.1 hne heq')

private lemma card_filter_rightCoset_pair {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {ℋ : Finset (AddSubgroup G)} (hℋ : AddSubgroup.IsPartialSpread ℋ) {a b : G} (hab : a ≠ b) :
    ((rightCosetDevelopment ℋ).filter fun β ↦ ({a, b} : Finset G) ⊆ β).card =
      (by classical exact if ∃ H ∈ ℋ, a - b ∈ H then 1 else 0) := by
  classical
  split_ifs with hex
  · rcases hex with ⟨H₀, hH₀, habH₀⟩
    let C₀ : Finset G := Finset.univ.filter fun x ↦ x - b ∈ H₀
    have hC₀_mem : C₀ ∈ rightCosetDevelopment ℋ :=
      mem_rightCosetDevelopment_iff.mpr ⟨H₀, hH₀, b, fun x ↦ by simp [C₀]⟩
    have hC₀_sub : ({a, b} : Finset G) ⊆ C₀ := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb
      · rw [hza]
        simp [C₀, habH₀]
      · rw [hzb]
        simp [C₀]
    have hfilt : ((rightCosetDevelopment ℋ).filter fun β ↦ ({a, b} : Finset G) ⊆ β) = {C₀} := by
      ext β
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hβ, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨hC₀_mem, hC₀_sub⟩⟩
      rcases mem_rightCosetDevelopment_iff.mp hβ with ⟨H, hH, g, hβg⟩
      have ha_mem : a - g ∈ H := (hβg a).mp (hsub (Finset.mem_insert_self a {b}))
      have hb_mem : b - g ∈ H :=
        (hβg b).mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have habH : a - b ∈ H := by
        have hxab : (a - g) - (b - g) = a - b := by
          rw [sub_eq_add_neg (a - g), sub_eq_add_neg a g, sub_eq_add_neg b g, neg_add_rev,
            neg_neg, ← add_assoc, add_assoc a (-g) g, neg_add_cancel, add_zero, ← sub_eq_add_neg]
        exact hxab ▸ H.sub_mem ha_mem hb_mem
      have hHeq : H = H₀ :=
        hℋ.eq_of_mem_of_mem_of_ne_zero hH hH₀ habH habH₀ (sub_ne_zero.mpr hab)
      subst hHeq
      ext x
      rw [hβg x]
      simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hxg
        have hxb : x - b = (x - g) - (b - g) := by
          rw [sub_eq_add_neg (x - g), sub_eq_add_neg x g, sub_eq_add_neg b g, neg_add_rev,
            neg_neg, ← add_assoc, add_assoc x (-g) g, neg_add_cancel, add_zero, ← sub_eq_add_neg]
        exact hxb ▸ H.sub_mem hxg hb_mem
      · intro hxb
        have hxg : x - g = (x - b) + (b - g) := by
          rw [sub_eq_add_neg x b, sub_eq_add_neg b g, ← add_assoc, add_assoc x (-b) b,
            neg_add_cancel, add_zero, ← sub_eq_add_neg]
        exact hxg ▸ H.add_mem hxb hb_mem
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro β hβ hsub
    rcases mem_rightCosetDevelopment_iff.mp hβ with ⟨H, hH, g, hβg⟩
    have ha_mem : a - g ∈ H := (hβg a).mp (hsub (Finset.mem_insert_self a {b}))
    have hb_mem : b - g ∈ H :=
      (hβg b).mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    have habH : a - b ∈ H := by
      have hxab : (a - g) - (b - g) = a - b := by
        rw [sub_eq_add_neg (a - g), sub_eq_add_neg a g, sub_eq_add_neg b g, neg_add_rev,
          neg_neg, ← add_assoc, add_assoc a (-g) g, neg_add_cancel, add_zero, ← sub_eq_add_neg]
      exact hxab ▸ H.sub_mem ha_mem hb_mem
    exact hex ⟨H, hH, habH⟩

/-- **Remark 3.2 (, part `(r1)`)**: In an arbitrary (possibly non-abelian) finite
group `G`, the right translates of the base blocks of an ordinary `(v, k, 1)`-DF (`2 ≤ k ≤ v`)
form a `G`-regular Steiner `2-(v, k, 1)` design. -/
theorem rem_nonabelian_ordinaryDF_r1 {G : Type*} [AddGroup G] [Fintype G]
    {ℱ : Finset (Finset G)} {k : ℕ} (hk : 2 ≤ k) (hkv : k ≤ Fintype.card G)
    (hℱ : IsNonAbelianOrdinaryDF ℱ k) :
    IsSteinerTwoDesign (rightTranslateDevelopment ℱ) (Fintype.card G) k ∧
      (rightTranslateDevelopment ℱ).IsGroupRegular G := by
  classical
  have hle : ∀ d : G, (ℱ.val.bind Finset.diffMultiset).count d ≤ 1 := fun d ↦ by
    have hbind : ℱ.val.bind Finset.diffMultiset = ((Finset.univ : Finset G).erase 0).val := by
      convert hℱ.2
    rw [hbind]
    exact Multiset.nodup_iff_count_le_one.mp ((Finset.univ : Finset G).erase 0).nodup d
  refine ⟨isSteinerTwoDesign_iff.mpr
      ⟨hk, hkv, Finset.isBIBD_iff.mpr ⟨rfl, Nat.zero_lt_one, ?_, ?_⟩⟩,
    isGroupRegular_rightTranslateDevelopment ℱ⟩
  · intro β hβ
    rcases mem_rightTranslateDevelopment_iff.mp hβ with ⟨B, hB, g, rfl⟩
    rw [Finset.card_image_of_injective _ (add_left_injective g)]
    exact hℱ.1 B hB
  · intro T hT
    rcases Finset.card_eq_two.mp hT with ⟨a, b, hab, rfl⟩
    rw [card_filter_rightTranslate_pair hle (fun B hB ↦ hℱ.1 B hB ▸ hk) hab]
    have hbind : ℱ.val.bind Finset.diffMultiset = ((Finset.univ : Finset G).erase 0).val := by
      convert hℱ.2
    rw [hbind]
    exact Multiset.count_eq_one_of_mem ((Finset.univ : Finset G).erase 0).nodup
      (Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hab, Finset.mem_univ _⟩)

/-- **Remark 3.2 (, part `(r2)`)**: In an arbitrary (possibly non-abelian) finite
group `G`, the right translates of `ℱ` together with all right cosets of subgroups in `ℋ` form
a `G`-regular Steiner `2-(v, k, 1)` design for any `(v, {k^s}, k, 1)`-DF (`2 ≤ k`). -/
theorem rem_nonabelian_partialSpreadDF_r2 {G : Type*} [AddGroup G] [Fintype G]
    {ℱ : Finset (Finset G)} {ℋ : Finset (AddSubgroup G)} {k s : ℕ} (hk : 2 ≤ k)
    (hℱ : IsNonAbelianPartialSpreadDF ℱ ℋ k s) :
    let ℬ : Finset (Finset G) := by
      classical
      exact rightTranslateDevelopment ℱ ∪ rightCosetDevelopment ℋ
    IsSteinerTwoDesign ℬ (Fintype.card G) k ∧ ℬ.IsGroupRegular G := by
  classical
  intro ℬ
  rcases hℱ with ⟨hℋ, hs, hcard, hbind⟩
  have hbind' : ℱ.val.bind Finset.diffMultiset =
      (Finset.univ.filter fun g : G ↦ ∀ H ∈ ℋ, g ∉ H).val := by
    convert hbind
  have hle : ∀ d : G, (ℱ.val.bind Finset.diffMultiset).count d ≤ 1 := fun d ↦ by
    rw [hbind', Finset.filter_val, Multiset.count_filter]
    split_ifs
    · exact le_of_eq (Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ d))
    · exact Nat.zero_le 1
  have hkv : k ≤ Fintype.card G := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp (hℋ.card.symm ▸ hs)
    have hleH : Nat.card H ≤ Nat.card G :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H.toSubgroup)
    rwa [hℋ.natCard_eq hH, Nat.card_eq_fintype_card] at hleH
  have hdisj : Disjoint (rightTranslateDevelopment ℱ) (rightCosetDevelopment ℋ) := by
    rw [Finset.disjoint_left]
    intro β hβ₁ hβ₂
    rcases mem_rightTranslateDevelopment_iff.mp hβ₁ with ⟨B, hB, g, hBg⟩
    rcases mem_rightCosetDevelopment_iff.mp hβ₂ with ⟨H, hH, g₀, hHg₀⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hcard B hB]; omega)
    have hxH : (x + g) - g₀ ∈ H := (hHg₀ (x + g)).mp (hBg ▸ Finset.mem_image_of_mem _ hx)
    have hyH : (y + g) - g₀ ∈ H := (hHg₀ (y + g)).mp (hBg ▸ Finset.mem_image_of_mem _ hy)
    have hx_sub : x - y ∈ H := by
      have heq : x - y = ((x + g) - g₀) - ((y + g) - g₀) := by
        have h1 : ((x + g) - g₀) - ((y + g) - g₀) = (x + g) - (y + g) := by
          rw [sub_eq_add_neg ((x + g) - g₀), sub_eq_add_neg (x + g) g₀,
            sub_eq_add_neg (y + g) g₀, neg_add_rev, neg_neg, ← add_assoc,
            add_assoc (x + g) (-g₀) g₀, neg_add_cancel, add_zero, ← sub_eq_add_neg]
        have h2 : (x + g) - (y + g) = x - y := by
          rw [sub_eq_add_neg, neg_add_rev, ← add_assoc, add_assoc x g (-g), add_neg_cancel,
            add_zero, ← sub_eq_add_neg]
        exact (h1.trans h2).symm
      exact heq ▸ H.sub_mem hxH hyH
    have hmem_diff : x - y ∈ B.diffMultiset :=
      Finset.mem_diffMultiset_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩
    have hpos : 0 < (ℱ.val.bind Finset.diffMultiset).count (x - y) :=
      Multiset.count_pos.mpr (Multiset.mem_bind.mpr ⟨B, hB, hmem_diff⟩)
    rw [hbind', Finset.filter_val, Multiset.count_filter,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)] at hpos
    split_ifs at hpos with hall
    · exact hall H hH hx_sub
    · exact Nat.lt_irrefl 0 hpos
  have hℬ_eq : ℬ = rightTranslateDevelopment ℱ ∪ rightCosetDevelopment ℋ := by
    dsimp only [ℬ]
  have hreg_ℬ : ℬ.IsGroupRegular G := by
    rw [Finset.isGroupRegular_iff]
    intro β hβ g
    rw [hℬ_eq] at hβ ⊢
    rcases Finset.mem_union.mp hβ with hβ₁ | hβ₂
    · exact Finset.mem_union_left _
        ((Finset.isGroupRegular_iff.mp
          (isGroupRegular_rightTranslateDevelopment ℱ)) β hβ₁ g)
    · exact Finset.mem_union_right _
        ((Finset.isGroupRegular_iff.mp
          (isGroupRegular_rightCosetDevelopment ℋ)) β hβ₂ g)
  refine ⟨isSteinerTwoDesign_iff.mpr
      ⟨hk, hkv, Finset.isBIBD_iff.mpr ⟨rfl, Nat.zero_lt_one, ?_, ?_⟩⟩,
    hreg_ℬ⟩
  · intro β hβ
    rw [hℬ_eq] at hβ
    rcases Finset.mem_union.mp hβ with hβ₁ | hβ₂
    · rcases mem_rightTranslateDevelopment_iff.mp hβ₁ with ⟨B, hB, g, rfl⟩
      rw [Finset.card_image_of_injective _ (add_left_injective g)]
      exact hcard B hB
    · rcases mem_rightCosetDevelopment_iff.mp hβ₂ with ⟨H, hH, g, hβg⟩
      have hβeq : β = (Finset.univ.filter (· ∈ H)).image (· + g) := by
        ext x
        rw [hβg x]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx ↦ ⟨x - g, hx, sub_add_cancel x g⟩,
          fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, add_sub_cancel_right]; exact hy⟩
      rw [hβeq, Finset.card_image_of_injective _ (add_left_injective g),
        ← Fintype.card_subtype (· ∈ H), ← Nat.card_eq_fintype_card (α := H)]
      exact hℋ.natCard_eq hH
  · intro T hT
    rcases Finset.card_eq_two.mp hT with ⟨a, b, hab, rfl⟩
    rw [hℬ_eq, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_filter_rightTranslate_pair hle (fun B hB ↦ hcard B hB ▸ hk) hab,
      card_filter_rightCoset_pair hℋ.isPartialSpread hab, hbind', Finset.filter_val,
      Multiset.count_filter, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)]
    by_cases hex : ∃ H ∈ ℋ, a - b ∈ H
    · have hnot : ¬ ∀ H ∈ ℋ, a - b ∉ H := fun h ↦ by rcases hex with ⟨H, hH, hx⟩; exact h H hH hx
      simp [hex, hnot]
    · simp [hex]

end RegularAndSpreadDF

section SuperRegularConditions

/-- **Proposition 3.3**: If `ℬ` is a `G`-super-regular Steiner `2-(v, k, 1)`
design on a finite abelian group `G`, then:
(i) `k • g = 0` for all `g : G`;
(ii) `v ≡ k [MOD k * (k - 1)]`;
(iii) `radical v = radical k`;
(iv) `¬ IsSinglyEven k` (`k % 4 ≠ 2`). -/
theorem prop_superRegular_necessary {G : Type*} [AddCommGroup G] [Fintype G]
    {ℬ : Finset (Finset G)} {v k : ℕ} (hst : IsSteinerTwoDesign ℬ v k)
    (hsup : ℬ.IsSuperRegular G) :
    (∀ g : G, k • g = 0) ∧ v ≡ k [MOD k * (k - 1)] ∧
      radical v = radical k ∧ ¬ IsSinglyEven k := by
  classical
  have hk2 : 2 ≤ k := hst.two_le_k
  have hkv : k ≤ v := hst.le_v
  have hℬ : ℬ.IsBIBD v k 1 := hst.isBIBD
  have hcardG : Fintype.card G = v := hℬ.card_ground
  have hnontriv : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  have h1 := hℬ.card_filter_subset_eq (Finset.card_pair hxy)
  obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (by omega : 0 < (ℬ.filter ({x, y} ⊆ ·)).card)
  have hB₀_mem : B₀ ∈ ℬ := (Finset.mem_filter.mp hB₀).1
  have htors : ∀ g : G, k • g = 0 := fun g ↦ by
    have hnsm := hsup.nsmul_eq_zero hB₀_mem g
    rwa [hℬ.card_block hB₀_mem] at hnsm
  have hmod_cases := AddSubgroup.exists_additive_df_of_superRegular_steiner_design hℬ hsup hk2
  have hnot1 : ¬ v ≡ 1 [MOD k * (k - 1)] := by
    intro h1mod
    have hdvd1 : k * (k - 1) ∣ v - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ v)).mp h1mod.symm
    have hkdvd1 : k ∣ v - 1 := (dvd_mul_right k (k - 1)).trans hdvd1
    obtain ⟨g, hg0⟩ := exists_ne (0 : G)
    have hord_k : addOrderOf g ∣ k := addOrderOf_dvd_of_nsmul_eq_zero (htors g)
    have hord_v1 : addOrderOf g ∣ v - 1 := hord_k.trans hkdvd1
    have hord_v : addOrderOf g ∣ v := hcardG ▸ addOrderOf_dvd_card
    have hord_1 : addOrderOf g ∣ 1 := by
      have hsub : addOrderOf g ∣ v - (v - 1) := Nat.dvd_sub hord_v hord_v1
      rwa [Nat.sub_sub_self (by omega)] at hsub
    exact hg0 (by rw [← one_smul ℕ g, ← Nat.dvd_one.mp hord_1, addOrderOf_nsmul_eq_zero])
  rcases hmod_cases with ⟨h1mod, _⟩ | ⟨hmodk, ℱ, ℋ, hs, hunif, hps, _, _, _⟩
  · exact (hnot1 h1mod).elim
  have hrad_dvd : radical v ∣ k :=
    (prop_strictly_additive_zeroSum_and_radical_dvd hst hsup.isZeroSumBlocks).2.1
  have hkdv : k ∣ v := by
    have hv_mod : v % k = 0 := by
      rw [← Nat.mod_mod_of_dvd v (dvd_mul_right k (k - 1)),
        hmodk, Nat.mod_mod_of_dvd k (dvd_mul_right k (k - 1)), Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hv_mod
  have hrad_eq : radical v = radical k := by
    refine radical_eq_of_forall_prime_dvd (by omega) (by omega) fun p hp ↦ ?_
    exact ⟨fun hpv ↦ (radical_dvd_nat_iff (by omega)).mp hrad_dvd p hp hpv,
      fun hpk ↦ hpk.trans hkdv⟩
  have hnsing : ¬ IsSinglyEven k := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp hs
    have hHcard : Fintype.card H = k := by
      rw [← Nat.card_eq_fintype_card]
      exact hunif.natCard_eq hH
    have hHsum : ∑ x : H, x = 0 := by
      apply Subtype.coe_injective
      have hcoe : ((∑ x : H, x : H) : G) = ∑ x : H, (x : G) :=
        map_sum H.subtype (fun x : H ↦ x) Finset.univ
      exact hcoe.trans (by convert hps.sum_subgroup_eq_zero hH)
    intro hsing
    exact not_isZeroSumGroup_of_isSinglyEven H (hHcard ▸ hsing) (isZeroSumGroup_iff.mpr hHsum)
  exact ⟨htors, hmodk, hrad_eq, hnsing⟩

/-- **Corollary to Proposition 3.3**: If there exists a `G`-super-regular `2-(v, k, 1)` design and
`p` is a prime divisor of `k` with `¬ p ^ 2 ∣ k`, then every `p`-power-torsion element of `G` has
order dividing `p`, and every Sylow `p`-subgroup of `Multiplicative G` is elementary abelian. -/
theorem cor_superRegular_sylow_elementaryAbelian {G : Type*} [AddCommGroup G] [Fintype G]
    {ℬ : Finset (Finset G)} {v k : ℕ} (hst : IsSteinerTwoDesign ℬ v k)
    (hsup : ℬ.IsSuperRegular G) {p : ℕ} [Fact p.Prime] (hp : p ∣ k) (hp2 : ¬ p ^ 2 ∣ k) :
    (∀ g : G, (∃ m : ℕ, p ^ m • g = 0) → p • g = 0) ∧
      ∀ P : Sylow p (Multiplicative G), Group.IsElementaryAbelianPGroup p P := by
  have hk_tors : ∀ g : G, k • g = 0 := (prop_superRegular_necessary hst hsup).1
  have hp_prime : p.Prime := Fact.out
  have hdiv : ∀ g : G, ∀ m : ℕ, p ^ m • g = 0 → p • g = 0 := fun g m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [pow_zero, one_smul] at hm
      rw [hm, smul_zero]
    · have hgcd_eq : Nat.gcd k (p ^ m) = p := by
        have h1 : Nat.gcd k (p ^ m) ∣ k := Nat.gcd_dvd_left k (p ^ m)
        have h2 : Nat.gcd k (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right k (p ^ m)
        obtain ⟨e, _, heq⟩ := (Nat.dvd_prime_pow hp_prime).mp h2
        have hp_dvd : p ∣ Nat.gcd k (p ^ m) := Nat.dvd_gcd hp (dvd_pow_self p hm_pos.ne')
        have he1 : 1 ≤ e := by
          rcases Nat.eq_zero_or_pos e with rfl | hepos
          · rw [heq, pow_zero] at hp_dvd
            exact False.elim (hp_prime.not_dvd_one hp_dvd)
          · exact hepos
        rcases eq_or_lt_of_le he1 with rfl | he2
        · rw [heq, pow_one]
        · exact False.elim (hp2 ((Nat.pow_dvd_pow p (by omega : 2 ≤ e)).trans (heq ▸ h1)))
      have hgcd_smul : Nat.gcd k (p ^ m) • g = 0 := by
        have hord := addOrderOf_dvd_of_nsmul_eq_zero (hk_tors g)
        have hord_pm := addOrderOf_dvd_of_nsmul_eq_zero hm
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd hord hord_pm)
      rwa [hgcd_eq] at hgcd_smul
  refine ⟨fun g ⟨m, hm⟩ ↦ hdiv g m hm, fun P ↦ ?_⟩
  rw [Group.isElementaryAbelianPGroup_iff]
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := P.2.1 x
  have hm' : ((x : Multiplicative G)) ^ (p ^ m) = 1 := Subtype.ext_iff.mp hm
  have hpm : (p ^ m) • Multiplicative.toAdd (x : Multiplicative G) = 0 := by
    rw [← toAdd_pow, hm', toAdd_one]
  have hpg : p • (Multiplicative.toAdd (x : Multiplicative G)) = 0 := hdiv _ m hpm
  exact Subtype.ext (Multiplicative.toAdd.injective
    (by rw [Subgroup.coe_pow, OneMemClass.coe_one, toAdd_pow, hpg, toAdd_one]))

/-- **Corollary to Proposition 3.3 (square-free case)**: If `ℬ` is a `G`-super-regular
`2-(v, k, 1)` design and `k` is square-free, then `G` is additively isomorphic to a direct product
of elementary abelian `p`-groups over the prime divisors `p` of `Nat.card G`. -/
theorem cor_superRegular_squarefree_directProduct {G : Type*} [AddCommGroup G] [Fintype G]
    {ℬ : Finset (Finset G)} {v k : ℕ} (hst : IsSteinerTwoDesign ℬ v k)
    (hsup : ℬ.IsSuperRegular G) (hsf : Squarefree k) :
    ∃ r : (Nat.card G).primeFactors → ℕ,
      Nonempty ((∀ p : (Nat.card G).primeFactors, Fin (r p) → ZMod p.1) ≃+ G) := by
  have hnec := prop_superRegular_necessary hst hsup
  have hrad : radical v = radical k := hnec.2.2.1
  have hvpos : 0 < v := by have := hst.two_le_k; have := hst.le_v; omega
  have hcardG : Fintype.card G = v := hst.isBIBD.card_ground
  let P : (p : (Nat.card (Multiplicative G)).primeFactors) → Sylow p.1 (Multiplicative G) :=
    fun p ↦ by
      have _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      exact Classical.arbitrary (Sylow p.1 (Multiplicative G))
  have hP_elem : ∀ p : (Nat.card (Multiplicative G)).primeFactors,
      Group.IsElementaryAbelianPGroup p.1 (P p) := fun p ↦ by
    have _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpdv : p.1 ∣ v := by
      rw [← hcardG, ← Nat.card_eq_fintype_card]
      exact Nat.dvd_of_mem_primeFactors p.2
    have hp_rad : p.1 ∣ radical k := by
      rw [← hrad]
      exact (prime_dvd_radical_iff hp_prime hvpos).mpr hpdv
    have hpk : p.1 ∣ k := hp_rad.trans (radical_dvd k)
    have hnp2 : ¬ p.1 ^ 2 ∣ k := fun hsq ↦
      hp_prime.ne_one (Nat.isUnit_iff.mp (hsf p.1 (by rwa [sq] at hsq)))
    exact (cor_superRegular_sylow_elementaryAbelian hst hsup hpk hnp2).2 (P p)
  have hP_iso : ∀ p : (Nat.card (Multiplicative G)).primeFactors,
      ∃ r : ℕ, Nonempty ((P p : Subgroup (Multiplicative G)) ≃*
        (Fin r → Multiplicative (ZMod p.1))) :=
    fun p ↦ by
      have _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      exact ⟨Group.rank (P p), (hP_elem p).nonempty_mulEquiv_pi_zmod⟩
  choose r hr using hP_iso
  have hdir := Group.IsNilpotent.sylowChoiceDirectProductEquiv P
  let eFin : (∀ p : (Nat.card (Multiplicative G)).primeFactors,
      Fin (r p) → Multiplicative (ZMod p.1)) ≃*
      (∀ p : (Nat.card (Multiplicative G)).primeFactors, (P p : Subgroup (Multiplicative G))) :=
    MulEquiv.piCongrRight fun p ↦ (Classical.choice (hr p)).symm
  let eMul : (∀ p : (Nat.card (Multiplicative G)).primeFactors,
      Fin (r p) → Multiplicative (ZMod p.1)) ≃* Multiplicative G :=
    eFin.trans hdir
  let r' : (Nat.card G).primeFactors → ℕ := fun p ↦ r ⟨p.1, p.2⟩
  refine ⟨r', ⟨?_⟩⟩
  exact
    { toFun := fun f ↦ Multiplicative.toAdd (eMul fun p i ↦ Multiplicative.ofAdd (f ⟨p.1, p.2⟩ i))
      invFun := fun g p i ↦
        Multiplicative.toAdd ((eMul.symm (Multiplicative.ofAdd g)) ⟨p.1, p.2⟩ i)
      left_inv := fun f ↦ by
        ext p i
        change Multiplicative.toAdd
          ((eMul.symm (eMul fun q j ↦ Multiplicative.ofAdd (f ⟨q.1, q.2⟩ j))) ⟨p.1, p.2⟩ i) =
          f p i
        rw [eMul.symm_apply_apply]
        rfl
      right_inv := fun g ↦ by
        change Multiplicative.toAdd (eMul (eMul.symm (Multiplicative.ofAdd g))) = g
        rw [eMul.apply_symm_apply]
        rfl
      map_add' := fun f₁ f₂ ↦ by
        have hmul : (fun (p : (Nat.card (Multiplicative G)).primeFactors) i ↦
              Multiplicative.ofAdd ((f₁ + f₂) ⟨p.1, p.2⟩ i)) =
            (fun (p : (Nat.card (Multiplicative G)).primeFactors) i ↦
              Multiplicative.ofAdd (f₁ ⟨p.1, p.2⟩ i)) *
              (fun (p : (Nat.card (Multiplicative G)).primeFactors) i ↦
              Multiplicative.ofAdd (f₂ ⟨p.1, p.2⟩ i)) := by
          ext p i
          exact ofAdd_add (f₁ ⟨p.1, p.2⟩ i) (f₂ ⟨p.1, p.2⟩ i)
        change Multiplicative.toAdd
            (eMul fun p i ↦ Multiplicative.ofAdd ((f₁ + f₂) ⟨p.1, p.2⟩ i)) =
          Multiplicative.toAdd
            (eMul fun p i ↦ Multiplicative.ofAdd (f₁ ⟨p.1, p.2⟩ i)) +
          Multiplicative.toAdd
            (eMul fun p i ↦ Multiplicative.ofAdd (f₂ ⟨p.1, p.2⟩ i))
        rw [hmul, map_mul, toAdd_mul] }

/-- **Lemma 3.4**: A `G`-super-regular `2-(v, k, 1)` design exists on a
finite abelian group `G` of order `v` (`2 ≤ k`) iff:
(i) `∀ g : G, k • g = 0`,
(ii) `v ≡ k [MOD k * (k - 1)]`, and
there exists a simple additive `(G, ℋ, k, 1)` partial-spread DF with uniform partial spread `ℋ` of
type `{k^s}` (`0 < s`). -/
theorem lem_superRegular_iff_additiveDF {G : Type*} [AddCommGroup G] [Fintype G]
    {v k : ℕ} (hv : Fintype.card G = v) (hk : 2 ≤ k) :
    ExistsSuperRegularSteinerDesignUnder G v k ↔
      (∀ g : G, k • g = 0) ∧ v ≡ k [MOD k * (k - 1)] ∧
        ∃ (ℱ : Finset (Finset G)) (ℋ : Finset (AddSubgroup G)) (s : ℕ),
          0 < s ∧ AddSubgroup.IsUniformPartialSpread ℋ k s ∧
            AddSubgroup.IsSimpleAdditivePartialSpreadDF ℱ ℋ k 1 := by
  classical
  rw [existsSuperRegularSteinerDesignUnder_iff]
  constructor
  · rintro ⟨ℬ, hst, hsup⟩
    have hnec := prop_superRegular_necessary hst hsup
    refine ⟨hnec.1, hnec.2.1, ?_⟩
    rcases AddSubgroup.exists_additive_df_of_superRegular_steiner_design hst.isBIBD hsup hk with
      ⟨h1, _⟩ | ⟨_, ℱ, ℋ, hs, hunif, hps, _⟩
    · exact (not_modEq_one_and_k hk h1 hnec.2.1).elim
    · exact ⟨ℱ, ℋ, ℋ.card, hs, hunif, hps⟩
  · rintro ⟨htors, _, ℱ, ℋ, s, hs, hunif, hps⟩
    have hkv : k ≤ v := by
      obtain ⟨H, hH⟩ := Finset.card_pos.mp (hunif.card.symm ▸ hs)
      have hdvd := Subgroup.card_subgroup_dvd_card H.toSubgroup
      change Nat.card H ∣ Nat.card G at hdvd
      rw [hunif.natCard_eq hH, Nat.card_eq_fintype_card, hv] at hdvd
      exact Nat.le_of_dvd (hv ▸ Fintype.card_pos) hdvd
    exact ⟨AddSubgroup.simplePartialSpreadDevelopment ℱ ℋ,
      isSteinerTwoDesign_iff.mpr
        ⟨hk, hkv, hv ▸ hps.isSimplePartialSpreadDF.isBIBD_simplePartialSpreadDevelopment hunif hk⟩,
      hps.isSuperRegular_simplePartialSpreadDevelopment hunif htors⟩

end SuperRegularConditions

section AdditiveExtensionLifting

private def liftCoordHom (G F K : Type*) [AddGroup G] [Field F] [Field K] [Algebra F K]
    (s : Kˣ) : G × F →+ G × K where
  toFun p := (p.1, (s : K) * algebraMap F K p.2)
  map_zero' := by simp
  map_add' p q := by
    ext
    · rfl
    · dsimp only [Prod.snd_add]
      rw [map_add, mul_add]

private lemma liftCoordHom_injective {G F K : Type*} [AddGroup G] [Field F] [Field K]
    [Algebra F K] (s : Kˣ) : Function.Injective (liftCoordHom G F K s) := by
  intro p q h
  have h1 : p.1 = q.1 := (Prod.mk.inj h).1
  have h2 : (s : K) * algebraMap F K p.2 = (s : K) * algebraMap F K q.2 := (Prod.mk.inj h).2
  exact Prod.ext h1 ((algebraMap F K).injective (mul_left_cancel₀ s.ne_zero h2))

/-- **Lemma 3.5 (arbitrary extension field form)**: Given a finite field `F` with `ringChar F ∣ k`,
`|F| ≡ 1 [MOD k - 1]`, a zero-sum group `G` of order `k` (`2 ≤ k`), and a simple additive
`(G × F, G × {0}, k, 1)`-DF `ℱ`, any finite extension field `K` of `F` (`[Algebra F K]`) admits a
`(G × K)`-super-regular `2-(k * |K|, k, 1)` design. -/
theorem lem_additive_kq_of_algebra {G F K : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {k : ℕ} (hk : 2 ≤ k)
    (hGcard : Fintype.card G = k) (hGzs : IsZeroSumGroup G) (hchar : ringChar F ∣ k)
    (hmod : Fintype.card F ≡ 1 [MOD k - 1]) {ℱ : Finset (Finset (G × F))}
    (hℱ : AddSubgroup.IsSimpleAdditiveRelativeDF ℱ (leftZeroSubgroup G F) k 1) :
    ExistsSuperRegularSteinerDesignUnder (G × K) (k * Fintype.card K) k := by
  classical
  let U : Subgroup Kˣ := (Units.map (algebraMap F K : F →* K)).range
  let _ : Fintype (Kˣ ⧸ U) := Fintype.ofFinite (Kˣ ⧸ U)
  let S : Finset Kˣ := (Finset.univ : Finset (Kˣ ⧸ U)).image Quotient.out
  have exists_unique_coset_rep : ∀ z : Kˣ, ∃! s ∈ S, s⁻¹ * z ∈ U := fun z ↦ by
    refine ⟨Quotient.out (z : Kˣ ⧸ U), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
    · have hq : ((Quotient.out (z : Kˣ ⧸ U) : Kˣ) : Kˣ ⧸ U) = (z : Kˣ ⧸ U) :=
        Quotient.out_eq (z : Kˣ ⧸ U)
      exact QuotientGroup.eq.mp hq
    · rintro s₁ ⟨hs₁, hz₁⟩
      rcases Finset.mem_image.mp hs₁ with ⟨q, _, rfl⟩
      have hq₁ : ((q.out : Kˣ) : Kˣ ⧸ U) = (z : Kˣ ⧸ U) := QuotientGroup.eq.mpr hz₁
      have hq₂ : q = (z : Kˣ ⧸ U) := (Quotient.out_eq q).symm.trans hq₁
      rw [hq₂]
  let ℱ' : Finset (Finset (G × K)) :=
    (ℱ ×ˢ S).image fun p ↦ p.1.map ⟨liftCoordHom G F K p.2, liftCoordHom_injective p.2⟩
  have hℱps : AddSubgroup.IsPartialSpreadDF ℱ.val {leftZeroSubgroup G F} k 1 :=
    AddSubgroup.isRelativeDF_iff.mp hℱ.isAdditiveRelativeDF.isRelativeDF
  have hd_nonzero : ∀ B ∈ ℱ, ∀ d ∈ B.diffMultiset, d.2 ≠ 0 := by
    intro B hB d hd hdz
    have hmem : d ∈ leftZeroSubgroup G F := mem_leftZeroSubgroup_iff.mpr hdz
    have h0 := hℱps.count_bind_diffMultiset_of_mem (Finset.mem_singleton_self _) hmem
    have hpos : 0 < (ℱ.val.bind Finset.diffMultiset).count d :=
      Multiset.count_pos.mpr (Multiset.mem_bind.mpr ⟨B, hB, hd⟩)
    omega
  have hinjOn : Set.InjOn (fun p : Finset (G × F) × Kˣ ↦
      p.1.map ⟨liftCoordHom G F K p.2, liftCoordHom_injective p.2⟩) (ℱ ×ˢ S : Finset _) := by
    rintro ⟨B₁, s₁⟩ h₁ ⟨B₂, s₂⟩ h₂ heq
    rw [Finset.coe_product] at h₁ h₂
    rcases h₁ with ⟨hB₁, hs₁⟩
    rcases h₂ with ⟨hB₂, hs₂⟩
    have hdiff_pos : 0 < B₁.diffMultiset.card := by
      rw [Finset.card_diffMultiset, hℱps.card_block hB₁]
      exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨d₁, hd₁⟩ := Multiset.card_pos_iff_exists_mem.mp hdiff_pos
    have hd₁_snd : d₁.2 ≠ 0 := hd_nonzero B₁ hB₁ d₁ hd₁
    have hdiff_eq : (B₁.map ⟨liftCoordHom G F K s₁, liftCoordHom_injective s₁⟩).diffMultiset =
        (B₂.map ⟨liftCoordHom G F K s₂, liftCoordHom_injective s₂⟩).diffMultiset :=
      congrArg Finset.diffMultiset heq
    rw [Finset.diffMultiset_map (liftCoordHom G F K s₁) (liftCoordHom_injective s₁),
      Finset.diffMultiset_map (liftCoordHom G F K s₂) (liftCoordHom_injective s₂)] at hdiff_eq
    have hmem2 : liftCoordHom G F K s₁ d₁ ∈
        B₂.diffMultiset.map (liftCoordHom G F K s₂) := by
      rw [← hdiff_eq]
      exact Multiset.mem_map_of_mem _ hd₁
    rcases Multiset.mem_map.mp hmem2 with ⟨d₂, hd₂, hd_eq⟩
    have hd₂_snd : d₂.2 ≠ 0 := hd_nonzero B₂ hB₂ d₂ hd₂
    have hsnd : (s₂ : K) * algebraMap F K d₂.2 = (s₁ : K) * algebraMap F K d₁.2 :=
      congrArg Prod.snd hd_eq
    let u₁ : Fˣ := Units.mk0 d₁.2 hd₁_snd
    let u₂ : Fˣ := Units.mk0 d₂.2 hd₂_snd
    have hprod_eq : s₁ * Units.map (algebraMap F K : F →* K) u₁ =
        s₂ * Units.map (algebraMap F K : F →* K) u₂ := by
      ext
      simpa [u₁, u₂] using hsnd.symm
    have hs₁_in : s₁⁻¹ * (s₁ * Units.map (algebraMap F K : F →* K) u₁) ∈ U := by
      rw [← mul_assoc, inv_mul_cancel, one_mul]
      exact ⟨u₁, rfl⟩
    have hs₂_in : s₂⁻¹ * (s₁ * Units.map (algebraMap F K : F →* K) u₁) ∈ U := by
      rw [hprod_eq, ← mul_assoc, inv_mul_cancel, one_mul]
      exact ⟨u₂, rfl⟩
    have hs_uniq := exists_unique_coset_rep (s₁ * Units.map (algebraMap F K : F →* K) u₁)
    obtain ⟨s₀, _, huniq⟩ := hs_uniq
    have hs_eq : s₁ = s₂ := (huniq s₁ ⟨hs₁, hs₁_in⟩).trans (huniq s₂ ⟨hs₂, hs₂_in⟩).symm
    subst hs_eq
    have hB_eq : B₁ = B₂ := by
      ext x
      have hx : liftCoordHom G F K s₁ x ∈
          B₁.map ⟨liftCoordHom G F K s₁, liftCoordHom_injective s₁⟩ ↔
          liftCoordHom G F K s₁ x ∈
          B₂.map ⟨liftCoordHom G F K s₁, liftCoordHom_injective s₁⟩ := by
        dsimp only at heq
        rw [heq]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
        (liftCoordHom_injective s₁).eq_iff, exists_eq_right] at hx
      exact hx
    exact Prod.ext hB_eq rfl
  have hℱ'_val : ℱ'.val = (ℱ ×ˢ S).val.map fun p ↦
      p.1.map ⟨liftCoordHom G F K p.2, liftCoordHom_injective p.2⟩ := by
    rw [Finset.image_val_of_injOn hinjOn]
  have hℱ'_bind : ℱ'.val.bind Finset.diffMultiset =
      (ℱ ×ˢ S).val.bind fun p ↦ p.1.diffMultiset.map (liftCoordHom G F K p.2) := by
    rw [hℱ'_val, Multiset.bind_map]
    refine Multiset.bind_congr fun p _ ↦ ?_
    exact Finset.diffMultiset_map (liftCoordHom G F K p.2) (liftCoordHom_injective p.2) p.1
  have hℱ'_rel : AddSubgroup.IsSimpleAdditiveRelativeDF ℱ' (leftZeroSubgroup G K) k 1 := by
    rw [AddSubgroup.isSimpleAdditiveRelativeDF_iff, AddSubgroup.isAdditiveRelativeDF_iff,
      AddSubgroup.isRelativeDF_iff, AddSubgroup.isPartialSpreadDF_iff]
    refine ⟨⟨AddSubgroup.isPartialSpread_singleton _, Nat.zero_lt_one, ?_, ?_⟩, ?_⟩
    · intro B' hB'
      rcases Finset.mem_image.mp hB' with ⟨⟨B, s⟩, hp, rfl⟩
      rw [Finset.card_map]
      exact hℱps.card_block (Finset.mem_product.mp hp).1
    · ext d
      have hrhs :
          (Finset.univ.filter fun g : G × K ↦
            ∀ H ∈ ({leftZeroSubgroup G K} : Finset (AddSubgroup (G × K))), g ∉ H).val.count d =
            if d.2 = 0 then 0 else 1 := by
        rw [Finset.filter_val, Multiset.count_filter,
          Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ d)]
        by_cases hdz : d.2 = 0
        · simp [hdz]
        · simp [hdz]
      have hcount_sum : (ℱ'.val.bind Finset.diffMultiset).count d =
          ∑ p ∈ ℱ ×ˢ S, (p.1.diffMultiset.map (liftCoordHom G F K p.2)).count d := by
        rw [hℱ'_bind, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
      rw [one_smul]
      refine Eq.trans (b := if d.2 = 0 then 0 else 1) ?_ (by convert hrhs.symm)
      rw [hcount_sum, Finset.sum_product]
      split_ifs with hdz
      · refine Finset.sum_eq_zero fun B hB ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        rw [Multiset.count_eq_zero]
        rintro hmem
        rcases Multiset.mem_map.mp hmem with ⟨d₀, hd₀, hd₀_eq⟩
        have hmul0 : (s : K) * algebraMap F K d₀.2 = 0 := by
          have := congrArg Prod.snd hd₀_eq
          simpa [liftCoordHom, hdz] using this
        have hd₀_snd : d₀.2 = 0 :=
          (algebraMap F K).injective (by simpa using mul_eq_zero.mp hmul0 |>.resolve_left s.ne_zero)
        exact hd_nonzero B hB d₀ hd₀ hd₀_snd
      · let z : Kˣ := Units.mk0 d.2 hdz
        obtain ⟨s₀, ⟨hs₀_mem, hs₀_in⟩, hs₀_uniq⟩ := exists_unique_coset_rep z
        rcases hs₀_in with ⟨u₀, hu₀⟩
        have hz_eq : (s₀ : K) * algebraMap F K (u₀ : F) = d.2 := by
          have := congrArg Units.val hu₀
          simpa [z] using congrArg ((s₀ : K) * ·) this
        let d₀ : G × F := (d.1, (u₀ : F))
        have hlift_iff : ∀ s ∈ S, ∀ a : G × F,
            liftCoordHom G F K s a = d ↔ s = s₀ ∧ a = d₀ := by
          intro s hs a
          constructor
          · intro ha
            have ha1 : a.1 = d.1 := congrArg Prod.fst ha
            have ha2 : (s : K) * algebraMap F K a.2 = d.2 := congrArg Prod.snd ha
            have ha2_ne : a.2 ≠ 0 := fun ha0 ↦ hdz (by rw [← ha2, ha0, map_zero, mul_zero])
            have hs_in : s⁻¹ * z ∈ U := by
              refine ⟨Units.mk0 a.2 ha2_ne, ?_⟩
              refine eq_inv_mul_iff_mul_eq.mpr ?_
              ext
              exact ha2
            have hseq : s = s₀ := hs₀_uniq s ⟨hs, hs_in⟩
            subst hseq
            have ha2' : a.2 = (u₀ : F) := by
              apply (algebraMap F K).injective
              apply mul_left_cancel₀ s.ne_zero
              exact ha2.trans hz_eq.symm
            exact ⟨rfl, Prod.ext ha1 ha2'⟩
          · rintro ⟨rfl, rfl⟩
            exact Prod.ext rfl hz_eq
        have hinner : ∀ B ∈ ℱ,
            ∑ s ∈ S, (B.diffMultiset.map (liftCoordHom G F K s)).count d =
              B.diffMultiset.count d₀ := fun B _ ↦ by
          rw [Finset.sum_eq_single s₀]
          · rw [← (hlift_iff s₀ hs₀_mem d₀).mpr ⟨rfl, rfl⟩,
              Multiset.count_map_eq_count' _ _ (liftCoordHom_injective s₀)]
          · intro s hs hne
            rw [Multiset.count_eq_zero]
            intro hmem
            rcases Multiset.mem_map.mp hmem with ⟨a, _, ha⟩
            exact hne ((hlift_iff s hs a).mp ha).1
          · intro hnot
            exact (hnot hs₀_mem).elim
        rw [Finset.sum_congr rfl hinner, Finset.sum_eq_multiset_sum, ← Multiset.count_bind]
        have hd₀_notin : ∀ H ∈ ({leftZeroSubgroup G F} : Finset (AddSubgroup (G × F))), d₀ ∉ H := by
          intro H hH hmem
          rw [Finset.mem_singleton] at hH
          subst hH
          exact u₀.ne_zero (mem_leftZeroSubgroup_iff.mp hmem)
        exact hℱps.count_bind_diffMultiset_of_forall_notMem hd₀_notin
    · intro B' hB'
      rcases Finset.mem_image.mp hB' with ⟨⟨B, s⟩, hp, rfl⟩
      rw [Finset.sum_map]
      change ∑ x ∈ B, liftCoordHom G F K s x = 0
      rw [← map_sum (liftCoordHom G F K s), hℱ.sum_eq_zero (Finset.mem_product.mp hp).1, map_zero]
  have hℱ'_ps : AddSubgroup.IsSimpleAdditivePartialSpreadDF ℱ' {leftZeroSubgroup G K} k 1 :=
    AddSubgroup.isSimpleAdditivePartialSpreadDF_singleton_iff.mpr
      ⟨hℱ'_rel, sum_leftZeroSubgroup_eq_zero hGzs⟩
  have hunif : AddSubgroup.IsUniformPartialSpread ({leftZeroSubgroup G K} : Finset _) k 1 := by
    rw [AddSubgroup.isUniformPartialSpread_iff]
    refine ⟨AddSubgroup.isPartialSpread_singleton _, Finset.card_singleton _, fun H hH ↦ ?_⟩
    rw [Finset.mem_singleton] at hH
    subst hH
    rw [natCard_leftZeroSubgroup, Nat.card_eq_fintype_card, hGcard]
  have htors : ∀ p : G × K, k • p = 0 := fun ⟨g, y⟩ ↦ by
    have hg : k • g = 0 := hGcard ▸ card_nsmul_eq_zero
    have hcharK : CharP K (ringChar F) :=
      charP_of_injective_ringHom (algebraMap F K).injective (ringChar F)
    have hkK : (k : K) = 0 := (CharP.cast_eq_zero_iff K (ringChar F) k).mpr hchar
    have hy : k • y = 0 := by rw [nsmul_eq_mul, hkK, zero_mul]
    exact Prod.ext hg hy
  have hmod_K : k * Fintype.card K ≡ k [MOD k * (k - 1)] := by
    have h1 : Fintype.card K ≡ 1 [MOD k - 1] := by
      rw [Module.card_eq_pow_finrank (K := F) (V := K)]
      have hp := hmod.pow (Module.finrank F K)
      rwa [one_pow] at hp
    rw [Nat.ModEq] at h1 ⊢
    calc (k * Fintype.card K) % (k * (k - 1))
        = k * (Fintype.card K % (k - 1)) := Nat.mul_mod_mul_left k (Fintype.card K) (k - 1)
      _ = k * (1 % (k - 1)) := by rw [h1]
      _ = (k * 1) % (k * (k - 1)) := (Nat.mul_mod_mul_left k 1 (k - 1)).symm
      _ = k % (k * (k - 1)) := by rw [mul_one]
  refine (lem_superRegular_iff_additiveDF (G := G × K)
      (by rw [Fintype.card_prod, hGcard]) hk).mpr
    ⟨htors, hmod_K, ℱ', {leftZeroSubgroup G K}, 1, Nat.zero_lt_one, hunif, hℱ'_ps⟩

/-- **Lemma 3.5**: If `G` is a zero-sum group of order `k`
(`2 ≤ k`), `F` is a finite field of order `q` with `ringChar F ∣ k` and `q ≡ 1 [MOD k - 1]`,
and there exists an additive `(G × F, G × {0}, k, 1)`-DF, then for every `n ≥ 1` there exists a
`(G × K)`-super-regular `2-(k * q^n, k, 1)` design for a finite extension `K / F` of cardinality
`q^n`. -/
theorem lem_additive_kq_superRegular {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k) (hGcard : Fintype.card G = k)
    (hGzs : IsZeroSumGroup G) (hchar : ringChar F ∣ k) (hmod : Fintype.card F ≡ 1 [MOD k - 1])
    {ℱ : Finset (Finset (G × F))}
    (hℱ : AddSubgroup.IsSimpleAdditiveRelativeDF ℱ (leftZeroSubgroup G F) k 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K),
      Fintype.card K = Fintype.card F ^ n ∧
        ExistsSuperRegularSteinerDesignUnder (G × K) (k * Fintype.card F ^ n) k := by
  classical
  obtain ⟨p, hcharP⟩ := CharP.exists F
  let _ : CharP F p := hcharP
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hrc : ringChar F = p := ringChar.eq F p
  obtain ⟨e, hp_prime, hFcard⟩ := FiniteField.card F p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  let m := Module.finrank (ZMod p) F
  have hm_eq : m = (e : ℕ) := by
    have hm1 : p ^ (e : ℕ) = p ^ m := by
      have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
      rwa [ZMod.card, hFcard] at hc
    exact (Nat.pow_right_injective hp_prime.two_le hm1).symm
  have hmn : m * n ≠ 0 := by rw [hm_eq]; exact Nat.mul_ne_zero e.pos.ne' (by omega)
  let K := GaloisField p (m * n)
  let _ : Fintype K := Fintype.ofFinite K
  have hGal_fr : Module.finrank (ZMod p) K = m * n := GaloisField.finrank p hmn
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) K := by
    rw [hGal_fr]
    exact dvd_mul_right m n
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let _ : Algebra F K := φ.toRingHom.toAlgebra
  have hKcard : Fintype.card K = Fintype.card F ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (m * n) hmn, hFcard, hm_eq, pow_mul]
  have hsr := lem_additive_kq_of_algebra (K := K) hk hGcard hGzs hchar hmod hℱ
  rw [hKcard] at hsr
  exact ⟨K, inferInstance, inferInstance, hKcard, hsr⟩

end AdditiveExtensionLifting

end Papers.arxiv_2202_04588

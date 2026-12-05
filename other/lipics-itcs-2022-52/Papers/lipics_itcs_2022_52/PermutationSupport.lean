module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.SubMulAction.Pointwise
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Permutation Supports, Bochert's Theorem, and Dixon–Mortimer Theorem 5.2B

This module formalizes the permutation-group support infrastructure used in the paper:

* Pointwise stabilizers (`pointwiseStab`) and supports of permutation subgroups (Definition 11).
* Closure of symmetric-group supports under intersection when `A ∪ B ≠ univ` (Lemma 13,
  Blass–Gurevich–Shelah [3, Lemma 26]) and uniqueness of canonical supports of size `< |Y| / 2`.
* Bochert's Theorem (1889): any primitive permutation group on `n` points not containing `Alt_n`
  has index at least `⌊(n + 1) / 2⌋!` in `Sym_n`.
* Theorem 15 (Dixon–Mortimer Theorem 5.2B): for `|Y| = n > 8` and `1 ≤ k ≤ n / 4`, any subgroup
  `G ≤ Alt_Y` of index `< n.choose k` contains the pointwise stabilizer in `Alt_Y` of some
  subset `X ⊆ Y` of size `< k`.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset MulAction
open scoped Pointwise

public section

/-! ### Pointwise stabilizers and supports (Definition 11 & Lemma 13) -/

/-- The pointwise stabilizer of a set `S ⊆ Y` inside a permutation subgroup `G ≤ Sym_Y`. -/
def pointwiseStab {Y : Type*} (G : Subgroup (Perm Y)) (S : Set Y) : Subgroup (Perm Y) where
  carrier := {σ | σ ∈ G ∧ ∀ y ∈ S, σ y = y}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσS⟩ ⟨hτ, hτS⟩
    exact ⟨G.mul_mem hσ hτ, fun y hy => by simp [hσS y hy, hτS y hy]⟩
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨hσ, hσS⟩
    refine ⟨G.inv_mem hσ, fun y hy => ?_⟩
    exact σ.injective (by simp [hσS y hy])

/-- Membership in `pointwiseStab G S`. -/
@[simp]
theorem mem_pointwiseStab {Y : Type*} {G : Subgroup (Perm Y)} {S : Set Y} {σ : Perm Y} :
    σ ∈ pointwiseStab G S ↔ σ ∈ G ∧ ∀ y ∈ S, σ y = y :=
  Iff.rfl

/-- `pointwiseStab G S` is a subgroup of `G`. -/
theorem pointwiseStab_le {Y : Type*} (G : Subgroup (Perm Y)) (S : Set Y) :
    pointwiseStab G S ≤ G :=
  fun _ h => h.1

/-- `pointwiseStab G` is antitone in the set `S`. -/
theorem pointwiseStab_anti {Y : Type*} (G : Subgroup (Perm Y)) {S T : Set Y} (h : S ⊆ T) :
    pointwiseStab G T ≤ pointwiseStab G S :=
  fun _ ⟨hG, hT⟩ => ⟨hG, fun y hy => hT y (h hy)⟩

/-- **Definition 11 (Support of a subgroup)**: a subset `S ⊆ Y` is a support of `H ≤ G`
relative to `G ≤ Sym_Y` if `pointwiseStab G S ≤ H`. -/
def IsSubgroupSupport {Y : Type*} (G H : Subgroup (Perm Y)) (S : Set Y) : Prop :=
  pointwiseStab G S ≤ H

/-- A support relative to the full symmetric group `Sym_Y`. -/
abbrev IsSymSupport {Y : Type*} (H : Subgroup (Perm Y)) (S : Set Y) : Prop :=
  IsSubgroupSupport (⊤ : Subgroup (Perm Y)) H S

/-- Conjugation identity for swaps: `(x z)(y z)(x z) = (x y)` for distinct `x, y, z`. -/
private theorem swap_conj_swap {Y : Type*} [DecidableEq Y] {x y z : Y}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Equiv.swap x y = Equiv.swap x z * Equiv.swap y z * Equiv.swap x z := by
  ext w
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- **Lemma 13 ([3, Lemma 26])**: Let `H ≤ Sym_Y` (for finite `Y`) and let `A, B ⊆ Y` be
supports of `H` in `Sym_Y`. If `A ∪ B ≠ Set.univ`, then `A ∩ B` is a support of `H`. -/
theorem isSymSupport_inter {Y : Type*} [Finite Y]
    {H : Subgroup (Perm Y)} {A B : Set Y}
    (hA : IsSymSupport H A) (hB : IsSymSupport H B) (hAB : A ∪ B ≠ Set.univ) :
    IsSymSupport H (A ∩ B) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have hz : ∃ z : Y, z ∉ A ∧ z ∉ B := by
    by_contra h
    push Not at h
    apply hAB
    ext y
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hyA : y ∈ A
    · exact Or.inl hyA
    · exact Or.inr (h y hyA)
  obtain ⟨z, hzA, hzB⟩ := hz
  -- Helper: any swap of two elements outside `A` (resp. `B`) belongs to `H`.
  have hswapA : ∀ x y : Y, x ∉ A → y ∉ A → Equiv.swap x y ∈ H := fun x y hx hy =>
    hA ⟨trivial, fun w hw =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hw)) (fun h => hy (h ▸ hw))⟩
  have hswapB : ∀ x y : Y, x ∉ B → y ∉ B → Equiv.swap x y ∈ H := fun x y hx hy =>
    hB ⟨trivial, fun w hw =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hw)) (fun h => hy (h ▸ hw))⟩
  -- Every transposition supported outside `A ∩ B` lies in `H`.
  have hswap : ∀ x y : Y, x ∉ A ∩ B → y ∉ A ∩ B → Equiv.swap x y ∈ H := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy; rw [Equiv.swap_self]; exact H.one_mem
    · by_cases hxA : x ∈ A
      · have hxB : x ∉ B := fun h => hx ⟨hxA, h⟩
        by_cases hyB : y ∈ B
        · have hyA : y ∉ A := fun h => hy ⟨h, hyB⟩
          have hne_xz : x ≠ z := fun h => hzA (h ▸ hxA)
          have hne_yz : y ≠ z := fun h => hzB (h ▸ hyB)
          rw [swap_conj_swap hxy hne_xz hne_yz]
          exact H.mul_mem (H.mul_mem (hswapB x z hxB hzB) (hswapA y z hyA hzA))
            (hswapB x z hxB hzB)
        · exact hswapB x y hxB hyB
      · by_cases hyA : y ∈ A
        · have hyB : y ∉ B := fun h => hy ⟨hyA, h⟩
          rw [Equiv.swap_comm]
          have hne_yz : y ≠ z := fun h => hzA (h ▸ hyA)
          by_cases hxz : x = z
          · subst hxz; exact hswapB y x hyB hzB
          · rw [swap_conj_swap (Ne.symm hxy) hne_yz hxz]
            exact H.mul_mem (H.mul_mem (hswapB y z hyB hzB) (hswapA x z hxA hzA))
              (hswapB y z hyB hzB)
        · exact hswapA x y hxA hyA
  -- Every permutation fixing `A ∩ B` pointwise is a product of swaps outside `A ∩ B`.
  intro σ ⟨_, hσ⟩
  suffices ∀ n (τ : Perm Y), τ.support.card = n → (∀ y ∈ A ∩ B, τ y = y) → τ ∈ H from
    this σ.support.card σ rfl hσ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ hcard hτ
    by_cases h1 : τ = 1
    · subst h1; exact H.one_mem
    · obtain ⟨x, hx⟩ : τ.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact h1 (Perm.support_eq_empty_iff.mp hemp)
      have hxne : τ x ≠ x := Perm.mem_support.mp hx
      have hxAB : x ∉ A ∩ B := fun h => hxne (hτ x h)
      have hτxAB : τ x ∉ A ∩ B := fun h => hxne (τ.injective (hτ (τ x) h))
      let τ' := Equiv.swap x (τ x) * τ
      have hτ'fix : ∀ y ∈ A ∩ B, τ' y = y := by
        intro y hy
        simp only [τ', Perm.mul_apply, hτ y hy]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hxAB (h ▸ hy)) (fun h => hτxAB (h ▸ hy))
      have hτ'supp : τ'.support ⊆ τ.support.erase x := by
        intro y hy
        rw [Finset.mem_erase, Perm.mem_support]
        have hy' : τ' y ≠ y := Perm.mem_support.mp hy
        refine ⟨?_, ?_⟩
        · intro hyx
          subst hyx
          simp [τ', Perm.mul_apply] at hy'
        · intro hfix
          apply hy'
          simp only [τ', Perm.mul_apply, hfix]
          by_cases hyx : y = x
          · subst hyx; exact absurd hfix hxne
          · by_cases hyτx : y = τ x
            · subst hyτx; exact absurd (τ.injective hfix) hxne
            · exact Equiv.swap_apply_of_ne_of_ne hyx hyτx
      have hlt : τ'.support.card < n := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_le_card hτ'supp) (Finset.card_erase_lt_of_mem hx)
      have hτ'H : τ' ∈ H := ih τ'.support.card hlt τ' rfl hτ'fix
      have hswH : Equiv.swap x (τ x) ∈ H := hswap x (τ x) hxAB hτxAB
      have hτeq : τ = Equiv.swap x (τ x) * τ' := by
        simp [τ', ← mul_assoc]
      rw [hτeq]
      exact H.mul_mem hswH hτ'H

/-- Corollary of Lemma 13: any two minimum-size supports of `H ≤ Sym_Y` of size `< |Y| / 2`
are equal (uniqueness of the canonical support `sp`). -/
theorem unique_min_symSupport {Y : Type*} [Fintype Y]
    {H : Subgroup (Perm Y)} {A B : Finset Y}
    (hA : IsSymSupport H (A : Set Y)) (hB : IsSymSupport H (B : Set Y))
    (hminA : ∀ C : Finset Y, IsSymSupport H (C : Set Y) → A.card ≤ C.card)
    (hminB : ∀ C : Finset Y, IsSymSupport H (C : Set Y) → B.card ≤ C.card)
    (hsmall : 2 * A.card < Fintype.card Y) : A = B := by
  classical
  have hcardeq : A.card = B.card := le_antisymm (hminA B hB) (hminB A hA)
  have hAB : (A : Set Y) ∪ (B : Set Y) ≠ Set.univ := by
    intro huniv
    have hcard : (A ∪ B).card = Fintype.card Y := by
      have : A ∪ B = Finset.univ := by
        ext y
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have := Set.ext_iff.mp huniv y
        simpa using this.mpr trivial
      rw [this, Finset.card_univ]
    have hle : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    omega
  have hinter : IsSymSupport H ((A ∩ B : Finset Y) : Set Y) := by
    rw [Finset.coe_inter]
    exact isSymSupport_inter hA hB hAB
  have hAle : A.card ≤ (A ∩ B).card := hminA (A ∩ B) hinter
  have hAeq : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hAle
  have hBeq : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hcardeq ▸ hAle)
  exact hAeq.symm.trans hBeq

/-! ### Bochert's Theorem (1889) -/

/-- If two permutations `h, g : Perm Y` have supports intersecting in a single point `{a}`,
then their commutator `h * g * h⁻¹ * g⁻¹` is a 3-cycle `(a, h a, g a)`. -/
theorem isThreeCycle_commutator_of_support_inter_eq_singleton {Y : Type*} [Fintype Y]
    [DecidableEq Y] {h g : Perm Y} {a : Y} (hint : h.support ∩ g.support = {a}) :
    (h * g * h⁻¹ * g⁻¹).IsThreeCycle := by
  have ha_mem : a ∈ h.support ∩ g.support := by rw [hint]; exact Finset.mem_singleton_self a
  rw [Finset.mem_inter, Perm.mem_support, Perm.mem_support] at ha_mem
  obtain ⟨hha, hga⟩ := ha_mem
  have h_not_g : ∀ x, h x ≠ x → x ≠ a → g x = x := by
    intro x hxh hxa
    by_contra hxg
    have hx : x ∈ h.support ∩ g.support :=
      Finset.mem_inter.mpr ⟨Perm.mem_support.mpr hxh, Perm.mem_support.mpr hxg⟩
    rw [hint, Finset.mem_singleton] at hx
    exact hxa hx
  have g_not_h : ∀ x, g x ≠ x → x ≠ a → h x = x := by
    intro x hxg hxa
    by_contra hxh
    have hx : x ∈ h.support ∩ g.support :=
      Finset.mem_inter.mpr ⟨Perm.mem_support.mpr hxh, Perm.mem_support.mpr hxg⟩
    rw [hint, Finset.mem_singleton] at hx
    exact hxa hx
  have h_inv_ne : h⁻¹ a ≠ a := fun heq => hha (by simpa using congrArg h heq.symm)
  have g_inv_ne : g⁻¹ a ≠ a := fun heq => hga (by simpa using congrArg g heq.symm)
  have hg_hha : g (h a) = h a := h_not_g (h a) (fun heq => hha (h.injective heq)) hha
  have hh_hga : h (g a) = g a := g_not_h (g a) (fun heq => hga (g.injective heq)) hga
  have hha_ne_ga : h a ≠ g a := by
    intro heq
    have := hh_hga
    rw [← heq] at this
    exact hha (h.injective this)
  have hg_inv_h : h⁻¹ (g⁻¹ a) = g⁻¹ a := by
    have hg1 : g (g⁻¹ a) ≠ g⁻¹ a := by simpa using g_inv_ne.symm
    have hfix : h (g⁻¹ a) = g⁻¹ a := g_not_h (g⁻¹ a) hg1 g_inv_ne
    exact h.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply]; exact hfix.symm)
  have hh_inv_g : g (h⁻¹ a) = h⁻¹ a := by
    have hh1 : h (h⁻¹ a) ≠ h⁻¹ a := by simpa using h_inv_ne.symm
    exact h_not_g (h⁻¹ a) hh1 h_inv_ne
  have hginv_ha : g⁻¹ (h a) = h a :=
    g.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply]; exact hg_hha.symm)
  -- Show `h * g * h⁻¹ * g⁻¹ = Equiv.swap (h a) a * Equiv.swap (h a) (g a)`.
  have heq : h * g * h⁻¹ * g⁻¹ = Equiv.swap (h a) a * Equiv.swap (h a) (g a) := by
    ext x
    simp only [Perm.mul_apply]
    by_cases hxa : x = a
    · rw [hxa, hg_inv_h]
      have h1 : g (g⁻¹ a) = a := g.apply_symm_apply a
      rw [h1, Equiv.swap_apply_of_ne_of_ne (Ne.symm hha) (Ne.symm hga), Equiv.swap_apply_right]
    · by_cases hxha : x = h a
      · subst hxha
        rw [hginv_ha]
        have h1 : h⁻¹ (h a) = a := h.symm_apply_apply a
        rw [h1, hh_hga, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hha_ne_ga.symm hga]
      · by_cases hxga : x = g a
        · subst hxga
          have h1 : g⁻¹ (g a) = a := g.symm_apply_apply a
          have h2 : h (h⁻¹ a) = a := h.apply_symm_apply a
          rw [h1, hh_inv_g, h2, Equiv.swap_apply_right, Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_of_ne_of_ne hxha hxga,
            Equiv.swap_apply_of_ne_of_ne hxha hxa]
          by_cases hxg : g x = x
          · have hxginv : g⁻¹ x = x :=
              g.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply]; exact hxg.symm)
            rw [hxginv]
            by_cases hxh : h x = x
            · have hxhinv : h⁻¹ x = x :=
                h.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply]; exact hxh.symm)
              rw [hxhinv, hxg, hxh]
            · have hhinv_ne_a : h⁻¹ x ≠ a := fun heq => hxha (by simp [← heq])
              have hhinv_moved : h (h⁻¹ x) ≠ h⁻¹ x := by
                have h1 : h (h⁻¹ x) = x := h.apply_symm_apply x
                rw [h1]
                intro heq
                exact hxh (by conv_lhs => rw [heq]; exact h1)
              have hghinv : g (h⁻¹ x) = h⁻¹ x := h_not_g (h⁻¹ x) hhinv_moved hhinv_ne_a
              rw [hghinv]
              exact h.apply_symm_apply x
          · have hginv_ne_a : g⁻¹ x ≠ a := fun heq => hxga (by simp [← heq])
            have hginv_moved : g (g⁻¹ x) ≠ g⁻¹ x := by
              have h1 : g (g⁻¹ x) = x := g.apply_symm_apply x
              rw [h1]
              intro heq
              exact hxg (by conv_lhs => rw [heq]; exact h1)
            have hhginv : h (g⁻¹ x) = g⁻¹ x := g_not_h (g⁻¹ x) hginv_moved hginv_ne_a
            have hhinv_ginv : h⁻¹ (g⁻¹ x) = g⁻¹ x :=
              h.injective (by rw [Perm.inv_def, Equiv.apply_symm_apply]; exact hhginv.symm)
            have hhx : h x = x := g_not_h x hxg hxa
            have h1 : g (g⁻¹ x) = x := g.apply_symm_apply x
            rw [hhinv_ginv, h1, hhx]
  rw [heq]
  exact Perm.isThreeCycle_swap_mul_swap_same hha hha_ne_ga hga.symm

/-- **Bochert's Theorem (1889)**: If `G ≤ Sym_Y` is a primitive permutation group not containing
`Alt_Y`, then `[Sym_Y : G] ≥ ⌊(|Y| + 1) / 2⌋!`. -/
theorem bochert_index_ge {Y : Type*} [Fintype Y] [DecidableEq Y]
    {G : Subgroup (Perm Y)} (hprim : IsPreprimitive G Y) (hnot : ¬ alternatingGroup Y ≤ G) :
    ((Fintype.card Y + 1) / 2).factorial ≤ G.index := by
  classical
  let P : Finset Y → Prop := fun Λ => ∀ g ∈ G, g.support ⊆ Λ → g = 1
  have hPempty : P ∅ := by
    intro g _ hsub
    exact Perm.support_eq_empty_iff.mp (Finset.subset_empty.mp hsub)
  let good : Finset (Finset Y) := Finset.univ.filter P
  have hgood_ne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPempty⟩⟩
  obtain ⟨Λ, hΛmem, hΛmax⟩ := Finset.exists_max_image good Finset.card hgood_ne
  have hPΛ : P Λ := (Finset.mem_filter.mp hΛmem).2
  -- Show `Λ.card ≥ (|Y| + 1) / 2`.
  have hΛcard : (Fintype.card Y + 1) / 2 ≤ Λ.card := by
    by_contra hlt
    push Not at hlt
    have hcompl_gt : Λ.card < Λᶜ.card := by
      rw [Finset.card_compl]
      omega
    have hnot_compl : ¬ P Λᶜ := by
      intro hPc
      have hle := hΛmax Λᶜ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPc⟩)
      omega
    simp only [P, not_forall] at hnot_compl
    obtain ⟨h, hhG, hhsupp, hh1⟩ := hnot_compl
    obtain ⟨a, ha⟩ : h.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hh1 (Perm.support_eq_empty_iff.mp hemp)
    have ha_not_Λ : a ∉ Λ := Finset.mem_compl.mp (hhsupp ha)
    have hins_gt : Λ.card < (insert a Λ).card := by
      rw [Finset.card_insert_of_notMem ha_not_Λ]; omega
    have hnot_ins : ¬ P (insert a Λ) := by
      intro hPi
      have hle := hΛmax (insert a Λ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩)
      omega
    simp only [P, not_forall] at hnot_ins
    obtain ⟨g, hgG, hgsupp, hg1⟩ := hnot_ins
    have ha_in_g : a ∈ g.support := by
      by_contra hnot_a
      have hsubΛ : g.support ⊆ Λ := by
        intro x hx
        have := hgsupp hx
        rw [Finset.mem_insert] at this
        rcases this with rfl | hΛx
        · exact absurd hx hnot_a
        · exact hΛx
      exact hg1 (hPΛ g hgG hsubΛ)
    have hint : h.support ∩ g.support = {a} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxh, hxg⟩
        have hx1 : x ∉ Λ := Finset.mem_compl.mp (hhsupp hxh)
        have hx2 := Finset.mem_insert.mp (hgsupp hxg)
        rcases hx2 with rfl | hxΛ
        · rfl
        · exact absurd hxΛ hx1
      · rintro rfl
        exact ⟨ha, ha_in_g⟩
    have h3 : (h * g * h⁻¹ * g⁻¹).IsThreeCycle :=
      isThreeCycle_commutator_of_support_inter_eq_singleton hint
    have hcommG : h * g * h⁻¹ * g⁻¹ ∈ G :=
      G.mul_mem (G.mul_mem (G.mul_mem hhG hgG) (G.inv_mem hhG)) (G.inv_mem hgG)
    exact hnot (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3 hcommG)
  -- The subgroup `H` of permutations supported in `Λ` intersects `G` trivially and has size `|Λ|!`.
  let H : Subgroup (Perm Y) := pointwiseStab (⊤ : Subgroup (Perm Y)) (Λᶜ : Set Y)
  have hdisj : H ⊓ G = ⊥ := by
    rw [eq_bot_iff]
    intro g ⟨hgH, hgG⟩
    rw [Subgroup.mem_bot]
    refine hPΛ g hgG fun x hx => ?_
    by_contra hxΛ
    have hfix : g x = x := hgH.2 x (by simpa using hxΛ)
    exact Perm.mem_support.mp hx hfix
  have hHcard_le : Nat.card H ≤ G.index := by
    have hinj : Function.Injective (fun x : H => (x.1 : Perm Y ⧸ G)) := by
      intro x y hxy
      rw [QuotientGroup.eq] at hxy
      have hmem : x.1⁻¹ * y.1 ∈ H ⊓ G := ⟨H.mul_mem (H.inv_mem x.2) y.2, hxy⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      exact Subtype.ext (inv_mul_eq_one.mp hmem)
    have hle := Nat.card_le_card_of_injective _ hinj
    rwa [Subgroup.index_eq_card]
  have hHcard_eq : Nat.card H = Λ.card.factorial := by
    let e : Perm Λ ≃ H :=
      { toFun := fun σ => ⟨Perm.ofSubtype σ, ⟨trivial, fun y hy => by
          rw [Perm.ofSubtype_apply_of_not_mem]
          simpa using hy⟩⟩
        invFun := fun τ => τ.1.subtypePerm fun y => by
          constructor
          · intro hy
            by_contra hnot
            have hfix : τ.1 y = y := τ.2.2 y (by simpa using hnot)
            exact hnot (hfix ▸ hy)
          · intro hy
            by_contra hnot
            have hfix : τ.1 (τ.1 y) = τ.1 y := τ.2.2 (τ.1 y) (by simpa using hnot)
            have h2 : τ.1 y = y := τ.1.injective hfix
            exact hnot (h2.symm ▸ hy)
        left_inv := fun σ => by
          ext ⟨y, hy⟩
          simp
        right_inv := fun τ => by
          ext y
          by_cases hy : y ∈ Λ
          · exact Perm.ofSubtype_apply_coe _ ⟨y, hy⟩
          · rw [Perm.ofSubtype_apply_of_not_mem _ hy]
            exact (τ.2.2 y (by simpa using hy)).symm }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]
  calc ((Fintype.card Y + 1) / 2).factorial
      ≤ Λ.card.factorial := Nat.factorial_le hΛcard
    _ = Nat.card H := hHcard_eq.symm
    _ ≤ G.index := hHcard_le

/-! ### Elementary binomial / factorial bounds for Theorem 15 -/

private theorem two_mul_choose_le_half_factorial {n k : ℕ} (hn : 8 < n) (hk4 : 4 * k ≤ n) :
    2 * n.choose k ≤ ((n + 1) / 2).factorial := by
  have h2pow : ∀ m, 20 ≤ m → 2 * 2 ^ m ≤ ((m + 1) / 2).factorial := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm22 : m < 22
      · interval_cases m <;> norm_num [Nat.factorial]
      · have hprev := ih (m - 2) (by omega) (by omega)
        have hm1 : (m + 1) / 2 = (m - 2 + 1) / 2 + 1 := by omega
        have hstep : 4 ≤ (m + 1) / 2 := by omega
        calc 2 * 2 ^ m = 4 * (2 * 2 ^ (m - 2)) := by
              have : m = (m - 2) + 2 := by omega
              conv_lhs => rw [this, pow_add]
              ring
          _ ≤ 4 * ((m - 2 + 1) / 2).factorial := Nat.mul_le_mul_left 4 hprev
          _ ≤ ((m + 1) / 2) * ((m - 2 + 1) / 2).factorial := Nat.mul_le_mul_right _ hstep
          _ = ((m + 1) / 2).factorial := by rw [hm1, Nat.factorial_succ]
  by_cases hn20 : 20 ≤ n
  · calc 2 * n.choose k ≤ 2 * 2 ^ n :=
          Nat.mul_le_mul_left 2 (Nat.choose_le_two_pow n k)
      _ ≤ ((n + 1) / 2).factorial := h2pow n hn20
  · have hkle : k ≤ 4 := by omega
    interval_cases n <;> interval_cases k <;> (try omega) <;>
      norm_num [Nat.factorial, Nat.choose]

private theorem fac_add_eq_prod (x t : ℕ) :
    (x + t).factorial = (∏ i ∈ Finset.range t, (x + 1 + i)) * x.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ← add_assoc, Nat.factorial_succ, ih]
    ring

private theorem prod_range_add_two (t x : ℕ) :
    ∏ j ∈ Finset.range (t + 2), (x + j) =
      x * (x + 1) * ∏ j ∈ Finset.range t, (x + 2 + j) := by
  induction t with
  | zero => simp [Finset.prod_range_succ]
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, Finset.prod_range_succ, ih, Finset.prod_range_succ]
    ring

/-- Auxiliary inequality for the imprimitive case of Theorem 15: for `n = a * b > 8` with
`a ≥ 2, b ≥ 2` and `4 * k ≤ n`, we have `2 * n.choose k * (a! ^ b * b!) ≤ n!`. -/
private theorem imprimitive_factorial_bound {a b k : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 8 < a * b) (hk4 : 4 * k ≤ a * b) :
    2 * (a * b).choose k * (a.factorial ^ b * b.factorial) ≤ (a * b).factorial := by
  suffices h : 2 * (a.factorial ^ b * b.factorial) ≤ k.factorial * (a * b - k).factorial by
    have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ a * b)
    calc 2 * (a * b).choose k * (a.factorial ^ b * b.factorial)
        = (a * b).choose k * (2 * (a.factorial ^ b * b.factorial)) := by ring
      _ ≤ (a * b).choose k * (k.factorial * (a * b - k).factorial) := Nat.mul_le_mul_left _ h
      _ = (a * b).factorial := by rw [← mul_assoc, hmul]
  -- Monotonicity: for `k ≤ n / 4`, `(n / 4)! * (n - n / 4)! ≤ k! * (n - k)!`.
  have hmono : ∀ n j, j ≤ n / 4 → (n / 4).factorial * (n - n / 4).factorial ≤
      j.factorial * (n - j).factorial := by
    intro n j hj
    have hstep : ∀ d, j + d ≤ n / 4 →
        (j + d).factorial * (n - (j + d)).factorial ≤ j.factorial * (n - j).factorial := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hsub : n - (j + d) = (n - (j + d + 1)) + 1 := by omega
        have hle : j + d + 1 ≤ n - (j + d + 1) + 1 := by omega
        have h2 : (j + d + 1).factorial * (n - (j + d + 1)).factorial ≤
            (j + d).factorial * (n - (j + d)).factorial := by
          rw [Nat.factorial_succ (j + d), hsub, Nat.factorial_succ]
          calc (j + d + 1) * (j + d).factorial * (n - (j + d + 1)).factorial
              = (j + d + 1) * ((j + d).factorial * (n - (j + d + 1)).factorial) := by ring
            _ ≤ (n - (j + d + 1) + 1) * ((j + d).factorial * (n - (j + d + 1)).factorial) :=
                Nat.mul_le_mul_right _ hle
            _ = (j + d).factorial * ((n - (j + d + 1) + 1) * (n - (j + d + 1)).factorial) := by ring
        exact h2.trans h1
    have hEq : j + (n / 4 - j) = n / 4 := by omega
    simpa [hEq] using hstep (n / 4 - j) (by omega)
  refine le_trans ?_ (hmono (a * b) k (by omega))
  by_cases hb2 : b = 2
  · subst hb2
    have ha5 : 5 ≤ a := by omega
    clear hn hk4
    induction a using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm7 : m < 7
      · interval_cases m <;> norm_num [Nat.factorial]
      · have hprev := ih (m - 2) (by omega) (by omega) (by omega)
        have hstep_div : m * 2 / 4 = (m - 2) * 2 / 4 + 1 := by omega
        have hstep_sub : m * 2 - m * 2 / 4 = (m - 2) * 2 - (m - 2) * 2 / 4 + 3 := by omega
        rw [hstep_sub, hstep_div]
        set k₀ := (m - 2) * 2 / 4
        set r₀ := (m - 2) * 2 - k₀
        have hlhs : 2 * (m.factorial ^ 2 * (2).factorial) =
            (m * (m - 1)) ^ 2 * (2 * ((m - 2).factorial ^ 2 * (2).factorial)) := by
          have hm0 : (m - 2) + 2 = m := by omega
          have hm1 : (m - 2) + 1 = m - 1 := by omega
          calc 2 * (m.factorial ^ 2 * (2).factorial)
              = 2 * (((m - 2 + 2).factorial) ^ 2 * (2).factorial) := by rw [hm0]
            _ = 2 * (((m - 2 + 2) * ((m - 2 + 1) * (m - 2).factorial)) ^ 2 * (2).factorial) := by
                simp only [Nat.factorial_succ]
            _ = (m * (m - 1)) ^ 2 * (2 * ((m - 2).factorial ^ 2 * (2).factorial)) := by
                rw [hm0, hm1]; ring
        rw [hlhs]
        have hrhs : (k₀ + 1).factorial * (r₀ + 3).factorial =
            ((k₀ + 1) * (r₀ + 3) * (r₀ + 2) * (r₀ + 1)) * (k₀.factorial * r₀.factorial) := by
          simp only [Nat.factorial_succ]; ring
        rw [hrhs]
        have hcoeff : (m * (m - 1)) ^ 2 ≤ (k₀ + 1) * (r₀ + 3) * (r₀ + 2) * (r₀ + 1) := by
          have hk0 : m - 1 ≤ 2 * (k₀ + 1) := by omega
          have hr3 : 3 * m ≤ 2 * (r₀ + 3) := by omega
          have hr2 : 3 * m - 2 ≤ 2 * (r₀ + 2) := by omega
          have hr1 : 2 * (m - 1) ≤ 2 * (r₀ + 1) := by omega
          have h8m : 8 * m * m ≤ (3 * m) * (3 * m - 2) := by
            have hsub : 3 * m - 2 + 2 = 3 * m := by omega
            have hm6 : 6 ≤ m := by omega
            nlinarith only [hsub, hm6]
          have hprod1 : (3 * m) * (3 * m - 2) ≤ (2 * (r₀ + 3)) * (2 * (r₀ + 2)) :=
            Nat.mul_le_mul hr3 hr2
          have hprod2 : (m - 1) * (2 * (m - 1)) ≤ (2 * (k₀ + 1)) * (2 * (r₀ + 1)) :=
            Nat.mul_le_mul hk0 hr1
          have h16 : 16 * (m * (m - 1)) ^ 2 ≤
              16 * ((k₀ + 1) * (r₀ + 3) * (r₀ + 2) * (r₀ + 1)) := by
            calc 16 * (m * (m - 1)) ^ 2
                = (8 * m * m) * ((m - 1) * (2 * (m - 1))) := by ring
              _ ≤ ((2 * (r₀ + 3)) * (2 * (r₀ + 2))) * ((2 * (k₀ + 1)) * (2 * (r₀ + 1))) :=
                  Nat.mul_le_mul (h8m.trans hprod1) hprod2
              _ = 16 * ((k₀ + 1) * (r₀ + 3) * (r₀ + 2) * (r₀ + 1)) := by ring
          omega
        exact Nat.mul_le_mul hcoeff hprev
  · have hb3 : 3 ≤ b := by omega
    by_cases ha2 : a = 2
    · subst ha2
      have hb5 : 5 ≤ b := by omega
      clear hn hk4 hb hb3 hb2
      induction b, hb5 using Nat.le_induction with
      | base => norm_num [Nat.factorial]
      | succ m hm ih =>
        set k := 2 * m / 4
        set k' := 2 * (m + 1) / 4
        have hk_cases : k' = k ∨ k' = k + 1 := by omega
        have hk_ge : 2 ≤ k := by omega
        have hmk_ge : m ≤ 2 * m - k := by omega
        have hlhs : 2 * ((2).factorial ^ (m + 1) * (m + 1).factorial) =
            (2 * (m + 1)) * (2 * ((2).factorial ^ m * m.factorial)) := by
          rw [pow_succ, Nat.factorial_succ m]
          have h2 : (2 : ℕ).factorial = 2 := rfl
          rw [h2]; ring
        rw [hlhs]
        rcases hk_cases with hkeq | hksucc
        · have hsub : 2 * (m + 1) - k' = (2 * m - k) + 2 := by omega
          rw [hsub, hkeq, Nat.factorial_succ, Nat.factorial_succ]
          have hcoeff : 2 * (m + 1) ≤ (2 * m - k + 2) * (2 * m - k + 1) := by
            nlinarith only [hm, hmk_ge]
          calc 2 * (m + 1) * (2 * ((2).factorial ^ m * m.factorial))
              ≤ ((2 * m - k + 2) * (2 * m - k + 1)) * (k.factorial * (2 * m - k).factorial) :=
                Nat.mul_le_mul hcoeff ih
            _ = k.factorial *
                ((2 * m - k + 1 + 1) * ((2 * m - k + 1) * (2 * m - k).factorial)) := by
                ring
        · have hsub : 2 * (m + 1) - k' = (2 * m - k) + 1 := by omega
          rw [hsub, hksucc, Nat.factorial_succ k, Nat.factorial_succ (2 * m - k)]
          have hcoeff : 2 * (m + 1) ≤ (k + 1) * (2 * m - k + 1) := by
            nlinarith only [hm, hk_ge, hmk_ge]
          calc 2 * (m + 1) * (2 * ((2).factorial ^ m * m.factorial))
              ≤ ((k + 1) * (2 * m - k + 1)) * (k.factorial * (2 * m - k).factorial) :=
                Nat.mul_le_mul hcoeff ih
            _ = ((k + 1) * k.factorial) * ((2 * m - k + 1) * (2 * m - k).factorial) := by ring
    · have ha3 : 3 ≤ a := by omega
      clear hn hk4 hb hb2 ha2
      have hbase : ∀ m, 3 ≤ m →
          2 * (m.factorial ^ 3 * (3).factorial) ≤
            (m * 3 / 4).factorial * (m * 3 - m * 3 / 4).factorial := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm3
          by_cases hm11 : m < 11
          · interval_cases m <;> norm_num [Nat.factorial]
          · have hprev := ih (m - 4) (by omega) (by omega)
            set k₀ := (m - 4) * 3 / 4
            set r₀ := (m - 4) * 3 - k₀
            have hk_eq : m * 3 / 4 = k₀ + 3 := by omega
            have hr_eq : m * 3 - m * 3 / 4 = r₀ + 9 := by omega
            rw [hr_eq, hk_eq]
            have hlhs : 2 * (m.factorial ^ 3 * (3).factorial) =
                (m * (m - 1) * (m - 2) * (m - 3)) ^ 3 *
                  (2 * ((m - 4).factorial ^ 3 * (3).factorial)) := by
              have h0 : (m - 4) + 4 = m := by omega
              have h1 : (m - 4) + 3 = m - 1 := by omega
              have h2 : (m - 4) + 2 = m - 2 := by omega
              have h3 : (m - 4) + 1 = m - 3 := by omega
              calc 2 * (m.factorial ^ 3 * (3).factorial)
                  = 2 * (((m - 4 + 4).factorial) ^ 3 * (3).factorial) := by rw [h0]
                _ = 2 * (((m - 4 + 4) * ((m - 4 + 3) * ((m - 4 + 2) *
                      ((m - 4 + 1) * (m - 4).factorial)))) ^ 3 * (3).factorial) := by
                    simp only [Nat.factorial_succ]
                _ = (m * (m - 1) * (m - 2) * (m - 3)) ^ 3 *
                      (2 * ((m - 4).factorial ^ 3 * (3).factorial)) := by
                    rw [h0, h1, h2, h3]; ring
            rw [hlhs]
            have hrhs : (k₀ + 3).factorial * (r₀ + 9).factorial =
                ((k₀ + 3) * (k₀ + 2) * (k₀ + 1) *
                  ((r₀ + 9) * (r₀ + 8) * (r₀ + 7) * (r₀ + 6) * (r₀ + 5) *
                    (r₀ + 4) * (r₀ + 3) * (r₀ + 2) * (r₀ + 1))) *
                  (k₀.factorial * r₀.factorial) := by
              simp only [Nat.factorial_succ]; ring
            rw [hrhs]
            have h1 : m ^ 4 ≤ (k₀ + 1) * (r₀ + 1) ^ 3 := by
              have hA : 3 * m ≤ 2 * (r₀ + 1) := by omega
              have hB : m ≤ 2 * (k₀ + 1) := by omega
              have hA3 : (3 * m) ^ 3 ≤ (2 * (r₀ + 1)) ^ 3 := Nat.pow_le_pow_left hA 3
              have hmul : m * (3 * m) ^ 3 ≤ (2 * (k₀ + 1)) * (2 * (r₀ + 1)) ^ 3 :=
                Nat.mul_le_mul hB hA3
              have h16 : 16 * m ^ 4 ≤ 16 * ((k₀ + 1) * (r₀ + 1) ^ 3) := by
                calc 16 * m ^ 4
                    ≤ 27 * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
                  _ = m * (3 * m) ^ 3 := by ring
                  _ ≤ (2 * (k₀ + 1)) * (2 * (r₀ + 1)) ^ 3 := hmul
                  _ = 16 * ((k₀ + 1) * (r₀ + 1) ^ 3) := by ring
              omega
            have hstep1 : m * (m - 1) * (m - 2) * (m - 3) ≤ m ^ 4 := by
              have h12 := Nat.mul_le_mul (le_refl m) (by omega : m - 1 ≤ m)
              have h34 := Nat.mul_le_mul (by omega : m - 2 ≤ m) (by omega : m - 3 ≤ m)
              calc m * (m - 1) * (m - 2) * (m - 3)
                  = (m * (m - 1)) * ((m - 2) * (m - 3)) := by ring
                _ ≤ (m * m) * (m * m) := Nat.mul_le_mul h12 h34
                _ = m ^ 4 := by ring
            have hcube : (m * (m - 1) * (m - 2) * (m - 3)) ^ 3 ≤ ((k₀ + 1) * (r₀ + 1) ^ 3) ^ 3 :=
              Nat.pow_le_pow_left (hstep1.trans h1) 3
            have hmon1 : (k₀ + 1) ^ 3 ≤ (k₀ + 3) * (k₀ + 2) * (k₀ + 1) := by
              calc (k₀ + 1) ^ 3 = (k₀ + 1) * (k₀ + 1) * (k₀ + 1) := by ring
                _ ≤ (k₀ + 3) * (k₀ + 2) * (k₀ + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (le_refl _)
            have hmon2 : (r₀ + 1) ^ 9 ≤ (r₀ + 9) * (r₀ + 8) * (r₀ + 7) * (r₀ + 6) *
                (r₀ + 5) * (r₀ + 4) * (r₀ + 3) * (r₀ + 2) * (r₀ + 1) := by
              have h2 : (r₀ + 1) ^ 3 ≤ (r₀ + 9) * (r₀ + 8) * (r₀ + 7) := by
                calc (r₀ + 1) ^ 3 = (r₀ + 1) * (r₀ + 1) * (r₀ + 1) := by ring
                  _ ≤ (r₀ + 9) * (r₀ + 8) * (r₀ + 7) :=
                      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
              have h3 : (r₀ + 1) ^ 3 ≤ (r₀ + 6) * (r₀ + 5) * (r₀ + 4) := by
                calc (r₀ + 1) ^ 3 = (r₀ + 1) * (r₀ + 1) * (r₀ + 1) := by ring
                  _ ≤ (r₀ + 6) * (r₀ + 5) * (r₀ + 4) :=
                      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
              have h4 : (r₀ + 1) ^ 3 ≤ (r₀ + 3) * (r₀ + 2) * (r₀ + 1) := by
                calc (r₀ + 1) ^ 3 = (r₀ + 1) * (r₀ + 1) * (r₀ + 1) := by ring
                  _ ≤ (r₀ + 3) * (r₀ + 2) * (r₀ + 1) :=
                      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (le_refl _)
              calc (r₀ + 1) ^ 9 = (r₀ + 1) ^ 3 * (r₀ + 1) ^ 3 * (r₀ + 1) ^ 3 := by ring
                _ ≤ ((r₀ + 9) * (r₀ + 8) * (r₀ + 7)) * ((r₀ + 6) * (r₀ + 5) * (r₀ + 4)) *
                      ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) :=
                    Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
                _ = _ := by ring
            have hcoeff : (m * (m - 1) * (m - 2) * (m - 3)) ^ 3 ≤
                (k₀ + 3) * (k₀ + 2) * (k₀ + 1) *
                  ((r₀ + 9) * (r₀ + 8) * (r₀ + 7) * (r₀ + 6) * (r₀ + 5) *
                    (r₀ + 4) * (r₀ + 3) * (r₀ + 2) * (r₀ + 1)) := by
              calc (m * (m - 1) * (m - 2) * (m - 3)) ^ 3
                  ≤ ((k₀ + 1) * (r₀ + 1) ^ 3) ^ 3 := hcube
                _ = (k₀ + 1) ^ 3 * (r₀ + 1) ^ 9 := by ring
                _ ≤ _ := Nat.mul_le_mul hmon1 hmon2
            exact Nat.mul_le_mul hcoeff hprev
      induction b, hb3 using Nat.le_induction with
      | base => exact hbase a ha3
      | succ m hm ih =>
        set k := a * m / 4
        set r := a * m - k
        set k' := a * (m + 1) / 4
        set r' := a * (m + 1) - k'
        set d := k' - k
        have hmul_a : a * (m + 1) = a * m + a := by ring
        have hk_le_k' : k ≤ k' := Nat.div_le_div_right (by omega)
        have hd_le : 4 * d ≤ a + 3 := by omega
        have hda : d + 2 ≤ a := by omega
        have hk'_eq : k' = k + d := by omega
        have hr'_eq : r' = r + (a - d) := by omega
        have hlhs : 2 * (a.factorial ^ (m + 1) * (m + 1).factorial) =
            (a.factorial * (m + 1)) * (2 * (a.factorial ^ m * m.factorial)) := by
          rw [pow_succ, Nat.factorial_succ]; ring
        rw [hlhs]
        have hrhs : k'.factorial * r'.factorial =
            ((∏ i ∈ Finset.range d, (k + 1 + i)) *
              (∏ j ∈ Finset.range (a - d), (r + 1 + j))) * (k.factorial * r.factorial) := by
          rw [hk'_eq, hr'_eq, fac_add_eq_prod k d, fac_add_eq_prod r (a - d)]
          ring
        rw [hrhs]
        have hd_fac : d.factorial ≤ ∏ i ∈ Finset.range d, (k + 1 + i) := by
          have h0 : d.factorial = ∏ i ∈ Finset.range d, (0 + 1 + i) := by
            simpa using fac_add_eq_prod 0 d
          rw [h0]
          exact Finset.prod_le_prod fun i _ => by omega
        have hsplit_r : ∏ j ∈ Finset.range (a - d), (r + 1 + j) =
            (r + 1) * (r + 2) * ∏ j ∈ Finset.range (a - d - 2), (r + 3 + j) := by
          have heq : a - d = (a - d - 2) + 2 := by omega
          conv_lhs => rw [heq, prod_range_add_two (a - d - 2) (r + 1)]
        have hsplit_d : ∏ j ∈ Finset.range (a - d), (d + 1 + j) =
            (d + 1) * (d + 2) * ∏ j ∈ Finset.range (a - d - 2), (d + 3 + j) := by
          have heq : a - d = (a - d - 2) + 2 := by omega
          conv_lhs => rw [heq, prod_range_add_two (a - d - 2) (d + 1)]
        have hr_ge : 3 * a * m ≤ 4 * r := by
          have h1 : 4 * k ≤ a * m := Nat.mul_div_le (a * m) 4
          have h2 : k + r = a * m := Nat.add_sub_of_le (Nat.div_le_self (a * m) 4)
          linarith
        have hdr : d ≤ r := by
          have : 3 * a * 3 ≤ 3 * a * m := Nat.mul_le_mul_left (3 * a) hm
          omega
        have hpair : (m + 1) * ((d + 1) * (d + 2)) ≤ (r + 1) * (r + 2) := by
          have h1 : d + 1 ≤ a := by omega
          have h2 : d + 2 ≤ a := by omega
          have h3 : (d + 1) * (d + 2) ≤ a * a := Nat.mul_le_mul h1 h2
          have h4 : 16 * (m + 1) ≤ 9 * m * m := by nlinarith only [hm]
          have h5 : 16 * ((m + 1) * (a * a)) ≤ (3 * a * m) * (3 * a * m) := by
            calc 16 * ((m + 1) * (a * a))
                = (16 * (m + 1)) * (a * a) := by ring
              _ ≤ (9 * m * m) * (a * a) := Nat.mul_le_mul_right _ h4
              _ = (3 * a * m) * (3 * a * m) := by ring
          have h6 : (3 * a * m) * (3 * a * m) ≤ (4 * r) * (4 * r) := Nat.mul_le_mul hr_ge hr_ge
          have h7 : (4 * r) * (4 * r) ≤ 16 * ((r + 1) * (r + 2)) := by
            have hid : 16 * ((r + 1) * (r + 2)) = (4 * r) * (4 * r) + 48 * r + 32 := by ring
            omega
          have h8 : 16 * ((m + 1) * ((d + 1) * (d + 2))) ≤ 16 * ((m + 1) * (a * a)) :=
            Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (m + 1) h3)
          exact Nat.le_of_mul_le_mul_left (h8.trans (h5.trans (h6.trans h7))) (by norm_num)
        have htail : ∏ j ∈ Finset.range (a - d - 2), (d + 3 + j) ≤
            ∏ j ∈ Finset.range (a - d - 2), (r + 3 + j) :=
          Finset.prod_le_prod fun j _ => by omega
        have hr_bound : (m + 1) * ∏ j ∈ Finset.range (a - d), (d + 1 + j) ≤
            ∏ j ∈ Finset.range (a - d), (r + 1 + j) := by
          rw [hsplit_d, hsplit_r]
          calc (m + 1) * ((d + 1) * (d + 2) * ∏ j ∈ Finset.range (a - d - 2), (d + 3 + j))
              = ((m + 1) * ((d + 1) * (d + 2))) * ∏ j ∈ Finset.range (a - d - 2), (d + 3 + j) := by
                ring
            _ ≤ ((r + 1) * (r + 2)) * ∏ j ∈ Finset.range (a - d - 2), (r + 3 + j) :=
                Nat.mul_le_mul hpair htail
        have hfac_a : d.factorial * ∏ j ∈ Finset.range (a - d), (d + 1 + j) = a.factorial := by
          have := fac_add_eq_prod d (a - d)
          rw [Nat.add_sub_of_le (by omega : d ≤ a)] at this
          linarith
        have hcoeff : a.factorial * (m + 1) ≤
            (∏ i ∈ Finset.range d, (k + 1 + i)) * (∏ j ∈ Finset.range (a - d), (r + 1 + j)) := by
          calc a.factorial * (m + 1)
              = d.factorial * ((m + 1) * ∏ j ∈ Finset.range (a - d), (d + 1 + j)) := by
                rw [← hfac_a]; ring
            _ ≤ (∏ i ∈ Finset.range d, (k + 1 + i)) * (∏ j ∈ Finset.range (a - d), (r + 1 + j)) :=
                Nat.mul_le_mul hd_fac hr_bound
        exact Nat.mul_le_mul hcoeff ih

/-! ### Cardinality bound for transitive imprimitive subgroups -/

/-- If `G ≤ Perm Y` is transitive and preserves a block `B` (`B.Nonempty`), then
`Nat.card G ≤ a! ^ b * b!` and `|Y| = a * b`, where `a = |B|` and `b = |orbit G B|`. -/
private theorem card_le_wreath_of_isBlock {Y : Type*} [Fintype Y]
    {G : Subgroup (Perm Y)} [IsPretransitive G Y] {B : Set Y} (hB : IsBlock G B)
    (hBne : B.Nonempty) :
    Nat.card G ≤ (Nat.card B).factorial ^ (Nat.card (orbit G B)) *
      (Nat.card (orbit G B)).factorial ∧
    Fintype.card Y = Nat.card B * Nat.card (orbit G B) := by
  classical
  let O := orbit G B
  have : Fintype O := Fintype.ofFinite O
  have hcard_block : ∀ C : O, C.1.toFinset.card = B.toFinset.card := by
    intro C
    obtain ⟨g, hg⟩ := C.2
    have hEq : C.1.toFinset = B.toFinset.map ⟨fun y => g • y, MulAction.injective g⟩ := by
      rw [← hg]
      ext y
      simp only [Set.mem_toFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
    rw [hEq, Finset.card_map]
  have hdisj : Pairwise (fun C₁ C₂ : O => Disjoint C₁.1 C₂.1) := by
    intro C₁ C₂ hne
    obtain ⟨g₁, hg₁⟩ := C₁.2
    obtain ⟨g₂, hg₂⟩ := C₂.2
    have hne' : g₁ • B ≠ g₂ • B := fun h => hne (Subtype.ext (hg₁.symm.trans (h.trans hg₂)))
    rw [← hg₁, ← hg₂]
    exact hB hne'
  have hcover : ∀ y : Y, ∃! C : O, y ∈ C.1 := by
    intro y
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨g, rfl⟩ := exists_smul_eq G b y
    refine ⟨⟨g • B, g, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
    intro C hyC
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hyC ⟨b, hb, rfl⟩
  have hBcard : Nat.card B = B.toFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hcardY : Fintype.card Y = Nat.card B * Nat.card O := by
    rw [hBcard]
    have hbi : (Finset.univ : Finset Y) = Finset.univ.biUnion (fun C : O => C.1.toFinset) := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, Set.mem_toFinset, true_iff]
      obtain ⟨C, hC, _⟩ := hcover y
      exact ⟨C, hC⟩
    have hpw : ((Finset.univ : Finset O) : Set O).PairwiseDisjoint (fun C : O => C.1.toFinset) := by
      intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact Set.disjoint_left.mp (hdisj hne) (Set.mem_toFinset.mp hy₁) (Set.mem_toFinset.mp hy₂)
    rw [← Finset.card_univ, hbi, Finset.card_biUnion hpw]
    simp [hcard_block, Nat.card_eq_fintype_card, mul_comm]
  let a := B.toFinset.card
  have heq_a : ∀ C : O, Fintype.card C.1 = a := fun C => by
    rw [← Set.toFinset_card, hcard_block C]
  let e : ∀ C : O, Fin a ≃ C.1 := fun C => (Fintype.equivFinOfCardEq (heq_a C)).symm
  -- Action of `G` on `O` by translation `g • C`.
  let actO : G → Perm O := fun g =>
    { toFun := fun C => ⟨g • C.1, by
        obtain ⟨h, hh⟩ := C.2
        exact ⟨g * h, by dsimp only at hh ⊢; rw [mul_smul, hh]⟩⟩
      invFun := fun C => ⟨g⁻¹ • C.1, by
        obtain ⟨h, hh⟩ := C.2
        exact ⟨g⁻¹ * h, by dsimp only at hh ⊢; rw [mul_smul, hh]⟩⟩
      left_inv := fun C => Subtype.ext (inv_smul_smul g C.1)
      right_inv := fun C => Subtype.ext (smul_inv_smul g C.1) }
  let φ : G → Perm O × (O → Perm (Fin a)) := fun g =>
    ( actO g,
      fun C =>
        let gC : O := actO g C
        { toFun := fun i => (e gC).symm ⟨g.1 (e C i).1, ⟨(e C i).1, (e C i).2, rfl⟩⟩
          invFun := fun j => (e C).symm ⟨g.1⁻¹ (e gC j).1, by
            obtain ⟨x, hx, hx'⟩ := (e gC j).2
            have hxeq : g.1⁻¹ (e gC j).1 = x := by
              rw [← hx']; exact g.1.symm_apply_apply x
            exact hxeq ▸ hx⟩
          left_inv := fun i => by
            apply (e C).injective
            ext
            simp [Equiv.apply_symm_apply]
          right_inv := fun j => by
            apply (e gC).injective
            ext
            simp [Equiv.apply_symm_apply] } )
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    ext y
    obtain ⟨C, hyC, _⟩ := hcover y
    have h1 : actO g₁ = actO g₂ := congrArg Prod.fst h
    have hCeq : actO g₁ C = actO g₂ C := Equiv.ext_iff.mp h1 C
    have h2 : (φ g₁).2 C = (φ g₂).2 C := congrFun (congrArg Prod.snd h) C
    let i : Fin a := (e C).symm ⟨y, hyC⟩
    have hi : (e C i).1 = y := congrArg Subtype.val ((e C).apply_symm_apply ⟨y, hyC⟩)
    have h2i : (φ g₁).2 C i = (φ g₂).2 C i := Equiv.ext_iff.mp h2 i
    have hval1 : (e (actO g₁ C) ((φ g₁).2 C i)).1 = g₁.1 y := by
      dsimp only [φ]
      simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      exact congrArg g₁.1 hi
    have hval2 : (e (actO g₂ C) ((φ g₂).2 C i)).1 = g₂.1 y := by
      dsimp only [φ]
      simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      exact congrArg g₂.1 hi
    rw [← hval1, ← hval2, h2i, hCeq]
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_prod, Nat.card_pi] at hle
  have hpermO : Nat.card (Perm O) = (Nat.card O).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  have hpermA : Nat.card (Perm (Fin a)) = a.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hpermO, hpermA] at hle
  simp only [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
  refine ⟨?_, hcardY⟩
  rw [hBcard]
  simpa [a, mul_comm] using hle

/-! ### Theorem 15 (Dixon–Mortimer Theorem 5.2B) -/

/-- Helper: for a subgroup `G ≤ alternatingGroup Y`, if `|Y| ≥ 5` and `[Alt_Y : G] < |Y|`, then
`alternatingGroup Y ≤ G`. -/
private theorem eq_alternatingGroup_of_index_lt_card {Y : Type*} [Fintype Y] [DecidableEq Y]
    (hY : 5 ≤ Fintype.card Y) {G : Subgroup (Perm Y)} (_hGle : G ≤ alternatingGroup Y)
    (hidx : (G.subgroupOf (alternatingGroup Y)).index < Fintype.card Y) :
    alternatingGroup Y ≤ G := by
  classical
  let G' : Subgroup (alternatingGroup Y) := G.subgroupOf (alternatingGroup Y)
  let Q := alternatingGroup Y ⧸ G'
  have hQcard : Nat.card Q = G'.index := (Subgroup.index_eq_card G').symm
  let ψ : alternatingGroup Y →* Perm Q := MulAction.toPermHom (alternatingGroup Y) Q
  have hsimp : IsSimpleGroup (alternatingGroup Y) :=
    alternatingGroup.isSimpleGroup (by rwa [Nat.card_eq_fintype_card])
  rcases hsimp.eq_bot_or_eq_top_of_normal ψ.ker with hbot | htop
  · have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
    have hcard_le : Nat.card (alternatingGroup Y) ≤ Nat.card (Perm Q) :=
      Nat.card_le_card_of_injective ψ hinj
    have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card] at hcard_le
    have hPQ : Nat.card (Perm Q) = G'.index.factorial := by
      have : Fintype Q := Fintype.ofFinite Q
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hQcard]
    rw [hPQ] at hcard_le
    have hidx' : G'.index < Fintype.card Y := hidx
    have hfac_le : G'.index.factorial ≤ (Fintype.card Y - 1).factorial :=
      Nat.factorial_le (by omega)
    have h1 : (Fintype.card Y).factorial / 2 ≤ (Fintype.card Y - 1).factorial :=
      hcard_le.trans hfac_le
    have h2 : (Fintype.card Y).factorial = Fintype.card Y * (Fintype.card Y - 1).factorial := by
      have hcard_eq : Fintype.card Y - 1 + 1 = Fintype.card Y := by omega
      conv_lhs => rw [← hcard_eq, Nat.factorial_succ]
      rw [hcard_eq]
    rw [h2] at h1
    have hpos : 0 < (Fintype.card Y - 1).factorial := Nat.factorial_pos _
    have h3 : 4 * (Fintype.card Y - 1).factorial <
        Fintype.card Y * (Fintype.card Y - 1).factorial :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    omega
  · intro σ hσ
    have hker : (⟨σ, hσ⟩ : alternatingGroup Y) ∈ ψ.ker := htop ▸ Subgroup.mem_top _
    rw [MonoidHom.mem_ker] at hker
    have hact : ψ ⟨σ, hσ⟩ (QuotientGroup.mk (1 : alternatingGroup Y)) =
        QuotientGroup.mk (1 : alternatingGroup Y) := by rw [hker]; rfl
    change QuotientGroup.mk ((⟨σ, hσ⟩ : alternatingGroup Y) * 1) =
        QuotientGroup.mk (1 : alternatingGroup Y) at hact
    rw [mul_one, QuotientGroup.eq] at hact
    have hmem : (⟨σ, hσ⟩ : alternatingGroup Y) ∈ G' := by
      simpa using G'.inv_mem hact
    exact Subgroup.mem_subgroupOf.mp hmem

/-- **Theorem 15 ([13], Dixon–Mortimer Theorem 5.2B)**: Let `Y` be a finite set with
`n := |Y| > 8` and `1 ≤ k ≤ n / 4`. If `G ≤ Alt_Y` has index `[Alt_Y : G] < n.choose k`, then
there exists `X ⊆ Y` with `|X| < k` such that `pointwiseStab (alternatingGroup Y) X ≤ G`. -/
theorem dixon_mortimer_5_2B {Y : Type*} [Fintype Y] [DecidableEq Y]
    {k : ℕ} (hn : 8 < Fintype.card Y) (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ Fintype.card Y)
    {G : Subgroup (Perm Y)} (hGle : G ≤ alternatingGroup Y)
    (hidx : (G.subgroupOf (alternatingGroup Y)).index < (Fintype.card Y).choose k) :
    ∃ X : Finset Y, X.card < k ∧ pointwiseStab (alternatingGroup Y) (X : Set Y) ≤ G := by
  classical
  induction k using Nat.strong_induction_on generalizing Y with
  | ind k ih =>
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      rw [Nat.choose_one_right] at hidx
      have hAlt : alternatingGroup Y ≤ G :=
        eq_alternatingGroup_of_index_lt_card (by omega) hGle hidx
      exact ⟨∅, by simp, fun σ hσ => hAlt hσ.1⟩
    have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases htrans : IsPretransitive G Y
    · by_cases hprim : IsPreprimitive G Y
      · by_cases hAlt : alternatingGroup Y ≤ G
        · exact ⟨∅, by simp; omega, fun σ hσ => hAlt hσ.1⟩
        · exfalso
          have hboch : ((Fintype.card Y + 1) / 2).factorial ≤ G.index :=
            bochert_index_ge hprim hAlt
          have hlag1 : Nat.card (G.subgroupOf (alternatingGroup Y)) *
              (G.subgroupOf (alternatingGroup Y)).index = Nat.card (alternatingGroup Y) :=
            Subgroup.card_mul_index _
          have hlag2 : Nat.card G * G.index = Nat.card (Perm Y) :=
            Subgroup.card_mul_index G
          have hcardG_eq : Nat.card (G.subgroupOf (alternatingGroup Y)) = Nat.card G := by
            let e : G.subgroupOf (alternatingGroup Y) ≃ G :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hGle x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr e
          rw [hcardG_eq] at hlag1
          have htwo : 2 * Nat.card (alternatingGroup Y) = Nat.card (Perm Y) :=
            two_mul_nat_card_alternatingGroup
          have hGpos : 0 < Nat.card G := Nat.card_pos
          have hidx_eq : G.index = 2 * (G.subgroupOf (alternatingGroup Y)).index := by
            have : Nat.card G * G.index =
                Nat.card G * (2 * (G.subgroupOf (alternatingGroup Y)).index) := by
              rw [hlag2, ← htwo, ← hlag1]; ring
            exact Nat.eq_of_mul_eq_mul_left hGpos this
          have hbound := two_mul_choose_le_half_factorial hn hk4
          omega
      · exfalso
        have hnot_all : ¬ ∀ B : Set Y, IsBlock G B → IsTrivialBlock B := by
          intro hall
          exact hprim ⟨fun {B} hB => hall B hB⟩
        push Not at hnot_all
        obtain ⟨B, hB, hBnt⟩ := hnot_all
        have hBne : B.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact hBnt (Or.inl (by rw [hemp]; exact Set.subsingleton_empty))
        have hBsub : ¬ B.Subsingleton := fun hs => hBnt (Or.inl hs)
        have hBneq : B ≠ Set.univ := fun hu => hBnt (Or.inr hu)
        obtain ⟨hcard_le, hcardY⟩ := card_le_wreath_of_isBlock hB hBne
        set a := Nat.card B
        set b := Nat.card (orbit G B)
        have hBcard : a = B.toFinset.card := by
          dsimp only [a]
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        have ha2 : 2 ≤ a := by
          rw [hBcard]
          obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hBsub
          exact Finset.one_lt_card.mpr ⟨x, Set.mem_toFinset.mpr hx, y, Set.mem_toFinset.mpr hy, hxy⟩
        have hb2 : 2 ≤ b := by
          by_contra hlt
          have hbpos : 0 < b := Nat.card_pos_iff.mpr ⟨⟨B, mem_orbit_self B⟩, inferInstance⟩
          have hb1 : b = 1 := by omega
          have : B.toFinset.card = Fintype.card Y := by rw [← hBcard, hcardY, hb1, mul_one]
          have hBtop : B.toFinset = Finset.univ := Finset.eq_univ_of_card _ this
          apply hBneq
          ext y
          simpa using Finset.ext_iff.mp hBtop y
        have himp := imprimitive_factorial_bound ha2 hb2 (hcardY ▸ hn) (hcardY ▸ hk4)
        have hlag : Nat.card G * (G.subgroupOf (alternatingGroup Y)).index =
            Nat.card (alternatingGroup Y) := by
          have h1 := Subgroup.card_mul_index (G.subgroupOf (alternatingGroup Y))
          have hcardG_eq : Nat.card (G.subgroupOf (alternatingGroup Y)) = Nat.card G := by
            let e : G.subgroupOf (alternatingGroup Y) ≃ G :=
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hGle x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Nat.card_congr e
          rwa [hcardG_eq] at h1
        have htwo : 2 * Nat.card (alternatingGroup Y) = (Fintype.card Y).factorial := by
          rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_perm]
        rw [← hcardY] at himp
        have : (Fintype.card Y).factorial ≤
            2 * (G.subgroupOf (alternatingGroup Y)).index * (a.factorial ^ b * b.factorial) := by
          rw [← htwo, ← hlag]
          calc 2 * (Nat.card G * (G.subgroupOf (alternatingGroup Y)).index)
              = 2 * (G.subgroupOf (alternatingGroup Y)).index * Nat.card G := by ring
            _ ≤ 2 * (G.subgroupOf (alternatingGroup Y)).index * (a.factorial ^ b * b.factorial) :=
                Nat.mul_le_mul_left _ hcard_le
        have hstrict : 2 * (G.subgroupOf (alternatingGroup Y)).index *
              (a.factorial ^ b * b.factorial) <
            2 * (Fintype.card Y).choose k * (a.factorial ^ b * b.factorial) := by
          have hpos : 0 < a.factorial ^ b * b.factorial :=
            Nat.mul_pos (pow_pos (Nat.factorial_pos a) b) (Nat.factorial_pos b)
          exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
        omega
    · have hnot_all : ∃ x y : Y, ∀ g : G, g • x ≠ y := by
        by_contra h
        push Not at h
        exact htrans ⟨h⟩
      obtain ⟨x₀, y₀, hxy₀⟩ := hnot_all
      let O₁ : Finset Y := (orbit G x₀).toFinset
      have hO₁_ne : O₁.Nonempty := ⟨x₀, Set.mem_toFinset.mpr (mem_orbit_self x₀)⟩
      have hO₁_lt : O₁.card < Fintype.card Y := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h => ?_⟩
        have hy : y₀ ∈ O₁ := h ▸ Finset.mem_univ y₀
        obtain ⟨g, hg⟩ := Set.mem_toFinset.mp hy
        exact hxy₀ g hg
      have hO₁_inv : ∀ g ∈ G, ∀ y, y ∈ O₁ ↔ g y ∈ O₁ := by
        intro g hg y
        simp only [O₁, Set.mem_toFinset]
        constructor
        · rintro ⟨h, rfl⟩
          exact ⟨⟨g, hg⟩ * h, rfl⟩
        · rintro ⟨h, hy⟩
          exact ⟨⟨g, hg⟩⁻¹ * h, by
            change g⁻¹ (h.1 x₀) = y
            change h.1 x₀ = g y at hy
            rw [hy]; exact g.symm_apply_apply y⟩
      let Δ : Finset Y := if 2 * O₁.card ≤ Fintype.card Y then O₁ else O₁ᶜ
      have hΔ_inv : ∀ g ∈ G, ∀ y, y ∈ Δ ↔ g y ∈ Δ := by
        intro g hg y
        dsimp only [Δ]
        split_ifs
        · exact hO₁_inv g hg y
        · simp only [Finset.mem_compl]; exact not_congr (hO₁_inv g hg y)
      have hΔ_pos : 1 ≤ Δ.card := by
        dsimp only [Δ]
        split_ifs
        · exact Finset.card_pos.mpr hO₁_ne
        · rw [Finset.card_compl]; omega
      have hΔ_half : 2 * Δ.card ≤ Fintype.card Y := by
        dsimp only [Δ]
        split_ifs with h
        · exact h
        · rw [Finset.card_compl]; omega
      set m := Δ.card
      let S_m := (Finset.univ : Finset Y).powersetCard m
      have hSm_card : S_m.card = (Fintype.card Y).choose m := by
        simp [S_m, Finset.card_powersetCard]
      have hAlt_trans_m : ∀ T ∈ S_m, ∃ σ ∈ alternatingGroup Y, Δ.image σ = T := by
        intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hcard_eq : Δ.card = T.card := hT.2.symm
        let e₁ : Δ ≃ T := Fintype.equivOfCardEq (by simp [hcard_eq])
        let e₂ : (Δᶜ : Finset Y) ≃ (Tᶜ : Finset Y) := Fintype.equivOfCardEq (by simp [hcard_eq])
        let τ : Perm Y :=
          { toFun := fun y => if hy : y ∈ Δ then (e₁ ⟨y, hy⟩).1
              else (e₂ ⟨y, Finset.mem_compl.mpr hy⟩).1
            invFun := fun y => if hy : y ∈ T then (e₁.symm ⟨y, hy⟩).1
              else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
            left_inv := fun y => by
              by_cases hy : y ∈ Δ
              · simp [hy, (e₁ ⟨y, hy⟩).2]
              · have hnotT : (e₂ ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ T :=
                  Finset.mem_compl.mp (e₂ ⟨y, Finset.mem_compl.mpr hy⟩).2
                simp [hy, hnotT]
            right_inv := fun y => by
              by_cases hy : y ∈ T
              · simp [hy, (e₁.symm ⟨y, hy⟩).2]
              · have hnotΔ : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ Δ :=
                  Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
                simp [hy, hnotΔ] }
        have hτ_im : Δ.image τ = T := by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            simp [τ, hx, (e₁ ⟨x, hx⟩).2]
          · intro hy
            refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
            simp [τ, (e₁.symm ⟨y, hy⟩).2]
        by_cases hsign : Perm.sign τ = 1
        · exact ⟨τ, Perm.mem_alternatingGroup.mpr hsign, hτ_im⟩
        · have hTc2 : 2 ≤ Tᶜ.card := by rw [Finset.card_compl, hT.2]; omega
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < Tᶜ.card)
          let σ := Equiv.swap u v * τ
          have hσ_alt : σ ∈ alternatingGroup Y := by
            rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap huv]
            rcases Int.units_eq_one_or (Perm.sign τ) with h1 | hm1
            · exact absurd h1 hsign
            · rw [hm1]; rfl
          have hσ_im : Δ.image σ = T := by
            rw [← hτ_im]
            ext y
            simp only [Finset.mem_image, σ, Perm.mul_apply]
            have hsw : ∀ z ∈ T, Equiv.swap u v z = z := fun z hz =>
              Equiv.swap_apply_of_ne_of_ne (fun h => Finset.mem_compl.mp hu (h ▸ hz))
                (fun h => Finset.mem_compl.mp hv (h ▸ hz))
            constructor
            · rintro ⟨x, hx, rfl⟩
              have hτx : τ x ∈ T := hτ_im ▸ Finset.mem_image_of_mem τ hx
              rw [hsw (τ x) hτx]
              exact ⟨x, hx, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              have hτx : τ x ∈ T := hτ_im ▸ Finset.mem_image_of_mem τ hx
              exact ⟨x, hx, hsw (τ x) hτx⟩
          exact ⟨σ, hσ_alt, hσ_im⟩
      let SΔ : Subgroup (alternatingGroup Y) :=
        { carrier := {σ | Δ.image σ.1 = Δ}
          mul_mem' := by
            intro σ τ hσ hτ
            change Δ.image (σ.1 * τ.1) = Δ
            have : Δ.image (σ.1 * τ.1) = (Δ.image τ.1).image σ.1 := by
              ext y; simp
            rw [this, hτ, hσ]
          one_mem' := by change Δ.image (1 : Perm Y) = Δ; simp
          inv_mem' := by
            intro σ hσ
            change Δ.image (σ.1⁻¹ : Perm Y) = Δ
            ext y
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rw [← hσ] at hx
              obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
              simpa [← hzx] using hz
            · intro hy
              exact ⟨σ.1 y, hσ ▸ Finset.mem_image_of_mem σ.1 hy, σ.1.symm_apply_apply y⟩ }
      let G' : Subgroup (alternatingGroup Y) := G.subgroupOf (alternatingGroup Y)
      have hG'_le_SΔ : G' ≤ SΔ := by
        intro σ hσ
        change Δ.image σ.1 = Δ
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hΔ_inv σ.1 hσ x).mp hx
        · intro hy
          refine ⟨(σ.1⁻¹ : Perm Y) y, ?_, by simp⟩
          exact (hΔ_inv σ.1 hσ ((σ.1⁻¹ : Perm Y) y)).mpr (by simpa using hy)
      have hSΔ_idx : SΔ.index = (Fintype.card Y).choose m := by
        rw [Subgroup.index_eq_card, ← hSm_card]
        let e : (alternatingGroup Y ⧸ SΔ) ≃ S_m :=
          Equiv.ofBijective
            (fun q => Quotient.liftOn' q
              (fun σ => ⟨Δ.image σ.1, Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ _, Finset.card_image_of_injective _ σ.1.injective⟩⟩)
              (fun σ τ h => by
                apply Subtype.ext
                dsimp only
                have hmem : σ⁻¹ * τ ∈ SΔ := QuotientGroup.leftRel_apply.mp h
                change Δ.image (σ.1⁻¹ * τ.1) = Δ at hmem
                have h1 : Δ.image τ.1 = (Δ.image (σ.1⁻¹ * τ.1)).image σ.1 := by
                  ext y; simp
                rw [h1, hmem]))
            ⟨by
              intro q₁ q₂ h
              refine Quotient.inductionOn₂' q₁ q₂ (fun σ τ h => ?_) h
              apply QuotientGroup.eq.mpr
              change Δ.image (σ.1⁻¹ * τ.1) = Δ
              have h' : Δ.image σ.1 = Δ.image τ.1 := congrArg Subtype.val h
              ext y
              simp only [Finset.mem_image, Perm.mul_apply]
              constructor
              · rintro ⟨x, hx, rfl⟩
                have hτx : τ.1 x ∈ Δ.image σ.1 := h' ▸ Finset.mem_image_of_mem τ.1 hx
                obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hτx
                simpa [← hzx] using hz
              · intro hy
                have hσy : σ.1 y ∈ Δ.image τ.1 := h' ▸ Finset.mem_image_of_mem σ.1 hy
                obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hσy
                exact ⟨z, hz, by rw [hzy]; exact σ.1.symm_apply_apply y⟩,
             by
              rintro ⟨T, hT⟩
              obtain ⟨σ, hσ, hσT⟩ := hAlt_trans_m T hT
              exact ⟨QuotientGroup.mk ⟨σ, hσ⟩, Subtype.ext hσT⟩⟩
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hidx_mul : (G'.subgroupOf SΔ).index * SΔ.index = G'.index :=
        Subgroup.relIndex_mul_index hG'_le_SΔ
      have hSΔ_le_G' : SΔ.index ≤ G'.index := by
        have hpos : 0 < (G'.subgroupOf SΔ).index := Subgroup.index_pos
        rw [← hidx_mul]
        exact Nat.le_mul_of_pos_left _ hpos
      have hm_lt_k : m < k := by
        rw [hSΔ_idx] at hSΔ_le_G'
        have hchoose_lt : (Fintype.card Y).choose m < (Fintype.card Y).choose k :=
          lt_of_le_of_lt hSΔ_le_G' hidx
        by_contra hge
        push Not at hge
        have hmono : ∀ d, k + d ≤ m →
            (Fintype.card Y).choose k ≤ (Fintype.card Y).choose (k + d) := by
          intro d
          induction d with
          | zero => intro _; exact le_refl _
          | succ d ihd =>
            intro hd
            have h1 := ihd (by omega)
            have h2 : (Fintype.card Y).choose (k + d) ≤ (Fintype.card Y).choose (k + d + 1) := by
              have hstep := Nat.choose_succ_right_eq (Fintype.card Y) (k + d)
              have hle : (k + d + 1) ≤ Fintype.card Y - (k + d) := by omega
              have hmul : (Fintype.card Y).choose (k + d) * (k + d + 1) ≤
                  (Fintype.card Y).choose (k + d + 1) * (k + d + 1) := by
                rw [hstep]
                exact Nat.mul_le_mul_left _ hle
              exact Nat.le_of_mul_le_mul_right hmul (by omega)
            exact h1.trans h2
        have hkm_le := hmono (m - k) (by omega)
        have hkm_eq : k + (m - k) = m := by omega
        rw [hkm_eq] at hkm_le
        omega
      let Γ := (Δᶜ : Finset Y)
      have hΓcard : Fintype.card Γ = Fintype.card Y - m := by
        rw [Fintype.card_coe, Finset.card_compl]
      let ι : alternatingGroup Γ →* SΔ :=
        { toFun := fun σ => ⟨⟨Perm.ofSubtype σ.1, by
            rw [Perm.mem_alternatingGroup, Perm.sign_ofSubtype]
            exact Perm.mem_alternatingGroup.mp σ.2⟩, by
            change Δ.image (Perm.ofSubtype σ.1) = Δ
            ext y
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rw [Perm.ofSubtype_apply_of_not_mem _ (by simpa [Γ] using hx)]
              exact hx
            · intro hy
              exact ⟨y, hy, Perm.ofSubtype_apply_of_not_mem _ (by simpa [Γ] using hy)⟩⟩
          map_one' := by ext y; simp
          map_mul' := fun σ τ => by ext y; simp }
      let K : Subgroup (Perm Γ) :=
        (G'.subgroupOf SΔ |>.comap ι).map (alternatingGroup Γ).subtype
      have hKle : K ≤ alternatingGroup Γ := by
        intro σ hσ
        obtain ⟨τ, _, rfl⟩ := hσ
        exact τ.2
      have hK_idx_le : (K.subgroupOf (alternatingGroup Γ)).index ≤ (G'.subgroupOf SΔ).index := by
        have hsub : K.subgroupOf (alternatingGroup Γ) = (G'.subgroupOf SΔ).comap ι := by
          ext σ
          simp [K, Subgroup.mem_subgroupOf, Subgroup.mem_map]
        rw [hsub, Subgroup.index_eq_card, Subgroup.index_eq_card]
        let f : (alternatingGroup Γ ⧸ (G'.subgroupOf SΔ).comap ι) →
            (SΔ ⧸ G'.subgroupOf SΔ) :=
          Quotient.lift (fun σ => QuotientGroup.mk (ι σ)) (fun a b hab => by
            have hab' : a⁻¹ * b ∈ (G'.subgroupOf SΔ).comap ι :=
              (QuotientGroup.leftRel_apply (s := (G'.subgroupOf SΔ).comap ι)).mp hab
            change QuotientGroup.mk (ι a) = QuotientGroup.mk (ι b)
            rw [QuotientGroup.eq]
            simpa [Subgroup.mem_comap, ← map_inv, ← map_mul] using hab')
        have hf_inj : Function.Injective f := by
          intro q₁ q₂ h
          refine Quotient.inductionOn₂ q₁ q₂ (fun a b h => ?_) h
          change QuotientGroup.mk (ι a) = QuotientGroup.mk (ι b) at h
          rw [QuotientGroup.eq] at h
          change QuotientGroup.mk a = QuotientGroup.mk b
          rw [QuotientGroup.eq]
          simpa [Subgroup.mem_comap, map_mul, map_inv] using h
        exact Nat.card_le_card_of_injective f hf_inj
      have hchoose_prod : (Fintype.card Y).choose k ≤
          (Fintype.card Y).choose m * (Fintype.card Y - m).choose (k - m) := by
        have hkm : m ≤ k := le_of_lt hm_lt_k
        have hid : (Fintype.card Y).choose m * (Fintype.card Y - m).choose (k - m) =
            (Fintype.card Y).choose k * k.choose m := by
          have := Nat.choose_mul (n := Fintype.card Y) hkm
          linarith
        rw [hid]
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hkm)
      have hK_idx_lt : (K.subgroupOf (alternatingGroup Γ)).index <
          (Fintype.card Γ).choose (k - m) := by
        rw [hΓcard]
        have h1 : (K.subgroupOf (alternatingGroup Γ)).index * (Fintype.card Y).choose m <
            (Fintype.card Y).choose k := by
          calc (K.subgroupOf (alternatingGroup Γ)).index * (Fintype.card Y).choose m
              ≤ (G'.subgroupOf SΔ).index * SΔ.index := by
                rw [hSΔ_idx]; exact Nat.mul_le_mul_right _ hK_idx_le
            _ = G'.index := hidx_mul
            _ < (Fintype.card Y).choose k := hidx
        have h2 : (K.subgroupOf (alternatingGroup Γ)).index * (Fintype.card Y).choose m <
            (Fintype.card Y).choose m * (Fintype.card Y - m).choose (k - m) :=
          lt_of_lt_of_le h1 hchoose_prod
        rw [mul_comm] at h2
        exact Nat.lt_of_mul_lt_mul_left h2
      have hX' : ∃ X' : Finset Γ, X'.card < k - m ∧
          pointwiseStab (alternatingGroup Γ) (X' : Set Γ) ≤ K := by
        by_cases hkm1 : k - m = 1
        · rw [hkm1, Nat.choose_one_right] at hK_idx_lt
          have hΓ5 : 5 ≤ Fintype.card Γ := by rw [hΓcard]; omega
          have hAltΓ := eq_alternatingGroup_of_index_lt_card hΓ5 hKle hK_idx_lt
          exact ⟨∅, by simp; omega, fun σ hσ => hAltΓ hσ.1⟩
        · have hΓ8 : 8 < Fintype.card Γ := by rw [hΓcard]; omega
          have hkm_ge1 : 1 ≤ k - m := by omega
          have hkm4 : 4 * (k - m) ≤ Fintype.card Γ := by rw [hΓcard]; omega
          exact ih (k - m) (by omega) hΓ8 hkm_ge1 hkm4 hKle hK_idx_lt
      obtain ⟨X', hX'card, hX'stab⟩ := hX'
      let X : Finset Y := Δ ∪ X'.image Subtype.val
      have hX_card : X.card < k := by
        have hle : X.card ≤ Δ.card + (X'.image Subtype.val).card := Finset.card_union_le _ _
        have him : (X'.image Subtype.val).card ≤ X'.card := Finset.card_image_le
        omega
      refine ⟨X, hX_card, ?_⟩
      intro σ ⟨hσAlt, hσX⟩
      have hσ_pres : ∀ y, σ y ∈ (Γ : Set Y) ↔ y ∈ (Γ : Set Y) := by
        intro y
        simp only [Γ, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
        constructor
        · intro hσy hy
          have hfix : σ y = y := hσX y (Finset.mem_union_left _ hy)
          exact hσy (hfix.symm ▸ hy)
        · intro hy hσy
          have hfix : σ (σ y) = σ y := hσX (σ y) (Finset.mem_union_left _ hσy)
          exact hy (σ.injective hfix ▸ hσy)
      let τ : Perm Γ := σ.subtypePerm (fun y => by simpa using hσ_pres y)
      have hof : Perm.ofSubtype τ = σ := by
        ext y
        by_cases hy : y ∈ Γ
        · exact Perm.ofSubtype_apply_coe τ ⟨y, hy⟩
        · rw [Perm.ofSubtype_apply_of_not_mem τ hy]
          have hyΔ : y ∈ Δ := by simpa [Γ] using hy
          exact (hσX y (Finset.mem_union_left _ hyΔ)).symm
      have hτAlt : τ ∈ alternatingGroup Γ := by
        rw [Perm.mem_alternatingGroup, ← Perm.sign_ofSubtype, hof]
        exact Perm.mem_alternatingGroup.mp hσAlt
      have hτX' : τ ∈ pointwiseStab (alternatingGroup Γ) (X' : Set Γ) := by
        refine ⟨hτAlt, fun y hy => ?_⟩
        apply Subtype.ext
        change σ y.1 = y.1
        exact hσX y.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      have hτK : τ ∈ K := hX'stab hτX'
      obtain ⟨⟨τ', hτ'Alt⟩, hτ'mem, hτ'eq⟩ := hτK
      change τ' = τ at hτ'eq
      subst hτ'eq
      simpa [ι, G', Subgroup.mem_subgroupOf, hof] using hτ'mem

end

end Papers.lipics_itcs_2022_52

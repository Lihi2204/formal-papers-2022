module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, "The
   $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups", arXiv:2212.02217,
   https://arxiv.org/abs/2212.02217, DOI: https://doi.org/10.1007/s00025-023-01927-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.GroupTheory.Subgroup.Saturated
public import TauCeti.GroupTheory.Complement.Local

import TauCeti.GroupTheory.FiniteAbelian.Generators

/-!
# Pure Subgroups and Prüfer's Complementation Theorem

This module formalizes Prüfer's concept of a pure subgroup and Prüfer's complementation theorem
for finite abelian groups, together with the power-endomorphism and $\mho$-subgroup
characterizations used in Section 3 of Stefanos Aivazidis and Maria Loukaki, *The
$\mathcal{X}$-series of a $p$-group and complements of abelian subgroups* (`arXiv:2212.02217v1`,
*Results in Mathematics* 78, 161, 2023), under standard Lean axioms.

## Main declarations

- **Purity predicate and basic API**: `IsPure`, `isPure_def`, `isPure_iff`, `isPure_bot`,
  `isPure_top`, `isPure_subgroupOf`, `isPure_trans`, `isPure_subgroupOf_iff_of_isPure`,
  `isPure_map`, `isPure_map_iff`, `isPure_comap_iff`, `isPure_iff_zpow`,
  `isPure_iff_pow_image_eq`, `isPure_of_powSaturated`, `isPure_iff_powSaturated`.
- **Power-endomorphism and agemo characterizations**:
  `isPure_iff_forall_map_powMonoidHom_eq`, `isPGroup_isPure_iff_forall_agemo_eq`.
- **Prüfer's complementation theorem**: `isPure_of_isComplement'_left`,
  `isPure_of_isComplement'_right`, `isPure_subgroupOf_of_isLocalComplement_left`,
  `isPure_subgroupOf_of_isLocalComplement_right`, `isPure_of_isLocalComplement_left`,
  `isPure_of_isLocalComplement_right`, `exists_isCyclic_isLocalComplement_of_isPure`,
  `exists_isComplement'_iff_isPure`.
- **Concrete positive and sharpness witnesses**:
  `exists_isComplement'_comap_fst_zmod_four_prod_zmod_two`,
  `isPure_comap_fst_zmod_four_prod_zmod_two`,
  `not_powSaturated_comap_fst_zmod_four_prod_zmod_two`,
  `not_isPure_zpowers_two_zmod_four`, `not_exists_isComplement'_zpowers_two_zmod_four`,
  `two_pow_pure_zpowers_two_one_zmod_eight_prod_zmod_two`,
  `not_four_pow_pure_zpowers_two_one_zmod_eight_prod_zmod_two`,
  `not_isPure_zpowers_two_one_zmod_eight_prod_zmod_two`,
  `not_exists_isComplement'_zpowers_two_one_zmod_eight_prod_zmod_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Definition 3.1 (lines 899–907): `IsPure`, `isPure_def`,
  `isPure_iff`, `isPure_iff_pow_image_eq`.
- Section 3, `\label{thm:pure}` (lines 918–938): `isPure_of_isComplement'_left`,
  `exists_isCyclic_isLocalComplement_of_isPure`, `exists_isComplement'_iff_isPure`.
- Section 3, equations $(\dagger)$ and $(\ddag)$ (lines 946–962):
  `isPure_iff_forall_map_powMonoidHom_eq`, `isPGroup_isPure_iff_forall_agemo_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02217

open Subgroup
open scoped IsMulCommutative

/-! ### 1. Definition, Lattice Properties, Tower Laws, and Isomorphism Invariance -/

section Basic

variable {G : Type*} [Group G]

/-- A subgroup `B ≤ G` is *pure* if whenever `a ^ n ∈ B` (`a : G`, `n : ℕ`), there exists
`b ∈ B` such that `a ^ n = b ^ n`. -/
def IsPure (B : Subgroup G) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃a : G⦄, a ^ n ∈ B → ∃ b ∈ B, a ^ n = b ^ n

/-- Definitional unfolding of `IsPure`. -/
theorem isPure_def (B : Subgroup G) :
    IsPure B = ∀ ⦃n : ℕ⦄ ⦃a : G⦄, a ^ n ∈ B → ∃ b ∈ B, a ^ n = b ^ n := by
  rfl

/-- Elementwise characterization of `IsPure` with explicit binders. -/
@[grind =]
theorem isPure_iff {B : Subgroup G} :
    IsPure B ↔ ∀ (n : ℕ) (a : G), a ^ n ∈ B → ∃ b ∈ B, a ^ n = b ^ n :=
  Iff.rfl

/-- The trivial subgroup `⊥` of any group is pure. -/
@[simp]
theorem isPure_bot : IsPure (⊥ : Subgroup G) :=
  fun n _ ha ↦ ⟨1, one_mem ⊥, by rw [mem_bot.mp ha, one_pow n]⟩

/-- The full ambient subgroup `⊤` of any group is pure. -/
@[simp]
theorem isPure_top : IsPure (⊤ : Subgroup G) :=
  fun _ a _ ↦ ⟨a, mem_top a, rfl⟩

/-- If `C ≤ B ≤ G` and `C` is pure in `G`, then `C.subgroupOf B` is pure in `B`. -/
theorem isPure_subgroupOf {B C : Subgroup G} (hC : IsPure C) (hCB : C ≤ B) :
    IsPure (C.subgroupOf B) := by
  intro n b hbn
  obtain ⟨c, hc, hbc⟩ := hC (mem_subgroupOf.mp hbn)
  exact ⟨⟨c, hCB hc⟩, mem_subgroupOf.mpr hc, Subtype.ext hbc⟩

/-- Transitivity of purity across subgroup towers. -/
theorem isPure_trans {B C : Subgroup G} (hCB : C ≤ B) (hC : IsPure (C.subgroupOf B))
    (hB : IsPure B) : IsPure C := by
  intro n a han
  obtain ⟨b, hb, hab⟩ := hB (hCB han)
  have hbn : (⟨b, hb⟩ : B) ^ n ∈ C.subgroupOf B := by
    rw [mem_subgroupOf, SubmonoidClass.coe_pow, ← hab]
    exact han
  obtain ⟨c, hc, hbc⟩ := hC hbn
  exact ⟨c.1, mem_subgroupOf.mp hc, hab.trans (congrArg Subtype.val hbc)⟩

/-- When `C ≤ B ≤ G` and `B` is pure in `G`, `IsPure (C.subgroupOf B) ↔ IsPure C`. -/
theorem isPure_subgroupOf_iff_of_isPure {B C : Subgroup G} (hCB : C ≤ B) (hB : IsPure B) :
    IsPure (C.subgroupOf B) ↔ IsPure C :=
  ⟨fun hC ↦ isPure_trans hCB hC hB, fun hC ↦ isPure_subgroupOf hC hCB⟩

/-- Group isomorphisms transport pure subgroups to pure subgroups. -/
theorem isPure_map {G' : Type*} [Group G'] {B : Subgroup G} (hB : IsPure B) (e : G ≃* G') :
    IsPure (B.map (e : G →* G')) := by
  intro n a' ha'
  have hmem : (e.symm a') ^ n ∈ B := by
    rw [← map_pow]
    obtain ⟨b, hb, hba⟩ := ha'
    have heq : e.symm (a' ^ n) = b :=
      (congrArg e.symm hba.symm).trans (e.symm_apply_apply b)
    exact heq ▸ hb
  obtain ⟨b, hb, hab⟩ := hB hmem
  refine ⟨e b, mem_map_of_mem (e : G →* G') hb, ?_⟩
  calc
    a' ^ n = e ((e.symm a') ^ n) := by rw [map_pow, e.apply_symm_apply]
    _ = (e b) ^ n := by rw [hab, map_pow]

/-- Purity is preserved and reflected under subgroup `map` along a group isomorphism. -/
@[simp]
theorem isPure_map_iff {G' : Type*} [Group G'] {B : Subgroup G} (e : G ≃* G') :
    IsPure (B.map (e : G →* G')) ↔ IsPure B := by
  refine ⟨fun h ↦ ?_, fun h ↦ isPure_map h e⟩
  have h' := isPure_map h e.symm
  have hcomp : (e.symm : G' →* G).comp (e : G →* G') = MonoidHom.id G := by
    ext x; exact e.symm_apply_apply x
  simpa only [map_map, hcomp, map_id] using h'

/-- Purity is preserved and reflected under subgroup `comap` along a group isomorphism. -/
@[simp]
theorem isPure_comap_iff {G' : Type*} [Group G'] {B : Subgroup G} (e : G' ≃* G) :
    IsPure (B.comap (e : G' →* G)) ↔ IsPure B := by
  have heq : B.comap (e : G' →* G) = B.map (e.symm : G →* G') := by
    ext x; simp [MulEquiv.symm_apply_eq]
  rw [heq, isPure_map_iff]

/-- Integer-exponent characterization of `IsPure`. -/
theorem isPure_iff_zpow {B : Subgroup G} :
    IsPure B ↔ ∀ (z : ℤ) (a : G), a ^ z ∈ B → ∃ b ∈ B, a ^ z = b ^ z := by
  refine ⟨fun hB z a haz ↦ ?_, fun h n a han ↦ ?_⟩
  · obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
    · rw [zpow_natCast] at haz
      obtain ⟨b, hb, hab⟩ := hB haz
      exact ⟨b, hb, by rw [zpow_natCast, zpow_natCast, hab]⟩
    · rw [zpow_neg, zpow_natCast, inv_mem_iff] at haz
      obtain ⟨b, hb, hab⟩ := hB haz
      exact ⟨b, hb, by rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hab]⟩
  · simpa only [zpow_natCast] using h n a (by rwa [zpow_natCast])

/-- Set-level power-image characterization of `IsPure`: `B ≤ A` is pure if and only if
`{b ^ n | b ∈ B} = B ∩ {a ^ n | a ∈ A}` for all `n : ℕ`. -/
theorem isPure_iff_pow_image_eq {A : Type*} [Group A] {B : Subgroup A} :
    IsPure B ↔
      ∀ n : ℕ, (fun b : A ↦ b ^ n) '' (B : Set A) =
        (B : Set A) ∩ Set.range (fun a : A ↦ a ^ n) := by
  refine ⟨fun hB n ↦ Set.ext fun x ↦ ⟨?_, ?_⟩, fun h n a han ↦ ?_⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨B.pow_mem hb n, b, rfl⟩
  · rintro ⟨hxB, a, rfl⟩
    obtain ⟨b, hb, hab⟩ := hB hxB
    exact ⟨b, hb, hab.symm⟩
  · have hmem : a ^ n ∈ (fun b : A ↦ b ^ n) '' (B : Set A) := by
      rw [h n]
      exact ⟨han, a, rfl⟩
    obtain ⟨b, hb, hba⟩ := hmem
    exact ⟨b, hb, hba.symm⟩

end Basic

/-! ### 2. Power Saturation, Power Endomorphisms, and Agemo Characterization -/

section PowerBridges

/-- Every power-saturated subgroup `B ≤ G` is pure in `G`. -/
theorem isPure_of_powSaturated {G : Type*} [Group G] {B : Subgroup G} (h : B.PowSaturated) :
    IsPure B := by
  intro n a han
  rcases h han with rfl | ha
  · exact ⟨1, B.one_mem, by rw [pow_zero, pow_zero]⟩
  · exact ⟨a, ha, rfl⟩

/-- In a torsion-free commutative group, purity coincides with power saturation. -/
theorem isPure_iff_powSaturated {A : Type*} [Group A] [IsMulCommutative A] [IsMulTorsionFree A]
    {B : Subgroup A} :
    IsPure B ↔ B.PowSaturated := by
  refine ⟨fun hB n a han ↦ ?_, isPure_of_powSaturated⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · obtain ⟨b, hb, hab⟩ := hB han
    exact Or.inr (eq_of_pow_eq_pow_of_commute hn (mul_comm' a b) hab ▸ hb)

/-- On a commutative group `A`, `B ≤ A` is pure iff
`B.map (powMonoidHom n) = B ⊓ (⊤ : Subgroup A).map (powMonoidHom n)` for all `n : ℕ`. -/
theorem isPure_iff_forall_map_powMonoidHom_eq {A : Type*} [CommGroup A] {B : Subgroup A} :
    IsPure B ↔ ∀ n : ℕ, B.map (powMonoidHom n) = B ⊓ (⊤ : Subgroup A).map (powMonoidHom n) := by
  rw [isPure_iff_pow_image_eq]
  refine forall_congr' fun n ↦ ?_
  rw [← SetLike.coe_set_eq (p := B.map (powMonoidHom n))]
  simp only [coe_map, coe_inf, coe_top, Set.image_univ, powMonoidHom_apply]

/-- On a commutative `p`-group `G` (`p` prime), `A ≤ G` is pure iff
`A.agemo p i = A ⊓ (⊤ : Subgroup G).agemo p i` for every `i : ℕ`. -/
theorem isPGroup_isPure_iff_forall_agemo_eq {G : Type*} [Group G] [IsMulCommutative G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {A : Subgroup G} :
    IsPure A ↔ ∀ i : ℕ, A.agemo p i = A ⊓ (⊤ : Subgroup G).agemo p i := by
  have hp : p.Prime := Fact.out
  refine ⟨fun hA i ↦ ?_, fun hag n g hgn ↦ ?_⟩
  · refine le_antisymm (le_inf agemo_le_self (agemo_mono le_top)) ?_
    intro x ⟨hxA, hxT⟩
    obtain ⟨y, hy⟩ := mem_top_agemo_iff_exists_pow.mp hxT
    obtain ⟨a, ha, hya⟩ := hA (hy ▸ hxA)
    exact mem_agemo_iff_exists_pow.mpr ⟨a, ha, hya.symm.trans hy⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, A.one_mem, by rw [pow_zero, pow_zero]⟩
    obtain ⟨i, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    obtain ⟨k, hgk⟩ := hG (g ^ (p ^ i))
    have hcop : Nat.Coprime m (p ^ k) := (hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right k
    have hbez : (m : ℤ) * Int.gcdA m (p ^ k) + (p ^ k : ℕ) * Int.gcdB m (p ^ k) = 1 := by
      have hgcd := Int.gcd_eq_gcd_ab (m : ℤ) (p ^ k : ℕ)
      rwa [Int.gcd_natCast_natCast, hcop.gcd_eq_one, Nat.cast_one, eq_comm] at hgcd
    have hgpi_eq :
        g ^ (p ^ i) = (g ^ (p ^ i * m)) ^ Int.gcdA m (p ^ k) *
          ((g ^ (p ^ i)) ^ (p ^ k)) ^ Int.gcdB m (p ^ k) := by
      calc
        g ^ (p ^ i) = (g ^ (p ^ i)) ^ (1 : ℤ) := (zpow_one _).symm
        _ = (g ^ (p ^ i)) ^ ((m : ℤ) * Int.gcdA m (p ^ k) + (p ^ k : ℕ) * Int.gcdB m (p ^ k)) := by
          rw [hbez]
        _ = ((g ^ (p ^ i)) ^ (m : ℤ)) ^ Int.gcdA m (p ^ k) *
            ((g ^ (p ^ i)) ^ ((p ^ k : ℕ) : ℤ)) ^ Int.gcdB m (p ^ k) := by
          rw [zpow_add, zpow_mul, zpow_mul]
        _ = (g ^ (p ^ i * m)) ^ Int.gcdA m (p ^ k) *
            ((g ^ (p ^ i)) ^ (p ^ k)) ^ Int.gcdB m (p ^ k) := by
          rw [zpow_natCast, zpow_natCast, pow_mul]
    have hgpi_mem : g ^ (p ^ i) ∈ A := by
      rw [hgpi_eq, hgk, one_zpow, mul_one]
      exact A.zpow_mem hgn _
    have hag_mem : g ^ (p ^ i) ∈ A.agemo p i := by
      rw [hag i]
      exact ⟨hgpi_mem, pow_mem_agemo (mem_top g)⟩
    obtain ⟨a, ha, hag_eq⟩ := mem_agemo_iff_exists_pow.mp hag_mem
    refine ⟨a, ha, ?_⟩
    rw [pow_mul, pow_mul, hag_eq]

end PowerBridges

/-! ### 3. Prüfer's Complementation Theorem for Finite Commutative Groups -/

section PruferComplement

/-- In a commutative group, the left factor of a complementary pair of subgroups is pure. -/
theorem isPure_of_isComplement'_left {A : Type*} [Group A] [IsMulCommutative A]
    {B C : Subgroup A} (h : B.IsComplement' C) : IsPure B := by
  intro n a han
  obtain ⟨⟨b, c⟩, hbc⟩ := h.2 a
  have hprod :
      (⟨a ^ n, han⟩ : B).1 * (⟨1, C.one_mem⟩ : C).1 =
        (⟨b.1 ^ n, B.pow_mem b.2 n⟩ : B).1 * (⟨c.1 ^ n, C.pow_mem c.2 n⟩ : C).1 := by
    change a ^ n * 1 = b.1 ^ n * c.1 ^ n
    rw [mul_one, ← hbc, (show Commute b.1 c.1 from mul_comm' b.1 c.1).mul_pow]
  have hinj := h.1 (a₁ := (⟨a ^ n, han⟩, ⟨1, C.one_mem⟩))
    (a₂ := (⟨b.1 ^ n, B.pow_mem b.2 n⟩, ⟨c.1 ^ n, C.pow_mem c.2 n⟩)) hprod
  exact ⟨b.1, b.2, congrArg (fun p : B × C ↦ p.1.1) hinj⟩

/-- In a commutative group, the right factor of a complementary pair of subgroups is pure. -/
theorem isPure_of_isComplement'_right {A : Type*} [Group A] [IsMulCommutative A]
    {B C : Subgroup A} (h : B.IsComplement' C) : IsPure C :=
  isPure_of_isComplement'_left h.symm

/-- In a commutative group, if `X` locally complements `B` in `C`, then `B.subgroupOf C` is pure
in `C`. -/
theorem isPure_subgroupOf_of_isLocalComplement_left {A : Type*} [Group A] [IsMulCommutative A]
    {B X C : Subgroup A} (h : B.IsLocalComplement X C) : IsPure (B.subgroupOf C) :=
  isPure_of_isComplement'_left h.isComplement'_subgroupOf

/-- In a commutative group, if `X` locally complements `B` in `C`, then `X.subgroupOf C` is pure
in `C`. -/
theorem isPure_subgroupOf_of_isLocalComplement_right {A : Type*} [Group A] [IsMulCommutative A]
    {B X C : Subgroup A} (h : B.IsLocalComplement X C) : IsPure (X.subgroupOf C) :=
  isPure_of_isComplement'_right h.isComplement'_subgroupOf

/-- In a commutative group, if `X` locally complements `B` in a pure subgroup `C ≤ A`, then `B` is
pure in `A`. -/
theorem isPure_of_isLocalComplement_left {A : Type*} [Group A] [IsMulCommutative A]
    {B X C : Subgroup A} (h : B.IsLocalComplement X C) (hC : IsPure C) : IsPure B :=
  isPure_trans h.left_le (isPure_subgroupOf_of_isLocalComplement_left h) hC

/-- In a commutative group, if `X` locally complements `B` in a pure subgroup `C ≤ A`, then `X` is
pure in `A`. -/
theorem isPure_of_isLocalComplement_right {A : Type*} [Group A] [IsMulCommutative A]
    {B X C : Subgroup A} (h : B.IsLocalComplement X C) (hC : IsPure C) : IsPure X :=
  isPure_trans h.right_le (isPure_subgroupOf_of_isLocalComplement_right h) hC

private lemma exists_inv_mul_mem_and_pow_eq_one_of_isPure {A : Type*} [Group A]
    [IsMulCommutative A] {B : Subgroup A} (hB : IsPure B) {c : A} {m : ℕ} (hcm : c ^ m ∈ B) :
    ∃ x : A, x⁻¹ * c ∈ B ∧ x ^ m = 1 := by
  obtain ⟨b, hb, hcb⟩ := hB hcm
  refine ⟨c * b⁻¹, ?_, ?_⟩
  · rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact hb
  · rw [mul_pow, inv_pow, hcb, mul_inv_cancel]

/-- **Cyclic quotient splitting over a pure subgroup**: if `B ≤ C` are subgroups of a commutative
group `A`, `B` is pure in `A`, and `C ⧸ B.subgroupOf C` is cyclic, then `B` admits a cyclic local
complement `X ≤ A` inside `C` with `Nat.card X = B.relIndex C`. -/
theorem exists_isCyclic_isLocalComplement_of_isPure {A : Type*} [Group A] [IsMulCommutative A]
    {B C : Subgroup A} (hBC : B ≤ C) (hB : IsPure B) [IsCyclic (C ⧸ B.subgroupOf C)] :
    ∃ X : Subgroup A, IsCyclic X ∧ B.IsLocalComplement X C ∧ Nat.card X = B.relIndex C := by
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := C ⧸ B.subgroupOf C)
  obtain ⟨c₀, rfl⟩ := QuotientGroup.mk_surjective q
  set m := orderOf (c₀ : C ⧸ B.subgroupOf C)
  have hc₀m : (c₀ : A) ^ m ∈ B := by
    have hq1 : ((c₀ ^ m : C) : C ⧸ B.subgroupOf C) = 1 := by
      rw [QuotientGroup.mk_pow, pow_orderOf_eq_one]
    exact mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hq1)
  obtain ⟨x, hxB, hxm⟩ := exists_inv_mul_mem_and_pow_eq_one_of_isPure hB hc₀m
  have hxC : x ∈ C := by
    have heq : x = c₀.1 * (x⁻¹ * c₀.1)⁻¹ := by simp
    exact heq ▸ C.mul_mem c₀.2 (C.inv_mem (hBC hxB))
  let xC : C := ⟨x, hxC⟩
  have hxC_mk : (xC : C ⧸ B.subgroupOf C) = (c₀ : C ⧸ B.subgroupOf C) := by
    rw [QuotientGroup.eq]
    exact mem_subgroupOf.mpr hxB
  let X : Subgroup A := zpowers x
  have hXC : X ≤ C := zpowers_le.mpr hxC
  have hloc : B.IsLocalComplement X C := by
    refine ⟨eq_bot_iff.mpr ?_, le_antisymm (sup_le hBC hXC) ?_⟩
    · rintro g ⟨hgB, hgX⟩
      obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp hgX
      have hqz : ((c₀ : C ⧸ B.subgroupOf C)) ^ z = 1 := by
        rw [← hxC_mk, ← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
        exact mem_subgroupOf.mpr hgB
      obtain ⟨k, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hqz
      rw [zpow_mul, zpow_natCast, hxm, one_zpow]
      exact one_mem ⊥
    · intro y hy
      let yC : C := ⟨y, hy⟩
      obtain ⟨z, hz⟩ := mem_zpowers_iff.mp (hq (yC : C ⧸ B.subgroupOf C))
      have hquot : ((xC ^ z : C) : C ⧸ B.subgroupOf C) = (yC : C ⧸ B.subgroupOf C) := by
        rw [QuotientGroup.mk_zpow, hxC_mk, hz]
      have hmemB : (x ^ z)⁻¹ * y ∈ B := mem_subgroupOf.mp (QuotientGroup.eq.mp hquot)
      have hy_eq : y = ((x ^ z)⁻¹ * y) * x ^ z := by
        rw [mul_comm ((x ^ z)⁻¹) y, mul_assoc, inv_mul_cancel, mul_one]
      rw [hy_eq]
      exact mul_mem_sup hmemB (zpow_mem_zpowers x z)
  refine ⟨X, inferInstance, hloc, ?_⟩
  exact (Nat.card_congr (subgroupOfEquivOfLe hXC).toEquiv).symm.trans
    hloc.isComplement'_subgroupOf.card_right

private lemma exists_isComplement'_of_isPure_finite {A : Type*} [Group A] [IsMulCommutative A]
    [Finite A] {B : Subgroup A} (hB : IsPure B) :
    ∃ C : Subgroup A, B.IsComplement' C := by
  classical
  let _ : CommGroup A := ⟨mul_comm'⟩
  let π : A →* A ⧸ B := QuotientGroup.mk' B
  obtain ⟨ι, _, σ, hσ_gen, hσ_prod⟩ :=
    CommGroup.exists_closure_range_eq_top_and_prod_orderOf_eq_card (A ⧸ B)
  set m : ι → ℕ := fun i ↦ orderOf (σ i)
  have hm_pos : ∀ i, 0 < m i := fun i ↦ orderOf_pos (σ i)
  have hex : ∀ i : ι, ∃ x : A, π x = σ i ∧ x ^ m i = 1 := by
    intro i
    obtain ⟨a₀, ha₀⟩ := QuotientGroup.mk_surjective (σ i)
    have ha₀m : a₀ ^ m i ∈ B := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ha₀, pow_orderOf_eq_one]
    obtain ⟨x, hxB, hxm⟩ := exists_inv_mul_mem_and_pow_eq_one_of_isPure hB ha₀m
    refine ⟨x, ?_, hxm⟩
    have hmk : (x : A ⧸ B) = (a₀ : A ⧸ B) := QuotientGroup.eq.mpr hxB
    exact hmk.trans ha₀
  choose x hxπ hxm using hex
  let C : Subgroup A := closure (Set.range x)
  have hpow_mod : ∀ (i : ι) (n : ℕ), x i ^ (n % m i) = x i ^ n := by
    intro i n
    conv_rhs => rw [← Nat.div_add_mod n (m i), pow_add, pow_mul, hxm i, one_pow, one_mul]
  let P : Subgroup A :=
    { carrier := Set.range fun k : (∀ i : ι, Fin (m i)) ↦ ∏ i : ι, x i ^ (k i).1
      one_mem' := ⟨fun i ↦ ⟨0, hm_pos i⟩, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        refine ⟨fun i ↦ ⟨((k₁ i).1 + (k₂ i).1) % m i, Nat.mod_lt _ (hm_pos i)⟩, ?_⟩
        dsimp only
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hpow_mod, pow_add]
      inv_mem' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨fun i ↦ ⟨(m i - (k i).1) % m i, Nat.mod_lt _ (hm_pos i)⟩, ?_⟩
        dsimp only
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        apply mul_left_cancel (a := x i ^ (k i).1)
        rw [hpow_mod, ← pow_add, mul_inv_cancel,
          Nat.add_sub_of_le (Nat.le_of_lt (k i).2), hxm i] }
  have hCP : C ≤ P := by
    rw [closure_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i ↦ if h : i = j then h ▸ ⟨1 % m j, Nat.mod_lt _ (hm_pos j)⟩ else ⟨0, hm_pos i⟩,
      ?_⟩
    change (∏ i : ι, x i ^ (if h : i = j then h ▸ ⟨1 % m j, _⟩ else ⟨0, hm_pos i⟩ : Fin (m i)).1) =
      x j
    have hprod_eq :
        (∏ i : ι, x i ^
            (if h : i = j then h ▸ ⟨1 % m j, Nat.mod_lt _ (hm_pos j)⟩
              else ⟨0, hm_pos i⟩ : Fin (m i)).1) =
          ∏ i : ι, if i = j then x j ^ (1 % m j) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hprod_eq, Finset.prod_ite_eq']
    simp [hpow_mod]
  have hcardP : Nat.card P ≤ Nat.card (A ⧸ B) := by
    let φ : (∀ i : ι, Fin (m i)) → P :=
      fun k ↦ ⟨∏ i : ι, x i ^ (k i).1, k, rfl⟩
    have hφ : Function.Surjective φ := by
      rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩
    calc
      Nat.card P ≤ Nat.card (∀ i : ι, Fin (m i)) := Nat.card_le_card_of_surjective φ hφ
      _ = ∏ i : ι, m i := by simp
      _ = Nat.card (A ⧸ B) := hσ_prod
  have hcardC : Nat.card C ≤ Nat.card (A ⧸ B) :=
    (Nat.card_le_card_of_injective (inclusion hCP) (inclusion_injective hCP)).trans hcardP
  have hmapC : C.map π = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    have hcomp : π ∘ x = σ := funext hxπ
    rw [hcomp, hσ_gen]
  let μ : B × C → A := fun bc ↦ bc.1.1 * bc.2.1
  have hμ_surj : Function.Surjective μ := by
    intro a
    have hmem : π a ∈ C.map π := by rw [hmapC]; exact mem_top _
    obtain ⟨c, hcC, hca⟩ := hmem
    have hbB : a * c⁻¹ ∈ B := by
      rw [← QuotientGroup.ker_mk' B, MonoidHom.mem_ker]
      change π (a * c⁻¹) = 1
      rw [map_mul, map_inv, hca, mul_inv_cancel]
    exact ⟨(⟨a * c⁻¹, hbB⟩, ⟨c, hcC⟩), inv_mul_cancel_right a c⟩
  have hcard_le : Nat.card A ≤ Nat.card (B × C) := Nat.card_le_card_of_surjective μ hμ_surj
  have hcard_ge : Nat.card (B × C) ≤ Nat.card A := by
    calc
      Nat.card (B × C) = Nat.card B * Nat.card C := Nat.card_prod B C
      _ ≤ Nat.card B * Nat.card (A ⧸ B) := Nat.mul_le_mul_left _ hcardC
      _ = Nat.card B * B.index := rfl
      _ = Nat.card A := B.card_mul_index
  exact ⟨C, (Nat.bijective_iff_surjective_and_card μ).mpr
    ⟨hμ_surj, le_antisymm hcard_ge hcard_le⟩⟩

/-- **Prüfer's Complementation Theorem**: a subgroup of a finite commutative group admits a
complement if and only if it is pure. -/
theorem exists_isComplement'_iff_isPure {A : Type*} [Group A] [IsMulCommutative A] [Finite A]
    {B : Subgroup A} :
    (∃ C : Subgroup A, B.IsComplement' C) ↔ IsPure B :=
  ⟨fun ⟨_, hC⟩ ↦ isPure_of_isComplement'_left hC, exists_isComplement'_of_isPure_finite⟩

end PruferComplement

/-! ### 4. Concrete Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- In `Multiplicative (ZMod 4 × ZMod 2)`, `{0} × ZMod 2` admits an explicit complement. -/
theorem exists_isComplement'_comap_fst_zmod_four_prod_zmod_two :
    ∃ C : Subgroup (Multiplicative (ZMod 4 × ZMod 2)),
      (comap (MonoidHom.mk' (fun x : Multiplicative (ZMod 4 × ZMod 2) ↦
        Multiplicative.ofAdd x.toAdd.1) (fun _ _ ↦ rfl)) ⊥).IsComplement' C := by
  let fstHom : Multiplicative (ZMod 4 × ZMod 2) →* Multiplicative (ZMod 4) :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd x.toAdd.1) (fun _ _ ↦ rfl)
  let sndHom : Multiplicative (ZMod 4 × ZMod 2) →* Multiplicative (ZMod 2) :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd x.toAdd.2) (fun _ _ ↦ rfl)
  refine ⟨comap sndHom ⊥, ?_⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ ⟨⟨b', hb'⟩, ⟨c', hc'⟩⟩ hprod
    have hb1 : b.toAdd.1 = 0 := congrArg Multiplicative.toAdd (mem_bot.mp hb)
    have hc2 : c.toAdd.2 = 0 := congrArg Multiplicative.toAdd (mem_bot.mp hc)
    have hb1' : b'.toAdd.1 = 0 := congrArg Multiplicative.toAdd (mem_bot.mp hb')
    have hc2' : c'.toAdd.2 = 0 := congrArg Multiplicative.toAdd (mem_bot.mp hc')
    have hadd := congrArg Multiplicative.toAdd hprod
    rw [toAdd_mul, toAdd_mul, Prod.ext_iff] at hadd
    simp only [Prod.fst_add, Prod.snd_add, hb1, hb1', hc2, hc2', zero_add, add_zero] at hadd
    have hb_eq : b = b' := Multiplicative.toAdd.injective (Prod.ext (hb1.trans hb1'.symm) hadd.2)
    have hc_eq : c = c' := Multiplicative.toAdd.injective (Prod.ext hadd.1 (hc2.trans hc2'.symm))
    subst hb_eq hc_eq; rfl
  · intro x
    refine ⟨(⟨Multiplicative.ofAdd (0, x.toAdd.2), mem_bot.mpr rfl⟩,
        ⟨Multiplicative.ofAdd (x.toAdd.1, 0), mem_bot.mpr rfl⟩), ?_⟩
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul]

/-- In `Multiplicative (ZMod 4 × ZMod 2)`, `{0} × ZMod 2` is pure yet not `PowSaturated`. -/
theorem not_powSaturated_comap_fst_zmod_four_prod_zmod_two :
    let fstHom : Multiplicative (ZMod 4 × ZMod 2) →* Multiplicative (ZMod 4) :=
      MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd x.toAdd.1) (fun _ _ ↦ rfl)
    IsPure (comap fstHom ⊥) ∧ ¬ (comap fstHom ⊥).PowSaturated := by
  dsimp only
  let fstHom : Multiplicative (ZMod 4 × ZMod 2) →* Multiplicative (ZMod 4) :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd x.toAdd.1) (fun _ _ ↦ rfl)
  refine ⟨?_, fun hsat ↦ ?_⟩
  · exact let ⟨_, hC⟩ := exists_isComplement'_comap_fst_zmod_four_prod_zmod_two
      isPure_of_isComplement'_left hC
  · have hmem : (Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2))) ^ 2 ∈ comap fstHom ⊥ := by
      rw [mem_comap, mem_bot]; apply Multiplicative.toAdd.injective; decide
    rcases hsat hmem with h2 | h20
    · exact absurd h2 (by decide)
    · change Multiplicative.ofAdd ((2 : ZMod 4), (0 : ZMod 2)) ∈ comap fstHom ⊥ at h20
      rw [mem_comap, mem_bot] at h20
      exact absurd (congrArg Multiplicative.toAdd h20) (by decide)

/-- In `Multiplicative (ZMod 4)`, `zpowers (ofAdd 2)` is neither pure nor complemented. -/
theorem not_isPure_and_not_exists_isComplement'_zpowers_two_zmod_four :
    ¬ IsPure (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) ∧
      ¬ ∃ C : Subgroup (Multiplicative (ZMod 4)),
        (zpowers (Multiplicative.ofAdd (2 : ZMod 4))).IsComplement' C := by
  have hnot : ¬ IsPure (zpowers (Multiplicative.ofAdd (2 : ZMod 4))) := by
    intro hpure
    have hmem : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ∈
        zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := ⟨(1 : ℤ), by decide⟩
    obtain ⟨b, hbB, hb⟩ := hpure hmem
    obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp hbB
    have hzero : (Multiplicative.ofAdd (2 : ZMod 4) ^ z) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm z _, zpow_mul, zpow_natCast,
        show Multiplicative.ofAdd (2 : ZMod 4) ^ 2 = 1 by decide, one_zpow]
    exact absurd (congrArg Multiplicative.toAdd (hb.trans hzero)) (by decide)
  exact ⟨hnot, fun hex ↦ hnot (exists_isComplement'_iff_isPure.mp hex)⟩

/-- In `Multiplicative (ZMod 8 × ZMod 2)`, `zpowers (ofAdd (2, 1))` satisfies purity at `n = 2`
while failing purity at `n = 4` and admitting no complement. -/
theorem two_pow_pure_and_not_isPure_zpowers_two_one_zmod_eight_prod_zmod_two :
    let B := zpowers (Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)))
    (∀ a : Multiplicative (ZMod 8 × ZMod 2), a ^ 2 ∈ B → ∃ b ∈ B, a ^ 2 = b ^ 2) ∧
      ¬ IsPure B ∧ ¬ ∃ C : Subgroup (Multiplicative (ZMod 8 × ZMod 2)), B.IsComplement' C := by
  intro B
  have h2 : ∀ a : Multiplicative (ZMod 8 × ZMod 2), a ^ 2 ∈ B → ∃ b ∈ B, a ^ 2 = b ^ 2 := by
    intro a ha
    obtain ⟨z, hz⟩ := mem_zpowers_iff.mp ha
    have hz2 : (z : ZMod 2) = 0 := by
      have hsnd := congrArg (fun g : Multiplicative (ZMod 8 × ZMod 2) ↦ g.toAdd.2) hz
      rw [toAdd_zpow, toAdd_ofAdd, Prod.smul_snd, zsmul_one, toAdd_pow, Prod.smul_snd,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hsnd
      exact hsnd
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hz2
    refine ⟨Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)) ^ k,
      zpow_mem (mem_zpowers _) k, ?_⟩
    rw [← hz, ← zpow_natCast, ← zpow_mul, mul_comm k _, Nat.cast_ofNat]
  have hnot4 : ¬ IsPure B := by
    intro hpure
    have hmem : (Multiplicative.ofAdd ((1 : ZMod 8), (0 : ZMod 2))) ^ 4 ∈ B :=
      ⟨(2 : ℤ), Multiplicative.toAdd.injective (by rw [toAdd_zpow, toAdd_pow, toAdd_ofAdd]; decide)⟩
    obtain ⟨b, hbB, hb⟩ := hpure hmem
    obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp hbB
    have hzero : (Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)) ^ z) ^ 4 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm z _, zpow_mul, zpow_natCast,
        show Multiplicative.ofAdd ((2 : ZMod 8), (1 : ZMod 2)) ^ 4 = 1 from
          Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_ofAdd]; decide), one_zpow]
    exact absurd (congrArg Multiplicative.toAdd (hb.trans hzero)) (by decide)
  exact ⟨h2, hnot4, fun hex ↦ hnot4 (exists_isComplement'_iff_isPure.mp hex)⟩

end Witnesses

end Papers.arxiv_2212_02217

end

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

public import PaperLib.Combinatorics.BlockDesign.PartialSpreadDF
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2202_04588.Defs
public import Papers.arxiv_2202_04588.DifferenceFamilies

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Partial Spread `{12^85}` in `F_{3^9} × F_{4^4}` (`arXiv:2202.04588v2`, Section 4)

Formalizes the constructive partial-spread remark at the end of Section 4 (`main.tex` `L690-L701`)
of Marco Buratti and Anamari Nakić, *"Super-regular Steiner 2-designs"* (`arXiv:2202.04588v2`),
under standard Lean axioms: `G = F_{3^9} × F_{4^4}` admits an explicit uniform partial spread `ℋ`
of type `{12^85}` satisfying all necessary conditions of Proposition 3.3 and
`(\ref{necessaryspread})` for `k = 12`.

## Main declarations

- `constr_fullSpread_submodules`: the set of `1`-dimensional `K`-subspaces of a finite nontrivial
  `K`-vector space `V` forms a full uniform partial spread of subgroup order `|K|` and size
  `(|V| - 1) / (|K| - 1)`.
- `constr_hardCase_k12_partialSpread_witness`: on `G = GaloisField 3 9 × GaloisField 2 8`,
  constructs an explicit uniform partial spread `ℋ` of type `{12^85}` satisfying
  `|G| = 3 ^ 9 * 4 ^ 4`, `12 • g = 0` for all `g : G`, `v ≡ 12 [MOD 12 * 11]`,
  `radical v = radical 12`, `85 ≡ 1 [MOD 12]`, and `twoTorsionSubgroup G ⊆ ⋃ K ∈ ℋ, K`.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v2`): Section 4 (`L690-L701`).

## Formalization Notes

None for the `{12^85}` partial-spread construction (`L690-L701`); the adjacent remark (`L680`) is
verified separately in `Errata`.
-/

public section

namespace Papers.arxiv_2202_04588

section PartialSpreadRemark

private noncomputable def spanLineSubgroup (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (v : V) : AddSubgroup V :=
  (Submodule.span K ({v} : Set V)).toAddSubgroup

private lemma mem_spanLineSubgroup_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v x : V} : x ∈ spanLineSubgroup K V v ↔ ∃ c : K, c • v = x :=
  Submodule.mem_span_singleton

private lemma natCard_spanLineSubgroup {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] {v : V} (hv : v ≠ 0) :
    Nat.card (spanLineSubgroup K V v) = Fintype.card K := by
  let e : K ≃ spanLineSubgroup K V v :=
    { toFun := fun c ↦ ⟨c • v, mem_spanLineSubgroup_iff.mpr ⟨c, rfl⟩⟩
      invFun := fun x ↦ Classical.choose (mem_spanLineSubgroup_iff.mp x.2)
      left_inv := fun c ↦ by
        have hc : (Classical.choose (mem_spanLineSubgroup_iff.mp
            (mem_spanLineSubgroup_iff.mpr ⟨c, rfl⟩ : c • v ∈ spanLineSubgroup K V v))) • v =
            c • v :=
          Classical.choose_spec (mem_spanLineSubgroup_iff.mp
            (mem_spanLineSubgroup_iff.mpr ⟨c, rfl⟩ : c • v ∈ spanLineSubgroup K V v))
        exact smul_left_injective K hv hc
      right_inv := fun x ↦ Subtype.ext
        (Classical.choose_spec (mem_spanLineSubgroup_iff.mp x.2)) }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]

private lemma spanLineSubgroup_inf_eq_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u v : V} (hne : spanLineSubgroup K V u ≠ spanLineSubgroup K V v) :
    spanLineSubgroup K V u ⊓ spanLineSubgroup K V v = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hxu, hxv⟩
  by_contra hx0
  rw [AddSubgroup.mem_bot] at hx0
  rcases mem_spanLineSubgroup_iff.mp hxu with ⟨a, rfl⟩
  rcases mem_spanLineSubgroup_iff.mp hxv with ⟨b, hbv⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hb0 : b ≠ 0 := by rintro rfl; exact hx0 (by simpa using hbv.symm)
  have hu_eq : spanLineSubgroup K V u = spanLineSubgroup K V v := by
    ext y
    simp only [mem_spanLineSubgroup_iff]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c * (a⁻¹ * b), ?_⟩
      have hu : u = (a⁻¹ * b) • v := by
        calc u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
          _ = a⁻¹ • (b • v) := by rw [hbv]
          _ = (a⁻¹ * b) • v := by rw [smul_smul]
      rw [hu, smul_smul]
    · rintro ⟨c, rfl⟩
      refine ⟨c * (b⁻¹ * a), ?_⟩
      have hv : v = (b⁻¹ * a) • u := by
        calc v = b⁻¹ • (b • v) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
          _ = b⁻¹ • (a • u) := by rw [hbv]
          _ = (b⁻¹ * a) • u := by rw [smul_smul]
      rw [hv, smul_smul]
  exact hne hu_eq

/-- For any finite field `K` and finite nontrivial `K`-vector space `V`, the `1`-dimensional
`K`-subspaces of `V` form a uniform partial spread covering all of `V`, with subgroup order
`Fintype.card K` and cardinality `(Fintype.card V - 1) / (Fintype.card K - 1)`. -/
theorem constr_fullSpread_submodules (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (hnt : 1 < Fintype.card V) :
    ∃ ℋ : Finset (AddSubgroup V),
      AddSubgroup.IsPartialSpread ℋ ∧
        (∀ H ∈ ℋ, Nat.card H = Fintype.card K) ∧
        ℋ.card * (Fintype.card K - 1) = Fintype.card V - 1 ∧
        (∀ v : V, ∃ H ∈ ℋ, v ∈ H) := by
  classical
  let U : Finset V := (Finset.univ : Finset V).erase 0
  let ℋ : Finset (AddSubgroup V) := U.image (spanLineSubgroup K V)
  have hps' : AddSubgroup.IsPartialSpread ℋ := by
    rw [AddSubgroup.isPartialSpread_iff]
    rintro H₁ hH₁ H₂ hH₂ hne
    rcases Finset.mem_image.mp hH₁ with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hH₂ with ⟨v, _, rfl⟩
    exact spanLineSubgroup_inf_eq_bot hne
  have hord : ∀ H ∈ ℋ, Nat.card H = Fintype.card K := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨v, hv, rfl⟩
    exact natCard_spanLineSubgroup (Finset.mem_erase.mp hv).1
  have hcov : ∀ v : V, ∃ H ∈ ℋ, v ∈ H := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0
      have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hnt
      obtain ⟨w, hw0⟩ := exists_ne (0 : V)
      exact ⟨spanLineSubgroup K V w,
        Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ _⟩),
        AddSubgroup.zero_mem _⟩
    · exact ⟨spanLineSubgroup K V v,
        Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩),
        mem_spanLineSubgroup_iff.mpr ⟨1, one_smul K v⟩⟩
  have hpart : U = ℋ.biUnion (fun H ↦ (Finset.univ.filter (· ∈ H)).erase 0) := by
    ext v
    simp only [U, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_biUnion,
      Finset.mem_filter, true_and]
    constructor
    · intro hv0
      exact ⟨spanLineSubgroup K V v,
        Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩), hv0,
        mem_spanLineSubgroup_iff.mpr ⟨1, one_smul K v⟩⟩
    · rintro ⟨_, _, hv0, _⟩
      exact hv0
  have hcardU : U.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : V)), Finset.card_univ]
  have hdisj : (ℋ : Set (AddSubgroup V)).PairwiseDisjoint
      (fun H ↦ (Finset.univ.filter (· ∈ H)).erase 0) := by
    intro H₁ hH₁ H₂ hH₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hv0 := (Finset.mem_erase.mp hv₁).1
    have hm₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₁).2).2
    have hm₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₂).2).2
    have hbot := (AddSubgroup.isPartialSpread_iff.mp hps') H₁ hH₁ H₂ hH₂ hne
    have hmem : v ∈ H₁ ⊓ H₂ := ⟨hm₁, hm₂⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hv0 hmem
  have hsum : U.card = ∑ H ∈ ℋ, ((Finset.univ.filter (· ∈ H)).erase 0).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ H ∈ ℋ, ((Finset.univ.filter (· ∈ H)).erase 0).card = Fintype.card K - 1 := by
    intro H hH
    have h0 : (0 : V) ∈ Finset.univ.filter (· ∈ H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, H.zero_mem⟩
    rw [Finset.card_erase_of_mem h0, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have hnat : Nat.card (↥(Finset.univ.filter (· ∈ H))) = Nat.card H :=
      Nat.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hnat, hord H hH]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcardU] at hsum
  exact ⟨ℋ, hps', hord, hsum.symm, hcov⟩

/-- **Section 4 Remark (`main.tex` L690–L701)**:
The finite abelian group `G = GaloisField 3 9 × GaloisField 2 8` of order `v = 3 ^ 9 * 4 ^ 4`
admits a uniform partial spread `ℋ` of type `{12^85}` constructed as `{f(H) × H | H ∈ ℋ₁}`
from a full spread `ℋ₁` of order-`4` subgroups in `GaloisField 2 8` (`|ℋ₁| = 85`) and an
injection `f : ℋ₁ → ℋ₂` into a full spread `ℋ₂` of order-`3` subgroups in `GaloisField 3 9`
(`|ℋ₂| = 9841 ≥ 85`). Moreover `(G, ℋ)` satisfies all Proposition 3.3 and `(\ref{necessaryspread})`
arithmetic conditions for `k = 12`: `∀ g, 12 • g = 0`, `v ≡ 12 [MOD 12 * 11]`,
`radical v = radical 12`, `85 ≡ 1 [MOD 12]`, and `twoTorsionSubgroup G ⊆ ⋃ K ∈ ℋ, K`. -/
theorem constr_hardCase_k12_partialSpread_witness :
    let G := GaloisField 3 9 × GaloisField 2 8
    ∃ (ℋ : Finset (AddSubgroup G)),
      Nat.card G = 3 ^ 9 * 4 ^ 4 ∧
      (∀ g : G, 12 • g = 0) ∧
      3 ^ 9 * 4 ^ 4 ≡ 12 [MOD 12 * (12 - 1)] ∧
      radical (3 ^ 9 * 4 ^ 4) = radical 12 ∧
      AddSubgroup.IsUniformPartialSpread ℋ 12 85 ∧
      85 ≡ 1 [MOD 12] ∧
      ∀ g ∈ twoTorsionSubgroup G, ∃ K ∈ ℋ, g ∈ K := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F4 := GaloisField 2 2
  let F4_4 := GaloisField 2 8
  let F3_9 := GaloisField 3 9
  let _ : Fintype F4 := Fintype.ofFinite F4
  let _ : Fintype F4_4 := Fintype.ofFinite F4_4
  let _ : Fintype F3_9 := Fintype.ofFinite F3_9
  have hF4_card : Fintype.card F4 = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hF44_card : Fintype.card F4_4 = 4 ^ 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
    norm_num
  have hF39_card : Fintype.card F3_9 = 3 ^ 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 9 (by decide)]
  have hF4_fr : Module.finrank (ZMod 2) F4 = 2 := GaloisField.finrank 2 (by decide)
  have hF44_fr : Module.finrank (ZMod 2) F4_4 = 8 := GaloisField.finrank 2 (by decide)
  have hdvd_fr : Module.finrank (ZMod 2) F4 ∣ Module.finrank (ZMod 2) F4_4 := by
    rw [hF4_fr, hF44_fr]; decide
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_fr
  let _ : Algebra F4 F4_4 := φ.toRingHom.toAlgebra
  obtain ⟨ℋ₁, hps₁, hord₁, hcard₁, hcov₁⟩ :=
    constr_fullSpread_submodules F4 F4_4 (by omega)
  have hℋ₁_card : ℋ₁.card = 85 := by
    rw [hF44_card, hF4_card] at hcard₁
    omega
  let _ : Algebra (ZMod 3) F3_9 := ZMod.algebra F3_9 3
  obtain ⟨ℋ₂, hps₂, hord₂, hcard₂, _⟩ :=
    constr_fullSpread_submodules (ZMod 3) F3_9 (by rw [hF39_card]; decide)
  have hℋ₂_card : ℋ₂.card = 9841 := by
    rw [hF39_card, ZMod.card] at hcard₂
    omega
  have hle_card : ℋ₁.card ≤ ℋ₂.card := by omega
  let e₁ : ℋ₁ ≃ Fin ℋ₁.card := (Fintype.equivFin ℋ₁).trans (finCongr (Fintype.card_coe ℋ₁))
  let e₂ : ℋ₂ ≃ Fin ℋ₂.card := (Fintype.equivFin ℋ₂).trans (finCongr (Fintype.card_coe ℋ₂))
  let emb : ℋ₁ → ℋ₂ := fun H ↦ e₂.symm ⟨(e₁ H).1, lt_of_lt_of_le (e₁ H).2 hle_card⟩
  have hemb_inj : Function.Injective emb := fun H₁ H₂ h ↦ by
    have hval := congrArg Fin.val (congrArg e₂ h)
    simp only [emb, Equiv.apply_symm_apply] at hval
    exact e₁.injective (Fin.ext hval)
  let f : AddSubgroup F4_4 → AddSubgroup F3_9 := fun H ↦
    if h : H ∈ ℋ₁ then (emb ⟨H, h⟩).1 else ⊥
  have hf_mem : ∀ {H : AddSubgroup F4_4} (hH : H ∈ ℋ₁), f H ∈ ℋ₂ := fun {H} hH ↦ by
    dsimp only [f]; rw [dite_eq_left hH]; exact (emb ⟨H, hH⟩).2
  have hf_inj : Set.InjOn f ℋ₁ := fun H₁ hH₁ H₂ hH₂ heq ↦ by
    dsimp only [f] at heq
    rw [dite_eq_left (Finset.mem_coe.mp hH₁), dite_eq_left (Finset.mem_coe.mp hH₂)] at heq
    exact congrArg Subtype.val (hemb_inj (Subtype.ext heq))
  let ℋ : Finset (AddSubgroup (F3_9 × F4_4)) := ℋ₁.image fun H ↦ (f H).prod H
  have hprod_inj : Function.Injective (fun H : AddSubgroup F4_4 ↦ (f H).prod H) := fun H₁ H₂ h ↦ by
    have hmem : ∀ y : F4_4, y ∈ H₁ ↔ y ∈ H₂ := fun y ↦ by
      have hiff := congrArg (fun K : AddSubgroup (F3_9 × F4_4) ↦ ((0 : F3_9), y) ∈ K) h
      simpa [AddSubgroup.mem_prod] using hiff
    ext y; exact hmem y
  have hcard_prod : ∀ H ∈ ℋ₁, Nat.card ↥((f H).prod H) = 12 := fun H hH ↦ by
    have h1 := hord₂ (f H) (hf_mem hH)
    have h2 := hord₁ H hH
    let e : ↥((f H).prod H) ≃ ↥(f H) × ↥H :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, h1, h2, ZMod.card, hF4_card]
  have hunif : AddSubgroup.IsUniformPartialSpread ℋ 12 85 := by
    rw [AddSubgroup.isUniformPartialSpread_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [AddSubgroup.isPartialSpread_iff]
      rintro K₁ hK₁ K₂ hK₂ hne
      rcases Finset.mem_image.mp hK₁ with ⟨H₁, hH₁, rfl⟩
      rcases Finset.mem_image.mp hK₂ with ⟨H₂, hH₂, rfl⟩
      have hH_ne : H₁ ≠ H₂ := fun h ↦ hne (congrArg (fun H ↦ (f H).prod H) h)
      have hf_ne : f H₁ ≠ f H₂ := fun h ↦ hH_ne (hf_inj hH₁ hH₂ h)
      rw [eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
      have hx0 : x = 0 := by
        have hbot := (AddSubgroup.isPartialSpread_iff.mp hps₂)
          (f H₁) (hf_mem hH₁) (f H₂) (hf_mem hH₂) hf_ne
        have hmem : x ∈ f H₁ ⊓ f H₂ := ⟨hx₁, hx₂⟩
        rwa [hbot, AddSubgroup.mem_bot] at hmem
      have hy0 : y = 0 := by
        have hbot := (AddSubgroup.isPartialSpread_iff.mp hps₁) H₁ hH₁ H₂ hH₂ hH_ne
        have hmem : y ∈ H₁ ⊓ H₂ := ⟨hy₁, hy₂⟩
        rwa [hbot, AddSubgroup.mem_bot] at hmem
      exact AddSubgroup.mem_bot.mpr (Prod.ext hx0 hy0)
    · rw [Finset.card_image_of_injective _ hprod_inj, hℋ₁_card]
    · intro K hK
      rcases Finset.mem_image.mp hK with ⟨H, hH, rfl⟩
      exact hcard_prod H hH
  have hcardG : Nat.card (F3_9 × F4_4) = 3 ^ 9 * 4 ^ 4 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hF39_card, hF44_card]
  have htors : ∀ g : F3_9 × F4_4, 12 • g = 0 := fun ⟨x, y⟩ ↦ by
    have hx : 3 • x = 0 := by
      have h3 : ((3 : ℕ) : F3_9) = 0 := (CharP.cast_eq_zero_iff F3_9 3 3).mpr dvd_rfl
      rw [← Nat.cast_smul_eq_nsmul F3_9 3 x, h3, zero_smul]
    have hy : 2 • y = 0 := by
      have h2 : ((2 : ℕ) : F4_4) = 0 := (CharP.cast_eq_zero_iff F4_4 2 2).mpr dvd_rfl
      rw [← Nat.cast_smul_eq_nsmul F4_4 2 y, h2, zero_smul]
    ext
    · change 12 • x = 0
      rw [show (12 : ℕ) = 4 * 3 by decide, mul_smul, hx, smul_zero]
    · change 12 • y = 0
      rw [show (12 : ℕ) = 6 * 2 by decide, mul_smul, hy, smul_zero]
  have hrad : radical (3 ^ 9 * 4 ^ 4) = radical 12 := by
    refine radical_eq_of_forall_prime_dvd (by decide) (by decide) fun p hp ↦ ?_
    simp only [hp.dvd_mul]
    have h4 : 4 ^ 4 = 2 ^ 8 := by decide
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by decide
    rw [h4, h12, hp.dvd_mul]
    exact ⟨fun h ↦ h.elim (fun h3 ↦ Or.inr (hp.dvd_of_dvd_pow h3))
        (fun h2 ↦ Or.inl (dvd_pow (hp.dvd_of_dvd_pow h2) (by decide))),
      fun h ↦ h.elim (fun h2 ↦ Or.inr (dvd_pow (hp.dvd_of_dvd_pow h2) (by decide)))
        (fun h3 ↦ Or.inl (dvd_pow h3 (by decide)))⟩
  refine ⟨ℋ, hcardG, htors, by decide, hrad, hunif, by decide, fun g hg ↦ ?_⟩
  rw [mem_twoTorsionSubgroup_iff] at hg
  have hx0 : g.1 = 0 := by
    have h3 : 3 • g.1 = 0 := by
      have h3' : ((3 : ℕ) : F3_9) = 0 := (CharP.cast_eq_zero_iff F3_9 3 3).mpr dvd_rfl
      rw [← Nat.cast_smul_eq_nsmul F3_9 3 g.1, h3', zero_smul]
    have h2 : 2 • g.1 = 0 := by
      have hadd := congrArg Prod.fst hg
      simpa [two_smul] using hadd
    have h1 : 1 • g.1 = 0 := by
      calc 1 • g.1 = 1 • g.1 + 0 := (add_zero _).symm
        _ = 1 • g.1 + 2 • g.1 := by rw [h2]
        _ = 3 • g.1 := (add_smul 1 2 g.1).symm
        _ = 0 := h3
    simpa using h1
  obtain ⟨H, hH, hyH⟩ := hcov₁ g.2
  refine ⟨(f H).prod H, Finset.mem_image_of_mem _ hH, ?_⟩
  rw [AddSubgroup.mem_prod, hx0]
  exact ⟨(f H).zero_mem, hyH⟩

end PartialSpreadRemark

end Papers.arxiv_2202_04588

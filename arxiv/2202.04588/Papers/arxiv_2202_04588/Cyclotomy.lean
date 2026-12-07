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
public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import PaperLib.NumberTheory.ExponentialSum.CyclotomicCoset
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2202_04588.Defs
public import Papers.arxiv_2202_04588.DifferenceFamilies

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Lifting of Strong Difference Families (`arXiv:2202.04588v2`, Section 7)

Formalizes Section 7 of Marco Buratti and Anamari Nakić, *"Super-regular Steiner 2-designs"*
(`arXiv:2202.04588v2`), constructing relative and additive relative difference families from
strong difference families via the Buratti–Pasotti cyclotomic coset-intersection theorem and
deriving the asymptotic criterion for infinitely many super-regular Steiner `2`-designs.

## Main declarations

- `lem_bp_cyclotomic_lt_card`, `lem_bp_cyclotomic_nonempty`, `lem_bp_cyclotomic_count`:
  Buratti–Pasotti shifted cyclotomic coset-intersection size and nonemptiness
  bounds (`Lemma 7.1`).
- `thm_sdf_to_relativeDF`: every `(G, k, lam)`-SDF yields a simple
  `(G × F, G × {0}, k, 1)`-relative DF whenever `|F| ≡ lam + 1 [MOD 2 * lam]` and
  `(k - 1) ^ 2 * lam ^ (2 * k - 2) < |F|` (`Theorem 7.2`).
- `thm_additive_sdf_to_relativeDF_coprime`, `thm_additive_sdf_to_relativeDF_dvd`,
  `thm_additive_sdf_to_relativeDF`: additive versions of
  `thm_sdf_to_relativeDF` in both the coprime (`¬ ringChar F ∣ k`) and divisible
  (`ringChar F ∣ k`) regimes (`Theorem 7.3`).
- `lem_crucial_exists_superRegular_ge`, `lem_crucial_infinitely_many_superRegular`: any additive
  `(G, k, lam)`-SDF with `|G| = k`, `G` zero-sum, and a
  prime `p ∣ k` with `¬ p ∣ lam` produces super-regular `2-(v, k, 1)` designs for infinitely
  many `v` (`Lemma 7.4`).

## Source correspondence

- `main.tex` (`arXiv:2202.04588v2`):
  - Section 7 (`L918-L1168`): , , ,
    .

## Formalization Notes

- In `Lemma 7.1` (, `main.tex` `L938`), the strict bound `|X| > 2 * lam ^ (t - 1)`
  additionally requires `2 ≤ t ∨ 3 ≤ lam` (sharpness counterexamples at `(t = 1, lam = 1, q = 2)`
  and `(t = 1, lam = 2, q = 5)` are formalized in `Errata`).
- In the proof of `Theorem 7.3(ii)` (`main.tex` `L1053`), the intermediate lower bound on
  `|X_{h, k-2}|` should read `2 * lam ^ (2 * k - 4)` (matching `|G| < 2 * lam ^ (2 * k - 5) * s`
  via `|X_{h, k-2}| > 2 * lam ^ (2 * k - 4) > lam * |G| / s = k * (k - 1) > |Y|`), obtained
  here by padding the `k - 3` constraints to `2 * k - 3` constraints under the stated hypothesis
  `q > (2 * k - 3) ^ 2 * lam ^ (4 * k - 6)`.
- In `Lemma 7.4`, the `k = 3` case excluded by `Theorem 7.3` cannot arise
  since any additive `(G, 3, lam)`-SDF with `|G| = 3` satisfies `3 ∣ lam`.
-/

public section

namespace Papers.arxiv_2202_04588

section BurattiPasottiLemma

/-- **Lemma 7.1 (, arbitrarily large size)**: for a finite field `F` with
`Fintype.card F ≡ 1 [MOD lam]`, `0 < lam`, `0 < t`, injective shifts `c` on a `t`-element
`Finset` `S`, coset indices `γ`, and `(M + t) ^ 2 * lam ^ (2 * t) < Fintype.card F`, the shifted
coset intersection has cardinality strictly greater than `M`. -/
theorem lem_bp_cyclotomic_lt_card {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {lam t : ℕ}
    (hlam : 0 < lam) (hmod : Fintype.card F ≡ 1 [MOD lam]) (ht : 0 < t)
    {S : Finset ι} (hS : S.card = t) {c : ι → F} (hc : Set.InjOn c S)
    (γ : ι → ZMod lam) (M : ℕ)
    (hq : (M + t) ^ 2 * lam ^ (2 * t) < Fintype.card F) :
    M < ((Finset.univ : Finset F).filter fun x ↦
      ∀ i ∈ S, x - c i ∈ ExponentialSum.cyclotomicClass F r lam (γ i)).card :=
  ExponentialSum.lt_card_filter_finset_sub_mem_cyclotomicClass hr hlam
    ((Nat.modEq_iff_dvd' (Nat.one_le_of_lt Fintype.one_lt_card)).mp hmod.symm)
    (Finset.card_pos.mp (hS.symm ▸ ht)) hc γ M (hS.symm ▸ hq)

/-- **Lemma 7.1 (, nonemptiness)**: for a finite field `F` with
`Fintype.card F ≡ 1 [MOD lam]`, `0 < lam`, `0 < t`, injective shifts `c` on a `t`-element
`Finset` `S`, coset indices `γ`, and `t ^ 2 * lam ^ (2 * t) < Fintype.card F`, the shifted coset
intersection `{x ∈ F | ∀ i ∈ S, x - c i ∈ C^lam_{γ i}}` is nonempty. -/
theorem lem_bp_cyclotomic_nonempty {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {lam t : ℕ}
    (hlam : 0 < lam) (hmod : Fintype.card F ≡ 1 [MOD lam]) (ht : 0 < t)
    {S : Finset ι} (hS : S.card = t) {c : ι → F} (hc : Set.InjOn c S)
    (γ : ι → ZMod lam) (hq : t ^ 2 * lam ^ (2 * t) < Fintype.card F) :
    ((Finset.univ : Finset F).filter fun x ↦
      ∀ i ∈ S, x - c i ∈ ExponentialSum.cyclotomicClass F r lam (γ i)).Nonempty :=
  ExponentialSum.filter_finset_sub_mem_cyclotomicClass_nonempty hr hlam
    ((Nat.modEq_iff_dvd' (Nat.one_le_of_lt Fintype.one_lt_card)).mp hmod.symm)
    (Finset.card_pos.mp (hS.symm ▸ ht)) hc γ (hS.symm ▸ hq)

/-- **Lemma 7.1 (, `2 * lam ^ (t - 1)` threshold)**: for a finite field `F` with
`Fintype.card F ≡ 1 [MOD lam]`, `0 < lam`, `0 < t`, `2 ≤ t ∨ 3 ≤ lam`, injective shifts `c` on a
`t`-element `Finset` `S`, coset indices `γ`, and `t ^ 2 * lam ^ (2 * t) < Fintype.card F`, the
shifted coset intersection has cardinality strictly greater than `2 * lam ^ (t - 1)`. -/
theorem lem_bp_cyclotomic_count {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {lam t : ℕ}
    (hlam : 0 < lam) (hmod : Fintype.card F ≡ 1 [MOD lam]) (ht : 0 < t)
    {S : Finset ι} (hS : S.card = t) {c : ι → F} (hc : Set.InjOn c S)
    (γ : ι → ZMod lam) (hq : t ^ 2 * lam ^ (2 * t) < Fintype.card F)
    (hcase : 2 ≤ t ∨ 3 ≤ lam) :
    2 * lam ^ (t - 1) < ((Finset.univ : Finset F).filter fun x ↦
      ∀ i ∈ S, x - c i ∈ ExponentialSum.cyclotomicClass F r lam (γ i)).card := by
  have hcnt := ExponentialSum.two_mul_pow_lt_card_filter_finset_sub_mem_cyclotomicClass hr hlam
    ((Nat.modEq_iff_dvd' (Nat.one_le_of_lt Fintype.one_lt_card)).mp hmod.symm)
    (Finset.card_pos.mp (hS.symm ▸ ht)) hc γ (hS.symm ▸ hq) (hS.symm ▸ hcase)
  simpa [hS] using hcnt

end BurattiPasottiLemma

section CyclotomicLiftingHelpers

private lemma exists_primitiveRoot_finiteField (F : Type*) [Field F] [Fintype F] :
    ∃ r : F, IsPrimitiveRoot r (Fintype.card F - 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  exact ⟨(g : F), IsPrimitiveRoot.iff_orderOf.mpr (by rwa [orderOf_units])⟩

private lemma modEq_one_dvd_of_modEq_add_one {F : Type*} [Field F] [Fintype F] {lam : ℕ}
    (hlam2 : 2 ≤ lam) (heven : Even lam) (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hgt : 2 * lam < Fintype.card F) :
    lam ∣ Fintype.card F - 1 ∧ Fintype.card F % 2 = 1 ∧ ringChar F ≠ 2 ∧ (2 : F) ≠ 0 := by
  have hge : lam + 1 ≤ Fintype.card F := by omega
  rcases (Nat.modEq_iff_dvd' hge).mp hmod.symm with ⟨t, ht⟩
  have hdvd : lam ∣ Fintype.card F - 1 := ⟨2 * t + 1, by
    have hmul : lam * (2 * t + 1) = (2 * lam) * t + lam := by ring
    omega⟩
  rcases (even_iff_two_dvd.mp heven).trans hdvd with ⟨u, hu⟩
  have hodd : Fintype.card F % 2 = 1 := by omega
  obtain ⟨e, _, hcard⟩ := FiniteField.card F (ringChar F)
  have hrc : ringChar F ≠ 2 := fun h2 ↦ by
    have h2dvd : 2 ∣ Fintype.card F := by rw [hcard, h2]; exact dvd_pow_self 2 e.pos.ne'
    omega
  have htwo : (2 : F) ≠ 0 := fun h0 ↦
    hrc ((Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0))
  exact ⟨hdvd, hodd, hrc, htwo⟩

private lemma exists_sdf_indexing {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Multiset (Multiset G)} {k lam : ℕ} (hS : S.IsStrongDiffFamily k lam) :
    ∃ b : Fin S.card → Fin k → G,
      S = (Finset.univ : Finset (Fin S.card)).val.map
        (fun h ↦ (Finset.univ : Finset (Fin k)).val.map (b h)) ∧
      ∀ g : G,
        ((Finset.univ : Finset (Fin S.card × Fin k × Fin k)).filter
          fun t ↦ t.2.1 ≠ t.2.2 ∧ b t.1 t.2.1 - b t.1 t.2.2 = g).card = lam := by
  have hrow : ∀ B : Multiset G, B.card = k →
      ∃ f : Fin k → G, (Finset.univ : Finset (Fin k)).val.map f = B := fun B hB ↦ by
    have hlen : B.toList.length = k := by simpa using hB
    let e : Fin k ≃ Fin B.toList.length := finCongr hlen.symm
    refine ⟨fun i ↦ B.toList.get (e i), ?_⟩
    have hmap : (Finset.univ : Finset (Fin k)).val.map e =
        (Finset.univ : Finset (Fin B.toList.length)).val := by
      rw [← Finset.image_val_of_injOn e.injective.injOn,
        Finset.image_univ_of_surjective e.surjective]
    change (Finset.univ : Finset (Fin k)).val.map (B.toList.get ∘ e) = B
    rw [← Multiset.map_map, hmap, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  let eS : Fin S.card ≃ Fin S.toList.length := finCongr (Multiset.length_toList S).symm
  choose b hb using fun h : Fin S.card ↦
    hrow (S.toList.get (eS h)) (hS.card_mem (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hSeq : S = (Finset.univ : Finset (Fin S.card)).val.map
      (fun h ↦ (Finset.univ : Finset (Fin k)).val.map (b h)) := by
    have h1 : (Finset.univ : Finset (Fin S.card)).val.map
        (fun h ↦ (Finset.univ : Finset (Fin k)).val.map (b h)) =
        (Finset.univ : Finset (Fin S.card)).val.map (fun h ↦ S.toList.get (eS h)) :=
      Multiset.map_congr rfl fun h _ ↦ hb h
    have hmap : (Finset.univ : Finset (Fin S.card)).val.map eS =
        (Finset.univ : Finset (Fin S.toList.length)).val := by
      rw [← Finset.image_val_of_injOn eS.injective.injOn,
        Finset.image_univ_of_surjective eS.surjective]
    rw [h1]; symm
    change (Finset.univ : Finset (Fin S.card)).val.map (S.toList.get ∘ eS) = S
    rw [← Multiset.map_map, hmap, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  refine ⟨b, hSeq, fun g ↦ ?_⟩
  have hbind : S.bind Multiset.diffMultiset =
      (Finset.univ : Finset (Fin S.card)).val.bind
        (fun h ↦ ((Finset.univ : Finset (Fin k)).offDiag.val).map
          fun p ↦ b h p.1 - b h p.2) := by
    conv_lhs => rw [hSeq]
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun h _ ↦ Multiset.diffMultiset_map_univ (b h)
  have hcnt := congrArg (Multiset.count g) hS.bind_diffMultiset_eq
  rw [hbind, Multiset.count_nsmul, Multiset.count_bind, ← Finset.sum_eq_multiset_sum] at hcnt
  rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ g), mul_one] at hcnt
  have hterm : ∀ h : Fin S.card,
      (((Finset.univ : Finset (Fin k)).offDiag.val).map
        (fun p ↦ b h p.1 - b h p.2)).count g =
      ((Finset.univ : Finset (Fin k × Fin k)).filter
        fun p ↦ p.1 ≠ p.2 ∧ b h p.1 - b h p.2 = g).card := fun h ↦ by
    rw [Multiset.count_map]
    change (((Finset.univ : Finset (Fin k)).offDiag).val.filter
      fun p ↦ g = b h p.1 - b h p.2).card = _
    rw [← Finset.filter_val]
    exact congrArg Finset.card (by ext ⟨i, j⟩; simp [Finset.mem_offDiag, eq_comm])
  simp_rw [hterm] at hcnt
  rw [← hcnt]
  have hprod : (Finset.univ : Finset (Fin S.card × Fin k × Fin k)) =
      (Finset.univ : Finset (Fin S.card)) ×ˢ (Finset.univ : Finset (Fin k × Fin k)) := by
    ext ⟨_, _, _⟩; simp
  rw [Finset.card_filter, hprod, Finset.sum_product]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [Finset.card_filter]

private lemma add_half_self_zmod {lam : ℕ} (heven : Even lam) (hlam : 0 < lam) :
    ((lam / 2 : ℕ) : ZMod lam) + ((lam / 2 : ℕ) : ZMod lam) = 0 := by
  have _ : NeZero lam := ⟨hlam.ne'⟩
  rcases heven with ⟨c, _⟩
  have hsum : lam / 2 + lam / 2 = lam := by omega
  rw [← Nat.cast_add, hsum, ZMod.natCast_self]

private lemma exists_balanced_diff_labeling {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {s k lam : ℕ} (b : Fin s → Fin k → G) (hlam : 0 < lam) (heven : Even lam)
    (hcount : ∀ g : G,
      ((Finset.univ : Finset (Fin s × Fin k × Fin k)).filter
        fun t ↦ t.2.1 ≠ t.2.2 ∧ b t.1 t.2.1 - b t.1 t.2.2 = g).card = lam) :
    ∃ ψ : Fin s × Fin k × Fin k → ZMod lam,
      (∀ g : G, ∀ γ : ZMod lam,
        ∃! t : Fin s × Fin k × Fin k,
          t.2.1 ≠ t.2.2 ∧ b t.1 t.2.1 - b t.1 t.2.2 = g ∧ ψ t = γ) ∧
      (∀ h : Fin s, ∀ i j : Fin k, i ≠ j →
        ψ (h, j, i) = ψ (h, i, j) + ((lam / 2 : ℕ) : ZMod lam)) := by
  classical
  let _ := Fintype.ofFinite G
  have _ : NeZero lam := ⟨hlam.ne'⟩
  let T : G → Finset (Fin s × Fin k × Fin k) := fun g ↦
    Finset.univ.filter fun t ↦ t.2.1 ≠ t.2.2 ∧ b t.1 t.2.1 - b t.1 t.2.2 = g
  let σ : Fin s × Fin k × Fin k → Fin s × Fin k × Fin k := fun t ↦ (t.1, t.2.2, t.2.1)
  have hσ_invol : ∀ t, σ (σ t) = t := fun _ ↦ rfl
  have hσ_mem : ∀ {g : G} {t}, t ∈ T g → σ t ∈ T (-g) := fun {g t} ht ↦ by
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, ht.2.1.symm, by
      dsimp [σ]; rw [← neg_sub (b t.1 t.2.1) (b t.1 t.2.2), ht.2.2]⟩
  let half : G → Finset (Fin s × Fin k × Fin k) := fun g ↦ (T g).filter fun t ↦ t.2.1 < t.2.2
  have hhalf_card : ∀ g : G, g = -g → (half g).card = lam / 2 := fun g hg ↦ by
    have hdisj : Disjoint (half g) ((half g).image σ) := by
      rw [Finset.disjoint_left]
      rintro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨t', ht', rfl⟩
      rw [Finset.mem_filter] at ht1 ht'; dsimp [σ] at ht1; omega
    have hunion : T g = half g ∪ (half g).image σ := by
      ext t; rw [Finset.mem_union, Finset.mem_image]
      constructor
      · intro ht
        rcases lt_or_gt_of_ne (Finset.mem_filter.mp ht).2.1 with hlt | hgt
        · exact Or.inl (Finset.mem_filter.mpr ⟨ht, hlt⟩)
        · exact Or.inr ⟨σ t, Finset.mem_filter.mpr ⟨hg ▸ hσ_mem ht, hgt⟩, hσ_invol t⟩
      · rintro (ht | ⟨t', ht', rfl⟩)
        · exact (Finset.mem_filter.mp ht).1
        · exact hg ▸ hσ_mem (Finset.mem_filter.mp ht').1
    have hinjσ : Function.Injective σ := fun a b h ↦ by
      simpa [hσ_invol] using congrArg σ h
    have h2 : (T g).card = 2 * (half g).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinjσ, two_mul]
    rw [hcount g] at h2; omega
  let e_half : ∀ g : G, g = -g → ↥(half g) ≃ Fin (lam / 2) := fun g hg ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hhalf_card g hg])
  let e_all : ∀ g : G, ↥(T g) ≃ ZMod lam := fun g ↦
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcount g])).trans
      ⟨fun i ↦ (i.1 : ZMod lam), fun z ↦ ⟨z.val, z.val_lt⟩,
       fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2), fun z ↦ ZMod.natCast_zmod_val z⟩
  let rank : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let ψSelf (g : G) (hg : g = -g) (t : Fin s × Fin k × Fin k) (ht : t ∈ T g) : ZMod lam :=
    if hlt : t.2.1 < t.2.2 then ((e_half g hg ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩).1 : ZMod lam)
    else ((e_half g hg ⟨σ t, Finset.mem_filter.mpr ⟨hg ▸ hσ_mem ht,
      lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_filter.mp ht).2.1.symm⟩⟩).1 : ZMod lam) +
        ((lam / 2 : ℕ) : ZMod lam)
  let ψPair (g : G) (t : Fin s × Fin k × Fin k) (ht : t ∈ T g) : ZMod lam :=
    if (rank g).1 < (rank (-g)).1 then e_all g ⟨t, ht⟩
    else e_all (-g) ⟨σ t, hσ_mem ht⟩ + ((lam / 2 : ℕ) : ZMod lam)
  let ψOn (g : G) (t : Fin s × Fin k × Fin k) (ht : t ∈ T g) : ZMod lam :=
    if hg : g = -g then ψSelf g hg t ht else ψPair g t ht
  let ψ (t : Fin s × Fin k × Fin k) : ZMod lam :=
    if ht : t.2.1 ≠ t.2.2 then
      ψOn (b t.1 t.2.1 - b t.1 t.2.2) t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, rfl⟩)
    else 0
  have hψ_eq : ∀ {g : G} {t} (ht : t ∈ T g), ψ t = ψOn g t ht := fun {g t} ht ↦ by
    have ht' := Finset.mem_filter.mp ht
    have hne : t.2.1 ≠ t.2.2 := ht'.2.1
    have hgd : b t.1 t.2.1 - b t.1 t.2.2 = g := ht'.2.2
    clear ht'
    dsimp only [ψ]; rw [dite_eq_left hne]; revert ht; rw [← hgd]; intro _; rfl
  have hadd_half : ((lam / 2 : ℕ) : ZMod lam) + ((lam / 2 : ℕ) : ZMod lam) = 0 :=
    add_half_self_zmod heven hlam
  have hflip : ∀ h : Fin s, ∀ i j : Fin k, i ≠ j →
      ψ (h, j, i) = ψ (h, i, j) + ((lam / 2 : ℕ) : ZMod lam) := by
    intro h i j hij
    set t : Fin s × Fin k × Fin k := (h, i, j)
    set g : G := b h i - b h j
    have ht : t ∈ T g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, rfl⟩
    rw [show (h, j, i) = σ t from rfl, hψ_eq (hσ_mem ht), hψ_eq ht]
    dsimp only [ψOn]
    by_cases hg : g = -g
    · have hg_neg : -g = -(-g) := congrArg Neg.neg hg
      rw [dite_eq_left hg_neg, dite_eq_left hg]
      have hcongr : ∀ {g' : G} (hg' : g' = -g') (hx' : σ t ∈ T g'),
          g' = g → ψSelf g' hg' (σ t) hx' = ψSelf g hg (σ t) (hg ▸ hσ_mem ht) := by
        rintro _ _ _ rfl; rfl
      rw [hcongr hg_neg (hσ_mem ht) hg.symm]
      dsimp only [ψSelf]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [dite_eq_right (by omega : ¬ j < i), dite_eq_left hlt]
      · rw [dite_eq_left hgt, dite_eq_right (by omega : ¬ i < j), add_assoc, hadd_half, add_zero]
    · have hg_neg : ¬ (-g = -(-g)) := fun hneg ↦ hg (by simpa using hneg.symm)
      rw [dite_eq_right hg_neg, dite_eq_right hg]
      dsimp only [ψPair]
      have hne_rank : (rank g).1 ≠ (rank (-g)).1 := fun hreq ↦ hg (rank.injective (Fin.ext hreq))
      have he_all_eq : ∀ {g' : G} (hx' : t ∈ T g'), g' = g →
          e_all g' ⟨t, hx'⟩ = e_all g ⟨t, ht⟩ := by rintro _ _ rfl; rfl
      by_cases hlt : (rank g).1 < (rank (-g)).1
      · rw [ite_eq_right (by rw [neg_neg]; omega), ite_eq_left hlt]
        exact congrArg (· + ((lam / 2 : ℕ) : ZMod lam)) (he_all_eq _ (neg_neg g))
      · rw [ite_eq_left (by rw [neg_neg]; omega), ite_eq_right hlt, add_assoc, hadd_half, add_zero]
  refine ⟨ψ, fun g γ ↦ ?_, hflip⟩
  have hinj : Function.Injective (fun t : ↥(T g) ↦ ψ t.1) := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hψ
    dsimp only at hψ; rw [hψ_eq ht₁, hψ_eq ht₂] at hψ; dsimp only [ψOn] at hψ
    have hval_lt : ∀ x : Fin (lam / 2), (x.1 : ZMod lam).val = x.1 := fun x ↦
      ZMod.val_natCast_of_lt (lt_of_lt_of_le x.2 (Nat.div_le_self lam 2))
    by_cases hg : g = -g
    · rw [dite_eq_left hg, dite_eq_left hg] at hψ; dsimp only [ψSelf] at hψ
      have hne1 : t₁.2.1 ≠ t₁.2.2 := (Finset.mem_filter.mp ht₁).2.1
      have hne2 : t₂.2.1 ≠ t₂.2.2 := (Finset.mem_filter.mp ht₂).2.1
      have hcross : ∀ {a b : Fin (lam / 2)},
          ((a.1 : ZMod lam)) ≠ ((b.1 : ZMod lam)) + ((lam / 2 : ℕ) : ZMod lam) := by
        intro a b heq
        have hv := congrArg ZMod.val (heq.trans (Nat.cast_add b.1 (lam / 2)).symm)
        rw [hval_lt a, ZMod.val_natCast_of_lt (by omega)] at hv; omega
      rcases lt_or_gt_of_ne hne1 with h1lt | h1gt <;>
        rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
      · rw [dite_eq_left h1lt, dite_eq_left h2lt] at hψ
        have hv := congrArg ZMod.val hψ; rw [hval_lt, hval_lt] at hv
        exact Subtype.ext
          (congrArg (Subtype.val : ↥(half g) → _) ((e_half g hg).injective (Fin.ext hv)))
      · rw [dite_eq_left h1lt, dite_eq_right (by omega : ¬ t₂.2.1 < t₂.2.2)] at hψ
        exact False.elim (hcross hψ)
      · rw [dite_eq_right (by omega : ¬ t₁.2.1 < t₁.2.2), dite_eq_left h2lt] at hψ
        exact False.elim (hcross hψ.symm)
      · rw [dite_eq_right (by omega : ¬ t₁.2.1 < t₁.2.2),
          dite_eq_right (by omega : ¬ t₂.2.1 < t₂.2.2)] at hψ
        have hv := congrArg ZMod.val (add_right_cancel hψ); rw [hval_lt, hval_lt] at hv
        have hσeq : σ t₁ = σ t₂ :=
          congrArg (Subtype.val : ↥(half g) → _) ((e_half g hg).injective (Fin.ext hv))
        exact Subtype.ext (show t₁ = t₂ from congrArg σ hσeq)
    · rw [dite_eq_right hg, dite_eq_right hg] at hψ; dsimp only [ψPair] at hψ
      by_cases hlt : (rank g).1 < (rank (-g)).1
      · rw [ite_eq_left hlt, ite_eq_left hlt] at hψ
        exact Subtype.ext (congrArg (Subtype.val : ↥(T g) → _) ((e_all g).injective hψ))
      · rw [ite_eq_right hlt, ite_eq_right hlt] at hψ
        have hσeq : σ t₁ = σ t₂ :=
          congrArg (Subtype.val : ↥(T (-g)) → _) ((e_all (-g)).injective (add_right_cancel hψ))
        exact Subtype.ext (show t₁ = t₂ from congrArg σ hσeq)
  have hbij : Function.Bijective (fun t : ↥(T g) ↦ ψ t.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_coe, hcount g, ZMod.card]⟩
  obtain ⟨⟨t, ht⟩, hψt⟩ := hbij.surjective γ
  have ht' := Finset.mem_filter.mp ht
  refine ⟨t, ⟨ht'.2.1, ht'.2.2, hψt⟩, fun y ⟨hy1, hy2, hyψ⟩ ↦ ?_⟩
  exact congrArg Subtype.val (hinj (hyψ.trans hψt.symm : ψ y = ψ t)
    (a₁ := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hy2⟩⟩) (a₂ := ⟨t, ht⟩))

private lemma inj_of_cyclotomic_diffs {F : Type*} [Field F] [Finite F]
    {r : F} (hr0 : r ≠ 0) {lam : ℕ} {ι : Type*} {ℓ : ι → F} {γ : ι → ι → ZMod lam}
    (hℓ : ∀ i j : ι, i ≠ j → ℓ i - ℓ j ∈ ExponentialSum.cyclotomicClass F r lam (γ i j)) :
    Function.Injective ℓ := by
  intro i j heq
  by_contra hne
  have h0 : (0 : F) ∈ ExponentialSum.cyclotomicClass F r lam (γ i j) := by
    rw [← sub_self (ℓ i), heq]; nth_rw 1 [← heq]; exact hℓ i j hne
  exact ExponentialSum.zero_notMem_cyclotomicClass hr0 lam (γ i j) h0

private lemma snoc_cyclotomic_diffs {F : Type*} [Field F] [Finite F] {r : F}
    (hr0 : r ≠ 0) {lam n k : ℕ} [NeZero lam] (hnk : n + 1 ≤ k)
    (hneg1 : (-1 : F) ∈ ExponentialSum.cyclotomicClass F r lam (lam / 2 : ℕ))
    {s : ℕ} {ψ : Fin s × Fin k × Fin k → ZMod lam}
    (hψ_flip : ∀ h : Fin s, ∀ i j : Fin k, i ≠ j →
      ψ (h, j, i) = ψ (h, i, j) + ((lam / 2 : ℕ) : ZMod lam))
    (h : Fin s) {ℓ₀ : Fin n → F}
    (hℓ₀ : ∀ i j : Fin n, i ≠ j →
      ℓ₀ i - ℓ₀ j ∈ ExponentialSum.cyclotomicClass F r lam
        (ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)))
    {x : F}
    (hx : ∀ j : Fin n,
      x - ℓ₀ j ∈ ExponentialSum.cyclotomicClass F r lam
        (ψ (h, ⟨n, by omega⟩, ⟨j.1, by omega⟩))) :
    ∀ i j : Fin (n + 1), i ≠ j →
      Fin.snoc (α := fun _ ↦ F) ℓ₀ x i - Fin.snoc (α := fun _ ↦ F) ℓ₀ x j ∈
        ExponentialSum.cyclotomicClass F r lam
          (ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) := by
  intro i j hij
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hℓ₀ i' j' (fun h' ↦ hij (congrArg Fin.castSucc h'))
  · rw [Fin.snoc_castSucc, Fin.snoc_last]
    have hmul : (-1 : F) * (x - ℓ₀ i') = ℓ₀ i' - x := by ring
    have hcls := ExponentialSum.mul_mem_cyclotomicClass hr0 hneg1 (hx i')
    rw [hmul, add_comm] at hcls
    have hfl := hψ_flip h ⟨n, by omega⟩ ⟨i'.1, by omega⟩ (fun h' ↦ by
      have hval : n = i'.1 := congrArg Fin.val h'; have hi' := i'.2; omega)
    simpa [← hfl] using hcls
  · rw [Fin.snoc_last, Fin.snoc_castSucc]
    exact hx j'
  · exact False.elim (hij rfl)

private lemma exists_prefix_cyclotomic_lift {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {lam s k : ℕ}
    (hlam : 0 < lam) (heven : Even lam) (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hdvd : lam ∣ Fintype.card F - 1) (ψ : Fin s × Fin k × Fin k → ZMod lam)
    (hψ_flip : ∀ h : Fin s, ∀ i j : Fin k, i ≠ j →
      ψ (h, j, i) = ψ (h, i, j) + ((lam / 2 : ℕ) : ZMod lam))
    (h : Fin s) :
    ∀ n : ℕ, ∀ hn : n ≤ k, (∀ m : ℕ, 0 < m → m < n → m ^ 2 * lam ^ (2 * m) < Fintype.card F) →
      ∃ ℓ : Fin n → F, ∀ i j : Fin n, i ≠ j →
        ℓ i - ℓ j ∈ ExponentialSum.cyclotomicClass F r lam
          (ψ (h, ⟨i.1, lt_of_lt_of_le i.2 hn⟩, ⟨j.1, lt_of_lt_of_le j.2 hn⟩)) := by
  classical
  have _ : NeZero lam := ⟨hlam.ne'⟩
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hneg1 : (-1 : F) ∈ ExponentialSum.cyclotomicClass F r lam (lam / 2 : ℕ) :=
    ExponentialSum.neg_one_mem_cyclotomicClass_half hr hlam heven hmod
  intro n
  induction n with
  | zero => intro _ _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro hn hqn
    obtain ⟨ℓ₀, hℓ₀⟩ := ih (Nat.le_of_succ_le hn)
      (fun m hm0 hmn ↦ hqn m hm0 (Nat.lt_succ_of_lt hmn))
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨fun _ ↦ 0, fun i j hij ↦ False.elim (hij (Fin.ext (by omega)))⟩
    · have hℓ₀_inj : Function.Injective ℓ₀ :=
        inj_of_cyclotomic_diffs hr0 (γ := fun i j ↦
          ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) hℓ₀
      have hq_n : n ^ 2 * lam ^ (2 * n) < Fintype.card F := hqn n hn_pos (Nat.lt_succ_self n)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (ExponentialSum.nonempty_filter_sub_mem_cyclotomicClass hr hlam hdvd hn_pos hℓ₀_inj
          (fun j ↦ ψ (h, ⟨n, hn⟩, ⟨j.1, by omega⟩)) hq_n)
      rw [Finset.mem_filter] at hx
      exact ⟨Fin.snoc ℓ₀ x, snoc_cyclotomic_diffs hr0 hn hneg1 hψ_flip h hℓ₀ hx.2⟩

private lemma block_diff_count {G F : Type*} [AddCommGroup G] [DecidableEq G]
    [Field F] [DecidableEq F] {k : ℕ} (b : Fin k → G) (ℓ : Fin k → F)
    (hℓ_inj : Function.Injective ℓ) {m : F} (hm0 : m ≠ 0) (d : G × F) :
    (Finset.univ.image fun i : Fin k ↦ (b i, m * ℓ i)).diffMultiset.count d =
      ((Finset.univ : Finset (Fin k)).offDiag.filter
        fun p ↦ (b p.1 - b p.2, m * (ℓ p.1 - ℓ p.2)) = d).card := by
  let f : Fin k → G × F := fun i ↦ (b i, m * ℓ i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    hℓ_inj (mul_left_cancel₀ hm0 (Prod.mk.inj hij).2)
  by_cases hd0 : d = 0
  · subst hd0
    rw [Finset.count_diffMultiset_zero]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ hij heq
    rw [Finset.mem_offDiag] at hij
    rcases mul_eq_zero.mp (congrArg Prod.snd heq) with hm0' | hsub0
    · exact hm0 hm0'
    · exact hij.2.2 (hℓ_inj (sub_eq_zero.mp hsub0))
  · rw [Finset.count_diffMultiset_of_ne _ hd0]
    symm
    refine Finset.card_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_filter, Finset.mem_offDiag] at hp
      have heq' : f i - f j = (b i - b j, m * (ℓ i - ℓ j)) :=
        Prod.ext rfl (mul_sub m (ℓ i) (ℓ j)).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
         Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, heq'.trans hp.2⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      injection heq with h1 h2
      exact Prod.ext (hf_inj h1) (hf_inj h2)
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases Finset.mem_image.mp hp.1.1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hp.1.2 with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun heq ↦ hd0 (by rw [← hp.2, heq, sub_self])
      have heq' : (b i - b j, m * (ℓ i - ℓ j)) = f i - f j :=
        Prod.ext rfl (mul_sub m (ℓ i) (ℓ j))
      exact ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩,
         heq'.trans hp.2⟩, rfl⟩

private lemma relativeDF_of_cyclotomic_liftings {G F : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Field F] [Fintype F] [DecidableEq F] {s k lam : ℕ}
    (hk : 2 ≤ k) (b : Fin s → Fin k → G) {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    (ψ : Fin s × Fin k × Fin k → ZMod lam)
    (hψ_bij : ∀ g : G, ∀ γ : ZMod lam,
      ∃! t : Fin s × Fin k × Fin k,
        t.2.1 ≠ t.2.2 ∧ b t.1 t.2.1 - b t.1 t.2.2 = g ∧ ψ t = γ)
    (ℓ : Fin s → Fin k → F)
    (hℓ : ∀ h : Fin s, ∀ i j : Fin k, i ≠ j →
      ℓ h i - ℓ h j ∈ ExponentialSum.cyclotomicClass F r lam (ψ (h, i, j))) :
    ∃ ℱ : Finset (Finset (G × F)),
      AddSubgroup.IsSimpleRelativeDF ℱ (leftZeroSubgroup G F) k 1 ∧
      ∀ B ∈ ℱ, ∃ (h : Fin s) (m : F), m ≠ 0 ∧
        B = Finset.univ.image fun i : Fin k ↦ (b h i, m * ℓ h i) := by
  classical
  have _ : NeZero lam := ⟨hlam.ne'⟩
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  let M : Finset F := ExponentialSum.cyclotomicClass F r lam 0
  have hm_ne : ∀ m ∈ M, m ≠ 0 := fun m hm h0 ↦
    ExponentialSum.zero_notMem_cyclotomicClass hr0 lam 0 (h0 ▸ hm)
  have hℓ_inj : ∀ h : Fin s, Function.Injective (ℓ h) := fun h ↦
    inj_of_cyclotomic_diffs hr0 (hℓ h)
  let block : Fin s → F → Finset (G × F) := fun h m ↦
    Finset.univ.image fun i : Fin k ↦ (b h i, m * ℓ h i)
  have hmap_inj : ∀ (h : Fin s) {m : F}, m ≠ 0 →
      Function.Injective (fun i : Fin k ↦ (b h i, m * ℓ h i)) :=
    fun h m hm0 i j hij ↦ hℓ_inj h (mul_left_cancel₀ hm0 (Prod.mk.inj hij).2)
  let ℱ_ms : Multiset (Finset (G × F)) :=
    ((Finset.univ : Finset (Fin s)) ×ˢ M).val.map fun p ↦ block p.1 p.2
  have hcard : ∀ B ∈ ℱ_ms, B.card = k := by
    intro B hB
    rcases Multiset.mem_map.mp hB with ⟨⟨h, m⟩, hhm, rfl⟩
    dsimp only [block]
    rw [Finset.card_image_of_injective _ (hmap_inj h (hm_ne m (Finset.mem_product.mp hhm).2)),
      Finset.card_fin]
  have hrel_ms : AddSubgroup.IsPartialSpreadDF ℱ_ms {leftZeroSubgroup G F} k 1 := by
    rw [AddSubgroup.isPartialSpreadDF_iff]
    refine ⟨AddSubgroup.isPartialSpread_singleton _, Nat.zero_lt_one, hcard, ?_⟩
    ext ⟨g, y⟩
    rw [one_smul, Multiset.count_bind]
    have hlhs : (ℱ_ms.map fun B ↦ B.diffMultiset.count (g, y)).sum =
        ∑ h : Fin s, ∑ m ∈ M, ∑ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
          if (b h p.1 - b h p.2, m * (ℓ h p.1 - ℓ h p.2)) = (g, y) then 1 else 0 := by
      dsimp only [ℱ_ms]
      rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      change (block h m).diffMultiset.count (g, y) = _
      rw [block_diff_count (b h) (ℓ h) (hℓ_inj h) (hm_ne m hm) (g, y), Finset.card_filter]
    rw [hlhs]
    by_cases hy0 : y = 0
    · rw [Multiset.count_eq_zero_of_notMem (by simp [hy0])]
      refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun m hm ↦
        Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_offDiag] at hp; rw [ite_eq_right]; intro heq
      rcases mul_eq_zero.mp ((congrArg Prod.snd heq).trans hy0) with hm0' | hsub0
      · exact hm_ne m hm hm0'
      · exact hp.2.2 (hℓ_inj h (sub_eq_zero.mp hsub0))
    · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (by simp [hy0])]
      have hy_erase : y ∈ (Finset.univ : Finset F).erase 0 :=
        Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩
      rw [← ExponentialSum.biUnion_cyclotomicClass_eq_erase_zero hr hdvd, Finset.mem_biUnion]
        at hy_erase
      rcases hy_erase with ⟨γ, _, hyγ⟩
      obtain ⟨⟨h₀, i₀, j₀⟩, ⟨ht₀_ne, ht₀_g, ht₀_ψ⟩, ht₀_uniq⟩ := hψ_bij g γ
      have hd₀_mem : ℓ h₀ i₀ - ℓ h₀ j₀ ∈ ExponentialSum.cyclotomicClass F r lam γ :=
        ht₀_ψ ▸ hℓ h₀ i₀ j₀ ht₀_ne
      obtain ⟨u, hu⟩ := ExponentialSum.mem_cyclotomicClass_iff.mp hyγ
      obtain ⟨v, hv⟩ := ExponentialSum.mem_cyclotomicClass_iff.mp hd₀_mem
      let m₀ : F := ((u * v⁻¹ : Fˣ) : F) ^ lam
      have hm₀_mem : m₀ ∈ M := ExponentialSum.mem_cyclotomicClass_iff.mpr ⟨u * v⁻¹, by simp [m₀]⟩
      have hm₀_mul : m₀ * (ℓ h₀ i₀ - ℓ h₀ j₀) = y := by
        rw [← hu, ← hv]; dsimp only [m₀]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        rw [mul_pow, inv_pow]
        calc ((u : F) ^ lam * ((v : F) ^ lam)⁻¹) * (r ^ γ.val * (v : F) ^ lam)
            = r ^ γ.val * (u : F) ^ lam * (((v : F) ^ lam)⁻¹ * (v : F) ^ lam) := by ring
          _ = r ^ γ.val * (u : F) ^ lam := by
            rw [inv_mul_cancel₀ (pow_ne_zero _ v.ne_zero), mul_one]
      have hd₀_ne : ℓ h₀ i₀ - ℓ h₀ j₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ ht₀_ne (hℓ_inj h₀ heq)
      have huniq : ∀ h : Fin s, ∀ m ∈ M, ∀ p ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ((b h p.1 - b h p.2, m * (ℓ h p.1 - ℓ h p.2)) = (g, y)) →
          h = h₀ ∧ m = m₀ ∧ p = (i₀, j₀) := by
        intro h m hm p hp heq
        have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        have hg_eq : b h p.1 - b h p.2 = g := congrArg Prod.fst heq
        have hy_eq : m * (ℓ h p.1 - ℓ h p.2) = y := congrArg Prod.snd heq
        have hcls : y ∈ ExponentialSum.cyclotomicClass F r lam (ψ (h, p.1, p.2)) := by
          rw [← hy_eq, ← zero_add (ψ (h, p.1, p.2))]
          exact ExponentialSum.mul_mem_cyclotomicClass hr0 hm (hℓ h p.1 p.2 hp_ne)
        have hψ_eq : ψ (h, p.1, p.2) = γ := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (ExponentialSum.disjoint_cyclotomicClass_of_ne hr hlam hdvd hne) hcls hyγ
        have ht_eq := ht₀_uniq (h, p.1, p.2) ⟨hp_ne, hg_eq, hψ_eq⟩
        have hh_eq : h = h₀ := congrArg Prod.fst ht_eq
        have hp1 : p.1 = i₀ := congrArg (fun x ↦ x.2.1) ht_eq
        have hp2 : p.2 = j₀ := congrArg (fun x ↦ x.2.2) ht_eq
        have hm_eq : m * (ℓ h₀ i₀ - ℓ h₀ j₀) = m₀ * (ℓ h₀ i₀ - ℓ h₀ j₀) := by
          calc m * (ℓ h₀ i₀ - ℓ h₀ j₀) = m * (ℓ h p.1 - ℓ h p.2) := by rw [hh_eq, hp1, hp2]
            _ = y := hy_eq
            _ = m₀ * (ℓ h₀ i₀ - ℓ h₀ j₀) := hm₀_mul.symm
        exact ⟨hh_eq, mul_right_cancel₀ hd₀_ne hm_eq, Prod.ext hp1 hp2⟩
      rw [Finset.sum_eq_single h₀]
      · rw [Finset.sum_eq_single m₀]
        · rw [Finset.sum_eq_single (i₀, j₀)]
          · exact ite_eq_left (Prod.ext ht₀_g hm₀_mul)
          · rintro p hp hpne
            exact ite_eq_right fun heq ↦ hpne (huniq h₀ m₀ hm₀_mem p hp heq).2.2
          · exact fun hnot ↦ False.elim (hnot (Finset.mem_offDiag.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _, ht₀_ne⟩))
        · intro m hm hmne
          exact Finset.sum_eq_zero fun p hp ↦
            ite_eq_right fun heq ↦ hmne (huniq h₀ m hm p hp heq).2.1
        · exact fun hnot ↦ False.elim (hnot hm₀_mem)
      · intro h _ hhne
        exact Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun p hp ↦
          ite_eq_right fun heq ↦ hhne (huniq h m hm p hp heq).1
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ h₀))
  obtain ⟨ℱ, hℱval, hℱps⟩ := hrel_ms.exists_isSimplePartialSpreadDF hk
  refine ⟨ℱ, AddSubgroup.isSimpleRelativeDF_iff.mpr hℱps, fun B hB ↦ ?_⟩
  have hBms : B ∈ ℱ_ms := by rw [← hℱval]; exact hB
  rcases Multiset.mem_map.mp hBms with ⟨⟨h, m⟩, hhm, rfl⟩
  exact ⟨h, m, hm_ne m (Finset.mem_product.mp hhm).2, rfl⟩

private lemma exists_sdf_cyclotomic_liftings {G F : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Field F] [Fintype F] [DecidableEq F] {S : Multiset (Multiset G)} {k lam : ℕ}
    (hS : S.IsStrongDiffFamily k lam) (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hq : (k - 1) ^ 2 * lam ^ (2 * k - 2) < Fintype.card F) :
    ∃ (b : Fin S.card → Fin k → G) (ℱ : Finset (Finset (G × F))),
      S = (Finset.univ : Finset (Fin S.card)).val.map
        (fun h ↦ (Finset.univ : Finset (Fin k)).val.map (b h)) ∧
      AddSubgroup.IsSimpleRelativeDF ℱ (leftZeroSubgroup G F) k 1 ∧
      ∀ B ∈ ℱ, ∃ (h : Fin S.card) (f : Fin k → F),
        Function.Injective f ∧ B = Finset.univ.image fun i : Fin k ↦ (b h i, f i) := by
  classical
  have hk2 : 2 ≤ k := hS.two_le_k
  have hlam_even : Even lam := hS.even_lambda
  have hlam2 : 2 ≤ lam := hS.two_le_lambda
  have hlam_pos : 0 < lam := hS.pos
  have h2lam_lt : 2 * lam < Fintype.card F := by
    have h1 : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow 2 (k - 1) (by omega)
    have h3 : lam ^ 2 ≤ lam ^ (2 * k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 * lam ≤ lam ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right lam hlam2
    calc 2 * lam ≤ 1 * lam ^ 2 := by omega
      _ ≤ (k - 1) ^ 2 * lam ^ (2 * k - 2) := Nat.mul_le_mul h1 h3
      _ < Fintype.card F := hq
  obtain ⟨hdvd, _, _, _⟩ := modEq_one_dvd_of_modEq_add_one hlam2 hlam_even hmod h2lam_lt
  obtain ⟨r, hr⟩ := exists_primitiveRoot_finiteField F
  obtain ⟨b, hSeq, hcount⟩ := exists_sdf_indexing hS
  obtain ⟨ψ, hψ_bij, hψ_flip⟩ := exists_balanced_diff_labeling b hlam_pos hlam_even hcount
  have hbound : ∀ h : Fin S.card,
      ∃ ℓ : Fin k → F, ∀ i j : Fin k, i ≠ j →
        ℓ i - ℓ j ∈ ExponentialSum.cyclotomicClass F r lam (ψ (h, i, j)) := fun h ↦ by
    refine exists_prefix_cyclotomic_lift hr hlam_pos hlam_even hmod hdvd ψ hψ_flip h k le_rfl
      fun m _ hmk ↦ ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (Nat.pow_le_pow_right (by omega) (by omega))) hq
  choose ℓ hℓ using hbound
  obtain ⟨ℱ, hℱ, hblocks⟩ :=
    relativeDF_of_cyclotomic_liftings hk2 b hr hlam_pos hdvd ψ hψ_bij ℓ hℓ
  refine ⟨b, ℱ, hSeq, hℱ, fun B hB ↦ ?_⟩
  rcases hblocks B hB with ⟨h, m, hm0, rfl⟩
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  exact ⟨h, fun i ↦ m * ℓ h i, (mul_right_injective₀ hm0).comp (inj_of_cyclotomic_diffs hr0 (hℓ h)),
    rfl⟩

end CyclotomicLiftingHelpers

section Section7Theorems

/-- **Theorem 7.2**: If `S` is a `(G, k, lam)`-strong difference family and
`F` is a finite field with `|F| ≡ lam + 1 [MOD 2 * lam]` and
`(k - 1) ^ 2 * lam ^ (2 * k - 2) < |F|`, then there exists a simple `(G × F, G × {0}, k, 1)`
relative difference family. -/
theorem thm_sdf_to_relativeDF {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {S : Multiset (Multiset G)} {k lam : ℕ}
    (hS : S.IsStrongDiffFamily k lam)
    (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hq : (k - 1) ^ 2 * lam ^ (2 * k - 2) < Fintype.card F) :
    ∃ ℱ : Finset (Finset (G × F)),
      AddSubgroup.IsSimpleRelativeDF ℱ (leftZeroSubgroup G F) k 1 := by
  classical
  let _ := Classical.decEq G
  let _ := Classical.decEq F
  obtain ⟨_, ℱ, _, hℱ, _⟩ := exists_sdf_cyclotomic_liftings hS hmod hq
  exact ⟨ℱ, hℱ⟩

/-- **Theorem 7.3, part `(i)`**: If `S` is an additive
`(G, k, lam)`-SDF, `F` is a finite field with `¬ ringChar F ∣ k`,
`|F| ≡ lam + 1 [MOD 2 * lam]`, and `(k - 1) ^ 2 * lam ^ (2 * k - 2) < |F|`, then there exists a
simple additive `(G × F, G × {0}, k, 1)` relative difference family. -/
theorem thm_additive_sdf_to_relativeDF_coprime {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {S : Multiset (Multiset G)} {k lam : ℕ}
    (hS : S.IsAdditiveSDF k lam) (hchar : ¬ ringChar F ∣ k)
    (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hq : (k - 1) ^ 2 * lam ^ (2 * k - 2) < Fintype.card F) :
    ∃ ℱ : Finset (Finset (G × F)),
      AddSubgroup.IsSimpleAdditiveRelativeDF ℱ (leftZeroSubgroup G F) k 1 := by
  classical
  let _ := Classical.decEq G
  let _ := Classical.decEq F
  have hS_sdf : S.IsStrongDiffFamily k lam := hS.isStrongDiffFamily
  have hk2 : 2 ≤ k := hS_sdf.two_le_k
  obtain ⟨b, ℱ, hSeq, hℱ_rel, hℱ_blocks⟩ := exists_sdf_cyclotomic_liftings hS_sdf hmod hq
  have hb_sum : ∀ h : Fin S.card, ∑ i : Fin k, b h i = 0 := fun h ↦ by
    have hmem : (Finset.univ : Finset (Fin k)).val.map (b h) ∈ S := by
      rw [hSeq]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ h)
    have hs := hS.sum_eq_zero hmem
    rwa [← Finset.sum_eq_multiset_sum] at hs
  have hkF : (k : F) ≠ 0 := fun h0 ↦ hchar ((CharP.cast_eq_zero_iff F (ringChar F) k).mp h0)
  let shiftBlock : Finset (G × F) → Finset (G × F) := fun B ↦
    B.image fun p ↦ p + ((0 : G), -(∑ q ∈ B, q.2) / (k : F))
  let ℱ'_ms : Multiset (Finset (G × F)) := ℱ.val.map shiftBlock
  have hℱ_ps : AddSubgroup.IsPartialSpreadDF ℱ.val {leftZeroSubgroup G F} k 1 :=
    AddSubgroup.isSimplePartialSpreadDF_iff.mp (AddSubgroup.isSimpleRelativeDF_iff.mp hℱ_rel)
  have hcard' : ∀ B' ∈ ℱ'_ms, B'.card = k := fun B' hB' ↦ by
    rcases Multiset.mem_map.mp hB' with ⟨B, hB, rfl⟩
    dsimp only [shiftBlock]
    rw [Finset.card_image_of_injective _ (add_left_injective _), hℱ_ps.card_block hB]
  have hrel_ms : AddSubgroup.IsPartialSpreadDF ℱ'_ms {leftZeroSubgroup G F} k 1 := by
    rw [AddSubgroup.isPartialSpreadDF_iff]
    refine ⟨AddSubgroup.isPartialSpread_singleton _, Nat.zero_lt_one, hcard', ?_⟩
    have hbind : ℱ'_ms.bind Finset.diffMultiset = ℱ.val.bind Finset.diffMultiset := by
      dsimp only [ℱ'_ms]; rw [Multiset.bind_map]
      exact Multiset.bind_congr fun B _ ↦ Finset.diffMultiset_image_add_right B _
    rw [hbind]; convert hℱ_ps.bind_diffMultiset
  obtain ⟨ℱ', hℱ'val, hℱ'ps⟩ := hrel_ms.exists_isSimplePartialSpreadDF hk2
  refine ⟨ℱ', ?_⟩
  rw [AddSubgroup.isSimpleAdditiveRelativeDF_iff, AddSubgroup.isAdditiveRelativeDF_iff]
  refine ⟨AddSubgroup.isRelativeDF_iff.mpr hℱ'ps.isPartialSpreadDF, fun B' hB' ↦ ?_⟩
  rcases Multiset.mem_map.mp (by rw [← hℱ'val]; exact hB' : B' ∈ ℱ'_ms) with ⟨B, hB, rfl⟩
  rcases hℱ_blocks B hB with ⟨h, f, hf_inj, rfl⟩
  have hinj_i : Function.Injective (fun i : Fin k ↦ (b h i, f i)) :=
    fun i j hij ↦ hf_inj (Prod.mk.inj hij).2
  have hBcard : (Finset.univ.image fun i : Fin k ↦ (b h i, f i)).card = k := by
    rw [Finset.card_image_of_injective _ hinj_i, Finset.card_fin]
  have hsum1 : ∑ q ∈ Finset.univ.image (fun i : Fin k ↦ (b h i, f i)), q.1 = 0 := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ hinj_i hij)]
    exact hb_sum h
  dsimp only [shiftBlock]
  rw [Finset.sum_image (fun p _ q _ hpq ↦ add_right_cancel hpq), Finset.sum_add_distrib,
    Finset.sum_const, hBcard]
  have hfst : (AddMonoidHom.fst G F)
      (∑ x ∈ Finset.image (fun i ↦ (b h i, f i)) Finset.univ, x +
        k • ((0 : G), (-∑ q ∈ Finset.image (fun i ↦ (b h i, f i)) Finset.univ, q.2) / ↑k)) =
      0 := by
    rw [map_add, map_nsmul, map_sum]
    change ∑ q ∈ Finset.image (fun i ↦ (b h i, f i)) Finset.univ, q.1 + k • (0 : G) = 0
    rw [smul_zero, add_zero, hsum1]
  have hsnd : (AddMonoidHom.snd G F)
      (∑ x ∈ Finset.image (fun i ↦ (b h i, f i)) Finset.univ, x +
        k • ((0 : G), (-∑ q ∈ Finset.image (fun i ↦ (b h i, f i)) Finset.univ, q.2) / ↑k)) =
      0 := by
    rw [map_add, map_nsmul, map_sum]
    change ∑ q ∈ Finset.image (fun i ↦ (b h i, f i)) Finset.univ, q.2 +
      k • ((-∑ q ∈ Finset.image (fun i ↦ (b h i, f i)) Finset.univ, q.2) / ↑k) = 0
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hkF, add_neg_cancel]
  exact Prod.ext hfst hsnd

private lemma five_le_k_of_odd_prime_dvd {k p : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≠ 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ∣ k) : 5 ≤ k := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpk_le : p ≤ k := Nat.le_of_dvd (by omega) hpk
  by_contra hlt
  have hk4 : k = 4 := by omega
  rw [hk4] at hpk
  have hp2' : p ∣ 2 ^ 2 := by simpa using hpk
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2'))

private lemma exists_padded_cyclotomic_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {lam m : ℕ}
    (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hm_pos : 0 < m) (ℓ₁ : Fin (m + 1) → F) (hℓ₁ : Function.Injective ℓ₁)
    (γ₁ : Fin (m + 1) → ZMod lam)
    (hq : (2 * (m + 4) - 3) ^ 2 * lam ^ (4 * (m + 4) - 6) < Fintype.card F) :
    2 * lam ^ (2 * (m + 4) - 4) < ((Finset.univ : Finset F).filter fun x ↦
      ∀ j : Fin (m + 1), x - ℓ₁ j ∈ ExponentialSum.cyclotomicClass F r lam (γ₁ j)).card := by
  let k := m + 4
  have h2k3_lt : 2 * k - 3 < Fintype.card F := by
    have hpow : 1 ≤ lam ^ (4 * k - 6) := Nat.one_le_pow _ _ (by omega)
    have hsq : 2 * k - 3 ≤ (2 * k - 3) ^ 2 := Nat.le_self_pow (by decide) _
    calc 2 * k - 3 ≤ (2 * k - 3) ^ 2 * 1 := by omega
      _ ≤ (2 * k - 3) ^ 2 * lam ^ (4 * k - 6) := Nat.mul_le_mul_left _ hpow
      _ < Fintype.card F := hq
  let U : Finset F := (Finset.univ : Finset F) \ Finset.univ.image ℓ₁
  have hU_ge : k ≤ U.card := by
    have hle : (Finset.univ.image ℓ₁ : Finset F).card ≤ m + 1 :=
      (Finset.card_image_le).trans (by simp)
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset F) (Finset.univ.image ℓ₁)
    rw [Finset.univ_inter, Finset.card_univ] at hsub
    dsimp only [U]; omega
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hU_ge
  let eU : Fin k ≃ U' := (U'.equivFin.trans (finCongr hU'card)).symm
  let c : Fin ((m + 1) + k) → F := Fin.append ℓ₁ (fun j ↦ (eU j : F))
  let γ : Fin ((m + 1) + k) → ZMod lam := Fin.append γ₁ (fun _ ↦ 0)
  have hc_inj : Function.Injective c := by
    intro a b hab
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ heq ↦ ?_) (fun j₂ heq ↦ ?_))
      (fun j₁ ↦ Fin.addCases (fun i₂ heq ↦ ?_) (fun j₂ heq ↦ ?_)) a b hab
    · dsimp only [c] at heq; rw [Fin.append_left, Fin.append_left] at heq
      exact congrArg (Fin.castAdd k) (hℓ₁ heq)
    · dsimp only [c] at heq; rw [Fin.append_left, Fin.append_right] at heq
      have hmem : (eU j₂ : F) ∈ U := hU'sub (eU j₂).2
      rw [← heq, Finset.mem_sdiff, Finset.mem_image] at hmem
      exact False.elim (hmem.2 ⟨i₁, Finset.mem_univ i₁, rfl⟩)
    · dsimp only [c] at heq; rw [Fin.append_right, Fin.append_left] at heq
      have hmem : (eU j₁ : F) ∈ U := hU'sub (eU j₁).2
      rw [heq, Finset.mem_sdiff, Finset.mem_image] at hmem
      exact False.elim (hmem.2 ⟨i₂, Finset.mem_univ i₂, rfl⟩)
    · dsimp only [c] at heq; rw [Fin.append_right, Fin.append_right] at heq
      exact congrArg (Fin.natAdd (m + 1)) (eU.injective (Subtype.ext heq))
  have ht_eq : (m + 1) + k = 2 * k - 3 := by dsimp [k]; omega
  have hX_sub : ((Finset.univ : Finset F).filter
      fun x ↦ ∀ i : Fin ((m + 1) + k), x - c i ∈ ExponentialSum.cyclotomicClass F r lam (γ i)) ⊆
      (Finset.univ : Finset F).filter
        fun x ↦ ∀ j : Fin (m + 1), x - ℓ₁ j ∈ ExponentialSum.cyclotomicClass F r lam (γ₁ j) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ x, fun j ↦ by simpa [c, γ] using hx.2 (Fin.castAdd k j)⟩
  have h2t : 2 * (2 * k - 3) = 4 * k - 6 := by dsimp [k]; omega
  have hcnt := ExponentialSum.two_mul_pow_lt_card_filter_sub_mem_cyclotomicClass
    hr hlam hdvd (by omega : 0 < (m + 1) + k) hc_inj γ (by rw [ht_eq, h2t]; exact hq)
    (Or.inl (by dsimp [k]; omega))
  have hm_sub : ((m + 1) + k) - 1 = 2 * k - 4 := by dsimp [k]; omega
  rw [hm_sub] at hcnt
  exact lt_of_lt_of_le hcnt (Finset.card_le_card hX_sub)

private lemma exists_careful_step_m1_m2 {G F : Type*} [Fintype G] [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {s m lam : ℕ}
    (hlam : 0 < lam) (heven : Even lam) (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hdvd : lam ∣ Fintype.card F - 1) (hm_pos : 0 < m)
    (hS_card : Fintype.card G * lam < 2 * lam ^ (2 * (m + 4) - 4) * s)
    (hcard_mul : s * ((m + 4) * (m + 4 - 1)) = lam * Fintype.card G)
    (hq : (2 * (m + 4) - 3) ^ 2 * lam ^ (4 * (m + 4) - 6) < Fintype.card F)
    (ψ : Fin s × Fin (m + 4) × Fin (m + 4) → ZMod lam)
    (hψ_flip : ∀ h : Fin s, ∀ i j : Fin (m + 4), i ≠ j →
      ψ (h, j, i) = ψ (h, i, j) + ((lam / 2 : ℕ) : ZMod lam))
    (h : Fin s) (ℓ₀ : Fin m → F)
    (hℓ₀ : ∀ i j : Fin m, i ≠ j →
      ℓ₀ i - ℓ₀ j ∈ ExponentialSum.cyclotomicClass F r lam
        (ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩))) :
    ∃ (x_m x_m1 : F),
      let ℓ₁ : Fin (m + 1) → F := Fin.snoc ℓ₀ x_m
      let σ₁ : F := ∑ j : Fin (m + 1), ℓ₁ j
      let ℓ₂ : Fin (m + 2) → F := Fin.snoc ℓ₁ x_m1
      (ringChar F = 3 → σ₁ ≠ 0) ∧
      (∀ a b : Fin (m + 1), x_m1 ≠ -σ₁ - ℓ₁ a - ℓ₁ b) ∧
      (∀ a : Fin (m + 1), x_m1 ≠ (2 : F)⁻¹ * (-σ₁ - ℓ₁ a)) ∧
      (ringChar F ≠ 3 → x_m1 ≠ -((3 : F)⁻¹ * σ₁)) ∧
      (∀ i j : Fin (m + 2), i ≠ j →
        ℓ₂ i - ℓ₂ j ∈ ExponentialSum.cyclotomicClass F r lam
          (ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩))) := by
  classical
  let _ := Classical.decEq F
  have _ : NeZero lam := ⟨hlam.ne'⟩
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hneg1 : (-1 : F) ∈ ExponentialSum.cyclotomicClass F r lam (lam / 2 : ℕ) :=
    ExponentialSum.neg_one_mem_cyclotomicClass_half hr hlam heven hmod
  let σ₀ : F := ∑ j : Fin m, ℓ₀ j
  have hℓ₀_inj : Function.Injective ℓ₀ :=
    inj_of_cyclotomic_diffs hr0 (γ := fun i j ↦ ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) hℓ₀
  have hq_m : (1 + m) ^ 2 * lam ^ (2 * m) < Fintype.card F :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (Nat.pow_le_pow_right (by omega) (by omega))) hq
  let X_m : Finset F := (Finset.univ : Finset F).filter fun x ↦
    ∀ j : Fin m, x - ℓ₀ j ∈ ExponentialSum.cyclotomicClass F r lam
      (ψ (h, ⟨m, by omega⟩, ⟨j.1, by omega⟩))
  have hXm_gt1 : 1 < X_m.card :=
    ExponentialSum.lt_card_filter_sub_mem_cyclotomicClass hr hlam hdvd hm_pos hℓ₀_inj
      (fun j ↦ ψ (h, ⟨m, by omega⟩, ⟨j.1, by omega⟩)) 1 hq_m
  have hx_m_ex : ∃ x_m ∈ X_m, ringChar F = 3 → x_m ≠ -σ₀ := by
    by_cases hrc3 : ringChar F = 3
    · have hsub : X_m.card - 1 ≤ (X_m.erase (-σ₀)).card := Finset.pred_card_le_card_erase
      obtain ⟨x_m, hx_m⟩ := Finset.card_pos.mp (by omega : 0 < (X_m.erase (-σ₀)).card)
      rw [Finset.mem_erase] at hx_m; exact ⟨x_m, hx_m.2, fun _ ↦ hx_m.1⟩
    · obtain ⟨x_m, hx_m⟩ := Finset.card_pos.mp (by omega : 0 < X_m.card)
      exact ⟨x_m, hx_m, fun h' ↦ absurd h' hrc3⟩
  obtain ⟨x_m, hx_m, hx_m_ne⟩ := hx_m_ex
  rw [Finset.mem_filter] at hx_m
  let ℓ₁ : Fin (m + 1) → F := Fin.snoc ℓ₀ x_m
  have hℓ₁ : ∀ i j : Fin (m + 1), i ≠ j →
      ℓ₁ i - ℓ₁ j ∈ ExponentialSum.cyclotomicClass F r lam
        (ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) :=
    snoc_cyclotomic_diffs hr0 (by omega) hneg1 hψ_flip h hℓ₀ hx_m.2
  have hℓ₁_inj : Function.Injective ℓ₁ :=
    inj_of_cyclotomic_diffs hr0 (γ := fun i j ↦ ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) hℓ₁
  let σ₁ : F := ∑ j : Fin (m + 1), ℓ₁ j
  have hσ₁_eq : σ₁ = σ₀ + x_m := by
    dsimp only [σ₁, ℓ₁]; rw [Fin.sum_univ_castSucc]; simp [σ₀]
  have hσ₁_ne : ringChar F = 3 → σ₁ ≠ 0 := fun hrc3 h0 ↦
    hx_m_ne hrc3 (eq_neg_of_add_eq_zero_right (hσ₁_eq ▸ h0))
  let Y₁ : Finset F := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).image
    fun p ↦ -σ₁ - ℓ₁ p.1 - ℓ₁ p.2
  let Y₂ : Finset F := (Finset.univ : Finset (Fin (m + 1))).image fun i ↦ -σ₁ - ℓ₁ i
  let Y₃ : Finset F := Y₂.image fun y ↦ (2 : F)⁻¹ * y
  let Y₄ : Finset F := if ringChar F = 3 then ∅ else {-((3 : F)⁻¹ * σ₁)}
  let Y : Finset F := Y₁ ∪ Y₂ ∪ Y₃ ∪ Y₄
  have hY_card : Y.card < (m + 4) * (m + 4 - 1) := by
    have h1 : Y₁.card ≤ (m + 1) * (m + 1) := (Finset.card_image_le).trans (by simp)
    have h2 : Y₂.card ≤ m + 1 := (Finset.card_image_le).trans (by simp)
    have h3 : Y₃.card ≤ m + 1 := (Finset.card_image_le).trans h2
    have h4 : Y₄.card ≤ 1 := by dsimp only [Y₄]; split_ifs <;> simp
    have hu : Y.card ≤ Y₁.card + Y₂.card + Y₃.card + Y₄.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have hm_sub : m + 4 - 1 = m + 3 := by omega
    rw [hm_sub]; nlinarith
  have hk_lt_lam : (m + 4) * (m + 4 - 1) < 2 * lam ^ (2 * (m + 4) - 4) := by
    refine Nat.lt_of_mul_lt_mul_left (a := s) ?_
    rw [hcard_mul, mul_comm lam, mul_comm s]; exact hS_card
  let X_m1 : Finset F := (Finset.univ : Finset F).filter fun x ↦
    ∀ j : Fin (m + 1), x - ℓ₁ j ∈ ExponentialSum.cyclotomicClass F r lam
      (ψ (h, ⟨m + 1, by omega⟩, ⟨j.1, by omega⟩))
  have hXm1_gt : 2 * lam ^ (2 * (m + 4) - 4) < X_m1.card :=
    exists_padded_cyclotomic_count hr hlam hdvd hm_pos ℓ₁ hℓ₁_inj
      (fun j ↦ ψ (h, ⟨m + 1, by omega⟩, ⟨j.1, by omega⟩)) hq
  have hYX_lt : Y.card < X_m1.card := hY_card.trans (hk_lt_lam.trans hXm1_gt)
  have hle := Finset.card_sdiff_add_card_inter X_m1 Y
  have hinter : (X_m1 ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨x_m1, hx_m1_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (X_m1 \ Y).card)
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx_m1_sdiff
  rcases hx_m1_sdiff with ⟨⟨_, hx_m1'⟩, hx_m1_notY⟩
  refine ⟨x_m, x_m1, hσ₁_ne, ?_, ?_, ?_,
    snoc_cyclotomic_diffs hr0 (by omega) hneg1 hψ_flip h hℓ₁ hx_m1'⟩
  · intro a b heq
    exact hx_m1_notY (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, heq.symm⟩))))
  · intro a heq
    exact hx_m1_notY (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-σ₁ - ℓ₁ a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        heq.symm⟩)))
  · intro hrc3 heq
    exact hx_m1_notY (Finset.mem_union_right _ (by
      dsimp only [Y₄]; rw [ite_eq_right hrc3, Finset.mem_singleton]; exact heq))

private lemma inj_careful_centers {F : Type*} [Field F] [Finite F] {m : ℕ} (h2ne : (2 : F) ≠ 0)
    (ℓ₁ : Fin (m + 1) → F) (x_m1 : F)
    (hℓ₂_inj : Function.Injective (Fin.snoc ℓ₁ x_m1))
    (hσ₁_ne : ringChar F = 3 → (∑ j : Fin (m + 1), ℓ₁ j) ≠ 0)
    (hnot_Y1 : ∀ a b : Fin (m + 1), x_m1 ≠ -(∑ j : Fin (m + 1), ℓ₁ j) - ℓ₁ a - ℓ₁ b)
    (hnot_Y3 : ∀ a : Fin (m + 1), x_m1 ≠ (2 : F)⁻¹ * (-(∑ j : Fin (m + 1), ℓ₁ j) - ℓ₁ a))
    (hnot_Y4 : ringChar F ≠ 3 → x_m1 ≠ -((3 : F)⁻¹ * (∑ j : Fin (m + 1), ℓ₁ j))) :
    Function.Injective (Sum.elim (Fin.snoc (α := fun _ ↦ F) ℓ₁ x_m1)
      (Sum.elim (fun j ↦ -(∑ i : Fin (m + 2), Fin.snoc (α := fun _ ↦ F) ℓ₁ x_m1 i) -
          Fin.snoc (α := fun _ ↦ F) ℓ₁ x_m1 j)
        (fun _ : Unit ↦ -((2 : F)⁻¹ *
          ∑ i : Fin (m + 2), Fin.snoc (α := fun _ ↦ F) ℓ₁ x_m1 i)))) := by
  let ℓ₂ : Fin (m + 2) → F := Fin.snoc ℓ₁ x_m1
  let σ₁ : F := ∑ j : Fin (m + 1), ℓ₁ j
  let σ₂ : F := ∑ j : Fin (m + 2), ℓ₂ j
  have hσ₂_eq : σ₂ = σ₁ + x_m1 := by
    dsimp only [σ₂, ℓ₂]; rw [Fin.sum_univ_castSucc]; simp [σ₁]
  have hnot_3x : 3 * x_m1 = -σ₁ → False := fun h3x ↦ by
    by_cases hrc3 : ringChar F = 3
    · have h30 : (3 : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) 3).mpr (by rw [hrc3])
      rw [h30, zero_mul] at h3x; exact hσ₁_ne hrc3 (neg_eq_zero.mp h3x.symm)
    · have h3ne : (3 : F) ≠ 0 := fun h0 ↦
        hrc3 ((Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) Nat.prime_three).mp
          ((CharP.cast_eq_zero_iff F (ringChar F) 3).mp h0))
      exact hnot_Y4 hrc3 (by
        calc x_m1 = (3 : F)⁻¹ * (3 * x_m1) := by rw [← mul_assoc, inv_mul_cancel₀ h3ne, one_mul]
          _ = -((3 : F)⁻¹ * σ₁) := by rw [h3x, mul_neg])
  have hnot_sig2 : ∀ j : Fin (m + 2), σ₂ + 2 * ℓ₂ j = 0 → False := fun j hj ↦ by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · dsimp only [ℓ₂] at hj; rw [Fin.snoc_castSucc, hσ₂_eq] at hj
      exact hnot_Y1 j' j' (add_right_cancel (by
        calc x_m1 + (σ₁ + 2 * ℓ₁ j') = σ₁ + x_m1 + 2 * ℓ₁ j' := by ring
          _ = 0 := hj
          _ = (-σ₁ - ℓ₁ j' - ℓ₁ j') + (σ₁ + 2 * ℓ₁ j') := by ring))
    · dsimp only [ℓ₂] at hj; rw [Fin.snoc_last, hσ₂_eq] at hj
      exact hnot_3x (eq_neg_of_add_eq_zero_left (by
        calc 3 * x_m1 + σ₁ = σ₁ + x_m1 + 2 * x_m1 := by ring
          _ = 0 := hj))
  have hnot_inl_inr : ∀ i j : Fin (m + 2), ℓ₂ i = -σ₂ - ℓ₂ j → False := fun i j hij ↦ by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · dsimp only [ℓ₂] at hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hσ₂_eq] at hij
      exact hnot_Y1 i' j' (by
        have h1 : ℓ₁ i' = -σ₁ - x_m1 - ℓ₁ j' := by rw [hij]; ring
        rw [h1]; ring)
    · dsimp only [ℓ₂] at hij; rw [Fin.snoc_castSucc, Fin.snoc_last, hσ₂_eq] at hij
      have h1 : ℓ₁ i' + (σ₁ + x_m1) + x_m1 = 0 := by rw [hij]; ring
      have h2x : 2 * x_m1 = -σ₁ - ℓ₁ i' := by
        calc 2 * x_m1 = -(σ₁ + ℓ₁ i') + (ℓ₁ i' + (σ₁ + x_m1) + x_m1) := by ring
          _ = -σ₁ - ℓ₁ i' := by rw [h1, add_zero]; ring
      exact hnot_Y3 i' (by
        calc x_m1 = (2 : F)⁻¹ * (2 * x_m1) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
          _ = (2 : F)⁻¹ * (-σ₁ - ℓ₁ i') := by rw [h2x])
    · dsimp only [ℓ₂] at hij; rw [Fin.snoc_last, Fin.snoc_castSucc, hσ₂_eq] at hij
      have h2x : 2 * x_m1 = -σ₁ - ℓ₁ j' := by
        calc 2 * x_m1 = x_m1 + x_m1 := two_mul _
          _ = (-(σ₁ + x_m1) - ℓ₁ j') + x_m1 := by rw [← hij]
          _ = -σ₁ - ℓ₁ j' := by ring
      exact hnot_Y3 j' (by
        calc x_m1 = (2 : F)⁻¹ * (2 * x_m1) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
          _ = (2 : F)⁻¹ * (-σ₁ - ℓ₁ j') := by rw [h2x])
    · dsimp only [ℓ₂] at hij; rw [Fin.snoc_last, hσ₂_eq] at hij
      exact hnot_3x (eq_neg_of_add_eq_zero_left (by
        have h1 : x_m1 + (σ₁ + x_m1) + x_m1 = 0 := by
          calc x_m1 + (σ₁ + x_m1) + x_m1 = x_m1 - (-(σ₁ + x_m1) - x_m1) := by ring
            _ = x_m1 - x_m1 := by rw [← hij]
            _ = 0 := sub_self _
        calc 3 * x_m1 + σ₁ = x_m1 + (σ₁ + x_m1) + x_m1 := by ring
          _ = 0 := h1))
  have hnot_inl_unit : ∀ i : Fin (m + 2), ℓ₂ i = -((2 : F)⁻¹ * σ₂) → False := fun i hi ↦ by
    refine hnot_sig2 i ?_
    have hmul := congrArg (2 * ·) hi
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at hmul
    calc σ₂ + 2 * ℓ₂ i = σ₂ + (-σ₂) := by rw [← hmul]
      _ = 0 := add_neg_cancel _
  have hnot_inr_unit : ∀ j : Fin (m + 2), -σ₂ - ℓ₂ j = -((2 : F)⁻¹ * σ₂) → False := fun j hj ↦ by
    refine hnot_sig2 j ?_
    have hmul := congrArg (2 * ·) hj
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at hmul
    calc σ₂ + 2 * ℓ₂ j = -(2 * (-σ₂ - ℓ₂ j) + σ₂) := by ring
      _ = -(-σ₂ + σ₂) := by rw [hmul]
      _ = 0 := by rw [neg_add_cancel, neg_zero]
  change Function.Injective (Sum.elim ℓ₂
    (Sum.elim (fun j ↦ -σ₂ - ℓ₂ j) (fun _ : Unit ↦ -((2 : F)⁻¹ * σ₂))))
  intro a b hab
  rcases a with i₁ | (j₁ | ⟨⟩) <;> rcases b with i₂ | (j₂ | ⟨⟩)
  · exact congrArg Sum.inl (hℓ₂_inj hab)
  · exact False.elim (hnot_inl_inr i₁ j₂ hab)
  · exact False.elim (hnot_inl_unit i₁ hab)
  · exact False.elim (hnot_inl_inr i₂ j₁ hab.symm)
  · exact congrArg (fun j ↦ Sum.inr (Sum.inl j))
      (hℓ₂_inj (sub_right_inj.mp hab))
  · exact False.elim (hnot_inr_unit j₁ hab)
  · exact False.elim (hnot_inl_unit i₂ hab.symm)
  · exact False.elim (hnot_inr_unit j₂ hab.symm)
  · rfl

private lemma exists_careful_step_m3_m4 {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {s m lam : ℕ}
    (hlam : 0 < lam) (heven : Even lam) (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hdvd : lam ∣ Fintype.card F - 1) (h2ne : (2 : F) ≠ 0)
    (hq : (2 * (m + 4) - 3) ^ 2 * lam ^ (4 * (m + 4) - 6) < Fintype.card F)
    (ψ : Fin s × Fin (m + 4) × Fin (m + 4) → ZMod lam)
    (hψ_flip : ∀ h : Fin s, ∀ i j : Fin (m + 4), i ≠ j →
      ψ (h, j, i) = ψ (h, i, j) + ((lam / 2 : ℕ) : ZMod lam))
    (h : Fin s) (ℓ₁ : Fin (m + 1) → F) (x_m1 : F)
    (hσ₁_ne : ringChar F = 3 → (∑ j : Fin (m + 1), ℓ₁ j) ≠ 0)
    (hnot_Y1 : ∀ a b : Fin (m + 1), x_m1 ≠ -(∑ j : Fin (m + 1), ℓ₁ j) - ℓ₁ a - ℓ₁ b)
    (hnot_Y3 : ∀ a : Fin (m + 1), x_m1 ≠ (2 : F)⁻¹ * (-(∑ j : Fin (m + 1), ℓ₁ j) - ℓ₁ a))
    (hnot_Y4 : ringChar F ≠ 3 → x_m1 ≠ -((3 : F)⁻¹ * (∑ j : Fin (m + 1), ℓ₁ j)))
    (hℓ₂ : ∀ i j : Fin (m + 2), i ≠ j →
      Fin.snoc (α := fun _ ↦ F) ℓ₁ x_m1 i - Fin.snoc (α := fun _ ↦ F) ℓ₁ x_m1 j ∈
        ExponentialSum.cyclotomicClass F r lam
          (ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩))) :
    ∃ ℓ : Fin (m + 4) → F, (∑ i : Fin (m + 4), ℓ i = 0) ∧
      ∀ i j : Fin (m + 4), i ≠ j →
        ℓ i - ℓ j ∈ ExponentialSum.cyclotomicClass F r lam (ψ (h, i, j)) := by
  classical
  let _ := Classical.decEq F
  have _ : NeZero lam := ⟨hlam.ne'⟩
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  have hneg1 : (-1 : F) ∈ ExponentialSum.cyclotomicClass F r lam (lam / 2 : ℕ) :=
    ExponentialSum.neg_one_mem_cyclotomicClass_half hr hlam heven hmod
  have hneg2_erase : (-2 : F) ∈ (Finset.univ : Finset F).erase 0 :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h2ne, Finset.mem_univ _⟩
  rw [← ExponentialSum.biUnion_cyclotomicClass_eq_erase_zero hr hdvd, Finset.mem_biUnion]
    at hneg2_erase
  obtain ⟨α, _, hneg2⟩ := hneg2_erase
  have hadd_half : ((lam / 2 : ℕ) : ZMod lam) + ((lam / 2 : ℕ) : ZMod lam) = 0 :=
    add_half_self_zmod heven hlam
  let ℓ₂ : Fin (m + 2) → F := Fin.snoc ℓ₁ x_m1
  have hℓ₂_inj : Function.Injective ℓ₂ :=
    inj_of_cyclotomic_diffs hr0 (γ := fun i j ↦ ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) hℓ₂
  let σ₂ : F := ∑ j : Fin (m + 2), ℓ₂ j
  let ι := Fin (m + 2) ⊕ Fin (m + 2) ⊕ Unit
  let c : ι → F := Sum.elim ℓ₂ (Sum.elim (fun j ↦ -σ₂ - ℓ₂ j) (fun _ ↦ -((2 : F)⁻¹ * σ₂)))
  let γ : ι → ZMod lam := Sum.elim (fun j ↦ ψ (h, ⟨m + 2, by omega⟩, ⟨j.1, by omega⟩))
    (Sum.elim (fun j ↦ ψ (h, ⟨m + 3, by omega⟩, ⟨j.1, by omega⟩) + ((lam / 2 : ℕ) : ZMod lam))
      (fun _ ↦ ψ (h, ⟨m + 3, by omega⟩, ⟨m + 2, by omega⟩) - α))
  have hc_inj : Function.Injective c :=
    inj_careful_centers h2ne ℓ₁ x_m1 hℓ₂_inj hσ₁_ne hnot_Y1 hnot_Y3 hnot_Y4
  have hι_card : (Finset.univ : Finset ι).card = 2 * (m + 4) - 3 := by simp [ι]; omega
  have hq_ι : (2 * (m + 4) - 3) ^ 2 * lam ^ (2 * (2 * (m + 4) - 3)) < Fintype.card F := by
    have h2t : 2 * (2 * (m + 4) - 3) = 4 * (m + 4) - 6 := by omega
    rw [h2t]; exact hq
  let e : Fin (2 * (m + 4) - 3) ≃ ι := ((Fintype.equivFin ι).trans (finCongr hι_card)).symm
  obtain ⟨x_m2, hx_m2⟩ := Finset.card_pos.mp
    (ExponentialSum.nonempty_filter_sub_mem_cyclotomicClass hr hlam hdvd
      (by omega : 0 < 2 * (m + 4) - 3) (hc_inj.comp e.injective) (γ ∘ e) hq_ι)
  rw [Finset.mem_filter] at hx_m2
  have hx_m2' : ∀ i ∈ (Finset.univ : Finset ι),
      x_m2 - c i ∈ ExponentialSum.cyclotomicClass F r lam (γ i) := fun i _ ↦ by
    have hmem := hx_m2.2 (e.symm i)
    dsimp only [Function.comp_apply] at hmem
    rwa [e.apply_symm_apply] at hmem
  let ℓ₃ : Fin (m + 3) → F := Fin.snoc ℓ₂ x_m2
  have hℓ₃ : ∀ i j : Fin (m + 3), i ≠ j →
      ℓ₃ i - ℓ₃ j ∈ ExponentialSum.cyclotomicClass F r lam
        (ψ (h, ⟨i.1, by omega⟩, ⟨j.1, by omega⟩)) :=
    snoc_cyclotomic_diffs hr0 (by omega) hneg1 hψ_flip h hℓ₂
      (fun j ↦ hx_m2' (Sum.inl j) (Finset.mem_univ _))
  let σ₃ : F := ∑ j : Fin (m + 3), ℓ₃ j
  have hσ₃_eq : σ₃ = σ₂ + x_m2 := by
    dsimp only [σ₃, ℓ₃]; rw [Fin.sum_univ_castSucc]; simp [σ₂]
  let x_m3 : F := -σ₃
  let ℓ : Fin (m + 4) → F := Fin.snoc ℓ₃ x_m3
  have hsum_ℓ : ∑ i : Fin (m + 4), ℓ i = 0 := by
    dsimp only [ℓ]; rw [Fin.sum_univ_castSucc]; simp [σ₃, x_m3]
  have hlast_diff : ∀ j : Fin (m + 3),
      x_m3 - ℓ₃ j ∈ ExponentialSum.cyclotomicClass F r lam
        (ψ (h, ⟨m + 3, by omega⟩, ⟨j.1, by omega⟩)) := fun j ↦ by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · dsimp only [ℓ₃]; rw [Fin.snoc_castSucc]
      have hmem := hx_m2' (Sum.inr (Sum.inl j')) (Finset.mem_univ _)
      dsimp only [c, γ, Sum.elim_inr, Sum.elim_inl] at hmem
      have hcls := ExponentialSum.mul_mem_cyclotomicClass hr0 hneg1 hmem
      have hmul : (-1 : F) * (x_m2 - (-σ₂ - ℓ₂ j')) = x_m3 - ℓ₂ j' := by
        dsimp only [x_m3]; rw [hσ₃_eq]; ring
      have hidx : ((lam / 2 : ℕ) : ZMod lam) +
          (ψ (h, ⟨m + 3, by omega⟩, ⟨j'.1, by omega⟩) + ((lam / 2 : ℕ) : ZMod lam)) =
          ψ (h, ⟨m + 3, by omega⟩, ⟨j'.1, by omega⟩) := by
        rw [add_left_comm, hadd_half, add_zero]
      rw [hmul, hidx] at hcls; exact hcls
    · dsimp only [ℓ₃]; rw [Fin.snoc_last]
      have hmem := hx_m2' (Sum.inr (Sum.inr ())) (Finset.mem_univ _)
      dsimp only [c, γ, Sum.elim_inr, Sum.elim_inr] at hmem
      have hcls := ExponentialSum.mul_mem_cyclotomicClass hr0 hneg2 hmem
      have hmul : (-2 : F) * (x_m2 - -((2 : F)⁻¹ * σ₂)) = x_m3 - x_m2 := by
        dsimp only [x_m3]; rw [hσ₃_eq]
        calc (-2 : F) * (x_m2 - -((2 : F)⁻¹ * σ₂))
            = -2 * x_m2 - (2 * (2 : F)⁻¹) * σ₂ := by ring
          _ = -(σ₂ + x_m2) - x_m2 := by rw [mul_inv_cancel₀ h2ne, one_mul]; ring
      rw [hmul, add_sub_cancel] at hcls; exact hcls
  exact ⟨ℓ, hsum_ℓ, snoc_cyclotomic_diffs hr0 (by omega) hneg1 hψ_flip h hℓ₃ hlast_diff⟩

private lemma exists_additive_careful_lift_aux {G F : Type*} [Fintype G] [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1)) {s m lam : ℕ}
    (hlam : 0 < lam) (heven : Even lam) (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hdvd : lam ∣ Fintype.card F - 1) (h2ne : (2 : F) ≠ 0) (hm_pos : 0 < m)
    (hS_card : Fintype.card G * lam < 2 * lam ^ (2 * (m + 4) - 4) * s)
    (hcard_mul : s * ((m + 4) * (m + 4 - 1)) = lam * Fintype.card G)
    (hq : (2 * (m + 4) - 3) ^ 2 * lam ^ (4 * (m + 4) - 6) < Fintype.card F)
    (ψ : Fin s × Fin (m + 4) × Fin (m + 4) → ZMod lam)
    (hψ_flip : ∀ h : Fin s, ∀ i j : Fin (m + 4), i ≠ j →
      ψ (h, j, i) = ψ (h, i, j) + ((lam / 2 : ℕ) : ZMod lam))
    (h : Fin s) :
    ∃ ℓ : Fin (m + 4) → F, (∑ i : Fin (m + 4), ℓ i = 0) ∧
      ∀ i j : Fin (m + 4), i ≠ j →
        ℓ i - ℓ j ∈ ExponentialSum.cyclotomicClass F r lam (ψ (h, i, j)) := by
  have hq_prefix : ∀ n : ℕ, 0 < n → n < m → n ^ 2 * lam ^ (2 * n) < Fintype.card F := fun n _ _ ↦
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (Nat.pow_le_pow_right (by omega) (by omega))) hq
  obtain ⟨ℓ₀, hℓ₀⟩ :=
    exists_prefix_cyclotomic_lift hr hlam heven hmod hdvd ψ hψ_flip h m (by omega) hq_prefix
  obtain ⟨x_m, x_m1, hσ₁_ne, hnot_Y1, hnot_Y3, hnot_Y4, hℓ₂⟩ :=
    exists_careful_step_m1_m2 hr hlam heven hmod hdvd hm_pos hS_card hcard_mul hq ψ hψ_flip
      h ℓ₀ hℓ₀
  exact exists_careful_step_m3_m4 hr hlam heven hmod hdvd h2ne hq ψ hψ_flip h (Fin.snoc ℓ₀ x_m)
    x_m1 hσ₁_ne hnot_Y1 hnot_Y3 hnot_Y4 hℓ₂

/-- **Theorem 7.3, part `(ii)`**: If `S` is an additive
`(G, k, lam)`-SDF with `k ≠ 3`, `F` is a finite field with `ringChar F ∣ k`,
`|F| ≡ lam + 1 [MOD 2 * lam]`, `|G| < 2 * lam ^ (2 * k - 5) * S.card`, and
`(2 * k - 3) ^ 2 * lam ^ (4 * k - 6) < |F|`, then there exists a simple additive
`(G × F, G × {0}, k, 1)` relative difference family. -/
theorem thm_additive_sdf_to_relativeDF_dvd {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {S : Multiset (Multiset G)} {k lam : ℕ}
    (hS : S.IsAdditiveSDF k lam) (hk3 : k ≠ 3) (hchar : ringChar F ∣ k)
    (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hG_lt : Fintype.card G < 2 * lam ^ (2 * k - 5) * S.card)
    (hq : (2 * k - 3) ^ 2 * lam ^ (4 * k - 6) < Fintype.card F) :
    ∃ ℱ : Finset (Finset (G × F)),
      AddSubgroup.IsSimpleAdditiveRelativeDF ℱ (leftZeroSubgroup G F) k 1 := by
  classical
  let _ := Classical.decEq G
  let _ := Classical.decEq F
  have hS_sdf : S.IsStrongDiffFamily k lam := hS.isStrongDiffFamily
  have hk2 : 2 ≤ k := hS_sdf.two_le_k
  have hlam_even : Even lam := hS_sdf.even_lambda
  have hlam2 : 2 ≤ lam := hS_sdf.two_le_lambda
  have hlam_pos : 0 < lam := hS_sdf.pos
  have h2lam_lt : 2 * lam < Fintype.card F := by
    have h1 : 1 ≤ (2 * k - 3) ^ 2 := Nat.one_le_pow 2 (2 * k - 3) (by omega)
    have h3 : lam ^ 2 ≤ lam ^ (4 * k - 6) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 * lam ≤ lam ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right lam hlam2
    calc 2 * lam ≤ 1 * lam ^ 2 := by omega
      _ ≤ (2 * k - 3) ^ 2 * lam ^ (4 * k - 6) := Nat.mul_le_mul h1 h3
      _ < Fintype.card F := hq
  obtain ⟨hdvd, _, hrc_ne2, h2ne⟩ :=
    modEq_one_dvd_of_modEq_add_one hlam2 hlam_even hmod h2lam_lt
  have hk5 : 5 ≤ k :=
    five_le_k_of_odd_prime_dvd hk2 hk3 (CharP.char_is_prime F (ringChar F)) hrc_ne2 hchar
  have hS_card : Fintype.card G * lam < 2 * lam ^ (2 * k - 4) * S.card := by
    have hpow : lam ^ (2 * k - 5) * lam = lam ^ (2 * k - 4) := by rw [← pow_succ]; congr 1; omega
    have h1 := Nat.mul_lt_mul_of_pos_right hG_lt hlam_pos
    rwa [mul_right_comm _ S.card lam, mul_assoc 2, hpow] at h1
  have hcard_mul := hS_sdf.card_mul_eq
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 4 := ⟨k - 4, by omega⟩
  have hm_pos : 0 < m := by omega
  obtain ⟨r, hr⟩ := exists_primitiveRoot_finiteField F
  obtain ⟨b, hSeq, hcount⟩ := exists_sdf_indexing hS_sdf
  have hb_sum : ∀ h : Fin S.card, ∑ i : Fin (m + 4), b h i = 0 := fun h ↦ by
    have hs := hS.sum_eq_zero (by rw [hSeq]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ h))
    rwa [← Finset.sum_eq_multiset_sum] at hs
  obtain ⟨ψ, hψ_bij, hψ_flip⟩ := exists_balanced_diff_labeling b hlam_pos hlam_even hcount
  have hlift : ∀ h : Fin S.card,
      ∃ ℓ : Fin (m + 4) → F, (∑ i : Fin (m + 4), ℓ i = 0) ∧
        ∀ i j : Fin (m + 4), i ≠ j →
          ℓ i - ℓ j ∈ ExponentialSum.cyclotomicClass F r lam (ψ (h, i, j)) :=
    exists_additive_careful_lift_aux hr hlam_pos hlam_even hmod hdvd h2ne hm_pos hS_card
      hcard_mul hq ψ hψ_flip
  choose ℓ hℓ_sum hℓ using hlift
  obtain ⟨ℱ, hℱ_rel, hℱ_blocks⟩ :=
    relativeDF_of_cyclotomic_liftings hk2 b hr hlam_pos hdvd ψ hψ_bij ℓ hℓ
  refine ⟨ℱ, ?_⟩
  rw [AddSubgroup.isSimpleAdditiveRelativeDF_iff, AddSubgroup.isAdditiveRelativeDF_iff]
  refine ⟨AddSubgroup.isRelativeDF_iff.mpr
    (AddSubgroup.isSimpleRelativeDF_iff.mp hℱ_rel).isPartialSpreadDF, fun B hB ↦ ?_⟩
  rcases hℱ_blocks B hB with ⟨h, c, hc0, rfl⟩
  have hinj_i : Function.Injective (fun i : Fin (m + 4) ↦ (b h i, c * ℓ h i)) :=
    fun i j hij ↦ (inj_of_cyclotomic_diffs (hr.ne_zero
      (Nat.sub_pos_of_lt Fintype.one_lt_card).ne') (hℓ h))
        (mul_left_cancel₀ hc0 (Prod.mk.inj hij).2)
  rw [Finset.sum_image (fun i _ j _ hij ↦ hinj_i hij)]
  refine Prod.ext ((map_sum (AddMonoidHom.fst G F) _ _).trans ?_)
    ((map_sum (AddMonoidHom.snd G F) _ _).trans ?_)
  · exact hb_sum h
  · change ∑ i : Fin (m + 4), c * ℓ h i = 0
    rw [← Finset.mul_sum, hℓ_sum h, mul_zero]

/-- **Theorem 7.3**: Combined coprime (`¬ ringChar F ∣ k`) and
divisible (`ringChar F ∣ k`) statement constructing an additive `(G × F, G × {0}, k, 1)`
relative difference family from an additive `(G, k, lam)`-SDF when `k ≠ 3` and
`|F| ≡ lam + 1 [MOD 2 * lam]`. -/
theorem thm_additive_sdf_to_relativeDF {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {S : Multiset (Multiset G)} {k lam : ℕ}
    (hS : S.IsAdditiveSDF k lam) (hk3 : k ≠ 3)
    (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam])
    (hcases : (¬ ringChar F ∣ k ∧ (k - 1) ^ 2 * lam ^ (2 * k - 2) < Fintype.card F) ∨
      (ringChar F ∣ k ∧ Fintype.card G < 2 * lam ^ (2 * k - 5) * S.card ∧
        (2 * k - 3) ^ 2 * lam ^ (4 * k - 6) < Fintype.card F)) :
    ∃ ℱ : Finset (Finset (G × F)),
      AddSubgroup.IsSimpleAdditiveRelativeDF ℱ (leftZeroSubgroup G F) k 1 := by
  rcases hcases with ⟨hcop, hq⟩ | ⟨hdvd, hG_lt, hq⟩
  · exact thm_additive_sdf_to_relativeDF_coprime hS hcop hmod hq
  · exact thm_additive_sdf_to_relativeDF_dvd hS hk3 hdvd hmod hG_lt hq

private lemma addEquiv_zmod_three_of_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Fintype.card G = 3) : Nonempty (ZMod 3 ≃+ G) := by
  have hnontriv : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : G)
  have hord_dvd : addOrderOf g₀ ∣ 3 := hG ▸ addOrderOf_dvd_card
  have hord_ne1 : addOrderOf g₀ ≠ 1 := fun h1 ↦
    hg₀ (by simpa [h1] using addOrderOf_nsmul_eq_zero g₀)
  have hord : addOrderOf g₀ = 3 := by
    rw [Nat.dvd_prime Nat.prime_three] at hord_dvd
    exact hord_dvd.resolve_left hord_ne1
  have h3g : 3 • g₀ = 0 := hord ▸ addOrderOf_nsmul_eq_zero g₀
  let f : ZMod 3 →+ G :=
    { toFun := fun x ↦ x.val • g₀
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [ZMod.val_add]
        have hdiv : (3 * ((x.val + y.val) / 3) + (x.val + y.val) % 3) • g₀ =
            ((x.val + y.val) % 3) • g₀ := by
          rw [add_smul, mul_comm 3 _, mul_smul, h3g, smul_zero, zero_add]
        rw [Nat.div_add_mod (x.val + y.val) 3] at hdiv
        rw [← hdiv, add_smul] }
  have hinj : Function.Injective f := by
    have hdiff : ∀ a b : ZMod 3, a.val ≤ b.val → a.val • g₀ = b.val • g₀ → a = b := by
      intro a b hab heq
      have hsub : (b.val - a.val) • g₀ = 0 := by
        have hadd : (b.val - a.val + a.val) • g₀ = b.val • g₀ := by rw [Nat.sub_add_cancel hab]
        rw [add_smul, ← heq] at hadd; exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hd : 3 ∣ b.val - a.val := by
        have hd' := addOrderOf_dvd_of_nsmul_eq_zero hsub; rwa [hord] at hd'
      have ha := a.val_lt; have hb := b.val_lt
      exact ZMod.val_injective 3 (by rcases hd with ⟨_ | t, ht⟩ <;> omega)
    intro x y hxy
    rcases le_total x.val y.val with hxy_le | hyx_le
    · exact hdiff x y hxy_le hxy
    · exact (hdiff y x hyx_le hxy.symm).symm
  exact ⟨AddEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [ZMod.card, hG]⟩)⟩

private lemma mod3_count_dvd (a b c : ℕ) (hsum : 3 = a + b + c)
    (hz : (0 : ZMod 3) = b • (1 : ZMod 3) + c • (2 : ZMod 3)) :
    3 ∣ a * (a - 1) + b * (b - 1) + c * (c - 1) := by
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | exact absurd hsum (by omega) | exact absurd hz (by decide) | decide

private lemma three_dvd_of_isAdditiveSDF_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Fintype.card G = 3) {S : Multiset (Multiset G)} {lam : ℕ}
    (hS : S.IsAdditiveSDF 3 lam) : 3 ∣ lam := by
  classical
  obtain ⟨e⟩ := addEquiv_zmod_three_of_card hG
  let S' : Multiset (Multiset (ZMod 3)) := S.map (Multiset.map e.symm)
  have hS' : S'.IsAdditiveSDF 3 lam := (e.symm.isAdditiveSDF_map_iff).mpr hS
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hcard_sum : ∀ B : Multiset (ZMod 3),
      B.card = B.count 0 + B.count 1 + B.count 2 ∧
      B.sum = B.count 1 • (1 : ZMod 3) + B.count 2 • (2 : ZMod 3) := by
    intro B
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      rcases ih with ⟨ihc, ihs⟩
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
        fin_cases a <;> first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      rcases ha with rfl | rfl | rfl
      · refine ⟨by rw [Multiset.card_cons, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h01.symm, Multiset.count_cons_of_ne h02.symm]; omega,
          by rw [Multiset.sum_cons, zero_add, Multiset.count_cons_of_ne h01.symm,
            Multiset.count_cons_of_ne h02.symm, ihs]⟩
      · refine ⟨by rw [Multiset.card_cons, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h01, Multiset.count_cons_of_ne h12.symm]; omega,
          by rw [Multiset.sum_cons, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h12.symm, ihs, succ_nsmul']; abel⟩
      · refine ⟨by rw [Multiset.card_cons, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h02, Multiset.count_cons_of_ne h12]; omega,
          by rw [Multiset.sum_cons, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h12, ihs, succ_nsmul']; abel⟩
  have hcount0_eq : ∀ B : Multiset (ZMod 3),
      B.diffMultiset.count 0 =
        B.count 0 * (B.count 0 - 1) + B.count 1 * (B.count 1 - 1) +
          B.count 2 * (B.count 2 - 1) := fun B ↦ by
    rw [Multiset.count_diffMultiset_zero]
    have hsum_univ : ∑ x : ZMod 3, B.count x * (B.count x - 1) =
        ∑ x ∈ B.toFinset, B.count x * (B.count x - 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ B.toFinset)]
      intro x _ hx
      simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hx)]
    rw [← hsum_univ]
    have h3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hdvd_B : ∀ B ∈ S', 3 ∣ B.diffMultiset.count 0 := fun B hB ↦ by
    obtain ⟨hc, hs⟩ := hcard_sum B
    rw [hS'.isStrongDiffFamily.card_mem hB] at hc; rw [hS'.sum_eq_zero hB] at hs
    rw [hcount0_eq B]; exact mod3_count_dvd _ _ _ hc hs
  have hcnt_lam : lam = (S'.map fun B : Multiset (ZMod 3) ↦ B.diffMultiset.count 0).sum := by
    have hc := congrArg (Multiset.count (0 : ZMod 3)) hS'.isStrongDiffFamily.bind_diffMultiset_eq
    have h1 : (Finset.univ : Finset (ZMod 3)).val.count 0 = 1 :=
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ (0 : ZMod 3))
    rw [Multiset.count_nsmul, Multiset.count_bind, h1, mul_one] at hc; exact hc.symm
  rw [hcnt_lam]
  exact Multiset.dvd_sum fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨B, hB, rfl⟩; exact hdvd_B B hB

/-- **Lemma 7.4 (, quantitative extension form)**: if `G` is a zero-sum group
of order `k`, `S` is an additive `(G, k, lam)`-SDF, and `p` is a prime dividing `k` with
`¬ p ∣ lam`, then for every `N : ℕ` there exist `n ≥ 1` and a finite field `K` of cardinality
`p ^ n` with `N ≤ k * p ^ n` and a `(G × K)`-super-regular `2-(k * p ^ n, k, 1)` design. -/
theorem lem_crucial_exists_superRegular_ge {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k lam p : ℕ}
    (hGcard : Fintype.card G = k) (hGzs : IsZeroSumGroup G)
    (hS : S.IsAdditiveSDF k lam) (hp : p.Prime) (hpk : p ∣ k) (hplam : ¬ p ∣ lam)
    (N : ℕ) :
    ∃ (n : ℕ) (K : Type) (_ : Field K) (_ : Fintype K),
      1 ≤ n ∧ N ≤ k * p ^ n ∧ Fintype.card K = p ^ n ∧
        ExistsSuperRegularSteinerDesignUnder (G × K) (k * p ^ n) k := by
  have hS_sdf : S.IsStrongDiffFamily k lam := hS.isStrongDiffFamily
  have hk2 : 2 ≤ k := hS_sdf.two_le_k
  have hlam_even : Even lam := hS_sdf.even_lambda
  have hlam2 : 2 ≤ lam := hS_sdf.two_le_lambda
  have hk3 : k ≠ 3 := by
    intro h3; subst h3
    exact hplam ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpk ▸
      three_dvd_of_isAdditiveSDF_three hGcard hS)
  have hp2 : p ≠ 2 := fun h2 ↦ hplam (h2 ▸ even_iff_two_dvd.mp hlam_even)
  have hk5 : 5 ≤ k := five_le_k_of_odd_prime_dvd hk2 hk3 hp hp2 hpk
  have _ : NeZero lam := ⟨by omega⟩
  let u : (ZMod lam)ˣ := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hplam)
  let n₀ : ℕ := orderOf u
  have hn₀_pos : 0 < n₀ := orderOf_pos u
  have hmod_pn : p ^ n₀ ≡ 1 [MOD lam] := by
    have hval : ((u ^ n₀ : (ZMod lam)ˣ) : ZMod lam) = 1 := by
      rw [pow_orderOf_eq_one u, Units.val_one]
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at hval
    exact (ZMod.natCast_eq_natCast_iff (p ^ n₀) 1 lam).mp (by simpa using hval)
  have hpn_gt1 : 1 < p ^ n₀ := Nat.one_lt_pow hn₀_pos.ne' hp.one_lt
  have hlam_dvd : lam ∣ p ^ n₀ - 1 :=
    (Nat.modEq_iff_dvd' (Nat.le_of_lt hpn_gt1)).mp hmod_pn.symm
  let m : ℕ := (p ^ n₀ - 1) / lam
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hlam_dvd) (by omega)
  let twoPow : ℕ := ordProj[2] m
  let mu : ℕ := ordCompl[2] m
  have htwoPow_pos : 0 < twoPow := Nat.ordProj_pos m 2
  have hm_eq : twoPow * mu = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hmu_odd : Odd mu :=
    Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ ↦
      Nat.not_dvd_ordCompl Nat.prime_two hm_pos.ne' ⟨t, by omega⟩)
  let lam₁ : ℕ := twoPow * lam
  let S₁ : Multiset (Multiset G) := twoPow • S
  have hS₁ : S₁.IsAdditiveSDF k lam₁ := hS.nsmul htwoPow_pos
  have hlam₁_even : Even lam₁ := hlam_even.mul_left twoPow
  have hpn_mod : p ^ n₀ ≡ lam₁ + 1 [MOD 2 * lam₁] := by
    rcases hmu_odd with ⟨t, ht⟩
    have hsub : p ^ n₀ - 1 = lam * m := (Nat.mul_div_cancel' hlam_dvd).symm
    have hmul : lam * m = (2 * lam₁) * t + lam₁ := by rw [← hm_eq, ht]; dsimp only [lam₁]; ring
    have hpn_eq : p ^ n₀ = (2 * lam₁) * t + (lam₁ + 1) := by omega
    rw [hpn_eq, Nat.ModEq, Nat.mul_add_mod_self_left]
  have hpn_sq_mod : (p ^ n₀) ^ 2 ≡ 1 [MOD 2 * lam₁] := by
    rcases hlam₁_even with ⟨c, hc⟩
    have hid : (lam₁ + 1) ^ 2 = (2 * lam₁) * (c + 1) + 1 := by
      have : lam₁ = 2 * c := by omega
      rw [this]; ring
    exact (hpn_mod.pow 2).trans (by rw [hid, Nat.ModEq, Nat.mul_add_mod_self_left])
  have hpow_mod : ∀ j : ℕ, p ^ (n₀ * (2 * j + 1)) ≡ lam₁ + 1 [MOD 2 * lam₁] := fun j ↦ by
    rw [show n₀ * (2 * j + 1) = n₀ + (n₀ * 2) * j by ring, pow_add, pow_mul, pow_mul]
    have h1 : ((p ^ n₀) ^ 2) ^ j ≡ 1 ^ j [MOD 2 * lam₁] := hpn_sq_mod.pow j
    rw [one_pow] at h1; simpa using hpn_mod.mul h1
  let j : ℕ := max N ((2 * k - 3) ^ 2 * lam₁ ^ (4 * k - 6))
  let exp : ℕ := n₀ * (2 * j + 1)
  have hexp_pos : 0 < exp := Nat.mul_pos hn₀_pos (by omega)
  have hexp_gt_j : j < exp := Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hn₀_pos)
  have hpexp_gt_exp : exp < p ^ exp :=
    lt_of_lt_of_le (Nat.lt_pow_self (n := exp) (by decide)) (Nat.pow_le_pow_left hp.two_le exp)
  have hN_le : N ≤ k * p ^ exp :=
    le_trans (le_max_left _ _)
      (le_trans hexp_gt_j.le (le_trans hpexp_gt_exp.le (Nat.le_mul_of_pos_left _ (by omega))))
  have hq_gt : (2 * k - 3) ^ 2 * lam₁ ^ (4 * k - 6) < p ^ exp :=
    lt_of_le_of_lt (le_max_right _ _) (hexp_gt_j.trans hpexp_gt_exp)
  have _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p exp
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ exp := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p exp hexp_pos.ne']
  have hcharF : ringChar F ∣ k := by rw [ringChar.eq F p]; exact hpk
  have hG_lt : Fintype.card G < 2 * lam₁ ^ (2 * k - 5) * S₁.card := by
    have hk_pow : k < 2 ^ (k - 1) := by
      have hind : ∀ t : ℕ, 3 ≤ t → t < 2 ^ (t - 1) := fun t ht ↦ by
        induction t, ht using Nat.le_induction with
        | base => decide
        | succ t _ ih =>
          rw [Nat.add_sub_cancel, show t = (t - 1) + 1 by omega, pow_succ']; omega
      exact hind k (by omega)
    have hpow_le : 2 ^ (k - 1) ≤ 2 * 2 ^ (2 * k - 5) := by
      rw [(pow_succ' 2 (2 * k - 5)).symm]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlam₁_2 : 2 ≤ lam₁ := le_trans hlam2 (Nat.le_mul_of_pos_left _ htwoPow_pos)
    calc Fintype.card G = k := hGcard
      _ < 2 ^ (k - 1) := hk_pow
      _ ≤ 2 * 2 ^ (2 * k - 5) := hpow_le
      _ ≤ 2 * lam₁ ^ (2 * k - 5) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlam₁_2 _)
      _ ≤ 2 * lam₁ ^ (2 * k - 5) * S₁.card :=
          Nat.le_mul_of_pos_right _ hS₁.isStrongDiffFamily.card_pos
  obtain ⟨ℱ, hℱ⟩ := thm_additive_sdf_to_relativeDF_dvd hS₁ hk3 hcharF
    (hFcard ▸ hpow_mod j) hG_lt (hFcard ▸ hq_gt)
  have hunif : AddSubgroup.IsUniformPartialSpread
      ({leftZeroSubgroup G F} : Finset (AddSubgroup (G × F))) k 1 := by
    rw [AddSubgroup.isUniformPartialSpread_iff]
    refine ⟨AddSubgroup.isPartialSpread_singleton _, Finset.card_singleton _, fun H hH ↦ ?_⟩
    rw [Finset.mem_singleton] at hH; subst hH
    rw [natCard_leftZeroSubgroup, Nat.card_eq_fintype_card, hGcard]
  have hdvd_k1 : (k - 1) ∣ Fintype.card F - 1 := by
    have hd := (AddSubgroup.isSimpleRelativeDF_iff.mp
      hℱ.isSimpleRelativeDF).sub_one_dvd_div_card_sub_one hunif le_rfl hk2 rfl
    rwa [Fintype.card_prod, hGcard, Nat.mul_div_right _ (by omega)] at hd
  have hmod_k1 : Fintype.card F ≡ 1 [MOD k - 1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_of_lt Fintype.one_lt_card)).mpr hdvd_k1 |>.symm
  have hsr := lem_additive_kq_of_algebra (G := G) (F := F) (K := F) hk2 hGcard hGzs
    hcharF hmod_k1 hℱ
  rw [hFcard] at hsr
  exact ⟨exp, F, inferInstance, inferInstance, hexp_pos, hN_le, hFcard, hsr⟩

/-- **Lemma 7.4**: if `G` is a zero-sum group of order `k`, `S` is an
additive `(G, k, lam)`-SDF, and `p` is a prime divisor of `k` not dividing `lam`, then there exist
super-regular `2-(v, k, 1)` designs for infinitely many values of `v`. -/
theorem lem_crucial_infinitely_many_superRegular {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Multiset (Multiset G)} {k lam p : ℕ}
    (hGcard : Fintype.card G = k) (hGzs : IsZeroSumGroup G)
    (hS : S.IsAdditiveSDF k lam) (hp : p.Prime) (hpk : p ∣ k) (hplam : ¬ p ∣ lam) :
    Set.Infinite {v : ℕ | ExistsSuperRegularSteinerDesign v k} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, K, _, _, _, hge, _, hsr⟩ :=
    lem_crucial_exists_superRegular_ge hGcard hGzs hS hp hpk hplam (N + 1)
  exact ⟨k * p ^ n, existsSuperRegularSteinerDesign_of_group hsr, by omega⟩

end Section7Theorems

end Papers.arxiv_2202_04588

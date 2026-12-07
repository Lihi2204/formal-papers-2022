module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.Assignments
public import Papers.arxiv_2210_15714.Cochains

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Representation Complex and Its Expansion Properties

Formalizes Section 3 (`sec:the-representation-complex`,
`subsec:on-the-structre-of-the-representation-complex`, and
`subsec:on-the-expansion-properties-of-the-representation-complex`) of Gotlib and Kaufman,
*List Agreement Expansion from Coboundary Expansion* (`arXiv:2210.15714`).

## Main definitions

* `repUnion`: the representation function `R(s) = ⋃_{v ∈ s} v` on sets of `k`-faces.
* `faceCore`: the core `core(s) = ⋂_{v ∈ s} v` of a nonempty set of `k`-faces.
* `repComplex K k hk`: the `k`-th representation complex `R̂ᵏ(K)` as a
  `PureComplex (Finset V) (d - k)`.
* `repOfCore c σ`: the unique representation `rᶜ_σ = {c ∪ {v} | v ∈ σ \ c}` of `σ` with core `c`.
* `repPreimage K k hk i σ`: the fiber `R⁻¹(σ)` of representations of `σ` in `R̂ᵏ(K)`.

## Main results

* `inter_eq_faceCore_of_card`: every pair of distinct vertices in a face of dimension
  `≥ 1` intersects in its core (`representation-has-a-core`, Section 3).
* `simplicialIsoRepComplexZero` and `expandsDim1_repComplex_zero`: `R̂⁰(K) ≅ K`.
* `existsUnique_repOfCore`: unique representation per core (`singular-representation-per-core`,
  Section 3.1) and its three corollaries (`repPreimage_eq_image`, `repOfCore_injective`,
  `card_repPreimage`).
* `weight_repComplex_eq`: `w_{R̂ᵏ(K)}(rᶜ_σ) = w_K(σ) / |R⁻¹(σ)|` and `faceNorm_repPreimage`
  (`weight-relation-between-a-complex-and-its-representation`, Section 3.1).
* `sampling_repComplex_eq_weight` and `oneUpDisagreementProb_eq_repComplex_faceNorm`:
  sampling from `R̂ᵏ(K)` (`sampling-from-representation-complex`) and exact equivalence with
  the `1`-up agreement test distribution.
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

/-! ### Representation Function, Core, and Representation Complex (Section 3) -/

/-- The representation function `R(s) = ⋃_{v ∈ s} v` on a finite set of faces (Section 3,
`main.tex:880-882`). -/
def repUnion [DecidableEq V] (s : Finset (Finset V)) : Finset V :=
  s.biUnion id

/-- The core `core(s) = ⋂_{v ∈ s} v` of a finite set of faces (Section 3, `main.tex:901-903`).
Returns `∅` when `s = ∅`. -/
def faceCore [DecidableEq V] (s : Finset (Finset V)) : Finset V :=
  (repUnion s).filter (fun x => ∀ v ∈ s, x ∈ v)

theorem mem_repUnion [DecidableEq V] {s : Finset (Finset V)} {x : V} :
    x ∈ repUnion s ↔ ∃ v ∈ s, x ∈ v := by
  simp [repUnion]

theorem mem_faceCore [DecidableEq V] {s : Finset (Finset V)} (hs : s.Nonempty) {x : V} :
    x ∈ faceCore s ↔ ∀ v ∈ s, x ∈ v := by
  simp only [faceCore, mem_filter, mem_repUnion]
  constructor
  · exact And.right
  · intro h
    obtain ⟨v₀, hv₀⟩ := hs
    exact ⟨⟨v₀, hv₀, h v₀ hv₀⟩, h⟩

theorem faceCore_subset_of_mem [DecidableEq V] {s : Finset (Finset V)} {v : Finset V} (hv : v ∈ s) :
    faceCore s ⊆ v :=
  fun _ hx => (mem_faceCore ⟨v, hv⟩).mp hx v hv

theorem subset_repUnion_of_mem [DecidableEq V] {s : Finset (Finset V)} {v : Finset V}
    (hv : v ∈ s) : v ⊆ repUnion s :=
  fun _ hx => mem_repUnion.mpr ⟨v, hv, hx⟩

@[simp]
theorem repUnion_singleton [DecidableEq V] (v : Finset V) : repUnion {v} = v := by
  ext x; simp [mem_repUnion]

@[simp]
theorem faceCore_singleton [DecidableEq V] (v : Finset V) : faceCore {v} = v := by
  ext x; simp [mem_faceCore (singleton_nonempty v)]

@[simp]
theorem repUnion_pair [DecidableEq V] (u v : Finset V) : repUnion {u, v} = u ∪ v := by
  ext x; simp [mem_repUnion]

@[simp]
theorem faceCore_pair [DecidableEq V] (u v : Finset V) : faceCore {u, v} = u ∩ v := by
  ext x; simp [mem_faceCore (insert_nonempty u {v})]

/-- The canonical representation `rᶜ_σ = {c ∪ {v} | v ∈ σ \ c}` of a face `σ` with core `c`
(Section 3.1, `main.tex:936`). -/
def repOfCore [DecidableEq V] (c σ : Finset V) : Finset (Finset V) :=
  (σ \ c).image (fun v => insert v c)

/-- Unfolding lemma for `repOfCore`. -/
theorem repOfCore_eq_image [DecidableEq V] (c σ : Finset V) :
    repOfCore c σ = (σ \ c).image (fun v => insert v c) := (rfl)

/-- Membership in `repOfCore c σ`. -/
theorem mem_repOfCore [DecidableEq V] {c σ u : Finset V} :
    u ∈ repOfCore c σ ↔ ∃ x ∈ σ \ c, insert x c = u :=
  mem_image

/-- Cardinality of `repOfCore c σ` equals `|σ \ c|`. -/
theorem card_repOfCore [DecidableEq V] {c σ : Finset V} :
    (repOfCore c σ).card = (σ \ c).card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hx' : x ∉ c := (mem_sdiff.mp hx).2
  have hy' : y ∉ c := (mem_sdiff.mp hy).2
  have hmem : x ∈ insert y c := hxy ▸ mem_insert_self x c
  rcases mem_insert.mp hmem with rfl | hxc
  · rfl
  · exact absurd hxc hx'

/-- If `c ⊆ σ` and `c ≠ σ`, then `repUnion (repOfCore c σ) = σ`. -/
theorem repUnion_repOfCore [DecidableEq V] {c σ : Finset V} (hcσ : c ⊆ σ) (hne : (σ \ c).Nonempty) :
    repUnion (repOfCore c σ) = σ := by
  ext x
  simp only [mem_repUnion, repOfCore, mem_image, mem_sdiff]
  constructor
  · rintro ⟨_, ⟨v, ⟨hvσ, _⟩, rfl⟩, hx⟩
    rcases mem_insert.mp hx with rfl | hxc
    · exact hvσ
    · exact hcσ hxc
  · intro hx
    by_cases hxc : x ∈ c
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨hvσ, hvc⟩ := mem_sdiff.mp hv
      exact ⟨insert v c, ⟨v, ⟨hvσ, hvc⟩, rfl⟩, mem_insert_of_mem hxc⟩
    · exact ⟨insert x c, ⟨x, ⟨hx, hxc⟩, rfl⟩, mem_insert_self x c⟩

/-- If `2 ≤ (σ \ c).card`, then `faceCore (repOfCore c σ) = c`. -/
theorem faceCore_repOfCore [DecidableEq V] {c σ : Finset V} (h2 : 2 ≤ (σ \ c).card) :
    faceCore (repOfCore c σ) = c := by
  have hne : (repOfCore c σ).Nonempty := Finset.card_pos.mp (by rw [card_repOfCore]; omega)
  ext x
  rw [mem_faceCore hne]
  constructor
  · intro hx
    obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (σ \ c).card)
    have h1 := hx (insert v₁ c) (mem_image_of_mem _ hv₁)
    have h2 := hx (insert v₂ c) (mem_image_of_mem _ hv₂)
    rcases mem_insert.mp h1 with rfl | hxc
    · rcases mem_insert.mp h2 with hxeq | hxc
      · exact absurd hxeq h12
      · exact hxc
    · exact hxc
  · intro hxc u hu
    obtain ⟨v, _, rfl⟩ := mem_image.mp hu
    exact mem_insert_of_mem hxc

/-- Lemma (`representation-has-a-core`, Section 3 `main.tex:904-912`): if `s` is a collection of
`(k + 1)`-element sets whose common intersection `faceCore s` has cardinality `k`, then any two
distinct elements `v₁, v₂ ∈ s` satisfy `v₁ ∩ v₂ = faceCore s`. -/
theorem inter_eq_faceCore_of_card [DecidableEq V] {k : ℕ} {s : Finset (Finset V)}
    (hcard : ∀ v ∈ s, v.card = k + 1) (hcore : (faceCore s).card = k)
    {v₁ v₂ : Finset V} (hv₁ : v₁ ∈ s) (hv₂ : v₂ ∈ s) (hne : v₁ ≠ v₂) :
    v₁ ∩ v₂ = faceCore s := by
  have hsub : faceCore s ⊆ v₁ ∩ v₂ :=
    subset_inter (faceCore_subset_of_mem hv₁) (faceCore_subset_of_mem hv₂)
  have hlt : (v₁ ∩ v₂).card < v₁.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩)
    intro heq
    have h12 : v₁ ⊆ v₂ := inter_eq_left.mp heq
    exact hne (Finset.eq_of_subset_of_card_le h12 (by rw [hcard v₁ hv₁, hcard v₂ hv₂]))
  have hle : (v₁ ∩ v₂).card ≤ (faceCore s).card := by
    rw [hcore]
    have := hcard v₁ hv₁
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

/-- Structure helper: if `2 ≤ s.card`, every `v ∈ s` has cardinality `k + 1`, and
`(faceCore s).card = k`, then `s = repOfCore (faceCore s) (repUnion s)` and
`(repUnion s).card = k + s.card`. -/
theorem eq_repOfCore_of_faceCore [DecidableEq V] {k : ℕ} {s : Finset (Finset V)}
    (hcard : ∀ v ∈ s, v.card = k + 1) (hcore : (faceCore s).card = k) :
    s = repOfCore (faceCore s) (repUnion s) ∧ (repUnion s).card = k + s.card := by
  have hcore_sub : faceCore s ⊆ repUnion s := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · simp [faceCore, repUnion]
    · exact (faceCore_subset_of_mem hv₀).trans (subset_repUnion_of_mem hv₀)
  have hs_eq : s = repOfCore (faceCore s) (repUnion s) := by
    ext u
    simp only [repOfCore, mem_image, mem_sdiff, mem_repUnion]
    constructor
    · intro hu
      have hsub : faceCore s ⊆ u := faceCore_subset_of_mem hu
      have hsdiff_card : (u \ faceCore s).card = 1 := by
        rw [card_sdiff_of_subset hsub, hcard u hu, hcore]
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff_card
      have hxmem : x ∈ u \ faceCore s := hx ▸ mem_singleton_self x
      obtain ⟨hxu, hxnot⟩ := mem_sdiff.mp hxmem
      refine ⟨x, ⟨⟨u, hu, hxu⟩, hxnot⟩, ?_⟩
      calc insert x (faceCore s) = {x} ∪ faceCore s := (singleton_union x _).symm
        _ = (u \ faceCore s) ∪ faceCore s := by rw [hx]
        _ = u := sdiff_union_of_subset hsub
    · rintro ⟨x, ⟨⟨v, hv, hxv⟩, hxnot⟩, rfl⟩
      have hsub : faceCore s ⊆ v := faceCore_subset_of_mem hv
      have hsub' : insert x (faceCore s) ⊆ v := insert_subset_iff.mpr ⟨hxv, hsub⟩
      have hcard' : (insert x (faceCore s)).card = v.card := by
        rw [card_insert_of_notMem hxnot, hcore, hcard v hv]
      have heq : insert x (faceCore s) = v :=
        Finset.eq_of_subset_of_card_le hsub' (by omega)
      rwa [heq]
  refine ⟨hs_eq, ?_⟩
  have hcard_s : s.card = (repUnion s \ faceCore s).card := by
    conv_lhs => rw [hs_eq]
    exact card_repOfCore
  have hdis := card_sdiff_add_card_eq_card hcore_sub
  omega

/-- The `k`-dimensional representation complex `R̂ᵏ(K)` of a pure `d`-dimensional complex `K`
(`k ≤ d`) packaged as a pure `(d - k)`-dimensional simplicial complex
(Definition `the-representation-complex` and Lemma in Section 3, `main.tex:883-923`). -/
def repComplex [DecidableEq V] (K : PureComplex V d) (k : ℕ) (hk : k ≤ d) :
    PureComplex (Finset V) (d - k) where
  toComplex :=
    { faces := {s : Finset (Finset V) |
        s.Nonempty ∧
        (∀ v ∈ s, v ∈ K.facesOfDim k) ∧
        (s.card = 1 ∨ (repUnion s ∈ K.toComplex ∧ (repUnion s).card = k + s.card ∧
          (faceCore s).card = k))}
      isRelLowerSet_faces := by
        rintro s ⟨hne, hverts, hstruct⟩
        refine ⟨hne, fun {t} hts htne => ⟨htne, fun v hv => hverts v (hts hv), ?_⟩⟩
        by_cases ht1 : t.card = 1
        · exact Or.inl ht1
        · right
          rcases hstruct with hs1 | ⟨hrepK, _, hcore_card⟩
          · have := Finset.card_le_card hts
            have := Finset.card_pos.mpr htne
            omega
          · have h2t : 2 ≤ t.card := by
              have := Finset.card_pos.mpr htne
              omega
            obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
            have hcard_s : ∀ v ∈ s, v.card = k + 1 :=
              fun v hv => ((K.mem_facesOfDim k).mp (hverts v hv)).2
            have hinter : v₁ ∩ v₂ = faceCore s :=
              inter_eq_faceCore_of_card hcard_s hcore_card (hts hv₁) (hts hv₂) h12
            have hcore_t : faceCore t = faceCore s := by
              apply Subset.antisymm
              · rw [← hinter]
                exact subset_inter (faceCore_subset_of_mem hv₁) (faceCore_subset_of_mem hv₂)
              · intro x hx
                exact (mem_faceCore htne).mpr fun v hv => faceCore_subset_of_mem (hts hv) hx
            have hcore_t_card : (faceCore t).card = k := hcore_t.symm ▸ hcore_card
            have hcard_t : ∀ v ∈ t, v.card = k + 1 := fun v hv => hcard_s v (hts hv)
            have hrep_card := (eq_repOfCore_of_faceCore hcard_t hcore_t_card).2
            have hrep_sub : repUnion t ⊆ repUnion s :=
              Finset.biUnion_subset_biUnion_of_subset_left id hts
            have hrep_ne : (repUnion t).Nonempty := Finset.card_pos.mp (by omega)
            exact ⟨(K.toComplex.isRelLowerSet_faces hrepK).2 hrep_sub hrep_ne, hrep_card,
              hcore_t_card⟩ }
  finite_faces := by
    refine (K.facesOfDim k).powerset.finite_toSet.subset ?_
    intro s hs
    exact mem_coe.mpr (mem_powerset.mpr hs.2.1)
  card_le s hs := by
    rcases hs.2.2 with hs1 | ⟨hrepK, hrepcard, _⟩
    · omega
    · have := K.card_le (repUnion s) hrepK
      omega
  exists_top_superset s hs := by
    obtain ⟨hne, hverts, hstruct⟩ := hs
    by_cases hkd : k = d
    · -- When `k = d`, every face is a singleton `{v}` with `v ∈ K.topFaces`, already top!
      by_cases hs1 : s.card = 1
      · exact ⟨s, ⟨hne, hverts, Or.inl hs1⟩, by omega, Subset.rfl⟩
      · rcases hstruct with h1 | ⟨hrepK, hrepcard, _⟩
        · exact absurd h1 hs1
        · have hle := K.card_le (repUnion s) hrepK
          have hpos := Finset.card_pos.mpr hne
          omega
    · have hklt : k < d := by omega
      rcases hstruct with hs1 | ⟨hrepK, hrepcard, hcore_card⟩
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hs1
        have hu := hverts u (mem_singleton_self u)
        obtain ⟨huK, hucard⟩ := (K.mem_facesOfDim k).mp hu
        obtain ⟨τ, hτK, hτcard, huτ⟩ := K.exists_top_superset u huK
        obtain ⟨c, hcu, hccard⟩ := Finset.exists_subset_card_eq (s := u) (n := k) (by omega)
        have hcτ : c ⊆ τ := hcu.trans huτ
        have hsdiff_card : (τ \ c).card = d - k + 1 := by
          rw [card_sdiff_of_subset hcτ, hτcard, hccard]; omega
        have h2 : 2 ≤ (τ \ c).card := by omega
        refine ⟨repOfCore c τ, ⟨Finset.card_pos.mp (by rw [card_repOfCore]; omega), ?_,
          Or.inr ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
        · intro w hw
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
          obtain ⟨hxτ, hxc⟩ := mem_sdiff.mp hx
          have hsub : insert x c ⊆ τ := insert_subset_iff.mpr ⟨hxτ, hcτ⟩
          exact (K.mem_facesOfDim k).mpr
            ⟨(K.toComplex.isRelLowerSet_faces hτK).2 hsub (insert_nonempty x c),
              by rw [card_insert_of_notMem hxc, hccard]⟩
        · rwa [repUnion_repOfCore hcτ (Finset.card_pos.mp (by omega))]
        · rw [repUnion_repOfCore hcτ (Finset.card_pos.mp (by omega)), card_repOfCore,
            hsdiff_card, hτcard]
          omega
        · rw [faceCore_repOfCore h2, hccard]
        · rw [card_repOfCore, hsdiff_card]
        · rw [singleton_subset_iff]
          have husdiff : (u \ c).card = 1 := by rw [card_sdiff_of_subset hcu, hucard, hccard]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp husdiff
          have hxmem : x ∈ u \ c := hx ▸ mem_singleton_self x
          obtain ⟨hxu, hxc⟩ := mem_sdiff.mp hxmem
          have hu_eq : insert x c = u := by
            calc insert x c = {x} ∪ c := (singleton_union x c).symm
              _ = (u \ c) ∪ c := by rw [hx]
              _ = u := sdiff_union_of_subset hcu
          exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨huτ hxu, hxc⟩, hu_eq⟩
      · obtain ⟨τ, hτK, hτcard, hrepτ⟩ := K.exists_top_superset (repUnion s) hrepK
        set c := faceCore s
        have hc_sub : c ⊆ repUnion s := by
          obtain ⟨v₀, hv₀⟩ := hne
          exact (faceCore_subset_of_mem hv₀).trans (subset_repUnion_of_mem hv₀)
        have hcτ : c ⊆ τ := hc_sub.trans hrepτ
        have hsdiff_card : (τ \ c).card = d - k + 1 := by
          rw [card_sdiff_of_subset hcτ, hτcard, hcore_card]; omega
        have h2 : 2 ≤ (τ \ c).card := by omega
        refine ⟨repOfCore c τ, ⟨Finset.card_pos.mp (by rw [card_repOfCore]; omega), ?_,
          Or.inr ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
        · intro w hw
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
          obtain ⟨hxτ, hxc⟩ := mem_sdiff.mp hx
          have hsub : insert x c ⊆ τ := insert_subset_iff.mpr ⟨hxτ, hcτ⟩
          exact (K.mem_facesOfDim k).mpr
            ⟨(K.toComplex.isRelLowerSet_faces hτK).2 hsub (insert_nonempty x c),
              by rw [card_insert_of_notMem hxc, hcore_card]⟩
        · rwa [repUnion_repOfCore hcτ (Finset.card_pos.mp (by omega))]
        · rw [repUnion_repOfCore hcτ (Finset.card_pos.mp (by omega)), card_repOfCore,
            hsdiff_card, hτcard]
          omega
        · rw [faceCore_repOfCore h2, hcore_card]
        · rw [card_repOfCore, hsdiff_card]
        · have hs_eq := (eq_repOfCore_of_faceCore
            (fun v hv => ((K.mem_facesOfDim k).mp (hverts v hv)).2) hcore_card).1
          rw [hs_eq]
          exact Finset.image_subset_image (sdiff_subset_sdiff hrepτ Subset.rfl)
  exists_top := by
    obtain ⟨τ, hτK, hτcard⟩ := K.exists_top
    by_cases hkd : k = d
    · refine ⟨{τ}, ⟨singleton_nonempty τ, fun v hv => ?_, Or.inl (card_singleton τ)⟩, ?_⟩
      · rw [mem_singleton.mp hv]
        exact (K.mem_facesOfDim k).mpr ⟨hτK, by omega⟩
      · rw [card_singleton]; omega
    · obtain ⟨c, hcτ, hccard⟩ := Finset.exists_subset_card_eq (s := τ) (n := k) (by omega)
      have hsdiff_card : (τ \ c).card = d - k + 1 := by
        rw [card_sdiff_of_subset hcτ, hτcard, hccard]; omega
      have h2 : 2 ≤ (τ \ c).card := by omega
      refine ⟨repOfCore c τ, ⟨Finset.card_pos.mp (by rw [card_repOfCore]; omega), ?_,
        Or.inr ⟨?_, ?_, ?_⟩⟩, ?_⟩
      · intro w hw
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
        obtain ⟨hxτ, hxc⟩ := mem_sdiff.mp hx
        have hsub : insert x c ⊆ τ := insert_subset_iff.mpr ⟨hxτ, hcτ⟩
        exact (K.mem_facesOfDim k).mpr
          ⟨(K.toComplex.isRelLowerSet_faces hτK).2 hsub (insert_nonempty x c),
            by rw [card_insert_of_notMem hxc, hccard]⟩
      · rwa [repUnion_repOfCore hcτ (Finset.card_pos.mp (by omega))]
      · rw [repUnion_repOfCore hcτ (Finset.card_pos.mp (by omega)), card_repOfCore,
          hsdiff_card, hτcard]
        omega
      · rw [faceCore_repOfCore h2, hccard]
      · rw [card_repOfCore, hsdiff_card]

/-- Membership characterization for faces of `repComplex K k hk`. -/
theorem mem_repComplex_iff [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    {s : Finset (Finset V)} :
    s ∈ (repComplex K k hk).toComplex ↔
      s.Nonempty ∧
      (∀ v ∈ s, v ∈ K.facesOfDim k) ∧
      (s.card = 1 ∨ (repUnion s ∈ K.toComplex ∧ (repUnion s).card = k + s.card ∧
        (faceCore s).card = k)) :=
  by rfl

/-- Membership of a `0`-face `{u}` in `repComplex K k hk`. -/
theorem mem_repComplex_dim0 [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    {u : Finset V} :
    ({u} : Finset (Finset V)) ∈ (repComplex K k hk).toComplex ↔ u ∈ K.facesOfDim k := by
  change ({u} : Finset (Finset V)).Nonempty ∧
      (∀ v ∈ ({u} : Finset (Finset V)), v ∈ K.facesOfDim k) ∧
      (({u} : Finset (Finset V)).card = 1 ∨ _) ↔ u ∈ K.facesOfDim k
  simp

/-- Membership of an `i`-face (`i ≥ 1`) in `repComplex K k hk`. -/
theorem mem_repComplex_facesOfDim_of_pos [DecidableEq V] (K : PureComplex V d) {k i : ℕ}
    (hk : k ≤ d) (hi : 1 ≤ i) {s : Finset (Finset V)} :
    s ∈ (repComplex K k hk).facesOfDim i ↔
      s.card = i + 1 ∧ (∀ v ∈ s, v ∈ K.facesOfDim k) ∧
      repUnion s ∈ K.facesOfDim (k + i) ∧ (faceCore s).card = k := by
  rw [(repComplex K k hk).mem_facesOfDim i]
  change (s.Nonempty ∧ (∀ v ∈ s, v ∈ K.facesOfDim k) ∧
      (s.card = 1 ∨ (repUnion s ∈ K.toComplex ∧ (repUnion s).card = k + s.card ∧
        (faceCore s).card = k))) ∧ s.card = i + 1 ↔ _
  constructor
  · rintro ⟨⟨_, hverts, hstruct⟩, hscard⟩
    rcases hstruct with hs1 | ⟨hrepK, hrepcard, hcore⟩
    · omega
    · refine ⟨hscard, hverts, (K.mem_facesOfDim (k + i)).mpr ⟨hrepK, by omega⟩, hcore⟩
  · rintro ⟨hscard, hverts, hrep, hcore⟩
    obtain ⟨hrepK, hrepcard⟩ := (K.mem_facesOfDim (k + i)).mp hrep
    exact ⟨⟨Finset.card_pos.mp (by omega), hverts, Or.inr ⟨hrepK, by omega, hcore⟩⟩, hscard⟩

/-- Characterization of edges (`1`-faces) in `repComplex K k hk`. -/
theorem mem_repComplex_edges_iff [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    {u v : Finset V} (huv : u ≠ v) :
    ({u, v} : Finset (Finset V)) ∈ (repComplex K k hk).facesOfDim 1 ↔
      u ∈ K.facesOfDim k ∧ v ∈ K.facesOfDim k ∧
      u ∪ v ∈ K.facesOfDim (k + 1) ∧ (u ∩ v).card = k := by
  rw [mem_repComplex_facesOfDim_of_pos K hk le_rfl]
  simp only [Finset.card_pair huv, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
    forall_eq, repUnion_pair, faceCore_pair, and_assoc]

/-- Characterization of adjacency in `(repComplex K k hk).toTwoComplex`. -/
theorem repComplex_adj_iff [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    {u v : Finset V} :
    (repComplex K k hk).toTwoComplex.Adj u v ↔
      u ≠ v ∧ u ∈ K.facesOfDim k ∧ v ∈ K.facesOfDim k ∧
      u ∪ v ∈ K.facesOfDim (k + 1) ∧ (u ∩ v).card = k := by
  rw [(repComplex K k hk).toTwoComplex.adj_iff_pair_mem_edges, PureComplex.toTwoComplex_edges]
  constructor
  · intro h
    have hcard := ((repComplex K k hk).mem_facesOfDim 1).mp h |>.2
    have hne : u ≠ v := Finset.card_pair_eq_two_iff.mp hcard
    exact ⟨hne, (mem_repComplex_edges_iff K hk hne).mp h⟩
  · rintro ⟨hne, h⟩
    exact (mem_repComplex_edges_iff K hk hne).mpr h

/-- The `0`-th representation complex `R̂⁰(K)` is isomorphic to `K` (used as base case `k = 0`
in Appendix A, `main.tex:2580`). -/
noncomputable def simplicialIsoRepComplexZero [DecidableEq V] (K : PureComplex V d) :
    PureComplex.SimplicialIso K.toComplex (repComplex K 0 (Nat.zero_le d)).toComplex := by
  classical
  have hv₀ : ∃ v : V, True := by
    obtain ⟨τ, _, hτcard⟩ := K.exists_top
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
    exact ⟨v, trivial⟩
  let v₀ : V := hv₀.choose
  let g : Finset V → V := fun s => if h : s.card = 1 then (Finset.card_eq_one.mp h).choose else v₀
  have hg_singleton : ∀ v : V, g {v} = v := by
    intro v
    have h1 : ({v} : Finset V).card = 1 := card_singleton v
    simp only [g, h1, dite_true]
    have hspec := (Finset.card_eq_one.mp h1).choose_spec
    exact (singleton_injective hspec).symm
  refine PureComplex.simplicialIsoOfVertexEquiv (fun v => ({v} : Finset V)) g
    (fun v _ => hg_singleton v) ?_ ?_ ?_
  · intro s hs
    have hs0 : s ∈ K.facesOfDim 0 := (mem_repComplex_dim0 K (Nat.zero_le d)).mp hs
    have h1 : s.card = 1 := ((K.mem_facesOfDim 0).mp hs0).2
    simp only [g, h1, dite_true]
    exact (Finset.card_eq_one.mp h1).choose_spec.symm
  · intro σ hσ
    have hne : σ.Nonempty := (K.toComplex.isRelLowerSet_faces hσ).1
    refine ⟨hne.image _, fun u hu => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      exact (K.mem_facesOfDim 0).mpr
        ⟨PreAbstractSimplicialComplex.singleton_mem_of_mem hσ hv, card_singleton v⟩
    · by_cases h1 : σ.card = 1
      · left
        rw [Finset.card_image_of_injective _ singleton_injective, h1]
      · right
        have hrep : repUnion (σ.image (fun v => ({v} : Finset V))) = σ := by
          ext x; simp [mem_repUnion]
        have hcore : faceCore (σ.image (fun v => ({v} : Finset V))) = ∅ := by
          ext x
          rw [mem_faceCore (hne.image _)]
          simp only [Finset.notMem_empty, iff_false, not_forall]
          have h2 : 1 < σ.card := by
            have := Finset.card_pos.mpr hne
            omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
          by_cases hxa : x = a
          · exact ⟨{b}, mem_image_of_mem _ hb, by simp [hxa, hab]⟩
          · exact ⟨{a}, mem_image_of_mem _ ha, by simp [hxa]⟩
        rw [hrep, hcore, Finset.card_image_of_injective _ singleton_injective]
        exact ⟨hσ, by omega, by simp⟩
  · intro s hs
    obtain ⟨hne, hverts, hstruct⟩ := hs
    have himg : s.image g = repUnion s := by
      ext x
      simp only [mem_image, mem_repUnion]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h1 : u.card = 1 := ((K.mem_facesOfDim 0).mp (hverts u hu)).2
        refine ⟨u, hu, ?_⟩
        simp only [g, h1, dite_true]
        set y := (Finset.card_eq_one.mp h1).choose
        have hspec : u = {y} := (Finset.card_eq_one.mp h1).choose_spec
        have hmem : y ∈ ({y} : Finset V) := mem_singleton_self y
        rwa [← hspec] at hmem
      · rintro ⟨u, hu, hxu⟩
        have h1 : u.card = 1 := ((K.mem_facesOfDim 0).mp (hverts u hu)).2
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
        rw [mem_singleton.mp hxu]
        exact ⟨{y}, hu, hg_singleton y⟩
    rw [himg]
    rcases hstruct with hs1 | ⟨hrepK, _, _⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hs1
      rw [repUnion_singleton]
      exact ((K.mem_facesOfDim 0).mp (hverts u (mem_singleton_self u))).1
    · exact hrepK

/-- Coboundary expansion in dimension `1` transfers from `K` to `R̂⁰(K)`. -/
theorem expandsDim1_repComplex_zero [DecidableEq V] (K : PureComplex V d) (G : Type*) [Group G]
    {γ : ℝ} (hK : PureComplex.ExpandsDim1 K G γ) :
    PureComplex.ExpandsDim1 (repComplex K 0 (Nat.zero_le d)) G γ :=
  PureComplex.expandsDim1_of_simplicialIso (simplicialIsoRepComplexZero K) hK

/-! ### Section 3.1: Structure and Weight Relations of `R̂ᵏ(K)` -/

/-- For `1 ≤ i`, `σ ∈ K(k + i)`, and a core `c ⊆ σ` of size `k`, `repOfCore c σ` is an `i`-face
of `R̂ᵏ(K)` with `repUnion = σ` and `faceCore = c`. -/
theorem repOfCore_mem_facesOfDim [DecidableEq V] (K : PureComplex V d) {k i : ℕ}
    (hk : k ≤ d) (hi : 1 ≤ i) {σ c : Finset V} (hσ : σ ∈ K.facesOfDim (k + i))
    (hcσ : c ⊆ σ) (hccard : c.card = k) :
    repOfCore c σ ∈ (repComplex K k hk).facesOfDim i ∧
      repUnion (repOfCore c σ) = σ ∧ faceCore (repOfCore c σ) = c := by
  obtain ⟨hσK, hσcard⟩ := (K.mem_facesOfDim (k + i)).mp hσ
  have hsdiff : (σ \ c).card = i + 1 := by
    rw [card_sdiff_of_subset hcσ, hσcard, hccard]; omega
  have hne : (σ \ c).Nonempty := Finset.card_pos.mp (by omega)
  have hrep : repUnion (repOfCore c σ) = σ := repUnion_repOfCore hcσ hne
  have hcore : faceCore (repOfCore c σ) = c := faceCore_repOfCore (by omega)
  refine ⟨(mem_repComplex_facesOfDim_of_pos K hk hi).mpr ⟨?_, ?_, ?_, ?_⟩, hrep, hcore⟩
  · rw [card_repOfCore, hsdiff]
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hxσ, hxc⟩ := mem_sdiff.mp hx
    have hsub : insert x c ⊆ σ := insert_subset_iff.mpr ⟨hxσ, hcσ⟩
    exact (K.mem_facesOfDim k).mpr
      ⟨(K.toComplex.isRelLowerSet_faces hσK).2 hsub (insert_nonempty x c),
        by rw [card_insert_of_notMem hxc, hccard]⟩
  · rwa [hrep]
  · rw [hcore, hccard]

/-- Lemma `singular-representation-per-core` (Section 3.1, `main.tex:929-952`):
for `1 ≤ i`, every `(k + i)`-face `σ ∈ K(k + i)` and every `k`-element subset `c ⊆ σ` determine
a unique `i`-face `s ∈ R̂ᵏ(K)(i)` with `R(s) = σ` and `core(s) = c`, namely `repOfCore c σ`. -/
theorem existsUnique_repOfCore [DecidableEq V] (K : PureComplex V d) {k i : ℕ}
    (hk : k ≤ d) (hi : 1 ≤ i) {σ c : Finset V} (hσ : σ ∈ K.facesOfDim (k + i))
    (hcσ : c ⊆ σ) (hccard : c.card = k) :
    ∃! s : Finset (Finset V),
      s ∈ (repComplex K k hk).facesOfDim i ∧ repUnion s = σ ∧ faceCore s = c := by
  refine ⟨repOfCore c σ, repOfCore_mem_facesOfDim K hk hi hσ hcσ hccard, ?_⟩
  rintro s ⟨hs, hrep, hcore⟩
  obtain ⟨_, hverts, _, hcore_card⟩ := (mem_repComplex_facesOfDim_of_pos K hk hi).mp hs
  have hcard : ∀ v ∈ s, v.card = k + 1 := fun v hv => ((K.mem_facesOfDim k).mp (hverts v hv)).2
  have hs_eq := (eq_repOfCore_of_faceCore hcard hcore_card).1
  rw [hs_eq, hcore, hrep]

/-- The fiber `R⁻¹(σ)` of `i`-faces in `R̂ᵏ(K)` representing a `(k + i)`-face `σ` of `K`. -/
noncomputable def repPreimage [DecidableEq V] (K : PureComplex V d) (k : ℕ) (hk : k ≤ d)
    (i : ℕ) (σ : Finset V) : Finset (Finset (Finset V)) :=
  ((repComplex K k hk).facesOfDim i).filter (fun s => repUnion s = σ)

/-- Membership characterization for `repPreimage`. -/
theorem mem_repPreimage [DecidableEq V] (K : PureComplex V d) {k i : ℕ} (hk : k ≤ d)
    {σ : Finset V} {s : Finset (Finset V)} :
    s ∈ repPreimage K k hk i σ ↔ s ∈ (repComplex K k hk).facesOfDim i ∧ repUnion s = σ :=
  mem_filter (s := (repComplex K k hk).facesOfDim i)

/-- Corollary (Section 3.1, `main.tex:958-962`): for `i ≥ 1` and `σ ∈ K(k + i)`,
`R⁻¹(σ) = {rᶜ_σ | c ∈ powersetCard k σ}`. -/
theorem repPreimage_eq_image [DecidableEq V] (K : PureComplex V d) {k i : ℕ}
    (hk : k ≤ d) (hi : 1 ≤ i) {σ : Finset V} (hσ : σ ∈ K.facesOfDim (k + i)) :
    repPreimage K k hk i σ = (σ.powersetCard k).image (fun c => repOfCore c σ) := by
  ext s
  simp only [repPreimage, mem_filter, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨hs, hrep⟩
    obtain ⟨hscard, hverts, _, hcore_card⟩ := (mem_repComplex_facesOfDim_of_pos K hk hi).mp hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hne
    have hsub : faceCore s ⊆ σ :=
      hrep ▸ (faceCore_subset_of_mem hv₀).trans (subset_repUnion_of_mem hv₀)
    refine ⟨faceCore s, ⟨hsub, hcore_card⟩, ?_⟩
    have hcard : ∀ v ∈ s, v.card = k + 1 := fun v hv => ((K.mem_facesOfDim k).mp (hverts v hv)).2
    rw [← hrep]
    exact (eq_repOfCore_of_faceCore hcard hcore_card).1.symm
  · rintro ⟨c, ⟨hcσ, hccard⟩, rfl⟩
    have h := repOfCore_mem_facesOfDim K hk hi hσ hcσ hccard
    exact ⟨h.1, h.2.1⟩

/-- For `i = 0` and `σ ∈ K(k)`, the preimage `R⁻¹(σ)` is the singleton `{{σ}}`. -/
theorem repPreimage_zero_eq [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k ≤ d)
    {σ : Finset V} (hσ : σ ∈ K.facesOfDim k) :
    repPreimage K k hk 0 σ = {{σ}} := by
  ext s
  simp only [repPreimage, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hs, hrep⟩
    have hcard : s.card = 1 := ((repComplex K k hk).mem_facesOfDim 0).mp hs |>.2
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [repUnion_singleton] at hrep
    rw [hrep]
  · rintro rfl
    refine ⟨((repComplex K k hk).mem_facesOfDim 0).mpr
      ⟨(mem_repComplex_dim0 K hk).mpr hσ, card_singleton σ⟩, repUnion_singleton σ⟩

/-- Corollary (Section 3.1, `main.tex:963-968`): distinct `k`-element cores `c₁ ≠ c₂` in
`σ ∈ K(k + i)` (`i ≥ 1`) yield distinct representations `r^{c₁}_σ ≠ r^{c₂}_σ`. -/
theorem repOfCore_injective [DecidableEq V] (K : PureComplex V d) {k i : ℕ}
    (hi : 1 ≤ i) {σ : Finset V} (hσ : σ ∈ K.facesOfDim (k + i))
    {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ σ.powersetCard k) (hc₂ : c₂ ∈ σ.powersetCard k)
    (heq : repOfCore c₁ σ = repOfCore c₂ σ) : c₁ = c₂ := by
  have hσcard : σ.card = k + i + 1 := ((K.mem_facesOfDim (k + i)).mp hσ).2
  obtain ⟨hc₁σ, hc₁card⟩ := mem_powersetCard.mp hc₁
  obtain ⟨hc₂σ, hc₂card⟩ := mem_powersetCard.mp hc₂
  have h1 : 2 ≤ (σ \ c₁).card := by rw [card_sdiff_of_subset hc₁σ, hσcard, hc₁card]; omega
  have h2 : 2 ≤ (σ \ c₂).card := by rw [card_sdiff_of_subset hc₂σ, hσcard, hc₂card]; omega
  calc c₁ = faceCore (repOfCore c₁ σ) := (faceCore_repOfCore h1).symm
    _ = faceCore (repOfCore c₂ σ) := by rw [heq]
    _ = c₂ := faceCore_repOfCore h2

/-- Corollary (Section 3.1, `main.tex:969-977`):
`|R⁻¹(σ)| = C(k + i + 1, k)` for `i ≥ 1`, and `|R⁻¹(σ)| = 1` for `i = 0`. -/
theorem card_repPreimage [DecidableEq V] (K : PureComplex V d) {k i : ℕ} (hk : k ≤ d)
    {σ : Finset V} (hσ : σ ∈ K.facesOfDim (k + i)) :
    (repPreimage K k hk i σ).card = if i = 0 then 1 else (k + i + 1).choose k := by
  split_ifs with hi0
  · subst hi0
    rw [repPreimage_zero_eq K hk (by simpa using hσ), card_singleton]
  · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
    rw [repPreimage_eq_image K hk hi hσ]
    rw [Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h =>
      repOfCore_injective K hi hσ hc₁ hc₂ h]
    rw [Finset.card_powersetCard, ((K.mem_facesOfDim (k + i)).mp hσ).2]

/-- Cardinality of top faces of `R̂ᵏ(K)`: `C(d + 1, k) * |K(d)|` when `k < d`. -/
theorem card_repComplex_topFaces [DecidableEq V] (K : PureComplex V d) {k : ℕ} (hk : k < d) :
    (repComplex K k hk.le).topFaces.card = (d + 1).choose k * K.topFaces.card := by
  have hi : 1 ≤ d - k := by omega
  have hpart : (repComplex K k hk.le).topFaces =
      K.topFaces.biUnion (fun τ => repPreimage K k hk.le (d - k) τ) := by
    ext s
    simp only [mem_biUnion, repPreimage, mem_filter]
    constructor
    · intro hs
      have hs' : s ∈ (repComplex K k hk.le).facesOfDim (d - k) :=
        (repComplex K k hk.le).topFaces_eq_facesOfDim ▸ hs
      obtain ⟨_, _, hrep, _⟩ := (mem_repComplex_facesOfDim_of_pos K hk.le hi).mp hs'
      have hrep_top : repUnion s ∈ K.topFaces := by
        rw [K.topFaces_eq_facesOfDim]
        have hkd : k + (d - k) = d := by omega
        rwa [hkd] at hrep
      exact ⟨repUnion s, hrep_top, hs', rfl⟩
    · rintro ⟨τ, _, hs', _⟩
      rwa [(repComplex K k hk.le).topFaces_eq_facesOfDim]
  rw [hpart, Finset.card_biUnion]
  · calc ∑ τ ∈ K.topFaces, (repPreimage K k hk.le (d - k) τ).card
        = ∑ _τ ∈ K.topFaces, (d + 1).choose k := by
          refine Finset.sum_congr rfl fun τ hτ => ?_
          have hτ' : τ ∈ K.facesOfDim (k + (d - k)) := by
            have hkd : k + (d - k) = d := by omega
            rw [hkd, ← K.topFaces_eq_facesOfDim]
            exact hτ
          rw [card_repPreimage K hk.le hτ']
          simp only [show d - k ≠ 0 by omega, ↓reduceIte]
          have hkd : k + (d - k) + 1 = d + 1 := by omega
          rw [hkd]
      _ = K.topFaces.card * (d + 1).choose k := by rw [Finset.sum_const, smul_eq_mul]
      _ = (d + 1).choose k * K.topFaces.card := mul_comm _ _
  · intro τ₁ _ τ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne ((mem_filter.mp hs₁).2.symm.trans (mem_filter.mp hs₂).2)

/-- Lemma `weight-relation-between-a-complex-and-its-representation` (Section 3.1,
`main.tex:982-1010`): for every `i`, `σ ∈ K(k + i)`, and `s ∈ R⁻¹(σ)`,
`w_{R̂ᵏ(K)}(s) = w_K(σ) / |R⁻¹(σ)|`. -/
theorem weight_repComplex_eq [DecidableEq V] (K : PureComplex V d) {k i : ℕ} (hk : k ≤ d)
    {σ : Finset V} (hσ : σ ∈ K.facesOfDim (k + i)) {s : Finset (Finset V)}
    (hs : s ∈ repPreimage K k hk i σ) :
    (repComplex K k hk).weight s = K.weight σ / ((repPreimage K k hk i σ).card : ℝ) := by
  classical
  have hs_dim : s ∈ (repComplex K k hk).facesOfDim i := (mem_filter.mp hs).1
  have hs_rep : repUnion s = σ := (mem_filter.mp hs).2
  have hs_card : s.card = i + 1 := ((repComplex K k hk).mem_facesOfDim i).mp hs_dim |>.2
  have hσ_card : σ.card = k + i + 1 := ((K.mem_facesOfDim (k + i)).mp hσ).2
  have hki_le : k + i ≤ d := by
    have := K.card_le σ ((K.mem_facesOfDim (k + i)).mp hσ).1
    omega
  by_cases hkd : k = d
  · -- Degenerate case `k = d`: `i = 0` and `R̂ᵈ(K)` is 0-dimensional with `|R̂ᵈ(K)(0)| = |K(d)|`.
    have hi0 : i = 0 := by omega
    subst hkd; subst hi0
    have hs_eq : s = {σ} := mem_singleton.mp (repPreimage_zero_eq K le_rfl hσ ▸ hs)
    subst hs_eq
    have hσtop : σ ∈ K.topFaces := by
      rw [K.topFaces_eq_facesOfDim]
      simpa using hσ
    have hstop : ({σ} : Finset (Finset V)) ∈ (repComplex K k le_rfl).topFaces := by
      rw [(repComplex K k le_rfl).topFaces_eq_facesOfDim]
      simpa using hs_dim
    rw [card_repPreimage K le_rfl hσ]
    simp only [↓reduceIte, Nat.cast_one, div_one]
    rw [(repComplex K k le_rfl).weight_of_mem_topFaces hstop, K.weight_of_mem_topFaces hσtop]
    congr 1
    have hcard_eq : (repComplex K k le_rfl).topFaces.card = K.topFaces.card := by
      refine Finset.card_bij (fun t _ => repUnion t) ?_ ?_ ?_
      · intro t ht
        have ht0 : t ∈ (repComplex K k le_rfl).facesOfDim 0 := by
          rw [(repComplex K k le_rfl).topFaces_eq_facesOfDim] at ht
          simpa using ht
        obtain ⟨u, rfl⟩ :=
          Finset.card_eq_one.mp (((repComplex K k le_rfl).mem_facesOfDim 0).mp ht0).2
        rw [repUnion_singleton, K.topFaces_eq_facesOfDim]
        exact (mem_repComplex_dim0 K le_rfl).mp
          (((repComplex K k le_rfl).mem_facesOfDim 0).mp ht0).1
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ ∈ (repComplex K k le_rfl).facesOfDim 0 := by
          rw [(repComplex K k le_rfl).topFaces_eq_facesOfDim] at ht₁; simpa using ht₁
        have h2 : t₂ ∈ (repComplex K k le_rfl).facesOfDim 0 := by
          rw [(repComplex K k le_rfl).topFaces_eq_facesOfDim] at ht₂; simpa using ht₂
        obtain ⟨u₁, rfl⟩ :=
          Finset.card_eq_one.mp (((repComplex K k le_rfl).mem_facesOfDim 0).mp h1).2
        obtain ⟨u₂, rfl⟩ :=
          Finset.card_eq_one.mp (((repComplex K k le_rfl).mem_facesOfDim 0).mp h2).2
        simp only [repUnion_singleton] at heq
        rw [heq]
      · intro τ hτ
        rw [K.topFaces_eq_facesOfDim] at hτ
        refine ⟨{τ}, ?_, repUnion_singleton τ⟩
        rw [(repComplex K k le_rfl).topFaces_eq_facesOfDim]
        have h0 : ({τ} : Finset (Finset V)) ∈ (repComplex K k le_rfl).facesOfDim 0 :=
          ((repComplex K k le_rfl).mem_facesOfDim 0).mpr
            ⟨(mem_repComplex_dim0 K le_rfl).mpr hτ, card_singleton τ⟩
        simpa using h0
    rw [hcard_eq]
  · have hklt : k < d := by omega
    have htop_card := card_repComplex_topFaces K hklt
    have hKtop_ne : (K.topFaces.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.topFaces_card_pos.ne'
    have hck_ne : ((d + 1).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hcdki_ne : ((d - k + 1).choose (i + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hcd_ne : ((d + 1).choose (k + i + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hcki_ne : ((k + i + 1).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    by_cases hi0 : i = 0
    · -- Case `i = 0`: every top face `τ ⊇ σ` has `k + 1` representations containing `{σ}`.
      subst hi0
      have hs_eq : s = {σ} := mem_singleton.mp (repPreimage_zero_eq K hk hσ ▸ hs)
      subst hs_eq
      have hcount :
          ((repComplex K k hk).topFaces.filter (fun η => ({σ} : Finset (Finset V)) ⊆ η)).card =
            (k + 1) * (K.topFaces.filter (fun τ => σ ⊆ τ)).card := by
        have hpart :
            (repComplex K k hk).topFaces.filter (fun η => ({σ} : Finset (Finset V)) ⊆ η) =
              (K.topFaces.filter (fun τ => σ ⊆ τ)).biUnion
                (fun τ => (σ.powersetCard k).image (fun c => repOfCore c τ)) := by
          ext η
          simp only [mem_filter, mem_biUnion, mem_image, mem_powersetCard, singleton_subset_iff]
          constructor
          · rintro ⟨hηtop, hση⟩
            rw [(repComplex K k hk).topFaces_eq_facesOfDim] at hηtop
            have hηpos := (mem_repComplex_facesOfDim_of_pos K hk (by omega : 1 ≤ d - k)).mp hηtop
            obtain ⟨_, hverts, hrep, hcore_card⟩ := hηpos
            have hτtop : repUnion η ∈ K.topFaces := by
              rw [K.topFaces_eq_facesOfDim]
              have hkd : k + (d - k) = d := by omega
              rwa [hkd] at hrep
            refine ⟨repUnion η, ⟨hτtop, subset_repUnion_of_mem hση⟩, faceCore η,
              ⟨faceCore_subset_of_mem hση, hcore_card⟩, ?_⟩
            have hcard : ∀ v ∈ η, v.card = k + 1 :=
              fun v hv => ((K.mem_facesOfDim k).mp (hverts v hv)).2
            exact (eq_repOfCore_of_faceCore hcard hcore_card).1.symm
          · rintro ⟨τ, ⟨hτtop, hστ⟩, c, ⟨hcσ, hccard⟩, rfl⟩
            have hτ' : τ ∈ K.facesOfDim (k + (d - k)) := by
              have hkd : k + (d - k) = d := by omega
              rw [hkd, ← K.topFaces_eq_facesOfDim]
              exact hτtop
            have hmem := (repOfCore_mem_facesOfDim K hk (by omega : 1 ≤ d - k) hτ'
              (hcσ.trans hστ) hccard).1
            refine ⟨(repComplex K k hk).topFaces_eq_facesOfDim ▸ hmem, ?_⟩
            have hσdiff : (σ \ c).card = 1 := by
              rw [card_sdiff_of_subset hcσ, hσ_card, hccard]; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hσdiff
            have hxmem : x ∈ σ \ c := hx ▸ mem_singleton_self x
            obtain ⟨hxσ, hxc⟩ := mem_sdiff.mp hxmem
            have hσeq : insert x c = σ := by
              calc insert x c = {x} ∪ c := (singleton_union x c).symm
                _ = (σ \ c) ∪ c := by rw [hx]
                _ = σ := sdiff_union_of_subset hcσ
            exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hστ hxσ, hxc⟩, hσeq⟩
        rw [hpart, Finset.card_biUnion]
        · calc ∑ τ ∈ K.topFaces.filter (fun τ => σ ⊆ τ),
                ((σ.powersetCard k).image (fun c => repOfCore c τ)).card
              = ∑ _τ ∈ K.topFaces.filter (fun τ => σ ⊆ τ), (k + 1) := by
                refine Finset.sum_congr rfl fun τ hτ => ?_
                have hτtop := (mem_filter.mp hτ).1
                have hστ := (mem_filter.mp hτ).2
                have hτ' : τ ∈ K.facesOfDim (k + (d - k)) := by
                  have hkd : k + (d - k) = d := by omega
                  rw [hkd, ← K.topFaces_eq_facesOfDim]
                  exact hτtop
                rw [Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h =>
                  repOfCore_injective K (by omega : 1 ≤ d - k) hτ'
                    (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hc₁).1.trans hστ,
                      (mem_powersetCard.mp hc₁).2⟩)
                    (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hc₂).1.trans hστ,
                      (mem_powersetCard.mp hc₂).2⟩) h]
                rw [Finset.card_powersetCard, hσ_card, Nat.choose_succ_self_right]
            _ = (K.topFaces.filter (fun τ => σ ⊆ τ)).card * (k + 1) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ = (k + 1) * (K.topFaces.filter (fun τ => σ ⊆ τ)).card := mul_comm _ _
        · intro τ₁ hτ₁ τ₂ hτ₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro η hη₁ hη₂
          obtain ⟨c₁, hc₁, rfl⟩ := mem_image.mp hη₁
          obtain ⟨c₂, hc₂, hηeq⟩ := mem_image.mp hη₂
          have h1 : repUnion (repOfCore c₁ τ₁) = τ₁ :=
            repUnion_repOfCore ((mem_powersetCard.mp hc₁).1.trans (mem_filter.mp hτ₁).2)
              (Finset.card_pos.mp (by
                rw [card_sdiff_of_subset ((mem_powersetCard.mp hc₁).1.trans (mem_filter.mp hτ₁).2),
                  ((K.mem_topFaces).mp (mem_filter.mp hτ₁).1).2, (mem_powersetCard.mp hc₁).2]
                omega))
          have h2 : repUnion (repOfCore c₂ τ₂) = τ₂ :=
            repUnion_repOfCore ((mem_powersetCard.mp hc₂).1.trans (mem_filter.mp hτ₂).2)
              (Finset.card_pos.mp (by
                rw [card_sdiff_of_subset ((mem_powersetCard.mp hc₂).1.trans (mem_filter.mp hτ₂).2),
                  ((K.mem_topFaces).mp (mem_filter.mp hτ₂).1).2, (mem_powersetCard.mp hc₂).2]
                omega))
          exact hne (h1.symm.trans ((congrArg repUnion hηeq).symm.trans h2))
      rw [card_repPreimage K hk hσ]
      simp only [↓reduceIte, Nat.cast_one, div_one]
      rw [(repComplex K k hk).weight_eq_div, K.weight_eq_div, hcount, htop_card,
        card_singleton, hσ_card, Nat.cast_mul, Nat.cast_mul]
      have hbinom : ((d - k + 1).choose 1 : ℝ) * ((d + 1).choose k : ℝ) =
          ((k + 1 : ℕ) : ℝ) * ((d + 1).choose (k + 1) : ℝ) := by
        have h := choose_rep_weight_identity (d := d) (k := k) (i := 0) (by omega)
        simpa [Nat.choose_succ_self_right] using (by exact_mod_cast h :
          ((d - k + 1).choose 1 : ℝ) * ((d + 1).choose k : ℝ) =
            ((k + 1).choose k : ℝ) * ((d + 1).choose (k + 1) : ℝ))
      field_simp [hKtop_ne, hck_ne, hcdki_ne, hcd_ne]
      linear_combination - ((K.topFaces.filter (fun τ => σ ⊆ τ)).card : ℝ) * hbinom
    · -- Case `i ≥ 1`: bijection between top faces of `R̂ᵏ(K)` over `s` and `K(d)` over `σ`.
      have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
      obtain ⟨_, hverts, _, hcore_card⟩ := (mem_repComplex_facesOfDim_of_pos K hk hi).mp hs_dim
      have hcard_s : ∀ v ∈ s, v.card = k + 1 :=
        fun v hv => ((K.mem_facesOfDim k).mp (hverts v hv)).2
      have hcount :
          ((repComplex K k hk).topFaces.filter (fun η => s ⊆ η)).card =
            (K.topFaces.filter (fun τ => σ ⊆ τ)).card := by
        refine Finset.card_bij (fun η _ => repUnion η) ?_ ?_ ?_
        · intro η hη
          obtain ⟨hηtop, hsη⟩ := mem_filter.mp hη
          rw [(repComplex K k hk).topFaces_eq_facesOfDim] at hηtop
          obtain ⟨_, _, hrep, _⟩ :=
            (mem_repComplex_facesOfDim_of_pos K hk (by omega : 1 ≤ d - k)).mp hηtop
          have hτtop : repUnion η ∈ K.topFaces := by
            rw [K.topFaces_eq_facesOfDim]
            have hkd : k + (d - k) = d := by omega
            rwa [hkd] at hrep
          exact mem_filter.mpr ⟨hτtop, hs_rep ▸ Finset.biUnion_subset_biUnion_of_subset_left id hsη⟩
        · intro η₁ hη₁ η₂ hη₂ heq
          obtain ⟨hη₁top, hsη₁⟩ := mem_filter.mp hη₁
          obtain ⟨hη₂top, hsη₂⟩ := mem_filter.mp hη₂
          rw [(repComplex K k hk).topFaces_eq_facesOfDim] at hη₁top hη₂top
          obtain ⟨_, hverts₁, _, hcore₁⟩ :=
            (mem_repComplex_facesOfDim_of_pos K hk (by omega : 1 ≤ d - k)).mp hη₁top
          obtain ⟨_, hverts₂, _, hcore₂⟩ :=
            (mem_repComplex_facesOfDim_of_pos K hk (by omega : 1 ≤ d - k)).mp hη₂top
          have hcore_eq₁ : faceCore η₁ = faceCore s := by
            have hsub : faceCore η₁ ⊆ faceCore s := by
              intro x hx
              exact (mem_faceCore (Finset.card_pos.mp (by omega))).mpr
                fun v hv => faceCore_subset_of_mem (hsη₁ hv) hx
            exact Finset.eq_of_subset_of_card_le hsub (by omega)
          have hcore_eq₂ : faceCore η₂ = faceCore s := by
            have hsub : faceCore η₂ ⊆ faceCore s := by
              intro x hx
              exact (mem_faceCore (Finset.card_pos.mp (by omega))).mpr
                fun v hv => faceCore_subset_of_mem (hsη₂ hv) hx
            exact Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [(eq_repOfCore_of_faceCore
                (fun v hv => ((K.mem_facesOfDim k).mp (hverts₁ v hv)).2) hcore₁).1,
            (eq_repOfCore_of_faceCore
                (fun v hv => ((K.mem_facesOfDim k).mp (hverts₂ v hv)).2) hcore₂).1,
            hcore_eq₁, hcore_eq₂, heq]
        · intro τ hτ
          obtain ⟨hτtop, hστ⟩ := mem_filter.mp hτ
          have hτ' : τ ∈ K.facesOfDim (k + (d - k)) := by
            have hkd : k + (d - k) = d := by omega
            rw [hkd, ← K.topFaces_eq_facesOfDim]
            exact hτtop
          obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
          have hcσ : faceCore s ⊆ σ :=
            hs_rep ▸ (faceCore_subset_of_mem hv₀).trans (subset_repUnion_of_mem hv₀)
          have hmem := repOfCore_mem_facesOfDim K hk (by omega : 1 ≤ d - k) hτ'
            (hcσ.trans hστ) hcore_card
          refine ⟨repOfCore (faceCore s) τ,
            mem_filter.mpr ⟨(repComplex K k hk).topFaces_eq_facesOfDim ▸ hmem.1, ?_⟩, hmem.2.1⟩
          conv_lhs => rw [(eq_repOfCore_of_faceCore hcard_s hcore_card).1, hs_rep]
          exact Finset.image_subset_image (sdiff_subset_sdiff hστ Subset.rfl)
      rw [card_repPreimage K hk hσ]
      simp only [hi0, ↓reduceIte]
      rw [(repComplex K k hk).weight_eq_div, K.weight_eq_div, hcount, htop_card,
        hs_card, hσ_card, Nat.cast_mul]
      have hbinom : ((d - k + 1).choose (i + 1) : ℝ) * ((d + 1).choose k : ℝ) =
          ((k + i + 1).choose k : ℝ) * ((d + 1).choose (k + i + 1) : ℝ) := by
        exact_mod_cast choose_rep_weight_identity (d := d) (k := k) (i := i) (by omega)
      field_simp [hKtop_ne, hck_ne, hcdki_ne, hcd_ne, hcki_ne]
      linear_combination - ((K.topFaces.filter (fun τ => σ ⊆ τ)).card : ℝ) * hbinom

/-- Corollary (Section 3.1, `main.tex:1011-1013`): `‖R⁻¹(σ)‖_{R̂ᵏ(K)} = w_K(σ)`. -/
theorem faceNorm_repPreimage [DecidableEq V] (K : PureComplex V d) {k i : ℕ} (hk : k ≤ d)
    {σ : Finset V} (hσ : σ ∈ K.facesOfDim (k + i)) :
    (repComplex K k hk).faceNorm (repPreimage K k hk i σ) = K.weight σ := by
  rw [PureComplex.faceNorm_eq_sum]
  have hsum : ∑ s ∈ repPreimage K k hk i σ, (repComplex K k hk).weight s =
      ∑ _s ∈ repPreimage K k hk i σ, K.weight σ / ((repPreimage K k hk i σ).card : ℝ) :=
    Finset.sum_congr rfl fun s hs => weight_repComplex_eq K hk hσ hs
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < (repPreimage K k hk i σ).card := by
    rw [card_repPreimage K hk hσ]
    split_ifs
    · omega
    · exact Nat.choose_pos (by omega)
  have hne : ((repPreimage K k hk i σ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hne]

/-- Lemma `sampling-from-representation-complex` (Section 3.1, `main.tex:1024-1043`):
sampling `σ ∈ K(k + i)` with probability `w_K(σ)` and a core `c ∈ powersetCard k σ` uniformly at
random produces `rᶜ_σ` with exact probability `w_{R̂ᵏ(K)}(rᶜ_σ)`. -/
theorem sampling_repComplex_eq_weight [DecidableEq V] (K : PureComplex V d) {k i : ℕ}
    (hk : k ≤ d) (hi : 1 ≤ i) {σ c : Finset V} (hσ : σ ∈ K.facesOfDim (k + i))
    (hcσ : c ⊆ σ) (hccard : c.card = k) :
    K.weight σ * (1 / ((k + i + 1).choose k : ℝ)) =
      (repComplex K k hk).weight (repOfCore c σ) := by
  have hmem := repOfCore_mem_facesOfDim K hk hi hσ hcσ hccard
  have hpre : repOfCore c σ ∈ repPreimage K k hk i σ := mem_filter.mpr ⟨hmem.1, hmem.2.1⟩
  rw [weight_repComplex_eq K hk hσ hpre, card_repPreimage K hk hσ]
  simp only [show i ≠ 0 by omega, ↓reduceIte]
  ring

/-- Equivalence between the `1`-up agreement test distribution and sampling an edge of `R̂ᵏ(K)`
(Section 3.1 prose, `main.tex:1044-1048`): for `k + 1 ≤ d`, the `1`-up disagreement probability of
`F` equals the `R̂ᵏ(K)`-norm of the set of edges `{u, v}` where `F u` and `F v` disagree on
`u ∩ v`. -/
theorem oneUpDisagreementProb_eq_repComplex_faceNorm [DecidableEq V] (K : PureComplex V d)
    {k : ℕ} (hk : k + 1 ≤ d) (F : Assignment V) :
    oneUpDisagreementProb K k F =
      (repComplex K k (by omega)).faceNorm
        (((repComplex K k (by omega)).facesOfDim 1).filter
          (fun e => ∃ u ∈ e, ∃ v ∈ e, ∃ x ∈ u ∩ v, F u x ≠ F v x)) := by
  classical
  rw [oneUpDisagreementProb_eq, PureComplex.faceNorm_eq_sum]
  have hpart :
      ((repComplex K k (by omega)).facesOfDim 1).filter
          (fun e => ∃ u ∈ e, ∃ v ∈ e, ∃ x ∈ u ∩ v, F u x ≠ F v x) =
        (K.facesOfDim (k + 1)).biUnion (fun η =>
          ((η.powersetCard (k + 1)).powersetCard 2).filter
            (fun p => ∃ σ₁ ∈ p, ∃ σ₂ ∈ p, ∃ x ∈ σ₁ ∩ σ₂, F σ₁ x ≠ F σ₂ x)) := by
    ext e
    simp only [mem_filter, mem_biUnion, mem_powersetCard]
    constructor
    · rintro ⟨he, hdis⟩
      obtain ⟨hecard, hverts, hrep, hcore⟩ :=
        (mem_repComplex_facesOfDim_of_pos K (by omega : k ≤ d) le_rfl).mp he
      refine ⟨repUnion e, hrep, ⟨?_, hecard⟩, hdis⟩
      intro u hu
      exact mem_powersetCard.mpr
        ⟨subset_repUnion_of_mem hu, ((K.mem_facesOfDim k).mp (hverts u hu)).2⟩
    · rintro ⟨η, hη, ⟨he_sub, hecard⟩, hdis⟩
      refine ⟨?_, hdis⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hecard
      have huη : u ⊆ η ∧ u.card = k + 1 := mem_powersetCard.mp (he_sub (mem_insert_self u {v}))
      have hvη : v ⊆ η ∧ v.card = k + 1 :=
        mem_powersetCard.mp (he_sub (mem_insert_of_mem (mem_singleton_self v)))
      have hηK := ((K.mem_facesOfDim (k + 1)).mp hη).1
      have hηcard := ((K.mem_facesOfDim (k + 1)).mp hη).2
      have hunion_sub : u ∪ v ⊆ η := union_subset huη.1 hvη.1
      have hunion_gt : k + 1 < (u ∪ v).card := by
        have hss : u ⊂ u ∪ v := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq => by
          have hvsub : v ⊆ u := subset_union_right.trans heq.symm.subset
          exact huv (Finset.eq_of_subset_of_card_le hvsub (by omega)).symm⟩
        have := Finset.card_lt_card hss
        omega
      have hunion_eq : u ∪ v = η := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
      have hinter_card : (u ∩ v).card = k := by
        have h := Finset.card_union_add_card_inter u v
        rw [hunion_eq, hηcard, huη.2, hvη.2] at h
        omega
      refine (mem_repComplex_edges_iff K (by omega) huv).mpr ⟨?_, ?_, hunion_eq ▸ hη, hinter_card⟩
      · exact (K.mem_facesOfDim k).mpr
          ⟨(K.toComplex.isRelLowerSet_faces hηK).2 huη.1 (Finset.card_pos.mp (by omega)), huη.2⟩
      · exact (K.mem_facesOfDim k).mpr
          ⟨(K.toComplex.isRelLowerSet_faces hηK).2 hvη.1 (Finset.card_pos.mp (by omega)), hvη.2⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun η hη => ?_
    have hηcard : η.card = k + 2 := ((K.mem_facesOfDim (k + 1)).mp hη).2
    have hsum :
        ∑ p ∈ ((η.powersetCard (k + 1)).powersetCard 2).filter
            (fun p => ∃ σ₁ ∈ p, ∃ σ₂ ∈ p, ∃ x ∈ σ₁ ∩ σ₂, F σ₁ x ≠ F σ₂ x),
            (repComplex K k (by omega)).weight p =
          ∑ _p ∈ ((η.powersetCard (k + 1)).powersetCard 2).filter
            (fun p => ∃ σ₁ ∈ p, ∃ σ₂ ∈ p, ∃ x ∈ σ₁ ∩ σ₂, F σ₁ x ≠ F σ₂ x),
            K.weight η / ((k + 2).choose 2 : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_sub := (mem_powersetCard.mp (mem_filter.mp hp).1).1
      have hp_card := (mem_powersetCard.mp (mem_filter.mp hp).1).2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp_card
      have huη := mem_powersetCard.mp (hp_sub (mem_insert_self u {v}))
      have hvη := mem_powersetCard.mp (hp_sub (mem_insert_of_mem (mem_singleton_self v)))
      have hunion_eq : u ∪ v = η := by
        have hss : u ⊂ u ∪ v := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq => by
          have hvsub : v ⊆ u := subset_union_right.trans heq.symm.subset
          exact huv (Finset.eq_of_subset_of_card_le hvsub (by omega)).symm⟩
        have := Finset.card_lt_card hss
        exact Finset.eq_of_subset_of_card_le (union_subset huη.1 hvη.1) (by omega)
      have hinter_card : (u ∩ v).card = k := by
        have h := Finset.card_union_add_card_inter u v
        rw [hunion_eq, hηcard, huη.2, hvη.2] at h; omega
      have hηK := ((K.mem_facesOfDim (k + 1)).mp hη).1
      have hpre : ({u, v} : Finset (Finset V)) ∈ repPreimage K k (by omega) 1 η := by
        refine mem_filter.mpr ⟨(mem_repComplex_edges_iff K (by omega) huv).mpr ⟨?_, ?_,
          hunion_eq ▸ hη, hinter_card⟩, by simp [hunion_eq]⟩
        · exact (K.mem_facesOfDim k).mpr
            ⟨(K.toComplex.isRelLowerSet_faces hηK).2 huη.1 (Finset.card_pos.mp (by omega)), huη.2⟩
        · exact (K.mem_facesOfDim k).mpr
            ⟨(K.toComplex.isRelLowerSet_faces hηK).2 hvη.1 (Finset.card_pos.mp (by omega)), hvη.2⟩
      rw [weight_repComplex_eq K (by omega) hη hpre, card_repPreimage K (by omega) hη]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have hch : (k + 2).choose k = (k + 2).choose 2 := by
        simpa using Nat.choose_symm (by omega : 2 ≤ k + 2)
      have hk11 : k + 1 + 1 = k + 2 := by omega
      rw [hk11, hch]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro η₁ hη₁ η₂ hη₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := mem_powersetCard.mp (mem_filter.mp hp₁).1
    have h2 := mem_powersetCard.mp (mem_filter.mp hp₂).1
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h1.2
    have hu1 := mem_powersetCard.mp (h1.1 (mem_insert_self u {v}))
    have hv1 := mem_powersetCard.mp (h1.1 (mem_insert_of_mem (mem_singleton_self v)))
    have hu2 := mem_powersetCard.mp (h2.1 (mem_insert_self u {v}))
    have hv2 := mem_powersetCard.mp (h2.1 (mem_insert_of_mem (mem_singleton_self v)))
    have hss : u ⊂ u ∪ v := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq => by
      have hvsub : v ⊆ u := subset_union_right.trans heq.symm.subset
      exact huv (Finset.eq_of_subset_of_card_le hvsub (by omega)).symm⟩
    have hlt := Finset.card_lt_card hss
    have hcard1 := ((K.mem_facesOfDim (k + 1)).mp hη₁).2
    have hcard2 := ((K.mem_facesOfDim (k + 1)).mp hη₂).2
    have heq1 : u ∪ v = η₁ := Finset.eq_of_subset_of_card_le (union_subset hu1.1 hv1.1) (by omega)
    have heq2 : u ∪ v = η₂ := Finset.eq_of_subset_of_card_le (union_subset hu2.1 hv2.1) (by omega)
    exact hne (heq1.symm.trans heq2)

end Papers.arxiv_2210_15714

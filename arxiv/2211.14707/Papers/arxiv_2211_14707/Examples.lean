module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaorong He, Zhongqiang Yang, Dongsheng
   Zhao, "Quasiexact posets and the moderate meet-continuity", arXiv:2211.14707v2,
   https://arxiv.org/abs/2211.14707, DOI: https://doi.org/10.46298/entics.10383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14707.JohnstoneExample
public import Papers.arxiv_2211_14707.Quasiexact

/-!
# Separating Examples for Quasiexact Posets and the WWB Topology

This module formalizes Examples 3.15 and 4.5 of Zhaorong He, Zhongqiang Yang, and Dongsheng
Zhao, *Quasiexact posets and
the moderate meet-continuity* (ENTICS, 2023), on `WithTop (ℕ ⊕ ℕ)`, and re-exports
`JohnstoneExample`, under standard Lean axioms. (Example 3.14 on `FourPointChainPoset` lives in
`Papers.arxiv_2211_14707.FourPointChainExample`.)

## Main declarations

- `WithTop (ℕ ⊕ ℕ)` examples: proved to be a quasicontinuous, quasiexact, weakly increasing dcpo
  (`example_3_15_isDirectedComplete`, `example_3_15_isQuasicontinuous`,
  `example_3_15_isQuasiexact`, `example_3_15_isWeaklyIncreasing`) that is neither exact nor a weak
  domain (`example_3_15_not_isExact`, `example_3_15_not_isWeakDomain`), with
  $\dda_w \top = \varnothing$ (`example_3_15_weakWayBelowIio_top`), complete finite
  `SetWayBelow` and `WeakWayBelowSet` characterizations (`example_3_15_setWayBelow_inl`,
  `example_3_15_setWayBelow_inr`, `example_3_15_setWayBelow_top`,
  `example_3_15_weakWayBelowSet_inl`, `example_3_15_weakWayBelowSet_inr`,
  `example_3_15_weakWayBelowSet_top`), and failing to admit the weak way-below topology
  (`example_4_5_not_hasWWBTopology`) since `Order.weakWayBelowIoi (⊤ : WithTop (ℕ ⊕ ℕ)) = ∅`.
- Re-exports `Papers.arxiv_2211_14707.JohnstoneExample` (`JohnstonePoset` and Example 3.16).

## Source correspondence

- Section 3:
  - `\label{quasiexact dcpo, not weak domain}` (Example 3.15):
    `example_3_15_isDirectedComplete`, `example_3_15_filtered_top`,
    `example_3_15_isQuasicontinuous`, `example_3_15_isQuasiexact`,
    `example_3_15_isWeaklyIncreasing`, `example_3_15_weakWayBelowIio_top`,
    `example_3_15_not_isExact`, `example_3_15_not_isWeakDomain`,
    `example_3_15_setWayBelow_inl`, `example_3_15_setWayBelow_inr`,
    `example_3_15_setWayBelow_top`, `example_3_15_weakWayBelowSet_inl`,
    `example_3_15_weakWayBelowSet_inr`, `example_3_15_weakWayBelowSet_top`
  - `\label{Johnstone space}` (Example 3.16): re-exported from
    `Papers.arxiv_2211_14707.JohnstoneExample`
- Section 4:
  - `\label{Example-4.3}` (Example 4.5):
    `example_4_5_weakWayBelowIoi_inl`, `example_4_5_weakWayBelowIoi_inr`,
    `example_4_5_weakWayBelowIoi_top`, `example_4_5_not_hasWWBTopology`
-/

public section

namespace Papers.arxiv_2211_14707

open Set Order Topology PaperLib PaperLib.Order

/-! ### Non-exact quasicontinuous dcpo without the WWB topology -/

section WithTopNatSumNat

private def inlTop (n : ℕ) : WithTop (ℕ ⊕ ℕ) :=
  ((Sum.inl n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))

private def inrTop (n : ℕ) : WithTop (ℕ ⊕ ℕ) :=
  ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))

private lemma inlTop_le_inlTop_iff {m n : ℕ} : inlTop m ≤ inlTop n ↔ m ≤ n := by
  simp [inlTop]

private lemma inrTop_le_inrTop_iff {m n : ℕ} : inrTop m ≤ inrTop n ↔ m ≤ n := by
  simp [inrTop]

private lemma not_inlTop_le_inrTop {m n : ℕ} : ¬ (inlTop m ≤ inrTop n) := by
  simp [inlTop, inrTop]

private lemma not_inrTop_le_inlTop {m n : ℕ} : ¬ (inrTop m ≤ inlTop n) := by
  simp [inlTop, inrTop]

private lemma directedOn_range_inlTop :
    DirectedOn (· ≤ ·) (Set.range inlTop) := by
  rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
  exact ⟨inlTop (max m₁ m₂), ⟨max m₁ m₂, rfl⟩,
    inlTop_le_inlTop_iff.mpr (le_max_left _ _), inlTop_le_inlTop_iff.mpr (le_max_right _ _)⟩

private lemma directedOn_range_inrTop :
    DirectedOn (· ≤ ·) (Set.range inrTop) := by
  rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
  exact ⟨inrTop (max n₁ n₂), ⟨max n₁ n₂, rfl⟩,
    inrTop_le_inrTop_iff.mpr (le_max_left _ _), inrTop_le_inrTop_iff.mpr (le_max_right _ _)⟩

private lemma isLUB_range_inlTop :
    IsLUB (Set.range inlTop) (⊤ : WithTop (ℕ ⊕ ℕ)) := by
  refine ⟨by rintro _ ⟨m, rfl⟩; exact le_top, fun u hu ↦ ?_⟩
  cases u with
  | top => exact le_rfl
  | coe s =>
    rcases s with k | r
    · exact False.elim ((Nat.lt_succ_self k).not_ge (inlTop_le_inlTop_iff.mp (hu ⟨k + 1, rfl⟩)))
    · exact False.elim (not_inlTop_le_inrTop (hu ⟨0, rfl⟩))

private lemma isLUB_range_inrTop :
    IsLUB (Set.range inrTop) (⊤ : WithTop (ℕ ⊕ ℕ)) := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact le_top, fun u hu ↦ ?_⟩
  cases u with
  | top => exact le_rfl
  | coe s =>
    rcases s with k | r
    · exact False.elim (not_inrTop_le_inlTop (hu ⟨0, rfl⟩))
    · exact False.elim ((Nat.lt_succ_self r).not_ge (inrTop_le_inrTop_iff.mp (hu ⟨r + 1, rfl⟩)))

/-- `WithTop (ℕ ⊕ ℕ)` is a directed-complete partial order. -/
theorem example_3_15_isDirectedComplete :
    Order.IsDirectedComplete (WithTop (ℕ ⊕ ℕ)) where
  exists_isLUB D hDne hDdir := by
    classical
    by_cases htop : (⊤ : WithTop (ℕ ⊕ ℕ)) ∈ D
    · exact ⟨⊤, fun _ _ ↦ le_top, fun _ hu ↦ hu htop⟩
    by_cases hleft : ∃ m : ℕ, inlTop m ∈ D
    · have h_no_right : ∀ n : ℕ, inrTop n ∉ D := fun n hn ↦ by
        obtain ⟨m, hm⟩ := hleft
        obtain ⟨z, hzD, hmz, hnz⟩ := hDdir _ hm _ hn
        cases z with
        | top => exact htop hzD
        | coe s =>
          rcases s with k | k
          · exact not_inrTop_le_inlTop hnz
          · exact not_inlTop_le_inrTop hmz
      by_cases hbdd : ∃ N : ℕ, ∀ m : ℕ, inlTop m ∈ D → m ≤ N
      · obtain ⟨N, hN⟩ := hbdd
        let S : Set ℕ := {m : ℕ | inlTop m ∈ D}
        have hSfin : S.Finite := (Set.finite_le_nat N).subset hN
        let m₀ := hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hleft)
        have hm₀D : inlTop m₀ ∈ D := hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
        refine ⟨inlTop m₀, fun x hxD ↦ ?_, fun _ hu ↦ hu hm₀D⟩
        cases x with
        | top => exact False.elim (htop hxD)
        | coe s =>
          rcases s with m | n
          · exact inlTop_le_inlTop_iff.mpr (Finset.le_max' _ _ (hSfin.mem_toFinset.mpr hxD))
          · exact False.elim (h_no_right n hxD)
      · push Not at hbdd
        refine ⟨⊤, fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
        cases u with
        | top => exact le_rfl
        | coe s =>
          rcases s with n | m
          · obtain ⟨k, hkD, hnk⟩ := hbdd n
            exact False.elim (hnk.not_ge (inlTop_le_inlTop_iff.mp (hu hkD)))
          · obtain ⟨k, hkD⟩ := hleft; exact False.elim (not_inlTop_le_inrTop (hu hkD))
    · by_cases hbdd : ∃ N : ℕ, ∀ n : ℕ, inrTop n ∈ D → n ≤ N
      · obtain ⟨N, hN⟩ := hbdd
        let S : Set ℕ := {n : ℕ | inrTop n ∈ D}
        have hSne : S.Nonempty := by
          obtain ⟨d, hdD⟩ := hDne
          cases d with
          | top => exact False.elim (htop hdD)
          | coe s =>
            cases s with
            | inl m => exact False.elim (hleft ⟨m, hdD⟩)
            | inr n => exact ⟨n, hdD⟩
        have hSfin : S.Finite := (Set.finite_le_nat N).subset hN
        let n₀ := hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hSne)
        have hn₀D : inrTop n₀ ∈ D := hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
        refine ⟨inrTop n₀, fun x hxD ↦ ?_, fun _ hu ↦ hu hn₀D⟩
        cases x with
        | top => exact False.elim (htop hxD)
        | coe s =>
          rcases s with m | n
          · exact False.elim (hleft ⟨m, hxD⟩)
          · exact inrTop_le_inrTop_iff.mpr (Finset.le_max' _ _ (hSfin.mem_toFinset.mpr hxD))
      · push Not at hbdd
        refine ⟨⊤, fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
        cases u with
        | top => exact le_rfl
        | coe s =>
          rcases s with m | n
          · obtain ⟨k, hkD, _⟩ := hbdd 0; exact False.elim (not_inrTop_le_inlTop (hu hkD))
          · obtain ⟨k, hkD, hnk⟩ := hbdd n
            exact False.elim (hnk.not_ge (inrTop_le_inrTop_iff.mp (hu hkD)))

private lemma setWayBelow_pair_top (m n : ℕ) :
    Order.SetWayBelow ({inlTop m, inrTop n} : Set (WithTop (ℕ ⊕ ℕ))) {⊤} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  have hutop : u = ⊤ := le_antisymm le_top hgu
  subst hutop
  by_contra! hmiss
  have htop : (⊤ : WithTop (ℕ ⊕ ℕ)) ∉ D := fun ht ↦
    hmiss ⊤ ht (mem_upperClosure.mpr ⟨inlTop m, Or.inl rfl, le_top⟩)
  have hleft_bdd : ∀ k, inlTop k ∈ D → k < m := by
    intro k hk
    by_contra hkm
    exact hmiss (inlTop k) hk
      (mem_upperClosure.mpr ⟨inlTop m, Or.inl rfl, inlTop_le_inlTop_iff.mpr (not_lt.mp hkm)⟩)
  have hright_bdd : ∀ r, inrTop r ∈ D → r < n := by
    intro r hr
    by_contra hrn
    exact hmiss (inrTop r) hr
      (mem_upperClosure.mpr ⟨inrTop n, Or.inr rfl, inrTop_le_inrTop_iff.mpr (not_lt.mp hrn)⟩)
  by_cases hleft : ∃ k, inlTop k ∈ D
  · obtain ⟨k₀, hk₀⟩ := hleft
    have h_no_right : ∀ r, inrTop r ∉ D := fun r hr ↦ by
      obtain ⟨z, hzD, hkz, hrz⟩ := hDdir _ hk₀ _ hr
      cases z with
      | top => exact htop hzD
      | coe s =>
        rcases s with j | j
        · exact not_inrTop_le_inlTop hrz
        · exact not_inlTop_le_inrTop hkz
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      have := hleft_bdd k₀ hk₀; omega
    have hle : (⊤ : WithTop (ℕ ⊕ ℕ)) ≤ inlTop (m - 1) := hDlub.2 fun d hdD ↦ by
      cases d with
      | top => exact False.elim (htop hdD)
      | coe s =>
        rcases s with k | r
        · exact inlTop_le_inlTop_iff.mpr (Nat.le_sub_one_of_lt (hleft_bdd k hdD))
        · exact False.elim (h_no_right r hdD)
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  · by_cases hright : ∃ r, inrTop r ∈ D
    · obtain ⟨r₀, hr₀⟩ := hright
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        have := hright_bdd r₀ hr₀; omega
      have hle : (⊤ : WithTop (ℕ ⊕ ℕ)) ≤ inrTop (n - 1) := hDlub.2 fun d hdD ↦ by
        cases d with
        | top => exact False.elim (htop hdD)
        | coe s =>
          rcases s with k | r
          · exact False.elim (hleft ⟨k, hdD⟩)
          · exact inrTop_le_inrTop_iff.mpr (Nat.le_sub_one_of_lt (hright_bdd r hdD))
      exact WithTop.coe_ne_top (top_le_iff.mp hle)
    · obtain ⟨d, hdD⟩ := hDne
      cases d with
      | top => exact htop hdD
      | coe s =>
        rcases s with k | r
        · exact hleft ⟨k, hdD⟩
        · exact hright ⟨r, hdD⟩

private lemma mem_of_isLUB_inlTop {D : Set (WithTop (ℕ ⊕ ℕ))} (hDne : D.Nonempty)
    {m : ℕ} (hDlub : IsLUB D (inlTop m)) : inlTop m ∈ D := by
  by_contra hm
  have hle : inlTop m ≤ inlTop (m - 1) := hDlub.2 fun d hdD ↦ by
    have hd_le := hDlub.1 hdD
    cases d with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hd_le))
    | coe t =>
      rcases t with j | j
      · have hjm : j < m := lt_of_le_of_ne (inlTop_le_inlTop_iff.mp hd_le) (fun h ↦ hm (h ▸ hdD))
        exact inlTop_le_inlTop_iff.mpr (Nat.le_sub_one_of_lt hjm)
      · exact False.elim (not_inrTop_le_inlTop hd_le)
  obtain ⟨d, hdD⟩ := hDne
  have hd_le := hDlub.1 hdD
  cases d with
  | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hd_le))
  | coe t =>
    rcases t with j | j
    · have hjm : j < m := lt_of_le_of_ne (inlTop_le_inlTop_iff.mp hd_le) (fun h ↦ hm (h ▸ hdD))
      have hle' : m ≤ m - 1 := inlTop_le_inlTop_iff.mp hle
      omega
    · exact False.elim (not_inrTop_le_inlTop hd_le)

private lemma mem_of_isLUB_inrTop {D : Set (WithTop (ℕ ⊕ ℕ))} (hDne : D.Nonempty)
    {n : ℕ} (hDlub : IsLUB D (inrTop n)) : inrTop n ∈ D := by
  by_contra hn
  have hle : inrTop n ≤ inrTop (n - 1) := hDlub.2 fun d hdD ↦ by
    have hd_le := hDlub.1 hdD
    cases d with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hd_le))
    | coe t =>
      rcases t with j | j
      · exact False.elim (not_inlTop_le_inrTop hd_le)
      · have hjn : j < n := lt_of_le_of_ne (inrTop_le_inrTop_iff.mp hd_le) (fun h ↦ hn (h ▸ hdD))
        exact inrTop_le_inrTop_iff.mpr (Nat.le_sub_one_of_lt hjn)
  obtain ⟨d, hdD⟩ := hDne
  have hd_le := hDlub.1 hdD
  cases d with
  | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hd_le))
  | coe t =>
    rcases t with j | j
    · exact False.elim (not_inlTop_le_inrTop hd_le)
    · have hjn : j < n := lt_of_le_of_ne (inrTop_le_inrTop_iff.mp hd_le) (fun h ↦ hn (h ▸ hdD))
      have hle' : n ≤ n - 1 := inrTop_le_inrTop_iff.mp hle
      omega

private lemma setWayBelow_pair_inl (m n : ℕ) :
    Order.SetWayBelow ({inlTop m, inrTop n} : Set (WithTop (ℕ ⊕ ℕ))) {inlTop m} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  cases u with
  | top => exact setWayBelow_pair_top m n ⊤ hDne hDdir hDlub ⟨⊤, rfl, le_rfl⟩
  | coe s =>
    rcases s with k | r
    · exact ⟨inlTop k, mem_of_isLUB_inlTop hDne hDlub,
        mem_upperClosure.mpr ⟨inlTop m, Or.inl rfl, hgu⟩⟩
    · exact False.elim (not_inlTop_le_inrTop hgu)

private lemma setWayBelow_pair_inr (m n : ℕ) :
    Order.SetWayBelow ({inlTop m, inrTop n} : Set (WithTop (ℕ ⊕ ℕ))) {inrTop n} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  cases u with
  | top => exact setWayBelow_pair_top m n ⊤ hDne hDdir hDlub ⟨⊤, rfl, le_rfl⟩
  | coe s =>
    rcases s with k | r
    · exact False.elim (not_inrTop_le_inlTop hgu)
    · exact ⟨inrTop r, mem_of_isLUB_inrTop hDne hDlub,
        mem_upperClosure.mpr ⟨inrTop n, Or.inr rfl, hgu⟩⟩

private lemma pair_subset_upperClosure_inter (m₁ n₁ m₂ n₂ : ℕ) :
    ({inlTop (max m₁ m₂), inrTop (max n₁ n₂)} : Set (WithTop (ℕ ⊕ ℕ))) ⊆
      (upperClosure ({inlTop m₁, inrTop n₁} : Set (WithTop (ℕ ⊕ ℕ))) : Set _) ∩
        (upperClosure ({inlTop m₂, inrTop n₂} : Set (WithTop (ℕ ⊕ ℕ))) : Set _) := by
  rintro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact ⟨mem_upperClosure.mpr ⟨inlTop m₁, Or.inl rfl, inlTop_le_inlTop_iff.mpr (le_max_left _ _)⟩,
      mem_upperClosure.mpr ⟨inlTop m₂, Or.inl rfl, inlTop_le_inlTop_iff.mpr (le_max_right _ _)⟩⟩
  · exact ⟨mem_upperClosure.mpr ⟨inrTop n₁, Or.inr rfl, inrTop_le_inrTop_iff.mpr (le_max_left _ _)⟩,
      mem_upperClosure.mpr ⟨inrTop n₂, Or.inr rfl, inrTop_le_inrTop_iff.mpr (le_max_right _ _)⟩⟩

/-- The family of pairs `{{(Sum.inl m : WithTop (ℕ ⊕ ℕ)), (Sum.inr n : WithTop (ℕ ⊕ ℕ))} | m n}`
is a nonempty downward-directed subfamily of `finWeakWayBelow (⊤ : WithTop (ℕ ⊕ ℕ))` whose upper
closures intersect to `Set.Ici ⊤`. -/
theorem example_3_15_filtered_top :
    let ℱ : Set (Set (WithTop (ℕ ⊕ ℕ))) :=
      {F : Set (WithTop (ℕ ⊕ ℕ)) |
        ∃ m n : ℕ, F = {((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ)),
          ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))}}
    ℱ.Nonempty ∧
      ℱ ⊆ finWeakWayBelow (⊤ : WithTop (ℕ ⊕ ℕ)) ∧
      (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
        F₃ ⊆ (upperClosure F₁ : Set (WithTop (ℕ ⊕ ℕ))) ∩
          (upperClosure F₂ : Set (WithTop (ℕ ⊕ ℕ)))) ∧
      (⋂ F ∈ ℱ, (upperClosure F : Set (WithTop (ℕ ⊕ ℕ)))) =
        Set.Ici (⊤ : WithTop (ℕ ⊕ ℕ)) := by
  dsimp only
  refine ⟨⟨{inlTop 0, inrTop 0}, 0, 0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨m, n, rfl⟩
    exact ⟨(finite_singleton _).insert _, WeakWayBelowSet.of_setWayBelow (setWayBelow_pair_top m n)⟩
  · rintro _ ⟨m₁, n₁, rfl⟩ _ ⟨m₂, n₂, rfl⟩
    exact ⟨{inlTop (max m₁ m₂), inrTop (max n₁ n₂)}, ⟨max m₁ m₂, max n₁ n₂, rfl⟩,
      pair_subset_upperClosure_inter m₁ n₁ m₂ n₂⟩
  · refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · simp only [mem_iInter] at hz
      cases z with
      | top => exact mem_Ici.mpr le_rfl
      | coe s =>
        rcases s with k | r
        · obtain ⟨g, hg, hgk⟩ :=
            mem_upperClosure.mp (hz {inlTop (k + 1), inrTop 0} ⟨k + 1, 0, rfl⟩)
          rcases hg with rfl | hgt
          · exact False.elim ((Nat.lt_succ_self k).not_ge (inlTop_le_inlTop_iff.mp hgk))
          · rw [mem_singleton_iff] at hgt; subst hgt
            exact False.elim (not_inrTop_le_inlTop hgk)
        · obtain ⟨g, hg, hgr⟩ :=
            mem_upperClosure.mp (hz {inlTop 0, inrTop (r + 1)} ⟨0, r + 1, rfl⟩)
          rcases hg with rfl | hgt
          · exact False.elim (not_inlTop_le_inrTop hgr)
          · rw [mem_singleton_iff] at hgt; subst hgt
            exact False.elim ((Nat.lt_succ_self r).not_ge (inrTop_le_inrTop_iff.mp hgr))
    · rw [mem_Ici, top_le_iff] at hz; subst hz
      simp only [mem_iInter]
      rintro _ ⟨m, n, rfl⟩
      exact mem_upperClosure.mpr ⟨inlTop m, Or.inl rfl, le_top⟩

/-- `WithTop (ℕ ⊕ ℕ)` is a quasicontinuous domain. -/
theorem example_3_15_isQuasicontinuous :
    Order.IsQuasicontinuous (WithTop (ℕ ⊕ ℕ)) where
  exists_filtered_finite x := by
    cases x with
    | top =>
      let ℱ : Set (Set (WithTop (ℕ ⊕ ℕ))) :=
        {F : Set (WithTop (ℕ ⊕ ℕ)) |
          ∃ m n : ℕ, F = {((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ)),
            ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))}}
      obtain ⟨hℱne, _, hℱfilt, hℱinter⟩ := example_3_15_filtered_top
      refine ⟨ℱ, hℱne, ?_, hℱfilt, hℱinter.subset⟩
      rintro _ ⟨m, n, rfl⟩
      exact ⟨⟨inlTop m, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_top m n⟩
    | coe s =>
      rcases s with m | n
      · let ℱ : Set (Set (WithTop (ℕ ⊕ ℕ))) := Set.range fun n : ℕ ↦ {inlTop m, inrTop n}
        refine ⟨ℱ, ⟨{inlTop m, inrTop 0}, 0, rfl⟩, ?_, ?_, ?_⟩
        · rintro _ ⟨n, rfl⟩
          exact ⟨⟨inlTop m, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_inl m n⟩
        · rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
          refine ⟨{inlTop m, inrTop (max n₁ n₂)}, ⟨max n₁ n₂, rfl⟩, ?_⟩
          simpa only [Nat.max_self] using pair_subset_upperClosure_inter m n₁ m n₂
        · intro z hz
          simp only [mem_iInter, ℱ, forall_mem_range] at hz
          cases z with
          | top => exact mem_Ici.mpr le_top
          | coe t =>
            rcases t with k | r
            · obtain ⟨g, hg, hgk⟩ := mem_upperClosure.mp (hz 0)
              rcases hg with rfl | hgt
              · exact hgk
              · rw [mem_singleton_iff] at hgt; subst hgt
                exact False.elim (not_inrTop_le_inlTop hgk)
            · obtain ⟨g, hg, hgr⟩ := mem_upperClosure.mp (hz (r + 1))
              rcases hg with rfl | hgt
              · exact False.elim (not_inlTop_le_inrTop hgr)
              · rw [mem_singleton_iff] at hgt; subst hgt
                exact False.elim ((Nat.lt_succ_self r).not_ge (inrTop_le_inrTop_iff.mp hgr))
      · let ℱ : Set (Set (WithTop (ℕ ⊕ ℕ))) := Set.range fun m : ℕ ↦ {inlTop m, inrTop n}
        refine ⟨ℱ, ⟨{inlTop 0, inrTop n}, 0, rfl⟩, ?_, ?_, ?_⟩
        · rintro _ ⟨m, rfl⟩
          exact ⟨⟨inlTop m, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_inr m n⟩
        · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
          refine ⟨{inlTop (max m₁ m₂), inrTop n}, ⟨max m₁ m₂, rfl⟩, ?_⟩
          simpa only [Nat.max_self] using pair_subset_upperClosure_inter m₁ n m₂ n
        · intro z hz
          simp only [mem_iInter, ℱ, forall_mem_range] at hz
          cases z with
          | top => exact mem_Ici.mpr le_top
          | coe t =>
            rcases t with k | r
            · obtain ⟨g, hg, hgk⟩ := mem_upperClosure.mp (hz (k + 1))
              rcases hg with rfl | hgt
              · exact False.elim ((Nat.lt_succ_self k).not_ge (inlTop_le_inlTop_iff.mp hgk))
              · rw [mem_singleton_iff] at hgt; subst hgt
                exact False.elim (not_inrTop_le_inlTop hgk)
            · obtain ⟨g, hg, hgr⟩ := mem_upperClosure.mp (hz 0)
              rcases hg with rfl | hgt
              · exact False.elim (not_inlTop_le_inrTop hgr)
              · rw [mem_singleton_iff] at hgt; subst hgt
                exact hgr

/-- `WithTop (ℕ ⊕ ℕ)` is quasiexact. -/
theorem example_3_15_isQuasiexact :
    IsQuasiexact (WithTop (ℕ ⊕ ℕ)) :=
  let _ : Order.IsQuasicontinuous (WithTop (ℕ ⊕ ℕ)) := example_3_15_isQuasicontinuous
  IsQuasiexact.of_isQuasicontinuous (WithTop (ℕ ⊕ ℕ))

private lemma weakWayBelow_self_coe_nat_sum_nat (s : ℕ ⊕ ℕ) :
    Order.WeakWayBelow (s : WithTop (ℕ ⊕ ℕ)) (s : WithTop (ℕ ⊕ ℕ)) := by
  intro D hDne _ hDlub
  rcases s with m | n
  · exact ⟨inlTop m, mem_of_isLUB_inlTop hDne hDlub, le_rfl⟩
  · exact ⟨inrTop n, mem_of_isLUB_inrTop hDne hDlub, le_rfl⟩

/-- The weak way-below relation on `WithTop (ℕ ⊕ ℕ)` is weakly increasing. -/
theorem example_3_15_isWeaklyIncreasing :
    Order.IsWeaklyIncreasing (WithTop (ℕ ⊕ ℕ)) where
  weakWayBelow_of_le_of_weakWayBelow x y z u hxy hyz hzu := by
    cases u with
    | top =>
      have hz_mem : z ∈ Order.weakWayBelowIio (⊤ : WithTop (ℕ ⊕ ℕ)) := hzu
      rw [Order.weakWayBelowIio_top_withTop_nat_sum_nat] at hz_mem
      exact False.elim hz_mem
    | coe s =>
      have hzs : z ≤ (s : WithTop (ℕ ⊕ ℕ)) := hzu.le
      cases z with
      | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hzs))
      | coe t =>
        exact (weakWayBelow_self_coe_nat_sum_nat t).mono_left (hxy.le.trans hyz)

/-- In `WithTop (ℕ ⊕ ℕ)`, $\dda_w \top = \varnothing$. -/
theorem example_3_15_weakWayBelowIio_top :
    Order.weakWayBelowIio (⊤ : WithTop (ℕ ⊕ ℕ)) = ∅ :=
  Order.weakWayBelowIio_top_withTop_nat_sum_nat

/-- `WithTop (ℕ ⊕ ℕ)` is not exact. -/
theorem example_3_15_not_isExact :
    ¬ Order.IsExact (WithTop (ℕ ⊕ ℕ)) :=
  Order.not_isExact_withTop_nat_sum_nat

/-- `WithTop (ℕ ⊕ ℕ)` is not a weak domain. -/
theorem example_3_15_not_isWeakDomain :
    ¬ Order.IsWeakDomain (WithTop (ℕ ⊕ ℕ)) :=
  Order.not_isWeakDomain_withTop_nat_sum_nat

/-- Finite `SetWayBelow` characterization at `Sum.inl m` in `WithTop (ℕ ⊕ ℕ)`: for finite `F`,
`F ≪ {(m, 1)}` if and only if `F` meets both `↓(m, 1)` and `{(n, 2) : n ∈ ℕ}`. -/
theorem example_3_15_setWayBelow_inl (m : ℕ) (F : Set (WithTop (ℕ ⊕ ℕ))) :
    (F.Finite ∧ Order.SetWayBelow F {((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))}) ↔
      (F.Finite ∧
        (F ∩ Set.Iic ((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty ∧
        (F ∩ Set.range fun n : ℕ ↦ ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty) := by
  change (F.Finite ∧ Order.SetWayBelow F {inlTop m}) ↔
    (F.Finite ∧ (F ∩ Set.Iic (inlTop m)).Nonempty ∧ (F ∩ Set.range inrTop).Nonempty)
  refine ⟨fun ⟨hFfin, hFinl⟩ ↦ ⟨hFfin, ?_, ?_⟩,
    fun ⟨hFfin, ⟨f₁, hf₁F, hf₁m⟩, ⟨_, hf₂F, n, hfn⟩⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, hd, hdF⟩ := hFinl (inlTop m) (singleton_nonempty _) (directedOn_singleton _)
      isLUB_singleton ⟨inlTop m, rfl, le_rfl⟩
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hfF, hfm⟩ := mem_upperClosure.mp hdF
    exact ⟨f, hfF, hfm⟩
  · obtain ⟨_, ⟨k, rfl⟩, hkF⟩ := hFinl ⊤ (Set.range_nonempty inrTop)
      directedOn_range_inrTop isLUB_range_inrTop ⟨inlTop m, rfl, le_top⟩
    obtain ⟨f, hfF, hfk⟩ := mem_upperClosure.mp hkF
    cases f with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hfk))
    | coe s =>
      rcases s with j | r
      · exact False.elim (not_inlTop_le_inrTop hfk)
      · exact ⟨inrTop r, hfF, r, rfl⟩
  · subst hfn
    refine (setWayBelow_pair_inl m n).mono ?_ subset_upperClosure
    rintro z hz
    obtain ⟨g, hg, hgz⟩ := mem_upperClosure.mp hz
    rcases hg with rfl | hgr
    · exact mem_upperClosure.mpr ⟨f₁, hf₁F, hf₁m.trans hgz⟩
    · rw [mem_singleton_iff.mp hgr] at hgz
      exact mem_upperClosure.mpr ⟨inrTop n, hf₂F, hgz⟩

/-- Finite `SetWayBelow` characterization at `Sum.inr n` in `WithTop (ℕ ⊕ ℕ)`: for finite `F`,
`F ≪ {(n, 2)}` if and only if `F` meets both `↓(n, 2)` and `{(m, 1) : m ∈ ℕ}`. -/
theorem example_3_15_setWayBelow_inr (n : ℕ) (F : Set (WithTop (ℕ ⊕ ℕ))) :
    (F.Finite ∧ Order.SetWayBelow F {((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))}) ↔
      (F.Finite ∧
        (F ∩ Set.Iic ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty ∧
        (F ∩ Set.range fun m : ℕ ↦ ((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty) := by
  change (F.Finite ∧ Order.SetWayBelow F {inrTop n}) ↔
    (F.Finite ∧ (F ∩ Set.Iic (inrTop n)).Nonempty ∧ (F ∩ Set.range inlTop).Nonempty)
  refine ⟨fun ⟨hFfin, hFinr⟩ ↦ ⟨hFfin, ?_, ?_⟩,
    fun ⟨hFfin, ⟨f₁, hf₁F, hf₁n⟩, ⟨_, hf₂F, m, hfm⟩⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, hd, hdF⟩ := hFinr (inrTop n) (singleton_nonempty _) (directedOn_singleton _)
      isLUB_singleton ⟨inrTop n, rfl, le_rfl⟩
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hfF, hfn⟩ := mem_upperClosure.mp hdF
    exact ⟨f, hfF, hfn⟩
  · obtain ⟨_, ⟨k, rfl⟩, hkF⟩ := hFinr ⊤ (Set.range_nonempty inlTop)
      directedOn_range_inlTop isLUB_range_inlTop ⟨inrTop n, rfl, le_top⟩
    obtain ⟨f, hfF, hfk⟩ := mem_upperClosure.mp hkF
    cases f with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hfk))
    | coe s =>
      rcases s with j | r
      · exact ⟨inlTop j, hfF, j, rfl⟩
      · exact False.elim (not_inrTop_le_inlTop hfk)
  · subst hfm
    refine (setWayBelow_pair_inr m n).mono ?_ subset_upperClosure
    rintro z hz
    obtain ⟨g, hg, hgz⟩ := mem_upperClosure.mp hz
    rcases hg with rfl | hgr
    · exact mem_upperClosure.mpr ⟨inlTop m, hf₂F, hgz⟩
    · rw [mem_singleton_iff.mp hgr] at hgz
      exact mem_upperClosure.mpr ⟨f₁, hf₁F, hf₁n.trans hgz⟩

/-- Finite `SetWayBelow` characterization at `⊤` in `WithTop (ℕ ⊕ ℕ)`: for finite `F`,
`F ≪ {⊤}` if and only if `F` meets both `{(m, 1) : m ∈ ℕ}` and `{(n, 2) : n ∈ ℕ}`. -/
theorem example_3_15_setWayBelow_top (F : Set (WithTop (ℕ ⊕ ℕ))) :
    (F.Finite ∧ Order.SetWayBelow F {(⊤ : WithTop (ℕ ⊕ ℕ))}) ↔
      (F.Finite ∧
        (F ∩ Set.range fun m : ℕ ↦ ((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty ∧
        (F ∩ Set.range fun n : ℕ ↦ ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty) := by
  change (F.Finite ∧ Order.SetWayBelow F {⊤}) ↔
    (F.Finite ∧ (F ∩ Set.range inlTop).Nonempty ∧ (F ∩ Set.range inrTop).Nonempty)
  refine ⟨fun ⟨hFfin, hFtop⟩ ↦ ⟨hFfin, ?_, ?_⟩,
    fun ⟨hFfin, ⟨_, hf₁F, m, hfm⟩, ⟨_, hf₂F, n, hfn⟩⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, ⟨k, rfl⟩, hkF⟩ := hFtop ⊤ (Set.range_nonempty inlTop)
      directedOn_range_inlTop isLUB_range_inlTop ⟨⊤, rfl, le_rfl⟩
    obtain ⟨f, hfF, hfk⟩ := mem_upperClosure.mp hkF
    cases f with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hfk))
    | coe s =>
      rcases s with j | r
      · exact ⟨inlTop j, hfF, j, rfl⟩
      · exact False.elim (not_inrTop_le_inlTop hfk)
  · obtain ⟨_, ⟨k, rfl⟩, hkF⟩ := hFtop ⊤ (Set.range_nonempty inrTop)
      directedOn_range_inrTop isLUB_range_inrTop ⟨⊤, rfl, le_rfl⟩
    obtain ⟨f, hfF, hfk⟩ := mem_upperClosure.mp hkF
    cases f with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hfk))
    | coe s =>
      rcases s with j | r
      · exact False.elim (not_inlTop_le_inrTop hfk)
      · exact ⟨inrTop r, hfF, r, rfl⟩
  · subst hfm; subst hfn
    refine (setWayBelow_pair_top m n).mono ?_ subset_upperClosure
    rintro z hz
    obtain ⟨g, hg, hgz⟩ := mem_upperClosure.mp hz
    rcases hg with rfl | hgr
    · exact mem_upperClosure.mpr ⟨inlTop m, hf₁F, hgz⟩
    · rw [mem_singleton_iff.mp hgr] at hgz
      exact mem_upperClosure.mpr ⟨inrTop n, hf₂F, hgz⟩

/-- Finite `WeakWayBelowSet` characterization at `Sum.inl m` in `WithTop (ℕ ⊕ ℕ)`: for finite `F`,
`WeakWayBelowSet F {(m, 1)}` if and only if `(F ∩ ↓(m, 1)).Nonempty`. -/
theorem example_3_15_weakWayBelowSet_inl (m : ℕ) (F : Set (WithTop (ℕ ⊕ ℕ))) :
    (F.Finite ∧ WeakWayBelowSet F {((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))}) ↔
      (F.Finite ∧ (F ∩ Set.Iic ((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty) := by
  change (F.Finite ∧ WeakWayBelowSet F {inlTop m}) ↔
    (F.Finite ∧ (F ∩ Set.Iic (inlTop m)).Nonempty)
  refine ⟨fun ⟨hFfin, hFinl⟩ ↦ ⟨hFfin, ?_⟩, fun ⟨hFfin, f, hfF, hfm⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, hd, hdF⟩ := hFinl (singleton_nonempty (inlTop m))
      (directedOn_singleton (inlTop m)) (inlTop m) (mem_singleton _) isLUB_singleton
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hfF, hfm⟩ := mem_upperClosure.mp hdF
    exact ⟨f, hfF, hfm⟩
  · exact (weakWayBelowSet_singleton_iff.mpr
      ((weakWayBelow_self_coe_nat_sum_nat (Sum.inl m)).mono_left hfm)).mono_left
      (singleton_subset_iff.mpr hfF)

/-- Finite `WeakWayBelowSet` characterization at `Sum.inr n` in `WithTop (ℕ ⊕ ℕ)`: for finite `F`,
`WeakWayBelowSet F {(n, 2)}` if and only if `(F ∩ ↓(n, 2)).Nonempty`. -/
theorem example_3_15_weakWayBelowSet_inr (n : ℕ) (F : Set (WithTop (ℕ ⊕ ℕ))) :
    (F.Finite ∧ WeakWayBelowSet F {((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))}) ↔
      (F.Finite ∧ (F ∩ Set.Iic ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty) := by
  change (F.Finite ∧ WeakWayBelowSet F {inrTop n}) ↔
    (F.Finite ∧ (F ∩ Set.Iic (inrTop n)).Nonempty)
  refine ⟨fun ⟨hFfin, hFinr⟩ ↦ ⟨hFfin, ?_⟩, fun ⟨hFfin, f, hfF, hfn⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, hd, hdF⟩ := hFinr (singleton_nonempty (inrTop n))
      (directedOn_singleton (inrTop n)) (inrTop n) (mem_singleton _) isLUB_singleton
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hfF, hfn⟩ := mem_upperClosure.mp hdF
    exact ⟨f, hfF, hfn⟩
  · exact (weakWayBelowSet_singleton_iff.mpr
      ((weakWayBelow_self_coe_nat_sum_nat (Sum.inr n)).mono_left hfn)).mono_left
      (singleton_subset_iff.mpr hfF)

/-- Finite `WeakWayBelowSet` characterization at `⊤` in `WithTop (ℕ ⊕ ℕ)`: for finite `F`,
`WeakWayBelowSet F {⊤}` if and only if `F` meets both `{(m, 1) : m ∈ ℕ}` and
`{(n, 2) : n ∈ ℕ}`. -/
theorem example_3_15_weakWayBelowSet_top (F : Set (WithTop (ℕ ⊕ ℕ))) :
    (F.Finite ∧ WeakWayBelowSet F {(⊤ : WithTop (ℕ ⊕ ℕ))}) ↔
      (F.Finite ∧
        (F ∩ Set.range fun m : ℕ ↦ ((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty ∧
        (F ∩ Set.range fun n : ℕ ↦ ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))).Nonempty) := by
  change (F.Finite ∧ WeakWayBelowSet F {⊤}) ↔
    (F.Finite ∧ (F ∩ Set.range inlTop).Nonempty ∧ (F ∩ Set.range inrTop).Nonempty)
  refine ⟨fun ⟨hFfin, hFtop⟩ ↦ ⟨hFfin, ?_, ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨_, ⟨k, rfl⟩, hkF⟩ := hFtop (Set.range_nonempty inlTop)
      directedOn_range_inlTop ⊤ (mem_singleton _) isLUB_range_inlTop
    obtain ⟨f, hfF, hfk⟩ := mem_upperClosure.mp hkF
    cases f with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hfk))
    | coe s =>
      rcases s with j | r
      · exact ⟨inlTop j, hfF, j, rfl⟩
      · exact False.elim (not_inrTop_le_inlTop hfk)
  · obtain ⟨_, ⟨k, rfl⟩, hkF⟩ := hFtop (Set.range_nonempty inrTop)
      directedOn_range_inrTop ⊤ (mem_singleton _) isLUB_range_inrTop
    obtain ⟨f, hfF, hfk⟩ := mem_upperClosure.mp hkF
    cases f with
    | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hfk))
    | coe s =>
      rcases s with j | r
      · exact False.elim (not_inlTop_le_inrTop hfk)
      · exact ⟨inrTop r, hfF, r, rfl⟩
  · obtain ⟨hFfin, hSWB⟩ := (example_3_15_setWayBelow_top F).mpr h
    exact ⟨hFfin, WeakWayBelowSet.of_setWayBelow hSWB⟩

/-- Upper weak way-below cone of `Sum.inl n` in `WithTop (ℕ ⊕ ℕ)`. -/
theorem example_4_5_weakWayBelowIoi_inl (n : ℕ) :
    Order.weakWayBelowIoi ((Sum.inl n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ)) =
      {y : WithTop (ℕ ⊕ ℕ) | ∃ m : ℕ, n ≤ m ∧
        y = ((Sum.inl m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))} := by
  ext y
  simp only [Order.mem_weakWayBelowIoi_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨m, hnm, hm⟩ ↦ hm ▸
    (weakWayBelow_self_coe_nat_sum_nat (Sum.inl m)).mono_left (inlTop_le_inlTop_iff.mpr hnm)⟩
  cases y with
  | top =>
    have hmem : inlTop n ∈ Order.weakWayBelowIio (⊤ : WithTop (ℕ ⊕ ℕ)) := h
    rw [Order.weakWayBelowIio_top_withTop_nat_sum_nat] at hmem
    exact False.elim hmem
  | coe s =>
    cases s with
    | inl m => exact ⟨m, inlTop_le_inlTop_iff.mp h.le, rfl⟩
    | inr _ => exact False.elim (not_inlTop_le_inrTop h.le)

/-- Upper weak way-below cone of `Sum.inr n` in `WithTop (ℕ ⊕ ℕ)`. -/
theorem example_4_5_weakWayBelowIoi_inr (n : ℕ) :
    Order.weakWayBelowIoi ((Sum.inr n : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ)) =
      {y : WithTop (ℕ ⊕ ℕ) | ∃ m : ℕ, n ≤ m ∧
        y = ((Sum.inr m : ℕ ⊕ ℕ) : WithTop (ℕ ⊕ ℕ))} := by
  ext y
  simp only [Order.mem_weakWayBelowIoi_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨m, hnm, hm⟩ ↦ hm ▸
    (weakWayBelow_self_coe_nat_sum_nat (Sum.inr m)).mono_left (inrTop_le_inrTop_iff.mpr hnm)⟩
  cases y with
  | top =>
    have hmem : inrTop n ∈ Order.weakWayBelowIio (⊤ : WithTop (ℕ ⊕ ℕ)) := h
    rw [Order.weakWayBelowIio_top_withTop_nat_sum_nat] at hmem
    exact False.elim hmem
  | coe s =>
    cases s with
    | inl _ => exact False.elim (not_inrTop_le_inlTop h.le)
    | inr m => exact ⟨m, inrTop_le_inrTop_iff.mp h.le, rfl⟩

/-- Upper weak way-below cone of `⊤` in `WithTop (ℕ ⊕ ℕ)` is empty. -/
theorem example_4_5_weakWayBelowIoi_top :
    Order.weakWayBelowIoi (⊤ : WithTop (ℕ ⊕ ℕ)) = ∅ := by
  ext y
  simp only [Order.mem_weakWayBelowIoi_iff, mem_empty_iff_false, iff_false]
  intro h
  have hy : y = ⊤ := top_le_iff.mp h.le
  subst hy
  have hmem : (⊤ : WithTop (ℕ ⊕ ℕ)) ∈ Order.weakWayBelowIio (⊤ : WithTop (ℕ ⊕ ℕ)) := h
  rw [Order.weakWayBelowIio_top_withTop_nat_sum_nat] at hmem
  exact hmem

/-- `WithTop (ℕ ⊕ ℕ)` does not admit the weak way-below topology, because `⊤` does not lie in
`Order.weakWayBelowIoi x` for any `x`. -/
theorem example_4_5_not_hasWWBTopology :
    ¬ Topology.HasWWBTopology (WithTop (ℕ ⊕ ℕ)) := by
  intro h
  rw [Topology.hasWWBTopology_iff] at h
  have hmem : (⊤ : WithTop (ℕ ⊕ ℕ)) ∈ ⋃₀ Topology.wwbBasis (WithTop (ℕ ⊕ ℕ)) := by
    rw [TopologicalSpace.IsTopologicalBasis.sUnion_eq (t := Topology.wwb (WithTop (ℕ ⊕ ℕ))) h]
    exact mem_univ _
  obtain ⟨U, hU, htopU⟩ := mem_sUnion.mp hmem
  obtain ⟨x, rfl⟩ := Topology.mem_wwbBasis_iff.mp hU
  have hx : x ∈ Order.weakWayBelowIio (⊤ : WithTop (ℕ ⊕ ℕ)) := htopU
  rw [Order.weakWayBelowIio_top_withTop_nat_sum_nat] at hx
  exact hx

end WithTopNatSumNat

end Papers.arxiv_2211_14707

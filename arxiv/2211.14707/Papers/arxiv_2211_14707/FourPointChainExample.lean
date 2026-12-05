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

public import Papers.arxiv_2211_14707.ExampleDefs
public import Papers.arxiv_2211_14707.Quasiexact

/-!
# Example 3.14: Exact Quasicontinuous Dcpo Not Weakly Increasing (`arXiv:2211.14707v2`)

This module formalizes Example 3.14 of Zhaorong He, Zhongqiang Yang,
and Dongsheng Zhao, *Quasiexact posets and the moderate meet-continuity* (ENTICS, 2023), on
`FourPointChainPoset` under standard Lean axioms.

## Main declarations

- `FourPointChainPoset.instIsDirectedComplete`, `FourPointChainPoset.instIsQuasicontinuous`,
  `FourPointChainPoset.instIsExact`: order-theoretic instances on `FourPointChainPoset`.
- `example_3_14_isDirectedComplete`, `example_3_14_isQuasicontinuous`,
  `example_3_14_not_isContinuousPreorder`, `example_3_14_isExact`, `example_3_14_isQuasiexact`:
  `FourPointChainPoset` is an exact quasicontinuous dcpo that is not continuous.
- `example_3_14_weakWayBelow_a_b`, `example_3_14_b_le_c`, `example_3_14_weakWayBelow_c_d`,
  `example_3_14_not_weakWayBelow_a_c`, `example_3_14_not_isWeaklyIncreasing`,
  `example_3_14_not_isWeakDomain`: $a \ll_w b \le c \ll_w d$ yet $a \not\ll_w c$, so
  `FourPointChainPoset` is neither weakly increasing nor a weak domain.
- `example_3_14_weakWayBelowIio_c`, `example_3_14_isLUB_weakWayBelow_c`,
  `example_3_14_wayBelowIio_c`, `example_3_14_isLUB_wayBelow_c`:
  $\dda_w c = \dda c = \{x_n : n \in \mathbb{N}\}$ with supremum $c$.
- `example_3_14_fin_x`, `example_3_14_fin_d`: finite `SetWayBelow` characterizations at $x_n$ and
  $d$.
- `erratum_example_3_14_iv_counterexample`, `erratum_example_3_14_iv_counterexample_b`,
  `erratum_example_3_14_iv_disproof`: refutation of the overbroad singleton characterization at
  $a$ and $b$ in item (iv) of Example 3.14 and sharp characterizations at $a$, $b$, and $c$.
-/

public section

namespace Papers.arxiv_2211_14707

open Set Order PaperLib PaperLib.Order

section FourPointChain

namespace FourPointChainPoset

private lemma no_ub_ab_x {p z : FourPointChainPoset} {n : ℕ}
    (hp : p = .a ∨ p = .b) (hpz : p ≤ z) (hnz : .x n ≤ z) (hc : z ≠ .c) (hd : z ≠ .d) :
    False := by
  change le p z at hpz
  change le (.x n) z at hnz
  rcases hp with rfl | rfl <;> cases z <;> simp_all

private lemma directedOn_range_x :
    DirectedOn (· ≤ ·) (Set.range FourPointChainPoset.x) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact ⟨.x (max m n), ⟨max m n, rfl⟩, Nat.le_max_left m n, Nat.le_max_right m n⟩

private lemma isLUB_range_x :
    IsLUB (Set.range FourPointChainPoset.x) FourPointChainPoset.c := by
  refine ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ trivial, fun u hu ↦ ?_⟩
  cases u with
  | a | b => exact False.elim (hu ⟨0, rfl⟩)
  | c => exact le_rfl
  | d => exact trivial
  | x n => exact False.elim ((Nat.lt_succ_self n).not_ge (hu ⟨n + 1, rfl⟩))

private lemma isDirectedComplete_aux (D : Set FourPointChainPoset)
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) :
    ∃ u : FourPointChainPoset, IsLUB D u := by
  classical
  by_cases hd : FourPointChainPoset.d ∈ D
  · exact ⟨.d, fun p _ ↦ le_d p, fun _ hu ↦ hu hd⟩
  by_cases hc : FourPointChainPoset.c ∈ D
  · refine ⟨.c, fun p hp ↦ ?_, fun _ hu ↦ hu hc⟩
    cases p with
    | a | b | c | x _ => exact trivial
    | d => exact False.elim (hd hp)
  by_cases hx : ∃ n : ℕ, FourPointChainPoset.x n ∈ D
  · have h_no_ab : FourPointChainPoset.a ∉ D ∧ FourPointChainPoset.b ∉ D := by
      obtain ⟨n, hn⟩ := hx
      refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
      · obtain ⟨z, hzD, haz, hnz⟩ := hDdir _ ha _ hn
        exact no_ub_ab_x (Or.inl rfl) haz hnz (fun h ↦ hc (h ▸ hzD)) (fun h ↦ hd (h ▸ hzD))
      · obtain ⟨z, hzD, hbz, hnz⟩ := hDdir _ hb _ hn
        exact no_ub_ab_x (Or.inr rfl) hbz hnz (fun h ↦ hc (h ▸ hzD)) (fun h ↦ hd (h ▸ hzD))
    by_cases hbdd : ∃ N : ℕ, ∀ n : ℕ, FourPointChainPoset.x n ∈ D → n ≤ N
    · obtain ⟨N, hN⟩ := hbdd
      let S : Set ℕ := {n : ℕ | FourPointChainPoset.x n ∈ D}
      have hSfin : S.Finite := (Set.finite_le_nat N).subset hN
      let m₀ := hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hx)
      have hm₀D : FourPointChainPoset.x m₀ ∈ D := hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
      refine ⟨.x m₀, fun p hp ↦ ?_, fun _ hu ↦ hu hm₀D⟩
      cases p with
      | a => exact False.elim (h_no_ab.1 hp)
      | b => exact False.elim (h_no_ab.2 hp)
      | c => exact False.elim (hc hp)
      | d => exact False.elim (hd hp)
      | x n => exact Finset.le_max' _ _ (hSfin.mem_toFinset.mpr hp)
    · push Not at hbdd
      refine ⟨.c, fun p hp ↦ ?_, fun u hu ↦ ?_⟩
      · cases p with
        | a | b | c | x _ => exact trivial
        | d => exact False.elim (hd hp)
      · cases u with
        | a | b => obtain ⟨n, hn⟩ := hx; exact False.elim (hu hn)
        | c => exact le_rfl
        | d => exact trivial
        | x n =>
          obtain ⟨m, hmD, hnm⟩ := hbdd n
          exact False.elim (hnm.not_ge (hu hmD))
  · by_cases hb : FourPointChainPoset.b ∈ D
    · refine ⟨.b, fun p hp ↦ ?_, fun _ hu ↦ hu hb⟩
      cases p with
      | a | b => exact trivial
      | c => exact False.elim (hc hp)
      | d => exact False.elim (hd hp)
      | x n => exact False.elim (hx ⟨n, hp⟩)
    · have hD_a : D = {.a} := by
        ext p
        refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
        · cases p <;> simp_all
        · rw [mem_singleton_iff.mp hp]
          obtain ⟨q, hq⟩ := hDne
          cases q <;> simp_all
      subst hD_a
      exact ⟨.a, isLUB_singleton⟩

/-- `FourPointChainPoset` is a directed-complete partial order. -/
instance instIsDirectedComplete : IsDirectedComplete FourPointChainPoset where
  exists_isLUB _ hne hdir := isDirectedComplete_aux _ hne hdir

private lemma setWayBelow_x_c (n : ℕ) :
    SetWayBelow ({FourPointChainPoset.x n} : Set FourPointChainPoset) {.c} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  by_contra! hmiss
  have h_no_cd : FourPointChainPoset.c ∉ D ∧ FourPointChainPoset.d ∉ D :=
    ⟨fun hc ↦ hmiss .c hc (mem_upperClosure.mpr ⟨.x n, rfl, trivial⟩),
     fun hd ↦ hmiss .d hd (mem_upperClosure.mpr ⟨.x n, rfl, le_d _⟩)⟩
  have h_no_x_ge : ∀ m, FourPointChainPoset.x m ∈ D → m < n := by
    intro m hm
    by_contra hmn
    exact hmiss (.x m) hm (mem_upperClosure.mpr ⟨.x n, rfl, not_lt.mp hmn⟩)
  cases u with
  | a | b | x _ => cases hgu
  | d =>
    have hle : FourPointChainPoset.d ≤ .c := hDlub.2 fun p hp ↦ by
      cases p with
      | a | b | c | x _ => exact trivial
      | d => exact False.elim (h_no_cd.2 hp)
    cases hle
  | c =>
    by_cases hx : ∃ m, FourPointChainPoset.x m ∈ D
    · obtain ⟨m₀, hm₀⟩ := hx
      have h_no_ab : FourPointChainPoset.a ∉ D ∧ FourPointChainPoset.b ∉ D := by
        refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
        · obtain ⟨z, hzD, haz, hm₀z⟩ := hDdir _ ha _ hm₀
          exact no_ub_ab_x (Or.inl rfl) haz hm₀z
            (fun h ↦ h_no_cd.1 (h ▸ hzD)) (fun h ↦ h_no_cd.2 (h ▸ hzD))
        · obtain ⟨z, hzD, hbz, hm₀z⟩ := hDdir _ hb _ hm₀
          exact no_ub_ab_x (Or.inr rfl) hbz hm₀z
            (fun h ↦ h_no_cd.1 (h ▸ hzD)) (fun h ↦ h_no_cd.2 (h ▸ hzD))
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        have := h_no_x_ge m₀ hm₀; omega
      have hle : FourPointChainPoset.c ≤ .x (n - 1) := hDlub.2 fun p hp ↦ by
        cases p with
        | a => exact False.elim (h_no_ab.1 hp)
        | b => exact False.elim (h_no_ab.2 hp)
        | c => exact False.elim (h_no_cd.1 hp)
        | d => exact False.elim (h_no_cd.2 hp)
        | x m => exact Nat.le_sub_one_of_lt (h_no_x_ge m hp)
      cases hle
    · have hle : FourPointChainPoset.c ≤ .b := hDlub.2 fun p hp ↦ by
        cases p with
        | a | b => exact trivial
        | c => exact False.elim (h_no_cd.1 hp)
        | d => exact False.elim (h_no_cd.2 hp)
        | x m => exact False.elim (hx ⟨m, hp⟩)
      cases hle

private lemma setWayBelow_pair_a (n : ℕ) :
    SetWayBelow ({FourPointChainPoset.a, .x n} : Set FourPointChainPoset) {.a} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  cases u with
  | a =>
    obtain ⟨p, hp⟩ := hDne
    cases p with
    | a => exact ⟨.a, hp, mem_upperClosure.mpr ⟨.a, Or.inl rfl, le_rfl⟩⟩
    | b | c | d | x _ => cases hDlub.1 hp
  | b =>
    by_cases hb : FourPointChainPoset.b ∈ D
    · exact ⟨.b, hb, mem_upperClosure.mpr ⟨.a, Or.inl rfl, trivial⟩⟩
    · have hle : FourPointChainPoset.b ≤ .a := hDlub.2 fun p hp ↦ by
        cases p with
        | a => exact le_rfl
        | b => exact False.elim (hb hp)
        | c | d | x _ => cases hDlub.1 hp
      cases hle
  | c =>
    obtain ⟨y, hyD, hxy⟩ := setWayBelow_x_c n .c hDne hDdir hDlub ⟨.c, rfl, le_rfl⟩
    exact ⟨y, hyD, upperClosure_anti (singleton_subset_iff.mpr (Or.inr rfl)) hxy⟩
  | d =>
    obtain ⟨y, hyD, hxy⟩ := setWayBelow_x_c n .d hDne hDdir hDlub ⟨.c, rfl, trivial⟩
    exact ⟨y, hyD, upperClosure_anti (singleton_subset_iff.mpr (Or.inr rfl)) hxy⟩
  | x _ => cases hgu

private lemma setWayBelow_pair_b (n : ℕ) :
    SetWayBelow ({FourPointChainPoset.b, .x n} : Set FourPointChainPoset) {.b} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  cases u with
  | a | x _ => cases hgu
  | b =>
    by_cases hb : FourPointChainPoset.b ∈ D
    · exact ⟨.b, hb, mem_upperClosure.mpr ⟨.b, Or.inl rfl, le_rfl⟩⟩
    · have hle : FourPointChainPoset.b ≤ .a := hDlub.2 fun p hp ↦ by
        cases p with
        | a => exact trivial
        | b => exact False.elim (hb hp)
        | c | d | x _ => cases hDlub.1 hp
      cases hle
  | c =>
    obtain ⟨y, hyD, hxy⟩ := setWayBelow_x_c n .c hDne hDdir hDlub ⟨.c, rfl, le_rfl⟩
    exact ⟨y, hyD, upperClosure_anti (singleton_subset_iff.mpr (Or.inr rfl)) hxy⟩
  | d =>
    obtain ⟨y, hyD, hxy⟩ := setWayBelow_x_c n .d hDne hDdir hDlub ⟨.c, rfl, trivial⟩
    exact ⟨y, hyD, upperClosure_anti (singleton_subset_iff.mpr (Or.inr rfl)) hxy⟩

private lemma setWayBelow_d :
    SetWayBelow ({FourPointChainPoset.d} : Set FourPointChainPoset) {.d} := by
  intro D u _ _ hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  have hud : u = .d := le_antisymm (le_d u) hgu
  subst hud
  by_cases hd : FourPointChainPoset.d ∈ D
  · exact ⟨.d, hd, mem_upperClosure.mpr ⟨.d, rfl, le_rfl⟩⟩
  · have hle : FourPointChainPoset.d ≤ .c := hDlub.2 fun p hp ↦ by
      cases p with
      | a | b | c | x _ => exact trivial
      | d => exact False.elim (hd hp)
    cases hle

private lemma setWayBelow_x_x (n : ℕ) :
    SetWayBelow ({FourPointChainPoset.x n} : Set FourPointChainPoset) {.x n} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  cases u with
  | a | b => cases hgu
  | c => exact setWayBelow_x_c n .c hDne hDdir hDlub ⟨.c, rfl, le_rfl⟩
  | d => exact setWayBelow_x_c n .d hDne hDdir hDlub ⟨.c, rfl, trivial⟩
  | x k =>
    by_contra! hmiss
    have h_no_cd : FourPointChainPoset.c ∉ D ∧ FourPointChainPoset.d ∉ D :=
      ⟨fun hc ↦ hmiss .c hc (mem_upperClosure.mpr ⟨.x n, rfl, trivial⟩),
       fun hd ↦ hmiss .d hd (mem_upperClosure.mpr ⟨.x n, rfl, le_d _⟩)⟩
    have h_no_x_ge : ∀ m, FourPointChainPoset.x m ∈ D → m < n := by
      intro m hm
      by_contra hmn
      exact hmiss (.x m) hm (mem_upperClosure.mpr ⟨.x n, rfl, not_lt.mp hmn⟩)
    by_cases hx : ∃ m, FourPointChainPoset.x m ∈ D
    · obtain ⟨m₀, hm₀⟩ := hx
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        have := h_no_x_ge m₀ hm₀; omega
      have hle : FourPointChainPoset.x k ≤ .x (n - 1) := hDlub.2 fun p hp ↦ by
        cases p with
        | a | b => cases hDlub.1 hp
        | c => exact False.elim (h_no_cd.1 hp)
        | d => exact False.elim (h_no_cd.2 hp)
        | x m => exact Nat.le_sub_one_of_lt (h_no_x_ge m hp)
      have hnk : n ≤ k := hgu
      have hkn : k ≤ n - 1 := hle
      omega
    · have hle : FourPointChainPoset.x k ≤ .b := hDlub.2 fun p hp ↦ by
        cases p with
        | a | b => exact trivial
        | c => exact False.elim (h_no_cd.1 hp)
        | d => exact False.elim (h_no_cd.2 hp)
        | x m => exact False.elim (hx ⟨m, hp⟩)
      cases hle

/-- `FourPointChainPoset` is a quasicontinuous domain. -/
instance instIsQuasicontinuous : IsQuasicontinuous FourPointChainPoset where
  exists_filtered_finite p := by
    cases p with
    | a =>
      let ℱ : Set (Set FourPointChainPoset) := Set.range fun n : ℕ ↦ {.a, .x n}
      refine ⟨ℱ, ⟨{.a, .x 0}, 0, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact ⟨⟨.a, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_a n⟩
      · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        refine ⟨{.a, .x (max m n)}, ⟨max m n, rfl⟩, ?_⟩
        rintro q (rfl | hq)
        · exact ⟨mem_upperClosure.mpr ⟨.a, Or.inl rfl, le_rfl⟩,
            mem_upperClosure.mpr ⟨.a, Or.inl rfl, le_rfl⟩⟩
        · rw [mem_singleton_iff] at hq; subst hq
          exact ⟨mem_upperClosure.mpr ⟨.x m, Or.inr rfl, Nat.le_max_left m n⟩,
            mem_upperClosure.mpr ⟨.x n, Or.inr rfl, Nat.le_max_right m n⟩⟩
      · intro z hz
        simp only [mem_iInter, ℱ, forall_mem_range] at hz
        cases z with
        | a | b | c | d => exact mem_Ici.mpr trivial
        | x k =>
          obtain ⟨q, hq_eq, hqk⟩ := mem_upperClosure.mp (hz (k + 1))
          rcases hq_eq with rfl | hxq
          · cases hqk
          · rw [mem_singleton_iff] at hxq; subst hxq
            exact False.elim ((Nat.lt_succ_self k).not_ge hqk)
    | b =>
      let ℱ : Set (Set FourPointChainPoset) := Set.range fun n : ℕ ↦ {.b, .x n}
      refine ⟨ℱ, ⟨{.b, .x 0}, 0, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact ⟨⟨.b, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_b n⟩
      · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        refine ⟨{.b, .x (max m n)}, ⟨max m n, rfl⟩, ?_⟩
        rintro q (rfl | hq)
        · exact ⟨mem_upperClosure.mpr ⟨.b, Or.inl rfl, le_rfl⟩,
            mem_upperClosure.mpr ⟨.b, Or.inl rfl, le_rfl⟩⟩
        · rw [mem_singleton_iff] at hq; subst hq
          exact ⟨mem_upperClosure.mpr ⟨.x m, Or.inr rfl, Nat.le_max_left m n⟩,
            mem_upperClosure.mpr ⟨.x n, Or.inr rfl, Nat.le_max_right m n⟩⟩
      · intro z hz
        simp only [mem_iInter, ℱ, forall_mem_range] at hz
        cases z with
        | a =>
          obtain ⟨q, hq_eq, hqa⟩ := mem_upperClosure.mp (hz 0)
          rcases hq_eq with rfl | hxq
          · cases hqa
          · rw [mem_singleton_iff] at hxq; subst hxq; cases hqa
        | b | c | d => exact mem_Ici.mpr trivial
        | x k =>
          obtain ⟨q, hq_eq, hqk⟩ := mem_upperClosure.mp (hz (k + 1))
          rcases hq_eq with rfl | hxq
          · cases hqk
          · rw [mem_singleton_iff] at hxq; subst hxq
            exact False.elim ((Nat.lt_succ_self k).not_ge hqk)
    | c =>
      let ℱ : Set (Set FourPointChainPoset) := Set.range fun n : ℕ ↦ {.x n}
      refine ⟨ℱ, ⟨{.x 0}, 0, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact ⟨singleton_nonempty _, finite_singleton _, setWayBelow_x_c n⟩
      · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        refine ⟨{.x (max m n)}, ⟨max m n, rfl⟩, singleton_subset_iff.mpr ⟨?_, ?_⟩⟩
        · exact mem_upperClosure.mpr ⟨.x m, rfl, Nat.le_max_left m n⟩
        · exact mem_upperClosure.mpr ⟨.x n, rfl, Nat.le_max_right m n⟩
      · intro z hz
        simp only [mem_iInter, ℱ, forall_mem_range] at hz
        cases z with
        | a | b =>
          obtain ⟨q, hq_eq, hq⟩ := mem_upperClosure.mp (hz 0)
          rw [mem_singleton_iff] at hq_eq; subst hq_eq; cases hq
        | c | d => exact mem_Ici.mpr trivial
        | x k =>
          obtain ⟨q, hq_eq, hqk⟩ := mem_upperClosure.mp (hz (k + 1))
          rw [mem_singleton_iff] at hq_eq; subst hq_eq
          exact False.elim ((Nat.lt_succ_self k).not_ge hqk)
    | d =>
      refine ⟨{{.d}}, ⟨{.d}, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ rfl
        exact ⟨singleton_nonempty _, finite_singleton _, setWayBelow_d⟩
      · rintro _ rfl _ rfl
        exact ⟨{.d}, rfl,
          singleton_subset_iff.mpr ⟨subset_upperClosure rfl, subset_upperClosure rfl⟩⟩
      · intro z hz
        simp only [mem_iInter, mem_singleton_iff, forall_eq, upperClosure_singleton,
          UpperSet.coe_Ici] at hz
        exact hz
    | x n =>
      refine ⟨{{.x n}}, ⟨{.x n}, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ rfl
        exact ⟨singleton_nonempty _, finite_singleton _, setWayBelow_x_x n⟩
      · rintro _ rfl _ rfl
        exact ⟨{.x n}, rfl,
          singleton_subset_iff.mpr ⟨subset_upperClosure rfl, subset_upperClosure rfl⟩⟩
      · intro z hz
        simp only [mem_iInter, mem_singleton_iff, forall_eq, upperClosure_singleton,
          UpperSet.coe_Ici] at hz
        exact hz

private lemma weakWayBelow_c_iff {p : FourPointChainPoset} :
    WeakWayBelow p .c ↔ ∃ n : ℕ, p = .x n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨_, ⟨n, rfl⟩, hpn⟩ :=
      (weakWayBelow_iff.mp h) (Set.range_nonempty x) directedOn_range_x isLUB_range_x
    cases p with
    | a | b | c | d => cases hpn
    | x m => exact ⟨m, rfl⟩
  · rintro ⟨n, rfl⟩
    exact weakWayBelowSet_singleton_iff.mp
      (WeakWayBelowSet.of_setWayBelow (setWayBelow_x_c n))

private lemma weakWayBelow_b_self : WeakWayBelow FourPointChainPoset.b .b := by
  intro D _ _ hDlub
  by_cases hb : FourPointChainPoset.b ∈ D
  · exact ⟨.b, hb, le_rfl⟩
  · have hle : FourPointChainPoset.b ≤ .a := hDlub.2 fun q hq ↦ by
      cases q with
      | a => exact trivial
      | b => exact False.elim (hb hq)
      | c | d | x _ => cases hDlub.1 hq
    cases hle

private lemma weakWayBelow_a_self : WeakWayBelow FourPointChainPoset.a .a := by
  intro D hDne _ hDlub
  obtain ⟨q, hq⟩ := hDne
  cases q <;> cases hDlub.1 hq
  exact ⟨.a, hq, le_rfl⟩

private lemma weakWayBelow_d_self : WeakWayBelow FourPointChainPoset.d .d :=
  weakWayBelowSet_singleton_iff.mp (WeakWayBelowSet.of_setWayBelow setWayBelow_d)

private lemma weakWayBelow_x_self (n : ℕ) :
    WeakWayBelow (FourPointChainPoset.x n) (.x n) :=
  weakWayBelowSet_singleton_iff.mp (WeakWayBelowSet.of_setWayBelow (setWayBelow_x_x n))

/-- `FourPointChainPoset` is an exact poset. -/
instance instIsExact : IsExact FourPointChainPoset where
  nonempty_weakWayBelow p := by
    cases p with
    | a => exact ⟨.a, weakWayBelow_a_self⟩
    | b => exact ⟨.b, weakWayBelow_b_self⟩
    | c => exact ⟨.x 0, weakWayBelow_c_iff.mpr ⟨0, rfl⟩⟩
    | d => exact ⟨.d, weakWayBelow_d_self⟩
    | x n => exact ⟨.x n, weakWayBelow_x_self n⟩
  directedOn_weakWayBelow p q hq r hr := by
    cases p with
    | a => exact ⟨.a, weakWayBelow_a_self, hq.le, hr.le⟩
    | b => exact ⟨.b, weakWayBelow_b_self, hq.le, hr.le⟩
    | c =>
      obtain ⟨m, rfl⟩ := weakWayBelow_c_iff.mp hq
      obtain ⟨n, rfl⟩ := weakWayBelow_c_iff.mp hr
      exact ⟨.x (max m n), weakWayBelow_c_iff.mpr ⟨max m n, rfl⟩,
        Nat.le_max_left m n, Nat.le_max_right m n⟩
    | d => exact ⟨.d, weakWayBelow_d_self, hq.le, hr.le⟩
    | x n => exact ⟨.x n, weakWayBelow_x_self n, hq.le, hr.le⟩
  isLUB_weakWayBelow p := by
    cases p with
    | a => exact ⟨fun _ hq ↦ hq.le, fun _ hu ↦ hu weakWayBelow_a_self⟩
    | b => exact ⟨fun _ hq ↦ hq.le, fun _ hu ↦ hu weakWayBelow_b_self⟩
    | c =>
      refine ⟨fun q hq ↦ hq.le, fun u hu ↦ isLUB_range_x.2 ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hu (weakWayBelow_c_iff.mpr ⟨n, rfl⟩)
    | d => exact ⟨fun _ hq ↦ hq.le, fun _ hu ↦ hu weakWayBelow_d_self⟩
    | x n => exact ⟨fun _ hq ↦ hq.le, fun _ hu ↦ hu (weakWayBelow_x_self n)⟩

end FourPointChainPoset

end FourPointChain

/-- `FourPointChainPoset` is a directed-complete partial order. -/
theorem example_3_14_isDirectedComplete :
    Order.IsDirectedComplete FourPointChainPoset :=
  FourPointChainPoset.instIsDirectedComplete

/-- `FourPointChainPoset` is a quasicontinuous domain. -/
theorem example_3_14_isQuasicontinuous :
    Order.IsQuasicontinuous FourPointChainPoset :=
  FourPointChainPoset.instIsQuasicontinuous

/-- `FourPointChainPoset` is not a continuous preorder (no element is way below `a`). -/
theorem example_3_14_not_isContinuousPreorder :
    ¬ Order.IsContinuousPreorder FourPointChainPoset := by
  intro hCP
  obtain ⟨p, hp⟩ := hCP.nonempty_wayBelow .a
  have hpa : p ≤ .a := hp.le_of_preorder
  cases p <;> cases hpa
  obtain ⟨_, ⟨n, rfl⟩, hpn⟩ := hp .c (Set.range_nonempty FourPointChainPoset.x)
    FourPointChainPoset.directedOn_range_x FourPointChainPoset.isLUB_range_x trivial
  cases hpn

/-- `FourPointChainPoset` is an exact poset. -/
theorem example_3_14_isExact :
    Order.IsExact FourPointChainPoset :=
  FourPointChainPoset.instIsExact

/-- `FourPointChainPoset` is quasiexact. -/
theorem example_3_14_isQuasiexact :
    IsQuasiexact FourPointChainPoset :=
  IsQuasiexact.of_isExact FourPointChainPoset

/-- In `FourPointChainPoset`, $a \ll_w b$. -/
theorem example_3_14_weakWayBelow_a_b :
    Order.WeakWayBelow FourPointChainPoset.a .b :=
  Order.WeakWayBelow.mono_left (show FourPointChainPoset.a ≤ .b from trivial)
    FourPointChainPoset.weakWayBelow_b_self

/-- In `FourPointChainPoset`, $b \le c$. -/
theorem example_3_14_b_le_c :
    (FourPointChainPoset.b : FourPointChainPoset) ≤ .c :=
  trivial

/-- In `FourPointChainPoset`, $c \ll_w d$. -/
theorem example_3_14_weakWayBelow_c_d :
    Order.WeakWayBelow FourPointChainPoset.c .d :=
  Order.WeakWayBelow.mono_left (show FourPointChainPoset.c ≤ .d from trivial)
    FourPointChainPoset.weakWayBelow_d_self

/-- In `FourPointChainPoset`, $a \not\ll_w c$, witnessed by the directed chain
$\{x_n : n \in \mathbb{N}\}$ with supremum $c$. -/
theorem example_3_14_not_weakWayBelow_a_c :
    ¬ Order.WeakWayBelow FourPointChainPoset.a .c := fun h ↦ by
  obtain ⟨n, hn⟩ := FourPointChainPoset.weakWayBelow_c_iff.mp h
  exact FourPointChainPoset.noConfusion hn

/-- `FourPointChainPoset` does not have a weakly increasing weak way-below relation. -/
theorem example_3_14_not_isWeaklyIncreasing :
    ¬ Order.IsWeaklyIncreasing FourPointChainPoset := fun hWI ↦
  example_3_14_not_weakWayBelow_a_c
    (hWI.weakWayBelow_of_le_of_weakWayBelow
      example_3_14_weakWayBelow_a_b example_3_14_b_le_c example_3_14_weakWayBelow_c_d)

/-- `FourPointChainPoset` is not a weak domain. -/
theorem example_3_14_not_isWeakDomain :
    ¬ Order.IsWeakDomain FourPointChainPoset := fun hWD ↦
  example_3_14_not_isWeaklyIncreasing hWD.toIsWeaklyIncreasing

/-- In `FourPointChainPoset`, `Order.weakWayBelowIio .c = Set.range FourPointChainPoset.x`. -/
theorem example_3_14_weakWayBelowIio_c :
    Order.weakWayBelowIio FourPointChainPoset.c = Set.range FourPointChainPoset.x := by
  ext p
  simp only [Order.mem_weakWayBelowIio_iff, FourPointChainPoset.weakWayBelow_c_iff,
    Set.mem_range, eq_comm]

/-- In `FourPointChainPoset`, `c` is the least upper bound of `Order.weakWayBelowIio .c`. -/
theorem example_3_14_isLUB_weakWayBelow_c :
    IsLUB (Order.weakWayBelowIio FourPointChainPoset.c) FourPointChainPoset.c := by
  rw [example_3_14_weakWayBelowIio_c]
  exact FourPointChainPoset.isLUB_range_x

/-- In `FourPointChainPoset`, `{p | Order.WayBelow p .c} = Set.range FourPointChainPoset.x`. -/
theorem example_3_14_wayBelowIio_c :
    {p : FourPointChainPoset | Order.WayBelow p .c} = Set.range FourPointChainPoset.x := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun h ↦ (FourPointChainPoset.weakWayBelow_c_iff.mp h.weakWayBelow).imp
    fun _ hn ↦ hn.symm, ?_⟩
  rintro ⟨n, rfl⟩
  exact Order.setWayBelow_singleton_iff.mp (FourPointChainPoset.setWayBelow_x_c n)

/-- In `FourPointChainPoset`, `c` is the least upper bound of `{p | Order.WayBelow p .c}`. -/
theorem example_3_14_isLUB_wayBelow_c :
    IsLUB {p : FourPointChainPoset | Order.WayBelow p .c} FourPointChainPoset.c := by
  rw [example_3_14_wayBelowIio_c]
  exact FourPointChainPoset.isLUB_range_x

/-- Finite way-below characterization at `x n` in `FourPointChainPoset`: for finite `F`,
`Order.SetWayBelow F {.x n}` holds if and only if `(F ∩ Set.Iic (.x n)).Nonempty`. -/
theorem example_3_14_fin_x (n : ℕ) (F : Set FourPointChainPoset) :
    (F.Finite ∧ Order.SetWayBelow F {.x n}) ↔
      (F.Finite ∧ (F ∩ Set.Iic (.x n)).Nonempty) := by
  refine ⟨fun ⟨hFfin, hFx⟩ ↦ ⟨hFfin, ?_⟩, fun ⟨hFfin, f, hfF, hfx⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, hd, hdF⟩ := hFx (.x n) (singleton_nonempty _) (directedOn_singleton _)
      isLUB_singleton ⟨.x n, rfl, le_rfl⟩
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hfF, hfx⟩ := mem_upperClosure.mp hdF
    exact ⟨f, hfF, hfx⟩
  · exact (FourPointChainPoset.setWayBelow_x_x n).mono
      (by
        rintro z hz
        obtain ⟨g, hg, hgz⟩ := mem_upperClosure.mp hz
        rw [mem_singleton_iff.mp hg] at hgz
        exact mem_upperClosure.mpr ⟨f, hfF, hfx.trans hgz⟩)
      subset_upperClosure

/-- Finite way-below characterization at `d` in `FourPointChainPoset`: for finite `F`,
`Order.SetWayBelow F {.d}` holds if and only if `(F ∩ Set.Iic (.d)).Nonempty`. -/
theorem example_3_14_fin_d (F : Set FourPointChainPoset) :
    (F.Finite ∧ Order.SetWayBelow F {.d}) ↔
      (F.Finite ∧ (F ∩ Set.Iic (.d)).Nonempty) := by
  refine ⟨fun ⟨hFfin, hFd⟩ ↦ ⟨hFfin, ?_⟩, fun ⟨hFfin, f, hfF, _⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, hd, hdF⟩ := hFd .d (singleton_nonempty _) (directedOn_singleton _)
      isLUB_singleton ⟨.d, rfl, le_rfl⟩
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hfF, hfd⟩ := mem_upperClosure.mp hdF
    exact ⟨f, hfF, hfd⟩
  · exact FourPointChainPoset.setWayBelow_d.mono
      (by
        rintro z hz
        obtain ⟨g, hg, hgz⟩ := mem_upperClosure.mp hz
        rw [mem_singleton_iff.mp hg] at hgz
        exact mem_upperClosure.mpr ⟨f, hfF, (FourPointChainPoset.le_d f).trans hgz⟩)
      subset_upperClosure

/-- Counterexample to the overbroad singleton characterization in `FourPointChainPoset` at $y = a$,
together with the sharp characterizations at $y = a$ and $y = c$:
1. `{FourPointChainPoset.x 0}` is finite and meets `Set.range FourPointChainPoset.x`, yet
   `¬ Order.SetWayBelow {FourPointChainPoset.x 0} {.a}`.
2. For finite `F : Set FourPointChainPoset`, `Order.SetWayBelow F {.a}` holds if and only if
   `FourPointChainPoset.a ∈ F` and `(F ∩ Set.range FourPointChainPoset.x).Nonempty`.
3. For finite `F : Set FourPointChainPoset`, `Order.SetWayBelow F {.c}` holds if and only if
   `(F ∩ Set.range FourPointChainPoset.x).Nonempty`. -/
theorem erratum_example_3_14_iv_counterexample :
    (({FourPointChainPoset.x 0} : Set FourPointChainPoset).Finite ∧
      ({FourPointChainPoset.x 0} ∩ Set.range FourPointChainPoset.x).Nonempty ∧
      ¬ Order.SetWayBelow {FourPointChainPoset.x 0} {.a}) ∧
    (∀ F : Set FourPointChainPoset,
      (F.Finite ∧ Order.SetWayBelow F {.a} ↔
        F.Finite ∧ FourPointChainPoset.a ∈ F ∧
          (F ∩ Set.range FourPointChainPoset.x).Nonempty)) ∧
    (∀ F : Set FourPointChainPoset,
      (F.Finite ∧ Order.SetWayBelow F {.c} ↔
        F.Finite ∧ (F ∩ Set.range FourPointChainPoset.x).Nonempty)) := by
  have h_not_a : ¬ Order.SetWayBelow {FourPointChainPoset.x 0} {.a} := by
    intro h
    obtain ⟨_, hd, hdF⟩ := h FourPointChainPoset.a
      (singleton_nonempty FourPointChainPoset.a)
      (directedOn_singleton FourPointChainPoset.a) isLUB_singleton
      ⟨FourPointChainPoset.a, rfl, le_rfl⟩
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hf, hfa⟩ := mem_upperClosure.mp hdF
    rw [mem_singleton_iff.mp hf] at hfa
    cases hfa
  have h_char_a : ∀ F : Set FourPointChainPoset,
      (F.Finite ∧ Order.SetWayBelow F {.a} ↔
        F.Finite ∧ FourPointChainPoset.a ∈ F ∧
          (F ∩ Set.range FourPointChainPoset.x).Nonempty) := by
    intro F
    refine ⟨fun ⟨hFfin, hFa⟩ ↦ ⟨hFfin, ?_, ?_⟩, fun ⟨hFfin, haF, ⟨_, hxF, n, hxn⟩⟩ ↦ ⟨hFfin, ?_⟩⟩
    · obtain ⟨_, hd, hdF⟩ := hFa FourPointChainPoset.a
        (singleton_nonempty FourPointChainPoset.a)
        (directedOn_singleton FourPointChainPoset.a) isLUB_singleton
        ⟨FourPointChainPoset.a, rfl, le_rfl⟩
      rw [mem_singleton_iff.mp hd] at hdF
      obtain ⟨f, hf, hfa⟩ := mem_upperClosure.mp hdF
      cases f with
      | a => exact hf
      | b | c | d | x _ => cases hfa
    · obtain ⟨_, hd, hdF⟩ := hFa FourPointChainPoset.c
        (Set.range_nonempty FourPointChainPoset.x)
        FourPointChainPoset.directedOn_range_x FourPointChainPoset.isLUB_range_x
        ⟨FourPointChainPoset.a, rfl, trivial⟩
      obtain ⟨n, rfl⟩ := hd
      obtain ⟨f, hf, hfx⟩ := mem_upperClosure.mp hdF
      cases f with
      | a | b | c | d => cases hfx
      | x m => exact ⟨.x m, hf, m, rfl⟩
    · subst hxn
      refine (FourPointChainPoset.setWayBelow_pair_a n).mono ?_ subset_upperClosure
      rintro z hz
      obtain ⟨g, hg, hgz⟩ := mem_upperClosure.mp hz
      rcases hg with rfl | hgx
      · exact mem_upperClosure.mpr ⟨.a, haF, hgz⟩
      · rw [mem_singleton_iff.mp hgx] at hgz
        exact mem_upperClosure.mpr ⟨.x n, hxF, hgz⟩
  have h_char_c : ∀ F : Set FourPointChainPoset,
      (F.Finite ∧ Order.SetWayBelow F {.c} ↔
        F.Finite ∧ (F ∩ Set.range FourPointChainPoset.x).Nonempty) := by
    intro F
    refine ⟨fun ⟨hFfin, hFc⟩ ↦ ⟨hFfin, ?_⟩, fun ⟨hFfin, ⟨_, hxF, n, hxn⟩⟩ ↦ ⟨hFfin, ?_⟩⟩
    · obtain ⟨_, hd, hdF⟩ := hFc FourPointChainPoset.c
        (Set.range_nonempty FourPointChainPoset.x)
        FourPointChainPoset.directedOn_range_x FourPointChainPoset.isLUB_range_x
        ⟨FourPointChainPoset.c, rfl, le_rfl⟩
      obtain ⟨n, rfl⟩ := hd
      obtain ⟨f, hf, hfx⟩ := mem_upperClosure.mp hdF
      cases f with
      | a | b | c | d => cases hfx
      | x m => exact ⟨.x m, hf, m, rfl⟩
    · subst hxn
      exact (FourPointChainPoset.setWayBelow_x_c n).mono_subset
        (singleton_subset_iff.mpr hxF) Subset.rfl
  exact ⟨⟨finite_singleton _, ⟨.x 0, rfl, 0, rfl⟩, h_not_a⟩, h_char_a, h_char_c⟩

/-- Companion counterexample to the overbroad singleton characterization in `FourPointChainPoset`
at $y = b$, together with the sharp characterization at $y = b$:
1. `{FourPointChainPoset.x 0}` is finite and meets `Set.range FourPointChainPoset.x`, yet
   `¬ Order.SetWayBelow {FourPointChainPoset.x 0} {.b}`.
2. For finite `F : Set FourPointChainPoset`, `Order.SetWayBelow F {.b}` holds if and only if
   `(F ∩ Set.Iic .b).Nonempty` (i.e. `a ∈ F ∨ b ∈ F`) and
   `(F ∩ Set.range FourPointChainPoset.x).Nonempty`. -/
theorem erratum_example_3_14_iv_counterexample_b :
    (({FourPointChainPoset.x 0} : Set FourPointChainPoset).Finite ∧
      ({FourPointChainPoset.x 0} ∩ Set.range FourPointChainPoset.x).Nonempty ∧
      ¬ Order.SetWayBelow {FourPointChainPoset.x 0} {.b}) ∧
    (∀ F : Set FourPointChainPoset,
      (F.Finite ∧ Order.SetWayBelow F {.b} ↔
        F.Finite ∧ (F ∩ Set.Iic .b).Nonempty ∧
          (F ∩ Set.range FourPointChainPoset.x).Nonempty)) := by
  have h_not_b : ¬ Order.SetWayBelow {FourPointChainPoset.x 0} {.b} := by
    intro h
    obtain ⟨_, hd, hdF⟩ := h FourPointChainPoset.b
      (singleton_nonempty FourPointChainPoset.b)
      (directedOn_singleton FourPointChainPoset.b) isLUB_singleton
      ⟨FourPointChainPoset.b, rfl, le_rfl⟩
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hf, hfb⟩ := mem_upperClosure.mp hdF
    rw [mem_singleton_iff.mp hf] at hfb
    cases hfb
  refine ⟨⟨finite_singleton _, ⟨.x 0, rfl, 0, rfl⟩, h_not_b⟩, fun F ↦ ?_⟩
  refine ⟨fun ⟨hFfin, hFb⟩ ↦ ⟨hFfin, ?_, ?_⟩,
    fun ⟨hFfin, ⟨f₁, hf₁F, hf₁b⟩, ⟨_, hxF, n, hxn⟩⟩ ↦ ⟨hFfin, ?_⟩⟩
  · obtain ⟨_, hd, hdF⟩ := hFb FourPointChainPoset.b
      (singleton_nonempty FourPointChainPoset.b)
      (directedOn_singleton FourPointChainPoset.b) isLUB_singleton
      ⟨FourPointChainPoset.b, rfl, le_rfl⟩
    rw [mem_singleton_iff.mp hd] at hdF
    obtain ⟨f, hf, hfb⟩ := mem_upperClosure.mp hdF
    exact ⟨f, hf, hfb⟩
  · obtain ⟨_, hd, hdF⟩ := hFb FourPointChainPoset.c
      (Set.range_nonempty FourPointChainPoset.x)
      FourPointChainPoset.directedOn_range_x FourPointChainPoset.isLUB_range_x
      ⟨FourPointChainPoset.b, rfl, trivial⟩
    obtain ⟨n, rfl⟩ := hd
    obtain ⟨f, hf, hfx⟩ := mem_upperClosure.mp hdF
    cases f with
    | a | b | c | d => cases hfx
    | x m => exact ⟨.x m, hf, m, rfl⟩
  · subst hxn
    refine (FourPointChainPoset.setWayBelow_pair_b n).mono ?_ subset_upperClosure
    rintro z hz
    obtain ⟨g, hg, hgz⟩ := mem_upperClosure.mp hz
    rcases hg with rfl | hgx
    · exact mem_upperClosure.mpr ⟨f₁, hf₁F, hf₁b.trans hgz⟩
    · rw [mem_singleton_iff.mp hgx] at hgz
      exact mem_upperClosure.mpr ⟨.x n, hxF, hgz⟩

/-- Direct refutation of the paper's overbroad universal singleton characterization in
`FourPointChainPoset` across `{a, b, c}` for nonempty finite subsets `F`. -/
theorem erratum_example_3_14_iv_disproof :
    ¬ (∀ x ∈ ({FourPointChainPoset.a, .b, .c} : Set FourPointChainPoset),
      ∀ F : Set FourPointChainPoset, F.Nonempty →
        ((F.Finite ∧ Order.SetWayBelow F {x}) ↔
          (F.Finite ∧ (F ∩ Set.range FourPointChainPoset.x).Nonempty))) := by
  intro h
  obtain ⟨hfin, hne, hnot⟩ := erratum_example_3_14_iv_counterexample.1
  exact hnot ((h .a (Or.inl rfl) {FourPointChainPoset.x 0} (singleton_nonempty _)).mpr ⟨hfin,
    hne⟩).2

end Papers.arxiv_2211_14707

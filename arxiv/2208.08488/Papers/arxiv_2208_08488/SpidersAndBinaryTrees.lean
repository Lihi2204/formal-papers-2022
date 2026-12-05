module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree
public import Papers.arxiv_2208_08488.Defs

import Mathlib.Data.Nat.Dist

/-!
# Odd Prime Labelings of Spider Graphs and Perfect Binary Trees

This module formalizes the first two results of Section 4 (*Trees*, ) of
Holly Carter and N. Bradley Fox, *Odd Prime Graph Labelings* (`arXiv:2208.08488v1`), under
standard Lean axioms, supporting `SimpleGraph.AllTreesOddPrimeConjecture`.

## Main declarations

* `Papers.arxiv_2208_08488.spiderGraphIsoOfEquiv`,
  `Papers.arxiv_2208_08488.isOddPrime_spiderGraph`,
  `Papers.arxiv_2208_08488.isOddPrime_of_isTree_of_subsingleton_three_le_degree`:
  every finite spider graph `SimpleGraph.spiderGraph arms` and every finite tree with at most one
  vertex of degree at least `3` is odd prime.
* `Papers.arxiv_2208_08488.perfectBinaryTreeRank`,
  `Papers.arxiv_2208_08488.perfectBinaryTreeRank_root`,
  `Papers.arxiv_2208_08488.perfectBinaryTreeRank_left`,
  `Papers.arxiv_2208_08488.perfectBinaryTreeRank_right`,
  `Papers.arxiv_2208_08488.perfectBinaryTreeRank_lt`,
  `Papers.arxiv_2208_08488.perfectBinaryTreeRank_injective`,
  `Papers.arxiv_2208_08488.isOddPrimeLabeling_perfectBinaryTree`,
  `Papers.arxiv_2208_08488.isOddPrime_perfectBinaryTree`,
  `Papers.arxiv_2208_08488.isOddPrime_perfectBinaryTree_of_iso`:
  recursive index rank on `SimpleGraph.PerfectBinaryTreeVertex h` and proof that
  `SimpleGraph.perfectBinaryTree h` (and every isomorphic graph) is odd prime for all `h : ℕ`.

## Source correspondence

* Section 4 (, spider graphs): `spiderGraphIsoOfEquiv`,
  `isOddPrime_spiderGraph`, `isOddPrime_of_isTree_of_subsingleton_three_le_degree`.
* Section 4 (, perfect binary trees): `perfectBinaryTreeRank`,
  `perfectBinaryTreeRank_lt`, `perfectBinaryTreeRank_injective`,
  `isOddPrimeLabeling_perfectBinaryTree`, `isOddPrime_perfectBinaryTree`,
  `isOddPrime_perfectBinaryTree_of_iso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### 1. Spider graphs and trees with at most one vertex of degree at least 3 -/

section SpiderGraphs

/-- Graph isomorphism on `SimpleGraph.spiderGraph` induced by reindexing the arm index type along
`e : ι ≃ κ`. -/
def spiderGraphIsoOfEquiv {ι κ : Type*} (e : ι ≃ κ) (arms : κ → ℕ) :
    spiderGraph (arms ∘ e) ≃g spiderGraph arms where
  toFun
    | none => none
    | some ⟨i, k⟩ => some ⟨e i, k⟩
  invFun
    | none => none
    | some ⟨j, k⟩ => some ⟨e.symm j, Fin.cast (by simp) k⟩
  left_inv
    | none => rfl
    | some ⟨i, k⟩ => by
      refine congrArg some (Sigma.ext (e.symm_apply_apply i) ?_)
      exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv
    | none => rfl
    | some ⟨j, k⟩ => by
      refine congrArg some (Sigma.ext (e.apply_symm_apply j) ?_)
      exact (Fin.heq_ext_iff (by simp)).mpr rfl
  map_rel_iff' {u v} := by
    rcases u with _ | ⟨i₁, k₁⟩ <;> rcases v with _ | ⟨i₂, k₂⟩
    · simp
    · simp
    · simp
    · simp only [Equiv.coe_fn_mk, spiderGraph_adj_some_some]
      exact ⟨fun ⟨h, hd⟩ ↦ ⟨e.injective h, hd⟩, fun ⟨h, hd⟩ ↦ ⟨congrArg e h, hd⟩⟩

private def spiderArmOffset {m : ℕ} (arms : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.Iio i, arms j

private lemma spiderArmOffset_add_le {m : ℕ} (arms : Fin m → ℕ) {i₁ i₂ : Fin m}
    (h : i₁ < i₂) : spiderArmOffset arms i₁ + arms i₁ ≤ spiderArmOffset arms i₂ := by
  dsimp only [spiderArmOffset]
  have hnot : i₁ ∉ Finset.Iio i₁ := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact Finset.mem_Iio.mpr h
  · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hj').trans h)

private lemma spiderArmOffset_add_le_sum {m : ℕ} (arms : Fin m → ℕ) (i : Fin m) :
    spiderArmOffset arms i + arms i ≤ ∑ j : Fin m, arms j := by
  dsimp only [spiderArmOffset]
  have hnot : i ∉ Finset.Iio i := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private def spiderRank {m : ℕ} (arms : Fin m → ℕ) :
    Option (Σ i : Fin m, Fin (arms i)) → ℕ
  | none => 0
  | some ⟨i, k⟩ => 1 + spiderArmOffset arms i + k.val

private lemma isOddPrime_spiderGraph_fin {m : ℕ} (arms : Fin m → ℕ) :
    (spiderGraph arms).IsOddPrime := by
  refine isOddPrime_of_index (spiderRank arms) ?_ ?_ ?_
  · rintro (none | ⟨i₁, k₁⟩) (none | ⟨i₂, k₂⟩) h
    · rfl
    · dsimp only [spiderRank] at h; omega
    · dsimp only [spiderRank] at h; omega
    · dsimp only [spiderRank] at h
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have := spiderArmOffset_add_le arms hlt
        have := k₁.isLt
        omega
      · congr 2
        exact Fin.ext (by omega)
      · have := spiderArmOffset_add_le arms hgt
        have := k₂.isLt
        omega
  · intro v
    have hcard :
        Fintype.card (Option (Σ i : Fin m, Fin (arms i))) = (∑ i : Fin m, arms i) + 1 := by
      simp [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    rw [hcard]
    rcases v with none | ⟨i, k⟩
    · exact Nat.succ_pos _
    · dsimp only [spiderRank]
      have := spiderArmOffset_add_le_sum arms i
      have := k.isLt
      omega
  · rintro (none | ⟨i₁, k₁⟩) (none | ⟨i₂, k₂⟩) hadj
    · exact hadj.elim
    · dsimp only [spiderRank]
      exact Nat.coprime_one_left _
    · dsimp only [spiderRank]
      exact Nat.coprime_one_right _
    · rw [spiderGraph_adj_some_some] at hadj
      rcases hadj with ⟨hij, hk | hk⟩
      · dsimp only at hij hk
        subst hij
        exact nat_coprime_of_odd_of_dist_eq_two ⟨_, rfl⟩
          (Or.inl (by dsimp only [spiderRank]; omega))
      · dsimp only at hij hk
        subst hij
        exact nat_coprime_of_odd_of_dist_eq_two ⟨_, rfl⟩
          (Or.inr (by dsimp only [spiderRank]; omega))

/-- Every finite spider graph `spiderGraph arms` is odd prime: the center `none` receives `1` and
each arm receives consecutive odd integers outward from the center. -/
theorem isOddPrime_spiderGraph {ι : Type*} [Fintype ι] (arms : ι → ℕ) :
    (spiderGraph arms).IsOddPrime := by
  let e := Fintype.equivFin ι
  exact (spiderGraphIsoOfEquiv e.symm arms).isOddPrime_iff.mp
    (isOddPrime_spiderGraph_fin (arms ∘ e.symm))

private lemma walk_split_last_aux {V : Type*} {G : SimpleGraph V} {c : V} (k : ℕ) :
    ∀ {a b : V} (pr : G.Walk a b),
      pr.IsPath → c ∉ pr.support → pr.length = k + 2 →
      ∃ (y : V) (q : G.Walk b y),
        G.Adj y a ∧ q.IsPath ∧ c ∉ q.support ∧ q.length = k + 1 ∧
        a ≠ q.reverse.getVert 1 ∧ G.Adj (q.reverse.getVert 1) y
  | _, _, .nil, _, _, hlen => by simp at hlen
  | _, _, .cons _ .nil, _, _, hlen => by simp at hlen
  | a, _, .cons (v := y) h₁ (.cons (v := z) h₂ s), hpr, hcpr, hlen => by
    refine ⟨y, (Walk.cons h₂ s).reverse, h₁.symm, hpr.of_cons.reverse, ?_, ?_, ?_, ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse]
      exact fun hm ↦ hcpr (List.mem_cons_of_mem _ hm)
    · rw [Walk.length_reverse]
      rw [Walk.length_cons, Walk.length_cons] at hlen
      rw [Walk.length_cons]
      omega
    · rw [Walk.reverse_reverse, Walk.getVert_cons_succ, Walk.getVert_zero]
      have hnodup : (Walk.cons h₁ (Walk.cons h₂ s)).support.Nodup := hpr.support_nodup
      rw [Walk.support_cons] at hnodup
      have hnot : a ∉ (Walk.cons h₂ s).support := (List.nodup_cons.mp hnodup).1
      rw [Walk.support_cons, List.mem_cons] at hnot
      exact fun hne ↦ hnot (Or.inr (hne ▸ Walk.start_mem_support s))
    · rw [Walk.reverse_reverse, Walk.getVert_cons_succ, Walk.getVert_zero]
      exact h₂.symm

private lemma walk_split_last {V : Type*} {G : SimpleGraph V} {c : V}
    {k : ℕ} {u w : V} (p : G.Walk u w)
    (hp : p.IsPath) (hc : c ∉ p.support) (hlen : p.length = k + 2) :
    ∃ (y : V) (q : G.Walk u y),
      G.Adj y w ∧ q.IsPath ∧ c ∉ q.support ∧ q.length = k + 1 ∧
      w ≠ q.reverse.getVert 1 ∧ G.Adj (q.reverse.getVert 1) y :=
  walk_split_last_aux k p.reverse hp.reverse (by simpa using hc) (by simp [hlen])

private lemma walk_exists_unique_degree_le_two_step {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hT : G.IsTree) (c : V)
    (hdeg : ∀ w : V, w ≠ c → G.degree w ≤ 2) :
    ∀ (k : ℕ) (u : V) (_hcu : G.Adj c u) (w₁ w₂ : V)
      (p₁ : G.Walk u w₁) (p₂ : G.Walk u w₂),
      p₁.IsPath → p₂.IsPath → c ∉ p₁.support → c ∉ p₂.support →
      p₁.length = k → p₂.length = k → w₁ = w₂
  | 0, _, _, _, _, p₁, p₂, _, _, _, _, hk1, hk2 => by
    cases p₁ <;> cases p₂ <;> simp at hk1 hk2 ⊢
  | 1, u, hcu, w₁, w₂, p₁, p₂, _, _, hc₁, hc₂, hk1, hk2 => by
    classical
    cases p₁ with
    | nil => simp at hk1
    | cons hu1 q₁ =>
      cases q₁ with
      | cons _ _ => simp at hk1
      | nil =>
        cases p₂ with
        | nil => simp at hk2
        | cons hu2 q₂ =>
          cases q₂ with
          | cons _ _ => simp at hk2
          | nil =>
            have huc : u ≠ c := (G.ne_of_adj hcu).symm
            have hdeg_u := hdeg u huc
            have hw1_ne : w₁ ≠ c := fun h ↦ hc₁ (h ▸ Walk.end_mem_support _)
            have hw2_ne : w₂ ≠ c := fun h ↦ hc₂ (h ▸ Walk.end_mem_support _)
            by_contra hne
            have hsub : ({c, w₁, w₂} : Finset V) ⊆ G.neighborFinset u := by
              intro x hx
              rcases Finset.mem_insert.mp hx with hxc | hx
              · rw [hxc]; exact (G.mem_neighborFinset u c).mpr hcu.symm
              · rcases Finset.mem_insert.mp hx with hxw₁ | hx
                · rw [hxw₁]; exact (G.mem_neighborFinset u w₁).mpr hu1
                · rw [Finset.mem_singleton.mp hx]
                  exact (G.mem_neighborFinset u w₂).mpr hu2
            have hcnot : c ∉ ({w₁, w₂} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hw1_ne.symm, hw2_ne.symm⟩
            have hw1not : w₁ ∉ ({w₂} : Finset V) := by
              simp only [Finset.mem_singleton]
              exact hne
            have hcard3 : ({c, w₁, w₂} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem hcnot, Finset.card_insert_of_notMem hw1not,
                Finset.card_singleton]
            have hle := Finset.card_le_card hsub
            rw [hcard3, card_neighborFinset_eq_degree] at hle
            omega
  | k + 2, u, hcu, w₁, w₂, p₁, p₂, hp₁, hp₂, hc₁, hc₂, hk1, hk2 => by
    classical
    obtain ⟨y₁, q₁, hy1, hq1_path, hq1_c, hq1_len, hw1z1, hz1⟩ :=
      walk_split_last p₁ hp₁ hc₁ hk1
    obtain ⟨y₂, q₂, hy2, hq2_path, hq2_c, hq2_len, hw2z2, hz2⟩ :=
      walk_split_last p₂ hp₂ hc₂ hk2
    have hy_eq : y₁ = y₂ :=
      walk_exists_unique_degree_le_two_step hT c hdeg (k + 1) u hcu y₁ y₂ q₁ q₂
        hq1_path hq2_path hq1_c hq2_c hq1_len hq2_len
    subst hy_eq
    have hq_eq : q₁ = q₂ :=
      ((isTree_iff_existsUnique_path.mp hT).2 u y₁).unique hq1_path hq2_path
    subst hq_eq
    set z := q₁.reverse.getVert 1
    have hy1_ne_c : y₁ ≠ c := fun h ↦ hq1_c (h ▸ Walk.end_mem_support _)
    have hdeg_y := hdeg y₁ hy1_ne_c
    by_contra hne
    have hsub : ({z, w₁, w₂} : Finset V) ⊆ G.neighborFinset y₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxz | hx
      · rw [hxz]; exact (G.mem_neighborFinset y₁ z).mpr hz1.symm
      · rcases Finset.mem_insert.mp hx with hxw₁ | hx
        · rw [hxw₁]; exact (G.mem_neighborFinset y₁ w₁).mpr hy1
        · rw [Finset.mem_singleton.mp hx]
          exact (G.mem_neighborFinset y₁ w₂).mpr hy2
    have hznot : z ∉ ({w₁, w₂} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hw1z1.symm, hw2z2.symm⟩
    have hw1not : w₁ ∉ ({w₂} : Finset V) := by
      simp only [Finset.mem_singleton]
      exact hne
    have hcard3 : ({z, w₁, w₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem hznot, Finset.card_insert_of_notMem hw1not,
        Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard3, card_neighborFinset_eq_degree] at hle
    omega

/-- Every finite tree `G` having at most one vertex of degree at least `3` (spider / starlike
tree) admits an odd prime labeling. -/
theorem isOddPrime_of_isTree_of_subsingleton_three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hT : G.IsTree)
    (hdeg : Set.Subsingleton {v : V | 3 ≤ G.degree v}) : G.IsOddPrime := by
  classical
  by_cases hcard1 : Fintype.card V ≤ 1
  · have hss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have hbot : G ≤ ⊥ := fun u v hadj ↦ False.elim (G.ne_of_adj hadj (Subsingleton.elim u v))
    exact isOddPrime_bot.of_le hbot
  · have hex_c : ∃ c : V, ∀ w : V, w ≠ c → G.degree w ≤ 2 := by
      by_cases h3 : ∃ v : V, 3 ≤ G.degree v
      · rcases h3 with ⟨c, hc⟩
        refine ⟨c, fun w hwc ↦ ?_⟩
        by_contra! hgt
        exact hwc (hdeg hgt hc)
      · push Not at h3
        obtain ⟨c⟩ := hT.connected.nonempty
        exact ⟨c, fun w _ ↦ Nat.lt_succ_iff.mp (h3 w)⟩
    rcases hex_c with ⟨c, hc_deg⟩
    let Arms := ↥(G.neighborFinset c)
    let S : Arms → Finset V := fun u ↦
      Finset.univ.filter fun w ↦ ∃ p : G.Walk u.1 w, p.IsPath ∧ c ∉ p.support
    let arms : Arms → ℕ := fun u ↦ (S u).card
    have hcover : ∀ w : V, w ≠ c → ∃ u : Arms, w ∈ S u := fun w hwc ↦ by
      obtain ⟨γ, hγ, _⟩ := (isTree_iff_existsUnique_path.mp hT).2 c w
      cases γ with
      | nil => exact absurd rfl hwc
      | @cons _ x _ hcx q =>
        refine ⟨⟨x, (G.mem_neighborFinset c x).mpr hcx⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, q, hγ.of_cons, (List.nodup_cons.mp hγ.support_nodup).1⟩⟩
    have hwalk_uniq : ∀ {u₁ u₂ : Arms} {w : V}
        (p₁ : G.Walk u₁.1 w) (p₂ : G.Walk u₂.1 w),
        p₁.IsPath → p₂.IsPath → c ∉ p₁.support → c ∉ p₂.support →
        u₁ = u₂ ∧ p₁.length = p₂.length := by
      intro u₁ u₂ w p₁ p₂ hp1 hp2 hc1 hc2
      have hγ1 : (Walk.cons ((G.mem_neighborFinset c u₁.1).mp u₁.2) p₁).IsPath := hp1.cons hc1
      have hγ2 : (Walk.cons ((G.mem_neighborFinset c u₂.1).mp u₂.2) p₂).IsPath :=
        hp2.cons hc2
      have heq := ((isTree_iff_existsUnique_path.mp hT).2 c w).unique hγ1 hγ2
      have hval : u₁.1 = u₂.1 := by
        have hg := congrArg (fun γ ↦ γ.getVert 1) heq
        simpa [Walk.getVert_cons_succ, Walk.getVert_zero] using hg
      refine ⟨Subtype.ext hval, ?_⟩
      have hlen := congrArg Walk.length heq
      simp only [Walk.length_cons] at hlen
      omega
    have hdisj : ∀ (u₁ u₂ : Arms) (w : V), w ∈ S u₁ → w ∈ S u₂ → u₁ = u₂ := by
      intro u₁ u₂ w hw1 hw2
      obtain ⟨p₁, hp1, hc1⟩ := (Finset.mem_filter.mp hw1).2
      obtain ⟨p₂, hp2, hc2⟩ := (Finset.mem_filter.mp hw2).2
      exact (hwalk_uniq p₁ p₂ hp1 hp2 hc1 hc2).1
    have hc_not_mem : ∀ u : Arms, c ∉ S u := fun u hc ↦ by
      obtain ⟨_, _, hcm⟩ := (Finset.mem_filter.mp hc).2
      exact hcm (Walk.end_mem_support _)
    have hlt_arms : ∀ {u : Arms} {w : V} (p : G.Walk u.1 w),
        p.IsPath → c ∉ p.support → p.length < arms u := by
      intro u w p hp hc
      have hsub : p.support.toFinset ⊆ S u := by
        intro x hx
        have hxp : x ∈ p.support := List.mem_toFinset.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, p.takeUntil x hxp,
          hp.takeUntil hxp, fun hcx ↦ hc (Walk.support_takeUntil_subset_support p hxp hcx)⟩
      have hcard_supp : p.support.toFinset.card = p.length + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
      have hle := Finset.card_le_card hsub
      dsimp only [arms]
      omega
    let armOf : ∀ w : V, w ≠ c → Arms := fun w hwc ↦ (hcover w hwc).choose
    have hmem_armOf : ∀ (w : V) (hwc : w ≠ c), w ∈ S (armOf w hwc) :=
      fun w hwc ↦ (hcover w hwc).choose_spec
    let lenOf : ∀ w : V, w ≠ c → ℕ :=
      fun w hwc ↦ (Finset.mem_filter.mp (hmem_armOf w hwc)).2.choose.length
    have hlen_lt : ∀ (w : V) (hwc : w ≠ c), lenOf w hwc < arms (armOf w hwc) := fun w hwc ↦ by
      have hspec := (Finset.mem_filter.mp (hmem_armOf w hwc)).2.choose_spec
      exact hlt_arms _ hspec.1 hspec.2
    let toSpider : V → Option (Σ u : Arms, Fin (arms u)) := fun w ↦
      if h : w = c then none else some ⟨armOf w h, ⟨lenOf w h, hlen_lt w h⟩⟩
    have htoSpider_eq : ∀ {w : V} (hwc : w ≠ c) {u : Arms} (p : G.Walk u.1 w)
        (hp : p.IsPath) (hc : c ∉ p.support),
        toSpider w = some ⟨u, ⟨p.length, hlt_arms p hp hc⟩⟩ := by
      intro w hwc u p hp hc
      dsimp only [toSpider]
      simp only [hwc, ↓reduceDIte]
      have hspec := (Finset.mem_filter.mp (hmem_armOf w hwc)).2.choose_spec
      obtain ⟨hu, hlen⟩ := hwalk_uniq _ p hspec.1 hp hspec.2 hc
      congr 1
      refine Sigma.ext hu ?_
      cases hu
      exact (Fin.heq_ext_iff rfl).mpr hlen
    have walk_uniq_step : ∀ {u₁ u₂ : Arms} (hu : u₁ = u₂) {w₁ w₂ : V}
        (p₁ : G.Walk u₁.1 w₁) (p₂ : G.Walk u₂.1 w₂),
        p₁.IsPath → p₂.IsPath → c ∉ p₁.support → c ∉ p₂.support →
        p₁.length = p₂.length → w₁ = w₂ := by
      intro u₁ u₂ hu w₁ w₂ p₁ p₂ hp1 hp2 hc1 hc2 hlen
      subst hu
      exact walk_exists_unique_degree_le_two_step hT c hc_deg p₁.length u₁.1
        ((G.mem_neighborFinset c u₁.1).mp u₁.2) w₁ w₂ p₁ p₂ hp1 hp2 hc1 hc2 rfl hlen.symm
    have hinj : Function.Injective toSpider := by
      intro v₁ v₂ h
      by_cases h1 : v₁ = c <;> by_cases h2 : v₂ = c
      · exact h1.trans h2.symm
      · simp [toSpider, h1, h2] at h
      · simp [toSpider, h1, h2] at h
      · simp only [toSpider, h1, h2, ↓reduceDIte, Option.some.injEq] at h
        have hu : armOf v₁ h1 = armOf v₂ h2 := congrArg Sigma.fst h
        have hval : lenOf v₁ h1 = lenOf v₂ h2 :=
          congrArg (fun x : (Σ u : Arms, Fin (arms u)) ↦ x.2.val) h
        have hspec1 := (Finset.mem_filter.mp (hmem_armOf v₁ h1)).2.choose_spec
        have hspec2 := (Finset.mem_filter.mp (hmem_armOf v₂ h2)).2.choose_spec
        exact walk_uniq_step hu _ _ hspec1.1 hspec2.1 hspec1.2 hspec2.2 hval
    have hcard_eq : Fintype.card V = Fintype.card (Option (Σ u : Arms, Fin (arms u))) := by
      have hbi : (Finset.univ \ {c} : Finset V) = Finset.univ.biUnion S := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
          Finset.mem_biUnion]
        exact ⟨hcover w, fun ⟨u, hu⟩ hwc ↦ hc_not_mem u (hwc ▸ hu)⟩
      have hpw : ∀ u₁ ∈ (Finset.univ : Finset Arms), ∀ u₂ ∈ (Finset.univ : Finset Arms),
          u₁ ≠ u₂ → Disjoint (S u₁) (S u₂) := fun u₁ _ u₂ _ hne ↦
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦ hne (hdisj u₁ u₂ w hw1 hw2)
      have hc_univ : (Finset.univ \ {c} : Finset V).card = Fintype.card V - 1 := by
        rw [Finset.card_sdiff]
        simp
      rw [hbi, Finset.card_biUnion hpw] at hc_univ
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
      dsimp only [arms]
      omega
    have hbij : Function.Bijective toSpider :=
      (Fintype.bijective_iff_injective_and_card toSpider).mpr ⟨hinj, hcard_eq⟩
    let e : V ≃ Option (Σ u : Arms, Fin (arms u)) := Equiv.ofBijective toSpider hbij
    have hadj_c : ∀ {w : V}, G.Adj c w → (spiderGraph arms).Adj none (toSpider w) := by
      intro w hcw
      have hwc : w ≠ c := (G.ne_of_adj hcw).symm
      let u : Arms := ⟨w, (G.mem_neighborFinset c w).mpr hcw⟩
      have hc_nil : c ∉ (Walk.nil : G.Walk u.1 w).support := by
        simp only [Walk.support_nil, List.mem_singleton]
        exact fun h ↦ hwc (by simpa [u] using h.symm)
      rw [htoSpider_eq hwc (Walk.nil : G.Walk u.1 w) Walk.IsPath.nil hc_nil]
      simp
    have hadj_ne : ∀ {v₁ v₂ : V} (hv1 : v₁ ≠ c) (hv2 : v₂ ≠ c),
        G.Adj v₁ v₂ → (spiderGraph arms).Adj (toSpider v₁) (toSpider v₂) := by
      intro v₁ v₂ hv1 hv2 hadj
      let u₁ := armOf v₁ hv1
      let p₁ := (Finset.mem_filter.mp (hmem_armOf v₁ hv1)).2.choose
      have hp1 := (Finset.mem_filter.mp (hmem_armOf v₁ hv1)).2.choose_spec
      rw [htoSpider_eq hv1 p₁ hp1.1 hp1.2]
      by_cases hv2_mem : v₂ ∈ p₁.support
      · let q := p₁.takeUntil v₂ hv2_mem
        have hq_path : q.IsPath := hp1.1.takeUntil hv2_mem
        have hq_c : c ∉ q.support := fun hm ↦
          hp1.2 (Walk.support_takeUntil_subset_support p₁ hv2_mem hm)
        rw [htoSpider_eq hv2 q hq_path hq_c, spiderGraph_adj_some_some]
        refine ⟨rfl, Or.inr ?_⟩
        have hdrop_path : (p₁.dropUntil v₂ hv2_mem).IsPath := hp1.1.dropUntil hv2_mem
        have hadj_path : (Walk.cons hadj.symm Walk.nil : G.Walk v₂ v₁).IsPath :=
          Walk.IsPath.nil.cons (by simp [(G.ne_of_adj hadj).symm])
        have hdrop_eq := ((isTree_iff_existsUnique_path.mp hT).2 v₂ v₁).unique hdrop_path hadj_path
        have hadd := congrArg Walk.length (p₁.take_spec hv2_mem)
        rw [Walk.length_append, hdrop_eq, Walk.length_cons, Walk.length_nil] at hadd
        change q.length + 1 = p₁.length
        omega
      · let q := p₁.concat hadj
        have hq_path : q.IsPath := hp1.1.concat hv2_mem hadj
        have hq_c : c ∉ q.support := by
          rw [Walk.support_concat]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hp1.2, hv2.symm⟩
        rw [htoSpider_eq hv2 q hq_path hq_c, spiderGraph_adj_some_some]
        refine ⟨rfl, Or.inl ?_⟩
        change p₁.length + 1 = q.length
        rw [Walk.length_concat]
    have hadj_spider : ∀ {v₁ v₂ : V}, G.Adj v₁ v₂ →
        (spiderGraph arms).Adj (toSpider v₁) (toSpider v₂) := by
      intro v₁ v₂ hadj
      by_cases h1 : v₁ = c <;> by_cases h2 : v₂ = c
      · subst h1; subst h2; exact False.elim (G.loopless.irrefl _ hadj)
      · subst h1
        have hto : toSpider v₁ = none := by simp [toSpider]
        rw [hto]
        exact hadj_c hadj
      · subst h2
        have hto : toSpider v₂ = none := by simp [toSpider]
        rw [hto]
        exact (hadj_c hadj.symm).symm
      · exact hadj_ne h1 h2 hadj
    let H : SimpleGraph V := (spiderGraph arms).comap e
    have hle : G ≤ H := fun v₁ v₂ hadj ↦ hadj_spider hadj
    have hiso : H ≃g spiderGraph arms :=
      { toEquiv := e, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact (hiso.isOddPrime_iff.mpr (isOddPrime_spiderGraph arms)).of_le hle

end SpiderGraphs

/-! ### 2. Perfect binary trees -/

section PerfectBinaryTrees

private lemma natDist_two_mul_add (a b c : ℕ) :
    Nat.dist (2 * a + c) (2 * b + c) = 2 * Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.dist_eq_sub_of_le (by omega)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right (by omega)]
    omega

/-- Recursive vertex rank on `PerfectBinaryTreeVertex h` taking values in
`{0, ..., 2 ^ (h + 1) - 2}`, mapping `.root ↦ 0`, `.left u ↦ 2 * r + 1`, and
`.right u ↦ 2 * r + 2`. Under `v ↦ 2 * perfectBinaryTreeRank v + 1`, a vertex at depth `k` with
odd label `x` has children labeled `x + 2 ^ (k + 1)` and `x + 2 ^ (k + 2)`. -/
def perfectBinaryTreeRank : {h : ℕ} → PerfectBinaryTreeVertex h → ℕ
  | _, .root => 0
  | _, .left u => 2 * perfectBinaryTreeRank u + 1
  | _, .right u => 2 * perfectBinaryTreeRank u + 2

/-- Rank of the root vertex of `PerfectBinaryTreeVertex h`. -/
@[simp, grind =]
theorem perfectBinaryTreeRank_root {h : ℕ} :
    perfectBinaryTreeRank (.root : PerfectBinaryTreeVertex h) = 0 := by rfl

/-- Rank of a left-subtree vertex `.left u` in `PerfectBinaryTreeVertex (h + 1)`. -/
@[simp, grind =]
theorem perfectBinaryTreeRank_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    perfectBinaryTreeRank (.left u) = 2 * perfectBinaryTreeRank u + 1 := by rfl

/-- Rank of a right-subtree vertex `.right u` in `PerfectBinaryTreeVertex (h + 1)`. -/
@[simp, grind =]
theorem perfectBinaryTreeRank_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    perfectBinaryTreeRank (.right u) = 2 * perfectBinaryTreeRank u + 2 := by rfl

/-- Every vertex of `PerfectBinaryTreeVertex h` has rank strictly less than `2 ^ (h + 1) - 1`. -/
theorem perfectBinaryTreeRank_lt {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    perfectBinaryTreeRank u < 2 ^ (h + 1) - 1 := by
  induction h with
  | zero =>
    cases u
    decide
  | succ h ih =>
    have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    cases u with
    | root =>
      rw [perfectBinaryTreeRank_root]
      omega
    | left u =>
      have := ih u
      simp only [perfectBinaryTreeRank_left]
      omega
    | right u =>
      have := ih u
      simp only [perfectBinaryTreeRank_right]
      omega

/-- The rank map `perfectBinaryTreeRank` on `PerfectBinaryTreeVertex h` is injective. -/
theorem perfectBinaryTreeRank_injective {h : ℕ} :
    Function.Injective (@perfectBinaryTreeRank h) := by
  induction h with
  | zero =>
    intro u v _
    cases u
    cases v
    rfl
  | succ h ih =>
    intro u v heq
    cases u <;> cases v
    · rfl
    · simp only [perfectBinaryTreeRank_root, perfectBinaryTreeRank_left] at heq; omega
    · simp only [perfectBinaryTreeRank_root, perfectBinaryTreeRank_right] at heq; omega
    · simp only [perfectBinaryTreeRank_left, perfectBinaryTreeRank_root] at heq; omega
    · simp only [perfectBinaryTreeRank_left] at heq
      exact congrArg PerfectBinaryTreeVertex.left (ih (by omega))
    · simp only [perfectBinaryTreeRank_left, perfectBinaryTreeRank_right] at heq; omega
    · simp only [perfectBinaryTreeRank_right, perfectBinaryTreeRank_root] at heq; omega
    · simp only [perfectBinaryTreeRank_right, perfectBinaryTreeRank_left] at heq; omega
    · simp only [perfectBinaryTreeRank_right] at heq
      exact congrArg PerfectBinaryTreeVertex.right (ih (by omega))

private lemma exists_natDist_perfectBinaryTreeRank_eq_two_pow {h : ℕ}
    {u v : PerfectBinaryTreeVertex h} (hadj : (perfectBinaryTree h).Adj u v) :
    ∃ k : ℕ, Nat.dist (perfectBinaryTreeRank u) (perfectBinaryTreeRank v) = 2 ^ k := by
  induction h with
  | zero => exact False.elim hadj
  | succ h ih =>
    cases u <;> cases v
    · simp only [perfectBinaryTree_adj_root_iff, reduceCtorEq, or_self] at hadj
    · rw [perfectBinaryTree_adj_root_iff] at hadj
      rcases hadj with h | h
      · obtain rfl := PerfectBinaryTreeVertex.left.inj h
        exact ⟨0, rfl⟩
      · cases h
    · rw [perfectBinaryTree_adj_root_iff] at hadj
      rcases hadj with h | h
      · cases h
      · obtain rfl := PerfectBinaryTreeVertex.right.inj h
        exact ⟨1, rfl⟩
    · rw [perfectBinaryTree_adj_left_root] at hadj
      subst hadj
      exact ⟨0, rfl⟩
    · obtain ⟨k, hk⟩ := ih (perfectBinaryTree_adj_left_left.mp hadj)
      refine ⟨k + 1, ?_⟩
      rw [perfectBinaryTreeRank_left, perfectBinaryTreeRank_left, natDist_two_mul_add, hk,
        pow_succ']
    · exact False.elim (not_perfectBinaryTree_adj_left_right _ _ hadj)
    · rw [perfectBinaryTree_adj_right_root] at hadj
      subst hadj
      exact ⟨1, rfl⟩
    · exact False.elim (not_perfectBinaryTree_adj_right_left _ _ hadj)
    · obtain ⟨k, hk⟩ := ih (perfectBinaryTree_adj_right_right.mp hadj)
      refine ⟨k + 1, ?_⟩
      rw [perfectBinaryTreeRank_right, perfectBinaryTreeRank_right, natDist_two_mul_add, hk,
        pow_succ']

/-- Assigning `2 * perfectBinaryTreeRank v + 1` to each vertex `v` defines an odd prime
labeling of `perfectBinaryTree h`. -/
theorem isOddPrimeLabeling_perfectBinaryTree (h : ℕ) :
    (perfectBinaryTree h).IsOddPrimeLabeling (fun v ↦ 2 * perfectBinaryTreeRank v + 1) := by
  rw [isOddPrimeLabeling_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v heq
    dsimp only at heq
    exact perfectBinaryTreeRank_injective (by omega)
  · intro v
    rw [card_perfectBinaryTreeVertex]
    have hv := perfectBinaryTreeRank_lt v
    exact mem_oddLabelSet_iff.mpr ⟨⟨perfectBinaryTreeRank v, rfl⟩, by omega⟩
  · intro u v hadj
    obtain ⟨k, hk⟩ := exists_natDist_perfectBinaryTreeRank_eq_two_pow hadj
    refine nat_coprime_of_odd_of_dist_eq_two_pow (k := k + 1) (by omega)
      ⟨perfectBinaryTreeRank u, rfl⟩ ?_
    rw [pow_succ']
    rcases le_total (perfectBinaryTreeRank u) (perfectBinaryTreeRank v) with huv | hvu
    · rw [Nat.dist_eq_sub_of_le huv] at hk
      exact Or.inl (by omega)
    · rw [Nat.dist_eq_sub_of_le_right hvu] at hk
      exact Or.inr (by omega)

/-- Every perfect binary tree `perfectBinaryTree h` (`h : ℕ`) is odd prime. -/
theorem isOddPrime_perfectBinaryTree (h : ℕ) : (perfectBinaryTree h).IsOddPrime :=
  isOddPrime_iff.mpr ⟨_, isOddPrimeLabeling_perfectBinaryTree h⟩

/-- Every graph isomorphic to a perfect binary tree `perfectBinaryTree h` is odd prime. -/
theorem isOddPrime_perfectBinaryTree_of_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    {h : ℕ} (e : G ≃g perfectBinaryTree h) : G.IsOddPrime :=
  e.isOddPrime_iff.mpr (isOddPrime_perfectBinaryTree h)

end PerfectBinaryTrees

end Papers.arxiv_2208_08488

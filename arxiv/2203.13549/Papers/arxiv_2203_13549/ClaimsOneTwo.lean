module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v3), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2203_13549.Defs
import Mathlib.Data.Fintype.Fin
import Papers.arxiv_2203_13549.WalkSurgery

/-!
# Hamiltonian Paths and Cycle–Path Decompositions in Edge-Maximal Counterexamples

Formalizes the first two structural steps of the main proof in Nikolai Karol, *An existence
criterion for a cycle such that the vertex set beyond this cycle is independent*
(`arXiv:2203.13549v3`, `publicationeng21.11.tex`, lines 173–286).

## Main declarations

* `Papers.arxiv_2203_13549.exists_hamiltonian_path_of_maximal_counterexample`: an edge-maximal
  counterexample on at least `6` vertices with `Fintype.card V ≤ 3 * G.minDegree` has a
  Hamiltonian path.
* `Papers.arxiv_2203_13549.exists_cyclePathDecomp_of_hamiltonian_path`: a Hamiltonian path together
  with `Fintype.card V ≤ 3 * G.minDegree` yields a cycle–path decomposition with cycle length `r`
  satisfying `Fintype.card V + 3 ≤ 3 * r`.
* `Papers.arxiv_2203_13549.exists_max_cyclePathDecomp`: existence of a maximum cycle length `r` in a
  cycle–path decomposition, with `r ≤ Fintype.card V - 2`.
* `Papers.arxiv_2203_13549.card_le_two_mul_max_cyclePathDecomp`: the maximum cycle length `r` in a
  cycle–path decomposition satisfies `Fintype.card V ≤ 2 * r`.

## Source correspondence

* Claim 1 (`publicationeng21.11.tex`, lines 180–241):
  `Papers.arxiv_2203_13549.exists_hamiltonian_path_of_maximal_counterexample`.
* Cycle–path decomposition and maximum cycle length `r` (`publicationeng21.11.tex`, lines 243–261):
  `Papers.arxiv_2203_13549.exists_cyclePathDecomp_of_hamiltonian_path`,
  `Papers.arxiv_2203_13549.exists_max_cyclePathDecomp`.
* Claim 2 (`publicationeng21.11.tex`, lines 263–278):
  `Papers.arxiv_2203_13549.card_le_two_mul_max_cyclePathDecomp`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2203_13549

/-! ### Private general helpers -/

private lemma isIndepSet_mono {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (hsub : ∀ w, w ∈ s → w ∈ t) (hind : G.IsIndepSet t) : G.IsIndepSet s :=
  fun x hx y hy hxy hadj ↦ hind (hsub x hx) (hsub y hy) hxy hadj

private lemma isIndepSet_insert_of_not_adj {V : Type*} {G : SimpleGraph V} {s : Set V} {z : V}
    (hind : G.IsIndepSet s) (hz : ∀ w ∈ s, ¬ G.Adj z w) :
    G.IsIndepSet (insert z s) := by
  intro x hx y hy hxy hadj
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact hxy rfl
    · exact hz y hy hadj
  · rcases hy with rfl | hy
    · exact hz x hx hadj.symm
    · exact hind hx hy hxy hadj

private lemma exists_nonadj_of_not_hasIndepComplementCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hno : ¬ HasIndepComplementCycle G) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  classical
  by_contra hall
  push Not at hall
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hadj : ∀ i : Fin (Fintype.card V),
      G.Adj (e i) (e ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    apply hall
    intro heq
    have hval : i.val = (i.val + 1) % Fintype.card V := congrArg Fin.val (e.injective heq)
    by_cases hi : i.val + 1 < Fintype.card V
    · rw [Nat.mod_eq_of_lt hi] at hval
      omega
    · have hieq : i.val + 1 = Fintype.card V := by omega
      rw [hieq, Nat.mod_self] at hval
      omega
  obtain ⟨u, c, hc, hclen, -⟩ := exists_isCycle_of_fin hcard e e.injective hadj
  exact hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc (by omega))

private lemma Walk.IsPath.length_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.length < Fintype.card V := by
  classical
  have hle : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hle
  omega

private lemma Walk.IsPath.exists_fin_param_of_span {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hspan : ∀ w, w ∈ p.support) :
    ∃ x : Fin (Fintype.card V) → V,
      Function.Injective x ∧
      (∀ i : ℕ, (hi : i + 1 < Fintype.card V) →
        G.Adj (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩)) ∧
      (∀ w, w ∈ Set.range x) := by
  have hlen : p.length + 1 = Fintype.card V := by
    have hnc := Walk.IsPath.ncard_support hp
    have huniv : ({w : V | w ∈ p.support} : Set V) = Set.univ :=
      Set.eq_univ_iff_forall.mpr hspan
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hnc
    exact hnc.symm
  obtain ⟨f, hf, -, -, hadj, hsupp⟩ := Walk.IsPath.exists_fin_param hp
  refine ⟨fun i ↦ f ⟨i.val, by omega⟩, fun i j hij ↦ ?_, fun i hi ↦ hadj i (by omega), fun w ↦ ?_⟩
  · have hfg : (⟨i.val, by omega⟩ : Fin (p.length + 1)) = ⟨j.val, by omega⟩ := hf hij
    exact Fin.ext (by simpa [Fin.mk.injEq] using hfg)
  · obtain ⟨k, hk⟩ := (hsupp w).mp (hspan w)
    exact ⟨⟨k.val, by omega⟩, hk⟩

private lemma minDegree_le_card_filter_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} {x : Fin n → V} (hx_inj : Function.Injective x)
    {v : V} (hv_nbr : ∀ w, G.Adj v w → w ∈ Set.range x) :
    G.minDegree ≤ (univ.filter fun i : Fin n ↦ G.Adj v (x i)).card := by
  classical
  calc G.minDegree ≤ G.degree v := G.minDegree_le_degree _
    _ = (G.neighborFinset v).card := (card_neighborFinset_eq_degree _ _).symm
    _ = (univ.filter fun i : Fin n ↦ G.Adj v (x i)).card := by
      symm
      refine Finset.card_bij (fun i _ ↦ x i)
        (fun i hi ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)
        (fun _ _ _ _ hi ↦ hx_inj hi) fun w hw ↦ ?_
      rw [mem_neighborFinset] at hw
      obtain ⟨i, rfl⟩ := hv_nbr w hw
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩

private lemma minDegree_le_card_filter_succ_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 0 < n) {x : Fin n → V} (hx_inj : Function.Injective x)
    {v : V} (hv_nbr : ∀ w, G.Adj v w → w ∈ Set.range x) (hv0 : ¬ G.Adj v (x ⟨0, hn⟩)) :
    G.minDegree ≤ (univ.filter fun t : Fin n ↦
      ∃ ht : t.val + 1 < n, G.Adj v (x ⟨t.val + 1, ht⟩)).card := by
  classical
  calc G.minDegree ≤ G.degree v := G.minDegree_le_degree _
    _ = (G.neighborFinset v).card := (card_neighborFinset_eq_degree _ _).symm
    _ = (univ.filter fun t : Fin n ↦
        ∃ ht : t.val + 1 < n, G.Adj v (x ⟨t.val + 1, ht⟩)).card := by
      symm
      refine Finset.card_bij (fun t ht ↦ x ⟨t.val + 1, (mem_filter.mp ht).2.1⟩)
        (fun t ht ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp ht).2.2)
        (fun _ _ _ _ ht ↦ Fin.ext (by
          have hval := hx_inj ht
          rw [Fin.mk.injEq] at hval
          omega))
        fun w hw ↦ ?_
      rw [mem_neighborFinset] at hw
      obtain ⟨s, rfl⟩ := hv_nbr w hw
      have hs0 : s.val ≠ 0 := by
        intro h0
        have hseq : s = ⟨0, hn⟩ := Fin.ext h0
        rw [hseq] at hw
        exact hv0 hw
      have hmem : (⟨s.val - 1, by omega⟩ : Fin n) ∈
          univ.filter fun t : Fin n ↦ ∃ ht : t.val + 1 < n, G.Adj v (x ⟨t.val + 1, ht⟩) := by
        refine mem_filter.mpr ⟨mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩
        have heq : (⟨(⟨s.val - 1, by omega⟩ : Fin n).val + 1, by dsimp only; omega⟩ : Fin n) =
            s := Fin.ext (by dsimp only; omega)
        simpa [heq] using hw
      refine ⟨⟨s.val - 1, by omega⟩, hmem, ?_⟩
      congr 1
      exact Fin.ext (by dsimp only; omega)

private lemma minDegree_le_card_filter_pred_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 0 < n) {x : Fin n → V} (hx_inj : Function.Injective x)
    {v : V} (hv_nbr : ∀ w, G.Adj v w → w ∈ Set.range x)
    (hvn : ¬ G.Adj v (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    G.minDegree ≤ (univ.filter fun t : Fin n ↦
      0 < t.val ∧ G.Adj v (x ⟨t.val - 1, by omega⟩)).card := by
  classical
  calc G.minDegree ≤ G.degree v := G.minDegree_le_degree _
    _ = (G.neighborFinset v).card := (card_neighborFinset_eq_degree _ _).symm
    _ = (univ.filter fun t : Fin n ↦
        0 < t.val ∧ G.Adj v (x ⟨t.val - 1, by omega⟩)).card := by
      symm
      refine Finset.card_bij (fun t ht ↦ x ⟨t.val - 1, by omega⟩)
        (fun t ht ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp ht).2.2)
        (fun t₁ ht₁ t₂ ht₂ ht ↦ by
          have h1 := (mem_filter.mp ht₁).2.1
          have h2 := (mem_filter.mp ht₂).2.1
          have hval := hx_inj ht
          rw [Fin.mk.injEq] at hval
          exact Fin.ext (by omega))
        fun w hw ↦ ?_
      rw [mem_neighborFinset] at hw
      obtain ⟨s, rfl⟩ := hv_nbr w hw
      have hsn : s.val ≠ n - 1 := by
        intro hn1
        have hseq : s = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hn1
        rw [hseq] at hw
        exact hvn hw
      have hmem : (⟨s.val + 1, by omega⟩ : Fin n) ∈
          univ.filter fun t : Fin n ↦ 0 < t.val ∧ G.Adj v (x ⟨t.val - 1, by omega⟩) := by
        refine mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, ?_⟩
        have heq : (⟨(⟨s.val + 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) = s :=
          Fin.ext (by dsimp only; omega)
        simpa [heq] using hw
      refine ⟨⟨s.val + 1, by omega⟩, hmem, ?_⟩
      congr 1

private lemma exists_cyclePathDecomp_of_fin_cycle_range {V : Type*} {G : SimpleGraph V}
    {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s + 1 ≤ n - 2)
    (x : Fin n → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (x ⟨j, by omega⟩) (x ⟨j + 1, hj⟩))
    (hx_span : ∀ w, w ∈ Set.range x)
    (cMap : Fin (s + 1) → V) (hc_inj : Function.Injective cMap)
    (hc_adj : ∀ t : Fin (s + 1),
      G.Adj (cMap t) (cMap ⟨(t.val + 1) % (s + 1), Nat.mod_lt _ (by omega)⟩))
    (hc_range : ∀ v, v ∈ Set.range cMap ↔ ∃ j : Fin n, j.val ≤ s ∧ x j = v) :
    HasCyclePathDecomp G (s + 1) := by
  obtain ⟨u, c, hc, hclen, hcsupp⟩ :=
    exists_isCycle_of_fin (by omega : 3 ≤ s + 1) cMap hc_inj hc_adj
  let hMap : Fin (n - (s + 1)) → V := fun j ↦ x ⟨s + 1 + j.val, by omega⟩
  have hh_inj : Function.Injective hMap := fun a b hab ↦ by
    have hval := hx_inj hab
    rw [Fin.mk.injEq] at hval
    exact Fin.ext (by omega)
  have hh_adj : ∀ j : ℕ, (hj : j + 1 < n - (s + 1)) →
      G.Adj (hMap ⟨j, by omega⟩) (hMap ⟨j + 1, hj⟩) := fun j hj ↦ by
    simpa [hMap, Nat.add_assoc] using hx_adj (s + 1 + j) (by omega)
  obtain ⟨h, hh, -, hhsupp⟩ := exists_isPath_of_fin (by omega : 1 ≤ n - (s + 1)) hMap hh_inj hh_adj
  rw [hasCyclePathDecomp_iff]
  refine ⟨u, c, _, _, h, hc, hclen, hh, ?_, ?_⟩
  · intro v hvc hvh
    rw [hcsupp, hc_range] at hvc
    rw [hhsupp] at hvh
    obtain ⟨j₁, hj₁, rfl⟩ := hvc
    obtain ⟨j₂, hj₂⟩ := hvh
    have hval := hx_inj hj₂
    rw [Fin.mk.injEq] at hval
    omega
  · intro v
    obtain ⟨j, rfl⟩ := hx_span v
    by_cases hj : j.val ≤ s
    · left
      rw [hcsupp, hc_range]
      exact ⟨j, hj, rfl⟩
    · right
      rw [hhsupp]
      refine ⟨⟨j.val - (s + 1), by omega⟩, ?_⟩
      dsimp only [hMap]
      congr 1
      exact Fin.ext (show s + 1 + (j.val - (s + 1)) = j.val by omega)

/-! ### Existence of a Hamiltonian path in an edge-maximal counterexample -/

private lemma claimOne_disjoint_B_C {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (z : Fin k → V) (hz_inj : Function.Injective z)
    (hz_adj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (z ⟨i, by omega⟩) (z ⟨i + 1, hi⟩))
    (hL0_indep : G.IsIndepSet {w : V | w ∉ Set.range z})
    (hL0_max : ∀ {a b : V} (q : G.Walk a b),
      q.IsPath → G.IsIndepSet {w : V | w ∉ q.support} → q.length ≤ k - 1)
    {y : V} (hy : y ∉ Set.range z)
    {t : Fin k} (htB : G.Adj (z ⟨k - 1, by omega⟩) (z t))
    (ht1 : t.val + 1 < k) (htC : G.Adj y (z ⟨t.val + 1, ht1⟩)) : False := by
  let gIdx : Fin (k + 1) → ℕ := fun j ↦
    if hj : j.val ≤ t.val then j.val else k + t.val - j.val
  have hgIdx_lt : ∀ j : Fin (k + 1), j.val < k → gIdx j < k := by
    intro j hj
    dsimp only [gIdx]
    split_ifs <;> omega
  let g : Fin (k + 1) → V := fun j ↦ if hj : j.val < k then z ⟨gIdx j, hgIdx_lt j hj⟩ else y
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb'
    · have hval := hz_inj hab
      rw [Fin.mk.injEq] at hval
      dsimp only [gIdx] at hval
      apply Fin.ext
      split_ifs at hval <;> omega
    · exact (hy ⟨_, hab⟩).elim
    · exact (hy ⟨_, hab.symm⟩).elim
    · exact Fin.ext (by omega)
  have hg_adj : ∀ j : ℕ, (hj : j + 1 < k + 1) →
      G.Adj (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩) := by
    intro j hj
    by_cases hj1 : j < t.val
    · have h1 : g ⟨j, by omega⟩ = z ⟨j, by omega⟩ := by
        dsimp only [g]; rw [dite_eq_left (by omega)]
        congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
      have h2 : g ⟨j + 1, hj⟩ = z ⟨j + 1, by omega⟩ := by
        dsimp only [g]; rw [dite_eq_left (by omega)]
        congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
      rw [h1, h2]
      exact hz_adj j (by omega)
    · by_cases hj2 : j = t.val
      · subst hj2
        have h1 : g ⟨t.val, by omega⟩ = z t := by
          dsimp only [g]; rw [dite_eq_left (by omega)]
          congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
        have h2 : g ⟨t.val + 1, hj⟩ = z ⟨k - 1, by omega⟩ := by
          dsimp only [g]; rw [dite_eq_left (by omega)]
          congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
        rw [h1, h2]
        exact htB.symm
      · by_cases hj3 : j + 1 < k
        · have h1 : g ⟨j, by omega⟩ = z ⟨k + t.val - j, by omega⟩ := by
            dsimp only [g]; rw [dite_eq_left (by omega)]
            congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
          have h2 : g ⟨j + 1, hj⟩ = z ⟨k + t.val - (j + 1), by omega⟩ := by
            dsimp only [g]; rw [dite_eq_left hj3]
            congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
          rw [h1, h2]
          have hstep := hz_adj (k + t.val - (j + 1)) (by omega)
          have heq1 : (⟨k + t.val - (j + 1) + 1, by omega⟩ : Fin k) =
              ⟨k + t.val - j, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1] at hstep
          exact hstep.symm
        · have hjk : j = k - 1 := by omega
          subst hjk
          have h1 : g ⟨k - 1, by omega⟩ = z ⟨t.val + 1, ht1⟩ := by
            dsimp only [g]; rw [dite_eq_left (by omega)]
            congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
          have h2 : g ⟨k - 1 + 1, hj⟩ = y := by dsimp only [g]; rw [dite_eq_right (by omega)]
          rw [h1, h2]
          exact htC.symm
  obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_isPath_of_fin (by omega : 1 ≤ k + 1) g hg_inj hg_adj
  have hsub : ∀ w, w ∈ Set.range z → w ∈ q.support := by
    rintro w ⟨s, rfl⟩
    rw [hqsupp]
    by_cases hs : s.val ≤ t.val
    · refine ⟨⟨s.val, by omega⟩, ?_⟩
      dsimp only [g]; rw [dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs; omega)
    · refine ⟨⟨k + t.val - s.val, by omega⟩, ?_⟩
      dsimp only [g]; rw [dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
  have hq_indep : G.IsIndepSet {w : V | w ∉ q.support} :=
    isIndepSet_mono (fun w hw hmem ↦ hw (hsub w hmem)) hL0_indep
  have hle := hL0_max q hq hq_indep
  omega

private lemma claimOne_disjoint_blocked_C {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (z : Fin k → V) (hz_inj : Function.Injective z)
    (hz_adj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (z ⟨i, by omega⟩) (z ⟨i + 1, hi⟩))
    (hL0_indep : G.IsIndepSet {w : V | w ∉ Set.range z})
    (hL0_max : ∀ {a b : V} (q : G.Walk a b),
      q.IsPath → G.IsIndepSet {w : V | w ∉ q.support} → q.length ≤ k - 1)
    {y : V} (hy : y ∉ Set.range z)
    {t : Fin k} (ht2 : t.val + 2 < k) (htA : G.Adj (z ⟨0, by omega⟩) (z ⟨t.val + 2, ht2⟩))
    (htC : G.Adj y (z ⟨t.val + 1, by omega⟩)) : False := by
  let gIdx : Fin (k + 1) → ℕ := fun j ↦
    if hj : j.val ≤ t.val + 2 then t.val + 2 - j.val else j.val - 1
  have hgIdx_lt : ∀ j : Fin (k + 1), 1 ≤ j.val → gIdx j < k := by
    intro j hj
    dsimp only [gIdx]
    split_ifs <;> omega
  let g : Fin (k + 1) → V := fun j ↦
    if hj : j.val = 0 then y else z ⟨gIdx j, hgIdx_lt j (Nat.pos_of_ne_zero hj)⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb'
    · exact Fin.ext (by omega)
    · exact (hy ⟨_, hab.symm⟩).elim
    · exact (hy ⟨_, hab⟩).elim
    · have hval := hz_inj hab
      rw [Fin.mk.injEq] at hval
      dsimp only [gIdx] at hval
      apply Fin.ext
      split_ifs at hval <;> omega
  have hg_adj : ∀ j : ℕ, (hj : j + 1 < k + 1) →
      G.Adj (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : g ⟨0, by omega⟩ = y := by dsimp only [g]; rw [dite_eq_left rfl]
      have h2 : g ⟨1, hj⟩ = z ⟨t.val + 1, by omega⟩ := by
        dsimp only [g]; rw [dite_eq_right (by omega)]; congr 1
      rw [h1, h2]
      exact htC
    · by_cases hj1 : j < t.val + 2
      · have h1 : g ⟨j, by omega⟩ = z ⟨t.val + 2 - j, by omega⟩ := by
          dsimp only [g]; rw [dite_eq_right hj0]
          congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
        have h2 : g ⟨j + 1, hj⟩ = z ⟨t.val + 2 - (j + 1), by omega⟩ := by
          dsimp only [g]; rw [dite_eq_right (by omega)]
          congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
        rw [h1, h2]
        have hstep := hz_adj (t.val + 2 - (j + 1)) (by omega)
        have heq1 : (⟨t.val + 2 - (j + 1) + 1, by omega⟩ : Fin k) =
            ⟨t.val + 2 - j, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq1] at hstep
        exact hstep.symm
      · by_cases hj2 : j = t.val + 2
        · subst hj2
          have h1 : g ⟨t.val + 2, by omega⟩ = z ⟨0, by omega⟩ := by
            dsimp only [g]; rw [dite_eq_right (by omega)]
            congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
          have h2 : g ⟨t.val + 2 + 1, hj⟩ = z ⟨t.val + 2, ht2⟩ := by
            dsimp only [g]; rw [dite_eq_right (by omega)]
            congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
          rw [h1, h2]
          exact htA
        · have h1 : g ⟨j, by omega⟩ = z ⟨j - 1, by omega⟩ := by
            dsimp only [g]; rw [dite_eq_right hj0]
            congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
          have h2 : g ⟨j + 1, hj⟩ = z ⟨j, by omega⟩ := by
            dsimp only [g]; rw [dite_eq_right (by omega)]
            congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
          rw [h1, h2]
          have hstep := hz_adj (j - 1) (by omega)
          have heq1 : (⟨j - 1 + 1, by omega⟩ : Fin k) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq1] at hstep
          exact hstep
  obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_isPath_of_fin (by omega : 1 ≤ k + 1) g hg_inj hg_adj
  have hsub : ∀ w, w ∈ Set.range z → w ∈ q.support := by
    rintro w ⟨s, rfl⟩
    rw [hqsupp]
    by_cases hs : s.val ≤ t.val + 1
    · refine ⟨⟨t.val + 2 - s.val, by omega⟩, ?_⟩
      dsimp only [g]; rw [dite_eq_right (by omega)]
      congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
    · refine ⟨⟨s.val + 1, by omega⟩, ?_⟩
      dsimp only [g]; rw [dite_eq_right (by omega)]
      congr 1; exact Fin.ext (by dsimp only [gIdx]; split_ifs <;> omega)
  have hq_indep : G.IsIndepSet {w : V | w ∉ q.support} :=
    isIndepSet_mono (fun w hw hmem ↦ hw (hsub w hmem)) hL0_indep
  have hle := hL0_max q hq hq_indep
  omega

private lemma claimOne_disjoint_blocked_B {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (z : Fin k → V) (hz_inj : Function.Injective z)
    (hz_adj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (z ⟨i, by omega⟩) (z ⟨i + 1, hi⟩))
    (hno : ¬ HasIndepComplementCycle G)
    (hL0_indep : G.IsIndepSet {w : V | w ∉ Set.range z})
    (hL0_max : ∀ {a b : V} (q : G.Walk a b),
      q.IsPath → G.IsIndepSet {w : V | w ∉ q.support} → q.length ≤ k - 1)
    (h0n : ¬ G.Adj (z ⟨0, by omega⟩) (z ⟨k - 1, by omega⟩))
    {t : Fin k} (htB : G.Adj (z ⟨k - 1, by omega⟩) (z t))
    (ht2 : t.val + 2 < k) (htA : G.Adj (z ⟨0, by omega⟩) (z ⟨t.val + 2, ht2⟩)) : False := by
  have ht0 : 1 ≤ t.val := by
    by_contra h0
    have hteq : t = ⟨0, by omega⟩ := Fin.ext (show t.val = 0 by omega)
    rw [hteq] at htB
    exact h0n htB.symm
  have ht2_lt : t.val + 2 < k - 1 := by
    by_contra hge
    have hteq : (⟨t.val + 2, ht2⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hteq] at htA
    exact h0n htA
  let cIdx : Fin (k - 1) → ℕ := fun j ↦
    if hj : j.val ≤ t.val then j.val else k + t.val - j.val
  have hcIdx_lt : ∀ j : Fin (k - 1), cIdx j < k := by
    intro j
    dsimp only [cIdx]
    split_ifs <;> omega
  let cMap : Fin (k - 1) → V := fun j ↦ z ⟨cIdx j, hcIdx_lt j⟩
  have hc_inj : Function.Injective cMap := by
    intro a b hab
    have hval := hz_inj hab
    rw [Fin.mk.injEq] at hval
    dsimp only [cIdx] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  have hc_adj : ∀ j : Fin (k - 1),
      G.Adj (cMap j) (cMap ⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩) := by
    intro j
    by_cases hj1 : j.val < t.val
    · have hmod : (j.val + 1) % (k - 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : cMap j = z ⟨j.val, by omega⟩ := by
        dsimp only [cMap]; congr 1; exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
      have h2 : cMap ⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ =
          z ⟨j.val + 1, by omega⟩ := by
        have hfin : (⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
            ⟨j.val + 1, by omega⟩ := Fin.ext hmod
        rw [hfin]; dsimp only [cMap]; congr 1
        exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
      rw [h1, h2]
      exact hz_adj j.val (by omega)
    · by_cases hj2 : j.val = t.val
      · have hmod : (j.val + 1) % (k - 1) = t.val + 1 := by
          rw [hj2]; exact Nat.mod_eq_of_lt (by omega)
        have h1 : cMap j = z t := by
          dsimp only [cMap]; congr 1; exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
        have h2 : cMap ⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ =
            z ⟨k - 1, by omega⟩ := by
          have hfin : (⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
              ⟨t.val + 1, by omega⟩ := Fin.ext hmod
          rw [hfin]; dsimp only [cMap]; congr 1
          exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
        rw [h1, h2]
        exact htB.symm
      · by_cases hj3 : j.val < k - 2
        · have hmod : (j.val + 1) % (k - 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : cMap j = z ⟨k + t.val - j.val, by omega⟩ := by
            dsimp only [cMap]; congr 1; exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
          have h2 : cMap ⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ =
              z ⟨k + t.val - (j.val + 1), by omega⟩ := by
            have hfin : (⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
                ⟨j.val + 1, by omega⟩ := Fin.ext hmod
            rw [hfin]; dsimp only [cMap]; congr 1
            exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
          rw [h1, h2]
          have hstep := hz_adj (k + t.val - (j.val + 1)) (by omega)
          have heq1 : (⟨k + t.val - (j.val + 1) + 1, by omega⟩ : Fin k) =
              ⟨k + t.val - j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1] at hstep
          exact hstep.symm
        · have hjeq : j.val = k - 2 := by omega
          have hmod : (j.val + 1) % (k - 1) = 0 := by
            rw [show j.val + 1 = k - 1 by omega, Nat.mod_self]
          have h1 : cMap j = z ⟨t.val + 2, ht2⟩ := by
            dsimp only [cMap]; congr 1; exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
          have h2 : cMap ⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ =
              z ⟨0, by omega⟩ := by
            have hfin : (⟨(j.val + 1) % (k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (k - 1)) =
                ⟨0, by omega⟩ := Fin.ext hmod
            rw [hfin]; dsimp only [cMap]; congr 1
          rw [h1, h2]
          exact htA.symm
  have hc_cover : ∀ s : Fin k, s.val ≠ t.val + 1 → ∃ j : Fin (k - 1), cMap j = z s := by
    intro s hs
    by_cases hs1 : s.val ≤ t.val
    · refine ⟨⟨s.val, by omega⟩, ?_⟩
      dsimp only [cMap]; congr 1; exact Fin.ext (by dsimp only [cIdx]; split_ifs; omega)
    · refine ⟨⟨k + t.val - s.val, by omega⟩, ?_⟩
      dsimp only [cMap]; congr 1; exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
  by_cases hex : ∃ h : V, h ∉ Set.range z ∧ G.Adj (z ⟨t.val + 1, by omega⟩) h
  · obtain ⟨h, hh, hadj_h⟩ := hex
    let g : Fin (k + 1) → V := fun j ↦
      if hj1 : j.val < k - 1 then cMap ⟨j.val, hj1⟩
      else if hj2 : j.val = k - 1 then z ⟨t.val + 1, by omega⟩
      else h
    have hg_inj : Function.Injective g := by
      intro a b hab
      dsimp only [g] at hab
      split_ifs at hab with ha1 ha2 hb1 hb2 hb1' hb2'
      · have hval := hc_inj hab; rw [Fin.mk.injEq] at hval; exact Fin.ext hval
      · have hval := hz_inj hab; rw [Fin.mk.injEq] at hval
        dsimp only [cIdx] at hval; split_ifs at hval <;> omega
      · exact (hh ⟨_, hab⟩).elim
      · have hval := hz_inj hab.symm; rw [Fin.mk.injEq] at hval
        dsimp only [cIdx] at hval; split_ifs at hval <;> omega
      · exact Fin.ext (by omega)
      · exact (hh ⟨_, hab⟩).elim
      · exact (hh ⟨_, hab.symm⟩).elim
      · exact (hh ⟨_, hab.symm⟩).elim
      · exact Fin.ext (by omega)
    have hg_adj : ∀ j : ℕ, (hj : j + 1 < k + 1) →
        G.Adj (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩) := by
      intro j hj
      by_cases hj1 : j + 1 < k - 1
      · have h1 : g ⟨j, by omega⟩ = cMap ⟨j, by omega⟩ := by
          dsimp only [g]; rw [dite_eq_left (by omega)]
        have h2 : g ⟨j + 1, hj⟩ = cMap ⟨j + 1, hj1⟩ := by
          dsimp only [g]; rw [dite_eq_left hj1]
        rw [h1, h2]
        have hmod : (j + 1) % (k - 1) = j + 1 := Nat.mod_eq_of_lt hj1
        simpa [hmod] using hc_adj ⟨j, by omega⟩
      · by_cases hj2 : j = k - 2
        · subst hj2
          have h1 : g ⟨k - 2, by omega⟩ = z ⟨t.val + 2, ht2⟩ := by
            dsimp only [g]; rw [dite_eq_left (by omega)]; dsimp only [cMap]
            congr 1; exact Fin.ext (by dsimp only [cIdx]; split_ifs <;> omega)
          have h2 : g ⟨k - 2 + 1, hj⟩ = z ⟨t.val + 1, by omega⟩ := by
            dsimp only [g]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          rw [h1, h2]
          exact (hz_adj (t.val + 1) (by omega)).symm
        · have hjeq : j = k - 1 := by omega
          subst hjeq
          have h1 : g ⟨k - 1, by omega⟩ = z ⟨t.val + 1, by omega⟩ := by
            dsimp only [g]; rw [dite_eq_right (by omega), dite_eq_left rfl]
          have h2 : g ⟨k - 1 + 1, hj⟩ = h := by
            dsimp only [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          rw [h1, h2]
          exact hadj_h
    obtain ⟨q, hq, hqlen, hqsupp⟩ := exists_isPath_of_fin (by omega : 1 ≤ k + 1) g hg_inj hg_adj
    have hsub : ∀ w, w ∈ Set.range z → w ∈ q.support := by
      rintro w ⟨s, rfl⟩
      rw [hqsupp]
      by_cases hs : s.val = t.val + 1
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        dsimp only [g]; rw [dite_eq_right (by omega), dite_eq_left rfl]
        congr 1; exact Fin.ext hs.symm
      · obtain ⟨j, hj⟩ := hc_cover s hs
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        dsimp only [g]; rw [dite_eq_left j.isLt]; exact hj
    have hq_indep : G.IsIndepSet {w : V | w ∉ q.support} :=
      isIndepSet_mono (fun w hw hmem ↦ hw (hsub w hmem)) hL0_indep
    have hle := hL0_max q hq hq_indep
    omega
  · push Not at hex
    obtain ⟨u, c, hc, -, hcsupp⟩ :=
      exists_isCycle_of_fin (by omega : 3 ≤ k - 1) cMap hc_inj hc_adj
    have hc_indep : G.IsIndepSet {w : V | w ∉ c.support} := by
      have hind_ins := isIndepSet_insert_of_not_adj hL0_indep hex
      refine isIndepSet_mono (fun a ha ↦ ?_) hind_ins
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      obtain ⟨hneq, ⟨s, rfl⟩⟩ := hnot
      have hne : s.val ≠ t.val + 1 := fun hs ↦ hneq (congrArg z (Fin.ext hs))
      obtain ⟨j, hj⟩ := hc_cover s hne
      exact ha ((hcsupp _).mpr ⟨j, hj⟩)
    exact hno ((hasIndepComplementCycle_iff G).mpr ⟨u, c, hc, hc_indep⟩)

private lemma exists_longest_indepCompl_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hno : ¬ HasIndepComplementCycle G)
    (hmax : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∃ p : G.Walk u v, p.IsPath ∧ G.IsIndepSet {w : V | w ∉ p.support}) :
    ∃ (u v : V) (L0 : G.Walk u v), L0.IsPath ∧ G.IsIndepSet {w : V | w ∉ L0.support} ∧
      ∀ {a b : V} (q : G.Walk a b), q.IsPath → G.IsIndepSet {w : V | w ∉ q.support} →
        q.length ≤ L0.length := by
  classical
  obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ := exists_nonadj_of_not_hasIndepComplementCycle hcard hno
  obtain ⟨p₀, hp₀, hp₀_indep⟩ := hmax u₀ v₀ huv₀ hnadj₀
  let lengths : Finset ℕ := (Finset.range (Fintype.card V)).filter fun len ↦
    ∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ G.IsIndepSet {w : V | w ∉ p.support} ∧ p.length = len
  have hp₀_mem : p₀.length ∈ lengths :=
    mem_filter.mpr ⟨mem_range.mpr (Walk.IsPath.length_lt_card hp₀),
      ⟨u₀, v₀, p₀, hp₀, hp₀_indep, rfl⟩⟩
  have hm_mem := mem_filter.mp (Finset.max'_mem lengths ⟨p₀.length, hp₀_mem⟩)
  obtain ⟨u, v, L0, hL0_path, hL0_indep, hL0_len⟩ := hm_mem.2
  refine ⟨u, v, L0, hL0_path, hL0_indep, fun {a b} q hq hq_indep ↦ ?_⟩
  have hmem : q.length ∈ lengths :=
    mem_filter.mpr ⟨mem_range.mpr (Walk.IsPath.length_lt_card hq),
      ⟨a, b, q, hq, hq_indep, rfl⟩⟩
  have hle := Finset.le_max' lengths q.length hmem
  omega

private lemma claimOne_blocked_card_le {k : ℕ} (hk : 4 ≤ k) {V : Type*} {G : SimpleGraph V}
    (z : Fin k → V) (A blocked : Finset (Fin k))
    (hA_def : ∀ t, t ∈ A ↔ G.Adj (z ⟨0, by omega⟩) (z t))
    (hblk_def : ∀ t, t ∈ blocked ↔ ∃ ht : t.val + 2 < k, (⟨t.val + 2, ht⟩ : Fin k) ∈ A) :
    A.card ≤ blocked.card + 1 := by
  have hle : (A.erase ⟨1, by omega⟩).card ≤ blocked.card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ ⟨u.val - 2, by omega⟩) ?_ ?_
    · intro u hu
      rw [mem_coe, mem_erase, hA_def] at hu
      have hu0 : u.val ≠ 0 := by
        intro h0
        have hueq : u = ⟨0, by omega⟩ := Fin.ext h0
        rw [hueq] at hu
        exact G.irrefl hu.2
      have hu1 : u.val ≠ 1 := fun h1 ↦ hu.1 (Fin.ext h1)
      rw [mem_coe, hblk_def]
      refine ⟨by dsimp only; omega, ?_⟩
      have heq : (⟨(⟨u.val - 2, by omega⟩ : Fin k).val + 2, by dsimp only; omega⟩ : Fin k) =
          u := Fin.ext (by dsimp only; omega)
      rw [heq, hA_def]
      exact hu.2
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [mem_coe, mem_erase, hA_def] at hu₁ hu₂
      have h10 : u₁.val ≠ 0 := by
        intro h0
        have hueq : u₁ = ⟨0, by omega⟩ := Fin.ext h0
        rw [hueq] at hu₁
        exact G.irrefl hu₁.2
      have h20 : u₂.val ≠ 0 := by
        intro h0
        have hueq : u₂ = ⟨0, by omega⟩ := Fin.ext h0
        rw [hueq] at hu₂
        exact G.irrefl hu₂.2
      have h11 : u₁.val ≠ 1 := fun h1 ↦ hu₁.1 (Fin.ext h1)
      have h21 : u₂.val ≠ 1 := fun h1 ↦ hu₂.1 (Fin.ext h1)
      rw [Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
  have her : A.card - 1 ≤ (A.erase ⟨1, by omega⟩).card := by
    have := Finset.pred_card_le_card_erase (s := A) (a := ⟨1, by omega⟩)
    omega
  omega

/-- If a finite graph `G` on at least `6` vertices satisfies `Fintype.card V ≤ 3 * G.minDegree`,
contains no cycle with independent complement, and joins every pair of distinct non-adjacent
vertices by a path with independent complement, then `G` contains a spanning path. -/
theorem exists_hamiltonian_path_of_maximal_counterexample {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 6 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    (hmax : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∃ p : G.Walk u v, p.IsPath ∧ G.IsIndepSet {w : V | w ∉ p.support}) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w, w ∈ p.support := by
  classical
  obtain ⟨u, v, L0, hL0_path, hL0_indep, hL0_max⟩ :=
    exists_longest_indepCompl_path (by omega) hno hmax
  by_contra hnot_ham
  push Not at hnot_ham
  obtain ⟨y, hy_not_mem⟩ := hnot_ham u v L0 hL0_path
  let k := L0.length + 1
  obtain ⟨z, hz_inj, hz0, hzend, hz_adj, hz_supp⟩ := Walk.IsPath.exists_fin_param hL0_path
  have hz_indep : G.IsIndepSet {w : V | w ∉ Set.range z} :=
    isIndepSet_mono (fun w hw hmem ↦ hw ((hz_supp w).mp hmem)) hL0_indep
  have hL0_max' : ∀ {a b : V} (q : G.Walk a b),
      q.IsPath → G.IsIndepSet {w : V | w ∉ q.support} → q.length ≤ k - 1 := fun q hq hi ↦ by
    have := hL0_max q hq hi; omega
  have hy_not_range : y ∉ Set.range z := fun h ↦ hy_not_mem ((hz_supp y).mpr h)
  have hk_lt : k < Fintype.card V := by
    have hss : (Finset.univ.image z) ⊆ Finset.univ.erase y := by
      intro w hw
      rw [mem_image] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact mem_erase.mpr ⟨fun h ↦ hy_not_range ⟨i, h⟩, mem_univ _⟩
    have h1 := Finset.card_le_card hss
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin,
      Finset.card_erase_of_mem (mem_univ y), Finset.card_univ] at h1
    omega
  have hu_nbr_range : ∀ w, G.Adj u w → w ∈ Set.range z := by
    intro w hadj
    by_contra hw
    let q := Walk.cons hadj.symm L0
    have hq_path : q.IsPath := hL0_path.cons fun hmem ↦ hw ((hz_supp w).mp hmem)
    have hq_indep : G.IsIndepSet {w' : V | w' ∉ q.support} :=
      isIndepSet_mono (fun w' hw' hmem ↦ hw' (List.mem_cons_of_mem w hmem)) hL0_indep
    have hle := hL0_max q hq_path hq_indep
    simp only [q, Walk.length_cons] at hle
    omega
  have hv_nbr_range : ∀ w, G.Adj v w → w ∈ Set.range z := by
    intro w hadj
    by_contra hw
    let q := L0.concat hadj
    have hq_path : q.IsPath := hL0_path.concat (fun hmem ↦ hw ((hz_supp w).mp hmem)) hadj
    have hq_indep : G.IsIndepSet {w' : V | w' ∉ q.support} :=
      isIndepSet_mono (fun w' hw' hmem ↦ hw' (by
        rw [Walk.support_concat, List.mem_append]; exact Or.inl hmem)) hL0_indep
    have hle := hL0_max q hq_path hq_indep
    simp only [q, Walk.length_concat] at hle
    omega
  have hy_nbr_range : ∀ w, G.Adj y w → w ∈ Set.range z := fun w hadj ↦ by
    by_contra hw; exact hz_indep hy_not_range hw hadj.ne hadj
  have hy_not_0 : ¬ G.Adj y (z ⟨0, by omega⟩) :=
    fun hadj ↦ hy_not_range (hu_nbr_range y (hz0 ▸ hadj.symm))
  have hy_not_last : ¬ G.Adj y (z ⟨k - 1, by omega⟩) :=
    fun hadj ↦ hy_not_range (hv_nbr_range y (hzend ▸ hadj.symm))
  have hmin_ge2 : 2 ≤ G.minDegree := by omega
  have hy_deg : 2 ≤ G.degree y := hmin_ge2.trans (G.minDegree_le_degree y)
  have hk_ge4 : 4 ≤ k := by
    have hss : G.neighborFinset y ⊆
        ((Finset.univ.image z).erase (z ⟨0, by omega⟩)).erase (z ⟨k - 1, by omega⟩) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨i, rfl⟩ := hy_nbr_range w hw
      refine mem_erase.mpr ⟨fun heq ↦ hy_not_last (heq ▸ hw),
        mem_erase.mpr ⟨fun heq ↦ hy_not_0 (heq ▸ hw), mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩⟩
    have hle := Finset.card_le_card hss
    rw [card_neighborFinset_eq_degree] at hle
    have hle2 : (((Finset.univ.image z).erase (z ⟨0, by omega⟩)).erase
        (z ⟨k - 1, by omega⟩)).card ≤ k - 2 := by
      by_cases hk2 : k ≤ 2
      · have hle_base : (Finset.univ.image z).card = k := by
          rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
        have h0_mem : z ⟨0, by omega⟩ ∈ Finset.univ.image z :=
          mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
        have hsub1 : ((Finset.univ.image z).erase (z ⟨0, by omega⟩)).card = k - 1 := by
          rw [Finset.card_erase_of_mem h0_mem, hle_base]
        have hsub2 : (((Finset.univ.image z).erase (z ⟨0, by omega⟩)).erase
            (z ⟨k - 1, by omega⟩)).card ≤
            ((Finset.univ.image z).erase (z ⟨0, by omega⟩)).card := Finset.card_erase_le
        omega
      · have hne : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h ↦ by
          have hval := congrArg Fin.val h; dsimp only at hval; omega
        have hz0_mem : z ⟨0, by omega⟩ ∈ Finset.univ.image z :=
          mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
        have hzk_mem : z ⟨k - 1, by omega⟩ ∈ (Finset.univ.image z).erase (z ⟨0, by omega⟩) :=
          mem_erase.mpr ⟨fun h ↦ hne (hz_inj h), mem_image.mpr ⟨⟨k - 1, by omega⟩, mem_univ _, rfl⟩⟩
        have hcard_im : (Finset.univ.image z).card = k := by
          rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin]
        rw [Finset.card_erase_of_mem hzk_mem, Finset.card_erase_of_mem hz0_mem, hcard_im]
        omega
    omega
  have h0_nbr_range : ∀ w, G.Adj (z ⟨0, by omega⟩) w → w ∈ Set.range z :=
    fun w hadj ↦ hu_nbr_range w (hz0 ▸ hadj)
  have hlast_nbr_range : ∀ w, G.Adj (z ⟨k - 1, by omega⟩) w → w ∈ Set.range z :=
    fun w hadj ↦ hv_nbr_range w (hzend ▸ hadj)
  have h0n : ¬ G.Adj (z ⟨0, by omega⟩) (z ⟨k - 1, by omega⟩) := by
    intro hadj
    have hc_adj : ∀ i : Fin k,
        G.Adj (z i) (z ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      by_cases hi : i.val + 1 < k
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi
        have heq : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, hi⟩ :=
          Fin.ext hmod
        rw [heq]; exact hz_adj i.val hi
      · have hieq : i.val = k - 1 := by omega
        have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
        have hi0 : i = ⟨k - 1, by omega⟩ := Fin.ext hieq
        have heq0 : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        rw [heq0]; convert hadj.symm
    obtain ⟨w₀, c, hc, -, hcsupp⟩ := exists_isCycle_of_fin (by omega : 3 ≤ k) z hz_inj hc_adj
    have hc_indep : G.IsIndepSet {w : V | w ∉ c.support} :=
      isIndepSet_mono (fun w hw hmem ↦ hw ((hcsupp w).mpr hmem)) hz_indep
    exact hno ((hasIndepComplementCycle_iff G).mpr ⟨w₀, c, hc, hc_indep⟩)
  let A : Finset (Fin k) := univ.filter fun t ↦ G.Adj (z ⟨0, by omega⟩) (z t)
  let B : Finset (Fin k) := univ.filter fun t ↦ G.Adj (z ⟨k - 1, by omega⟩) (z t)
  let C : Finset (Fin k) := univ.filter fun t ↦ ∃ ht : t.val + 1 < k, G.Adj y (z ⟨t.val + 1, ht⟩)
  let blocked : Finset (Fin k) :=
    univ.filter fun t ↦ ∃ ht : t.val + 2 < k, (⟨t.val + 2, ht⟩ : Fin k) ∈ A
  have hA_card : G.minDegree ≤ A.card := minDegree_le_card_filter_adj hz_inj h0_nbr_range
  have hB_card : G.minDegree ≤ B.card := minDegree_le_card_filter_adj hz_inj hlast_nbr_range
  have hC_card : G.minDegree ≤ C.card :=
    minDegree_le_card_filter_succ_adj (by omega) hz_inj hy_nbr_range hy_not_0
  have hblk_card : A.card ≤ blocked.card + 1 :=
    claimOne_blocked_card_le (G := G) hk_ge4 z A blocked
      (fun _ ↦ mem_filter.trans (and_iff_right (mem_univ _)))
      (fun _ ↦ mem_filter.trans (and_iff_right (mem_univ _)))
  have hBC_disj : Disjoint B C := by
    rw [Finset.disjoint_left]; intro t htB htC; rw [mem_filter] at htB htC
    exact claimOne_disjoint_B_C hk_ge4 z hz_inj hz_adj hz_indep hL0_max' hy_not_range
      htB.2 htC.2.1 htC.2.2
  have hblkC_disj : Disjoint blocked C := by
    rw [Finset.disjoint_left]; intro t htb htC; rw [mem_filter] at htb htC
    obtain ⟨ht2, htA⟩ := htb.2; rw [mem_filter] at htA
    exact claimOne_disjoint_blocked_C hk_ge4 z hz_inj hz_adj hz_indep hL0_max' hy_not_range
      ht2 htA.2 htC.2.2
  have hblkB_disj : Disjoint blocked B := by
    rw [Finset.disjoint_left]; intro t htb htB; rw [mem_filter] at htb htB
    obtain ⟨ht2, htA⟩ := htb.2; rw [mem_filter] at htA
    exact claimOne_disjoint_blocked_B hk_ge4 z hz_inj hz_adj hno hz_indep hL0_max' h0n
      htB.2 ht2 htA.2
  have hsub_erase : blocked ∪ B ∪ C ⊆ Finset.univ.erase ⟨k - 1, by omega⟩ := by
    intro t ht
    refine mem_erase.mpr ⟨fun hteq ↦ ?_, mem_univ _⟩
    subst hteq
    rcases mem_union.mp ht with ht | htC
    · rcases mem_union.mp ht with htb | htB
      · obtain ⟨ht2, -⟩ := (mem_filter.mp htb).2; dsimp only at ht2; omega
      · exact G.irrefl (mem_filter.mp htB).2
    · obtain ⟨ht1, -⟩ := (mem_filter.mp htC).2; dsimp only at ht1; omega
  have hcard_union : (blocked ∪ B ∪ C).card = blocked.card + B.card + C.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hblkC_disj, hBC_disj⟩),
      Finset.card_union_of_disjoint hblkB_disj]
  have hle_k1 := Finset.card_le_card hsub_erase
  rw [hcard_union, Finset.card_erase_of_mem (mem_univ _), Finset.card_fin] at hle_k1
  omega

/-! ### Existence of a cycle–path decomposition and maximum cycle length `r` -/

/-- On at least `6` vertices, a spanning path together with `Fintype.card V ≤ 3 * G.minDegree` and
the absence of a cycle with independent complement yields a cycle–path decomposition of cycle
length `r` satisfying `Fintype.card V + 3 ≤ 3 * r`. -/
theorem exists_cyclePathDecomp_of_hamiltonian_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hspan : ∀ w, w ∈ p.support)
    (hcard : 6 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G) :
    ∃ r, HasCyclePathDecomp G r ∧ Fintype.card V + 3 ≤ 3 * r := by
  classical
  let n := Fintype.card V
  obtain ⟨x, hx_inj, hx_adj, hx_span⟩ := Walk.IsPath.exists_fin_param_of_span hp hspan
  let S : Finset (Fin n) := univ.filter fun i ↦ G.Adj (x ⟨0, by omega⟩) (x i)
  have hS_card : G.minDegree ≤ S.card :=
    minDegree_le_card_filter_adj hx_inj fun w _ ↦ hx_span w
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i := S.max' hS_ne
  have hi_mem := mem_filter.mp (Finset.max'_mem S hS_ne)
  have hS_le_i : S.card ≤ i.val := by
    have hss : S.image Fin.val ⊆ Finset.Ico 1 (i.val + 1) := by
      intro k hk
      rw [mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hj0 : j.val ≠ 0 := by
        intro h0
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hjeq] at hj
        exact G.irrefl (mem_filter.mp hj).2
      have hle : j ≤ i := Finset.le_max' S j hj
      exact Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le hle⟩
    have hle := Finset.card_le_card hss
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hle
    omega
  have hi_ge2 : 2 ≤ i.val := by omega
  let cMap : Fin (i.val + 1) → V := fun t ↦ x ⟨t.val, by omega⟩
  have hc_inj : Function.Injective cMap := fun a b hab ↦ by
    have hval := hx_inj hab; rw [Fin.mk.injEq] at hval; exact Fin.ext hval
  have hc_adj : ∀ t : Fin (i.val + 1),
      G.Adj (cMap t) (cMap ⟨(t.val + 1) % (i.val + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht : t.val + 1 < i.val + 1
    · have hmod : (t.val + 1) % (i.val + 1) = t.val + 1 := Nat.mod_eq_of_lt ht
      have h1 : cMap t = x ⟨t.val, by omega⟩ := rfl
      have h2 : cMap ⟨(t.val + 1) % (i.val + 1), Nat.mod_lt _ (by omega)⟩ =
          x ⟨t.val + 1, by omega⟩ := by
        dsimp only [cMap]; congr 1; exact Fin.ext hmod
      rw [h1, h2]
      exact hx_adj t.val (by omega)
    · have hteq : t.val = i.val := by omega
      have hmod : (t.val + 1) % (i.val + 1) = 0 := by
        rw [show t.val + 1 = i.val + 1 by omega, Nat.mod_self]
      have h1 : cMap t = x i := by dsimp only [cMap]; congr 1; exact Fin.ext hteq
      have h2 : cMap ⟨(t.val + 1) % (i.val + 1), Nat.mod_lt _ (by omega)⟩ =
          x ⟨0, by omega⟩ := by dsimp only [cMap]; congr 1; exact Fin.ext hmod
      rw [h1, h2]
      exact hi_mem.2.symm
  have hi_lt : i.val < n - 2 := by
    by_contra hge
    obtain ⟨w, c, hc, hclen, -⟩ :=
      exists_isCycle_of_fin (by omega : 3 ≤ i.val + 1) cMap hc_inj hc_adj
    exact hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc (by omega))
  refine ⟨i.val + 1, ?_, by omega⟩
  refine exists_cyclePathDecomp_of_fin_cycle_range hi_ge2 (by omega) x hx_inj hx_adj hx_span
    cMap hc_inj hc_adj ?_
  intro v
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨⟨t.val, by omega⟩, Nat.lt_succ_iff.mp t.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩

/-- If a finite graph `G` on at least `6` vertices satisfies `Fintype.card V ≤ 3 * G.minDegree`,
has no cycle with independent complement, and contains a spanning path, then `G` admits a maximum
cycle length `r` in a cycle–path decomposition, with `r ≤ Fintype.card V - 2`. -/
theorem exists_max_cyclePathDecomp {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hcard : 6 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    (hham : ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w, w ∈ p.support) :
    ∃ r, HasCyclePathDecomp G r ∧
      (∀ r', HasCyclePathDecomp G r' → r' ≤ r) ∧ r ≤ Fintype.card V - 2 := by
  classical
  obtain ⟨u, v, p, hp, hspan⟩ := hham
  obtain ⟨r₀, hr₀, -⟩ := exists_cyclePathDecomp_of_hamiltonian_path hp hspan hcard hdeg hno
  have hup : ∀ r', HasCyclePathDecomp G r' → r' ≤ Fintype.card V - 2 := by
    intro r' hr'
    rw [hasCyclePathDecomp_iff] at hr'
    obtain ⟨w, c, a, b, h, hc, rfl, hh, hdisj, hcover⟩ := hr'
    have hsum := HasCyclePathDecomp.card_eq hc hh hdisj hcover
    have hlt : c.length < Fintype.card V - 1 := by
      by_contra hge
      exact hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc (by omega))
    omega
  let R : Finset ℕ := (Finset.range (Fintype.card V)).filter fun r' ↦ HasCyclePathDecomp G r'
  have hr₀_mem : r₀ ∈ R := mem_filter.mpr ⟨mem_range.mpr (by have := hup r₀ hr₀; omega), hr₀⟩
  let r := R.max' ⟨r₀, hr₀_mem⟩
  have hr_mem := mem_filter.mp (Finset.max'_mem R ⟨r₀, hr₀_mem⟩)
  refine ⟨r, hr_mem.2, fun r' hr' ↦ ?_, hup r hr_mem.2⟩
  exact Finset.le_max' R r' (mem_filter.mpr ⟨mem_range.mpr (by have := hup r' hr'; omega), hr'⟩)

/-! ### Lower bound `Fintype.card V ≤ 2 * r` on the maximum cycle length -/

private lemma prefix_adj_lt_max_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n r : ℕ} (hcard : Fintype.card V = n) (hno : ¬ HasIndepComplementCycle G)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ r) (hr3 : 3 ≤ r)
    (x : Fin n → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (x ⟨j, by omega⟩) (x ⟨j + 1, hj⟩))
    (hx_span : ∀ w, w ∈ Set.range x)
    {i : Fin n} (hi : G.Adj (x ⟨0, Fin.pos i⟩) (x i)) :
    1 ≤ i.val ∧ i.val < r := by
  have hi_lt_n : i.val < n := i.isLt
  have hi1 : 1 ≤ i.val := by
    by_contra h0
    have hieq : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
    rw [hieq] at hi
    exact G.irrefl hi
  refine ⟨hi1, ?_⟩
  by_cases hi2 : i.val = 1
  · omega
  · have hi_ge2 : 2 ≤ i.val := by omega
    let c0 : Fin (i.val + 1) → V := fun t ↦ x ⟨t.val, by omega⟩
    have hc0_inj : Function.Injective c0 := fun a b hab ↦ by
      have hval := hx_inj hab; rw [Fin.mk.injEq] at hval; exact Fin.ext hval
    have hc0_adj : ∀ t : Fin (i.val + 1),
        G.Adj (c0 t) (c0 ⟨(t.val + 1) % (i.val + 1), Nat.mod_lt _ (by omega)⟩) := by
      intro t
      by_cases ht : t.val + 1 < i.val + 1
      · have hmod : (t.val + 1) % (i.val + 1) = t.val + 1 := Nat.mod_eq_of_lt ht
        have h1 : c0 t = x ⟨t.val, by omega⟩ := rfl
        have h2 : c0 ⟨(t.val + 1) % (i.val + 1), Nat.mod_lt _ (by omega)⟩ =
            x ⟨t.val + 1, by omega⟩ := by
          dsimp only [c0]; congr 1; exact Fin.ext hmod
        rw [h1, h2]
        exact hx_adj t.val (by omega)
      · have hteq : t.val = i.val := by omega
        have hmod : (t.val + 1) % (i.val + 1) = 0 := by
          rw [show t.val + 1 = i.val + 1 by omega, Nat.mod_self]
        have h1 : c0 t = x i := by dsimp only [c0]; congr 1; exact Fin.ext hteq
        have h2 : c0 ⟨(t.val + 1) % (i.val + 1), Nat.mod_lt _ (by omega)⟩ =
            x ⟨0, by omega⟩ := by dsimp only [c0]; congr 1; exact Fin.ext hmod
        rw [h1, h2]
        exact hi.symm
    by_cases hilong : n - 2 ≤ i.val
    · exfalso
      obtain ⟨w, c, hc, hclen, -⟩ :=
        exists_isCycle_of_fin (by omega : 3 ≤ i.val + 1) c0 hc0_inj hc0_adj
      exact hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc (by omega))
    · have hdec := exists_cyclePathDecomp_of_fin_cycle_range hi_ge2 (by omega)
        x hx_inj hx_adj hx_span c0 hc0_inj hc0_adj fun v ↦ by
          constructor
          · rintro ⟨t, rfl⟩; exact ⟨⟨t.val, by omega⟩, Nat.lt_succ_iff.mp t.isLt, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩
      have hle := hrmax (i.val + 1) hdec
      omega

private lemma prefix_not_adj_middle {V : Type*} {G : SimpleGraph V}
    {n r m₀ : ℕ} (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ r)
    (hr3 : 3 ≤ r) (hm0_ge : r ≤ m₀) (hm0_le : m₀ + 2 ≤ n - 1)
    (x : Fin n → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (x ⟨j, by omega⟩) (x ⟨j + 1, hj⟩))
    (hx_span : ∀ w, w ∈ Set.range x)
    {i : Fin n} (hi1 : 1 ≤ i.val) (hi_lt : i.val < r)
    (hi : G.Adj (x ⟨0, by omega⟩) (x i)) :
    ¬ G.Adj (x ⟨m₀, by omega⟩) (x ⟨i.val - 1, by omega⟩) := by
  intro hadj_mid
  let idx : ℕ → ℕ := fun t ↦
    if t = 0 then 0 else if t ≤ m₀ + 1 - i.val then i.val + t - 1 else m₀ + 1 - t
  have hidx0 : idx 0 = 0 := rfl
  have hidx_mid : ∀ a, 1 ≤ a → a ≤ m₀ + 1 - i.val → idx a = i.val + a - 1 := fun a ha1 ha2 ↦ by
    dsimp only [idx]; split_ifs <;> omega
  have hidx_tail : ∀ a, m₀ + 1 - i.val < a → idx a = m₀ + 1 - a := fun a ha ↦ by
    dsimp only [idx]; split_ifs <;> omega
  have hidx_lt : ∀ t : ℕ, t < m₀ + 1 → idx t < n := fun t ht ↦ by
    dsimp only [idx]; split_ifs <;> omega
  let cMap : Fin (m₀ + 1) → V := fun t ↦ x ⟨idx t.val, hidx_lt t.val t.isLt⟩
  have hc_inj : Function.Injective cMap := by
    intro a b hab
    have hval := hx_inj hab; rw [Fin.mk.injEq] at hval; dsimp only [idx] at hval
    apply Fin.ext; split_ifs at hval <;> omega
  have hc_adj : ∀ t : Fin (m₀ + 1),
      G.Adj (cMap t) (cMap ⟨(t.val + 1) % (m₀ + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht0 : t.val = 0
    · have hmod : (t.val + 1) % (m₀ + 1) = 1 := by
        rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have h1 : cMap t = x ⟨0, by omega⟩ := by
        dsimp only [cMap]; congr 1; exact Fin.ext (by change idx t.val = 0; rw [ht0, hidx0])
      have h2 : cMap ⟨(t.val + 1) % (m₀ + 1), Nat.mod_lt _ (by omega)⟩ = x i := by
        dsimp only [cMap]; congr 1
        exact Fin.ext (by
          change idx ((t.val + 1) % (m₀ + 1)) = i.val
          rw [hmod, hidx_mid 1 (by omega) (by omega)]; omega)
      rw [h1, h2]; exact hi
    · by_cases ht_lt : t.val < m₀ + 1 - i.val
      · have hmod : (t.val + 1) % (m₀ + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : cMap t = x ⟨i.val + t.val - 1, by omega⟩ := by
          dsimp only [cMap]; congr 1
          exact Fin.ext (by
            change idx t.val = i.val + t.val - 1; exact hidx_mid t.val (by omega) (by omega))
        have h2 : cMap ⟨(t.val + 1) % (m₀ + 1), Nat.mod_lt _ (by omega)⟩ =
            x ⟨i.val + t.val, by omega⟩ := by
          dsimp only [cMap]; congr 1
          exact Fin.ext (by
            change idx ((t.val + 1) % (m₀ + 1)) = i.val + t.val
            rw [hmod, hidx_mid (t.val + 1) (by omega) (by omega)]; omega)
        rw [h1, h2]
        have hstep := hx_adj (i.val + t.val - 1) (by omega)
        have heq1 : (⟨i.val + t.val - 1 + 1, by omega⟩ : Fin n) =
            ⟨i.val + t.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq1] at hstep; exact hstep
      · by_cases ht_eq : t.val = m₀ + 1 - i.val
        · have h1 : cMap t = x ⟨m₀, by omega⟩ := by
            dsimp only [cMap]; congr 1
            exact Fin.ext (by
              change idx t.val = m₀; rw [hidx_mid t.val (by omega) (by omega)]; omega)
          by_cases hi_eq1 : i.val = 1
          · have hmod : (t.val + 1) % (m₀ + 1) = 0 := by
              rw [show t.val + 1 = m₀ + 1 by omega, Nat.mod_self]
            have h2 : cMap ⟨(t.val + 1) % (m₀ + 1), Nat.mod_lt _ (by omega)⟩ =
                x ⟨i.val - 1, by omega⟩ := by
              dsimp only [cMap]; congr 1
              exact Fin.ext (by
                change idx ((t.val + 1) % (m₀ + 1)) = i.val - 1; rw [hmod, hidx0]; omega)
            rw [h1, h2]; exact hadj_mid
          · have hmod : (t.val + 1) % (m₀ + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have h2 : cMap ⟨(t.val + 1) % (m₀ + 1), Nat.mod_lt _ (by omega)⟩ =
                x ⟨i.val - 1, by omega⟩ := by
              dsimp only [cMap]; congr 1
              exact Fin.ext (by
                change idx ((t.val + 1) % (m₀ + 1)) = i.val - 1
                rw [hmod, hidx_tail (t.val + 1) (by omega)]; omega)
            rw [h1, h2]; exact hadj_mid
        · by_cases ht_last : t.val < m₀
          · have hmod : (t.val + 1) % (m₀ + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have h1 : cMap t = x ⟨m₀ + 1 - t.val, by omega⟩ := by
              dsimp only [cMap]; congr 1
              exact Fin.ext (by change idx t.val = m₀ + 1 - t.val; exact hidx_tail t.val (by omega))
            have h2 : cMap ⟨(t.val + 1) % (m₀ + 1), Nat.mod_lt _ (by omega)⟩ =
                x ⟨m₀ - t.val, by omega⟩ := by
              dsimp only [cMap]; congr 1
              exact Fin.ext (by
                change idx ((t.val + 1) % (m₀ + 1)) = m₀ - t.val
                rw [hmod, hidx_tail (t.val + 1) (by omega)]; omega)
            rw [h1, h2]
            have hstep := hx_adj (m₀ - t.val) (by omega)
            have heq1 : (⟨m₀ - t.val + 1, by omega⟩ : Fin n) =
                ⟨m₀ + 1 - t.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq1] at hstep; exact hstep.symm
          · have hteq : t.val = m₀ := by omega
            have hmod : (t.val + 1) % (m₀ + 1) = 0 := by
              rw [show t.val + 1 = m₀ + 1 by omega, Nat.mod_self]
            have h1 : cMap t = x ⟨1, by omega⟩ := by
              dsimp only [cMap]; congr 1
              exact Fin.ext (by change idx t.val = 1; rw [hidx_tail t.val (by omega)]; omega)
            have h2 : cMap ⟨(t.val + 1) % (m₀ + 1), Nat.mod_lt _ (by omega)⟩ =
                x ⟨0, by omega⟩ := by
              dsimp only [cMap]; congr 1
              exact Fin.ext (by change idx ((t.val + 1) % (m₀ + 1)) = 0; rw [hmod, hidx0])
            rw [h1, h2]; exact (hx_adj 0 (by omega)).symm
  have hc_range : ∀ v, v ∈ Set.range cMap ↔ ∃ j : Fin n, j.val ≤ m₀ ∧ x j = v := by
    intro v
    constructor
    · rintro ⟨t, rfl⟩; refine ⟨⟨idx t.val, hidx_lt t.val t.isLt⟩, ?_, rfl⟩
      dsimp only [idx]; split_ifs <;> omega
    · rintro ⟨j, hj, rfl⟩
      by_cases hj0 : j.val = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only [cMap]; congr 1
        exact Fin.ext (by change idx 0 = j.val; rw [hidx0]; exact hj0.symm)
      · by_cases hji : j.val < i.val
        · refine ⟨⟨m₀ + 1 - j.val, by omega⟩, ?_⟩
          dsimp only [cMap]; congr 1
          exact Fin.ext (by
            change idx (m₀ + 1 - j.val) = j.val
            rw [hidx_tail (m₀ + 1 - j.val) (by omega)]; omega)
        · refine ⟨⟨j.val + 1 - i.val, by omega⟩, ?_⟩
          dsimp only [cMap]; congr 1
          exact Fin.ext (by
            change idx (j.val + 1 - i.val) = j.val
            rw [hidx_mid (j.val + 1 - i.val) (by omega) (by omega)]; omega)
  have hdec := exists_cyclePathDecomp_of_fin_cycle_range (by omega : 2 ≤ m₀)
    (by omega) x hx_inj hx_adj hx_span cMap hc_inj hc_adj hc_range
  have hle := hrmax (m₀ + 1) hdec
  omega

/-- If `r` is an upper bound on the cycle length in every cycle–path decomposition of `G`, under
`6 ≤ Fintype.card V`, `Fintype.card V ≤ 3 * G.minDegree`, `¬ G.HasIndepComplementCycle`, and
existence of a spanning path, then `Fintype.card V ≤ 2 * r`. -/
theorem card_le_two_mul_max_cyclePathDecomp {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hcard : 6 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    (hham : ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w, w ∈ p.support)
    {r : ℕ} (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ r) :
    Fintype.card V ≤ 2 * r := by
  classical
  by_contra hlt
  push Not at hlt
  let n := Fintype.card V
  obtain ⟨u, v, p, hp, hspan⟩ := hham
  obtain ⟨r₀, hr₀, h3r₀⟩ := exists_cyclePathDecomp_of_hamiltonian_path hp hspan hcard hdeg hno
  have hr3 : 3 ≤ r := by have := hrmax r₀ hr₀; omega
  obtain ⟨x, hx_inj, hx_adj, hx_span⟩ := Walk.IsPath.exists_fin_param_of_span hp hspan
  let m₀ := (n - 1) / 2
  have hm0_ge : r ≤ m₀ := by omega
  have hm0_le : m₀ + 2 ≤ n - 1 := by omega
  let m₀' := n - 1 - m₀
  have hm0'_ge : r ≤ m₀' := by omega
  have hm0'_le : m₀' + 2 ≤ n - 1 := by omega
  let xRev : Fin n → V := fun k ↦ x ⟨n - 1 - k.val, by omega⟩
  have hxRev_inj : Function.Injective xRev := fun a b hab ↦ by
    have hval := hx_inj hab; rw [Fin.mk.injEq] at hval; exact Fin.ext (by omega)
  have hxRev_adj : ∀ j : ℕ, (hj : j + 1 < n) →
      G.Adj (xRev ⟨j, by omega⟩) (xRev ⟨j + 1, hj⟩) := fun j hj ↦ by
    have hstep := hx_adj (n - 1 - (j + 1)) (by omega)
    have heq1 : (⟨n - 1 - (j + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - j, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq1] at hstep
    exact hstep.symm
  have hxRev_span : ∀ w, w ∈ Set.range xRev := fun w ↦ by
    obtain ⟨j, rfl⟩ := hx_span w
    refine ⟨⟨n - 1 - j.val, by omega⟩, ?_⟩
    dsimp only [xRev]; congr 1; exact Fin.ext (by dsimp only; omega)
  let A' : Finset (Fin n) := univ.filter fun k ↦
    ∃ hk : k.val + 1 < n, G.Adj (x ⟨0, by omega⟩) (x ⟨k.val + 1, hk⟩)
  let B' : Finset (Fin n) := univ.filter fun k ↦
    0 < k.val ∧ G.Adj (x ⟨n - 1, by omega⟩) (x ⟨k.val - 1, by omega⟩)
  let N : Finset (Fin n) := univ.filter fun k ↦ G.Adj (x ⟨m₀, by omega⟩) (x k)
  have hA'_prop : ∀ k ∈ A', k.val < m₀ ∧ ¬ G.Adj (x ⟨m₀, by omega⟩) (x k) := by
    intro k hk
    obtain ⟨hk1, hadj⟩ := (mem_filter.mp hk).2
    obtain ⟨hi1, hlt_r⟩ :=
      prefix_adj_lt_max_cycle rfl hno hrmax hr3 x hx_inj hx_adj hx_span hadj
    have hnadj := prefix_not_adj_middle hrmax hr3 hm0_ge hm0_le x hx_inj hx_adj hx_span
      hi1 hlt_r hadj
    dsimp only at hlt_r hnadj
    have heq : (⟨k.val + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
    rw [heq] at hnadj
    exact ⟨by omega, hnadj⟩
  have hB'_prop : ∀ k ∈ B', m₀ < k.val ∧ ¬ G.Adj (x ⟨m₀, by omega⟩) (x k) := by
    intro k hk
    obtain ⟨hk0, hadj⟩ := (mem_filter.mp hk).2
    let j' : Fin n := ⟨n - 1 - (k.val - 1), by omega⟩
    have hj' : G.Adj (xRev ⟨0, by omega⟩) (xRev j') := by
      have h0 : xRev ⟨0, by omega⟩ = x ⟨n - 1, by omega⟩ := by dsimp only [xRev]; congr 1
      have hj : xRev j' = x ⟨k.val - 1, by omega⟩ := by
        dsimp only [xRev, j']; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [h0, hj]; exact hadj
    obtain ⟨hj'1, hj'_r⟩ :=
      prefix_adj_lt_max_cycle rfl hno hrmax hr3 xRev hxRev_inj hxRev_adj hxRev_span hj'
    have hnadj := prefix_not_adj_middle hrmax hr3 hm0'_ge hm0'_le xRev hxRev_inj hxRev_adj
      hxRev_span hj'1 hj'_r hj'
    dsimp only [j'] at hj'_r hnadj
    have hmid : xRev ⟨m₀', by omega⟩ = x ⟨m₀, by omega⟩ := by
      dsimp only [xRev]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hprev : xRev ⟨n - 1 - (k.val - 1) - 1, by omega⟩ = x k := by
      dsimp only [xRev]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hmid, hprev] at hnadj
    exact ⟨by omega, hnadj⟩
  have hA'_card : G.minDegree ≤ A'.card :=
    minDegree_le_card_filter_succ_adj (by omega) hx_inj (fun w _ ↦ hx_span w) (G.irrefl)
  have hB'_card : G.minDegree ≤ B'.card :=
    minDegree_le_card_filter_pred_adj (by omega) hx_inj (fun w _ ↦ hx_span w) (G.irrefl)
  have hN_card : G.minDegree ≤ N.card :=
    minDegree_le_card_filter_adj hx_inj (fun w _ ↦ hx_span w)
  let mFin : Fin n := ⟨m₀, by omega⟩
  have hAB : Disjoint A' B' := by
    rw [Finset.disjoint_left]; intro k hkA hkB
    have h1 := (hA'_prop k hkA).1; have h2 := (hB'_prop k hkB).1; omega
  have hAN : Disjoint A' N := by
    rw [Finset.disjoint_left]; intro k hkA hkN
    exact (hA'_prop k hkA).2 (mem_filter.mp hkN).2
  have hBN : Disjoint B' N := by
    rw [Finset.disjoint_left]; intro k hkB hkN
    exact (hB'_prop k hkB).2 (mem_filter.mp hkN).2
  have hAm : Disjoint A' {mFin} := by
    rw [Finset.disjoint_left]; intro k hkA hkm; rw [mem_singleton] at hkm
    have h1 := (hA'_prop k hkA).1; subst hkm; dsimp [mFin] at h1; omega
  have hBm : Disjoint B' {mFin} := by
    rw [Finset.disjoint_left]; intro k hkB hkm; rw [mem_singleton] at hkm
    have h2 := (hB'_prop k hkB).1; subst hkm; dsimp [mFin] at h2; omega
  have hNm : Disjoint N {mFin} := by
    rw [Finset.disjoint_left]; intro k hkN hkm; rw [mem_singleton] at hkm
    subst hkm; exact G.irrefl (mem_filter.mp hkN).2
  have hcard_sum : (A' ∪ B' ∪ N ∪ {mFin}).card = A'.card + B'.card + N.card + 1 := by
    have hdisj1 : Disjoint (A' ∪ B' ∪ N) {mFin} :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAm, hBm⟩, hNm⟩
    have hdisj2 : Disjoint (A' ∪ B') N := Finset.disjoint_union_left.mpr ⟨hAN, hBN⟩
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hAB, Finset.card_singleton]
  have hle_n : (A' ∪ B' ∪ N ∪ {mFin}).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
  omega

end Papers.arxiv_2203_13549

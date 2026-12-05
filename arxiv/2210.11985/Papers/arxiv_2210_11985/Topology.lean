module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2210_11985.Invariants

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Topological Properties and Complement-Johnson Duality of Token Graphs

This module establishes, in Lean with standard Lean axioms, the global topological properties and
complement duality of $k$-particle graphs (token graphs) `tokenGraph L k`:

1. **Connectedness**: `tokenGraph L k` is connected if and only if `L` is connected, for all
   `1 ≤ k` and `k ≤ Fintype.card V - 1`.
2. **Bipartiteness**: `tokenGraph L k` is bipartite whenever `L` is bipartite; conversely, if
   `tokenGraph L k` is bipartite for `1 ≤ k`, every odd cycle in `L` has length strictly exceeding
   `Fintype.card V - k + 1`, and for `1 ≤ k ≤ Fintype.card V - 1` bipartiteness of `tokenGraph L k`
   implies bipartiteness of `L` via multi-token rotation around an odd cycle and particle-hole
   symmetry.
3. **Complement and Johnson-graph duality**: complementary degree identity
   `(tokenGraph L k).degree s + (tokenGraph Lᶜ k).degree s = k * (Fintype.card V - k)`, spanning
   equality `tokenGraph Lᶜ k = johnsonGraph V k \ tokenGraph L k`, canonical isomorphism
   `tokenGraphComplIsoJohnsonSdiff`, and the combined duality with `tokenGraphSymmIso`.

## Main declarations

- **Connectedness**:
  `connected_tokenGraph`, `connected_tokenGraph_iff`.
- **Bipartiteness**:
  `isBipartite_tokenGraph`, `not_isBipartite_tokenGraph_of_odd_cycle_length_le`,
  `lt_length_odd_cycle_of_isBipartite_tokenGraph`, `isBipartite_of_isBipartite_tokenGraph`,
  `isBipartite_iff_isBipartite_tokenGraph`.
- **Complement and Johnson duality**:
  `degree_tokenGraph_add_degree_tokenGraph_compl`, `tokenGraph_compl_eq_sdiff`,
  `tokenGraphComplIsoJohnsonSdiff`, `tokenGraphComplIsoJohnsonSdiff_apply`,
  `tokenGraphComplIsoJohnsonSdiff_symm_apply`, `nonempty_iso_tokenGraph_compl_and_sub`.

## Source correspondence

Corresponds to `arXiv:2210.11985v2`, Sections 3.1 and 4:
- Theorem 3.1 and inline converse remark:
  `connected_tokenGraph`, `connected_tokenGraph_iff`.
- Theorem 3.2, Proposition 4.1, Lemma 4.2, and Proposition 4.3:
  `isBipartite_tokenGraph`, `not_isBipartite_tokenGraph_of_odd_cycle_length_le`,
  `lt_length_odd_cycle_of_isBipartite_tokenGraph`, `isBipartite_of_isBipartite_tokenGraph`,
  `isBipartite_iff_isBipartite_tokenGraph`.
- Lemma 4.4 and Theorem 3.3:
  `degree_tokenGraph_add_degree_tokenGraph_compl`, `tokenGraph_compl_eq_sdiff`,
  `tokenGraphComplIsoJohnsonSdiff`, `nonempty_iso_tokenGraph_compl_and_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph

/-! ### 1. Connectedness of Token Graphs -/

private lemma reachable_tokenGraph_of_card_sdiff {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    (hL : L.Preconnected) {k : ℕ} :
    ∀ d : ℕ, ∀ (s t : {s : Finset V // s.card = k}),
      (s.1 \ t.1).card = d → (tokenGraph L k).Reachable s t
  | 0, s, t, hd => by
    have hsub : s.1 ⊆ t.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    have heq : s = t := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.2, t.2]))
    exact heq ▸ Reachable.refl s
  | d + 1, s, t, hd => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (s.1 \ t.1).card by omega)
    obtain ⟨hvs, hvt⟩ := Finset.mem_sdiff.mp hv
    have hcard_ts : 0 < (t.1 \ s.1).card := by
      have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
      have h2 := Finset.card_sdiff_add_card_inter t.1 s.1
      rw [s.2] at h1
      rw [t.2, Finset.inter_comm] at h2
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_ts
    obtain ⟨hwt, hws⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨p⟩ := hL v w
    obtain ⟨q, -⟩ := exists_walk_tokenGraph_erase_insert_le s hvs hws p
    let s' : {u : Finset V // u.card = k} :=
      ⟨insert w (s.1.erase v), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hws (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hvs, s.2]⟩
    have hs'_sdiff : s'.1 \ t.1 = (s.1 \ t.1).erase v := by
      ext x
      simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      grind
    have hs'_card : (s'.1 \ t.1).card = d := by
      have := Finset.card_erase_add_one hv
      rw [hs'_sdiff]
      omega
    exact q.reachable.trans (reachable_tokenGraph_of_card_sdiff hL d s' t hs'_card)

/-- If `L` is connected and `1 ≤ k ≤ Fintype.card V - 1`, then the $k$-particle graph
`tokenGraph L k` is connected. -/
theorem connected_tokenGraph {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    (hL : L.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    (tokenGraph L k).Connected := by
  have hk_le : k ≤ Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    omega
  obtain ⟨s₀, -, hs₀⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa using hk_le)
  have : Nonempty {s : Finset V // s.card = k} := ⟨⟨s₀, hs₀⟩⟩
  exact ⟨fun s t ↦ reachable_tokenGraph_of_card_sdiff hL.preconnected _ s t rfl⟩

private lemma card_filter_reachable_eq_of_adj {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} (P : V → Prop) [DecidablePred P] (hP : ∀ {a b}, L.Adj a b → (P a ↔ P b))
    {x y : {s : Finset V // s.card = k}} (hadj : (tokenGraph L k).Adj x y) :
    (x.1.filter P).card = (y.1.filter P).card := by
  obtain ⟨a, ha, b, hb, hab, hy⟩ := tokenGraph_adj_iff_exists_mem.mp hadj
  have habP := hP hab
  by_cases haP : P a
  · have hbP : P b := habP.mp haP
    have ha_mem : a ∈ x.1.filter P := Finset.mem_filter.mpr ⟨ha, haP⟩
    have hb_notMem : b ∉ (x.1.filter P).erase a := fun h ↦
      hb (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    have hfilt : y.1.filter P = insert b ((x.1.filter P).erase a) := by
      rw [hy]
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      grind
    rw [hfilt, Finset.card_insert_of_notMem hb_notMem, Finset.card_erase_add_one ha_mem]
  · have hbP : ¬ P b := fun h ↦ haP (habP.mpr h)
    have hfilt : y.1.filter P = x.1.filter P := by
      rw [hy]
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      grind
    rw [hfilt]

private lemma card_filter_reachable_eq_of_walk {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} (P : V → Prop) [DecidablePred P] (hP : ∀ {a b}, L.Adj a b → (P a ↔ P b))
    {s t : {s : Finset V // s.card = k}} (q : (tokenGraph L k).Walk s t) :
    (s.1.filter P).card = (t.1.filter P).card := by
  induction q with
  | nil => rfl
  | cons hadj _ ih => exact (card_filter_reachable_eq_of_adj P hP hadj).trans ih

/-- For `1 ≤ k ≤ Fintype.card V - 1`, `tokenGraph L k` is connected if and only if `L` is
connected. -/
theorem connected_tokenGraph_iff {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    (tokenGraph L k).Connected ↔ L.Connected := by
  refine ⟨fun hconn ↦ ?_, fun hL ↦ connected_tokenGraph hL hk1 hkn⟩
  have hn2 : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · exact huv ▸ Reachable.refl u
  · classical
    have hrem : k - 1 ≤ (Finset.univ \ ({u, v} : Finset V)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair huv]
      omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hrem
    have huA : u ∉ A := fun h ↦ (Finset.mem_sdiff.mp (hA_sub h)).2 (by simp)
    have hvA : v ∉ A := fun h ↦ (Finset.mem_sdiff.mp (hA_sub h)).2 (by simp)
    let s : {x : Finset V // x.card = k} :=
      ⟨insert u A, by rw [Finset.card_insert_of_notMem huA, hA_card]; omega⟩
    let t : {x : Finset V // x.card = k} :=
      ⟨insert v A, by rw [Finset.card_insert_of_notMem hvA, hA_card]; omega⟩
    obtain ⟨q⟩ := hconn s t
    have heq := card_filter_reachable_eq_of_walk (L.Reachable u)
      (fun hab ↦ ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩) q
    have hs_filt : s.1.filter (L.Reachable u) = insert u (A.filter (L.Reachable u)) := by
      simp [s, Finset.filter_insert]
    have hu_nfilt : u ∉ A.filter (L.Reachable u) := fun h ↦ huA (Finset.mem_filter.mp h).1
    by_contra hnr
    have ht_filt : t.1.filter (L.Reachable u) = A.filter (L.Reachable u) := by
      simp [t, Finset.filter_insert, hnr]
    rw [hs_filt, Finset.card_insert_of_notMem hu_nfilt, ht_filt] at heq
    omega

/-! ### 2. Bipartiteness and Odd-Cycle Bounds -/

/-- If `L` is bipartite, then `tokenGraph L k` is bipartite for every `k : ℕ`. -/
theorem isBipartite_tokenGraph {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    (hL : L.IsBipartite) (k : ℕ) : (tokenGraph L k).IsBipartite := by
  obtain ⟨c⟩ := hL
  refine ⟨Coloring.mk
    (fun s ↦ (⟨(s.1.filter fun x ↦ c x = 1).card % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
  intro s t hadj
  obtain ⟨v, hvs, w, hws, hadjL, ht⟩ := tokenGraph_adj_iff_exists_mem.mp hadj
  have hcvw : c v ≠ c w := c.valid hadjL
  intro heq
  have hmod : (s.1.filter fun x ↦ c x = 1).card % 2 =
      (t.1.filter fun x ↦ c x = 1).card % 2 := congrArg Fin.val heq
  have hcv_cases : c v = 0 ∧ c w = 1 ∨ c v = 1 ∧ c w = 0 := by
    have h1 := (c v).isLt
    have h2 := (c w).isLt
    have hne : (c v).val ≠ (c w).val := fun h ↦ hcvw (Fin.ext h)
    rcases (show (c v).val = 0 ∧ (c w).val = 1 ∨ (c v).val = 1 ∧ (c w).val = 0 by omega) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
    · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
  rcases hcv_cases with ⟨hcv, hcw⟩ | ⟨hcv, hcw⟩
  · have hw_nfilt : w ∉ s.1.filter (fun x ↦ c x = 1) := fun h ↦ hws (Finset.mem_filter.mp h).1
    have ht_filt : (t.1.filter fun x ↦ c x = 1) =
        insert w (s.1.filter fun x ↦ c x = 1) := by
      rw [ht]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      grind
    rw [ht_filt, Finset.card_insert_of_notMem hw_nfilt] at hmod
    omega
  · have hv_filt : v ∈ s.1.filter (fun x ↦ c x = 1) := Finset.mem_filter.mpr ⟨hvs, hcv⟩
    have ht_filt : (t.1.filter fun x ↦ c x = 1) =
        (s.1.filter fun x ↦ c x = 1).erase v := by
      rw [ht]
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      grind
    have hcard := Finset.card_erase_add_one hv_filt
    rw [ht_filt] at hmod
    omega

private def liftWalkInsert {V : Type*} [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    (A : Finset V) (hA : A.card + 1 = k) :
    ∀ {x y : V} (q : L.Walk x y) (hq : ∀ z ∈ q.support, z ∉ A),
      (tokenGraph L k).Walk
        ⟨insert x A, by
          rw [Finset.card_insert_of_notMem (hq x (Walk.start_mem_support q)), hA]⟩
        ⟨insert y A, by
          rw [Finset.card_insert_of_notMem (hq y (Walk.end_mem_support q)), hA]⟩
  | _, _, .nil, _ => .nil
  | x, y, .cons (v := z) hadj q', hq =>
    have hxA : x ∉ A := hq x (Walk.start_mem_support _)
    have hzA : z ∉ A := hq z (List.mem_cons_of_mem _ (Walk.start_mem_support q'))
    have hq'A : ∀ w ∈ q'.support, w ∉ A := fun w hw ↦ hq w (List.mem_cons_of_mem _ hw)
    have hxz : x ≠ z := L.ne_of_adj hadj
    have hstep :
        (tokenGraph L k).Adj
          ⟨insert x A, by rw [Finset.card_insert_of_notMem hxA, hA]⟩
          ⟨insert z A, by rw [Finset.card_insert_of_notMem hzA, hA]⟩ := by
      refine tokenGraph_adj_iff_exists_mem.mpr ⟨x, Finset.mem_insert_self x A, z, ?_, hadj, ?_⟩
      · simp [hxz.symm, hzA]
      · rw [Finset.erase_insert hxA]
    Walk.cons hstep (liftWalkInsert A hA q' hq'A)

private lemma length_liftWalkInsert {V : Type*} [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    (A : Finset V) (hA : A.card + 1 = k) {x y : V} (q : L.Walk x y)
    (hq : ∀ z ∈ q.support, z ∉ A) :
    (liftWalkInsert A hA q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ _ ih =>
    simp only [liftWalkInsert, Walk.length_cons]
    rw [ih]

/-- If `L` contains an odd cycle `p` of length at most `Fintype.card V - k + 1` and `1 ≤ k`, then
`tokenGraph L k` is not bipartite. -/
theorem not_isBipartite_tokenGraph_of_odd_cycle_length_le {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) {u : V} {p : L.Walk u u} (hp : p.IsCycle)
    (hodd : Odd p.length) (hlen : p.length ≤ Fintype.card V - k + 1) :
    ¬ (tokenGraph L k).IsBipartite := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hS_eq : p.support.toFinset = p.support.tail.toFinset := by
    cases p with
    | nil => exact (hp.not_nil Walk.Nil.nil).elim
    | cons hadj q =>
      ext x
      simp only [Walk.support_cons, List.tail_cons, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset]
      exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ Walk.end_mem_support q) id, Or.inr⟩
  have hS_card : p.support.toFinset.card = p.length := by
    rw [hS_eq, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support,
      Nat.add_sub_cancel]
  have hrem : k - 1 ≤ (Finset.univ \ p.support.toFinset).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS_card]
    omega
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hrem
  have hA1 : A.card + 1 = k := by omega
  have hpA : ∀ z ∈ p.support, z ∉ A := fun z hz hA ↦
    (Finset.mem_sdiff.mp (hA_sub hA)).2 (List.mem_toFinset.mpr hz)
  let P := liftWalkInsert A hA1 p hpA
  have hPlen : P.length = p.length := length_liftWalkInsert A hA1 p hpA
  intro hbip
  have heven : Even P.length := (isBipartite_iff_forall_walk_even_length.mp hbip) _ P
  rw [hPlen] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- If `tokenGraph L k` is bipartite for `1 ≤ k`, then every odd cycle in `L` has length strictly
greater than `Fintype.card V - k + 1`. -/
theorem lt_length_odd_cycle_of_isBipartite_tokenGraph {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) (hbip : (tokenGraph L k).IsBipartite) {u : V}
    {p : L.Walk u u} (hp : p.IsCycle) (hodd : Odd p.length) :
    Fintype.card V - k + 1 < p.length := by
  by_contra! hle
  exact not_isBipartite_tokenGraph_of_odd_cycle_length_le hk1 hp hodd hle hbip

private lemma exists_loop_decomp_of_not_nodup {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b), ¬ q.support.Nodup →
      ∃ (z : V) (p₁ : G.Walk a z) (c : G.Walk z z) (p₂ : G.Walk z b),
        c.length ≠ 0 ∧ p₁.length + c.length + p₂.length = q.length
  | a, _, .nil, h => (h (by simp)).elim
  | a, b, .cons h q', hnd => by
    classical
    rw [Walk.support_cons, List.nodup_cons] at hnd
    push Not at hnd
    by_cases ha : a ∈ q'.support
    · refine ⟨a, .nil, Walk.cons h (q'.takeUntil a ha), q'.dropUntil a ha, by simp, ?_⟩
      have hspec := congrArg Walk.length (Walk.take_spec q' ha)
      rw [Walk.length_append] at hspec
      simp only [Walk.length_nil, Walk.length_cons]
      omega
    · obtain ⟨z, p₁', c, p₂, hc0, hsum⟩ := exists_loop_decomp_of_not_nodup q' (hnd ha)
      refine ⟨z, Walk.cons h p₁', c, p₂, hc0, ?_⟩
      simp only [Walk.length_cons]
      omega

private lemma exists_isCycle_odd_of_odd_loop {V : Type*} {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ {u : V} (w : G.Walk u u), w.length = n → Odd n →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ Odd p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hlen hodd
    subst hlen
    cases w with
    | nil => simp at hodd
    | cons hadj q =>
      cases q with
      | nil => exact (G.loopless.irrefl u hadj).elim
      | cons hadj₂ q₂ =>
        have h3 : 3 ≤ (Walk.cons hadj (Walk.cons hadj₂ q₂)).length := by
          simp only [Walk.length_cons] at hodd ⊢
          obtain ⟨t, ht⟩ := hodd
          omega
        by_cases hcyc : (Walk.cons hadj (Walk.cons hadj₂ q₂)).IsCycle
        · exact ⟨u, Walk.cons hadj (Walk.cons hadj₂ q₂), hcyc, hodd⟩
        · have hnot_path : ¬ (Walk.cons hadj₂ q₂).IsPath := fun hp ↦
            hcyc (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp, h3⟩)
          rw [Walk.isPath_def] at hnot_path
          obtain ⟨z, p₁, c, p₂, hc0, hsum⟩ :=
            exists_loop_decomp_of_not_nodup (Walk.cons hadj₂ q₂) hnot_path
          let w' : G.Walk u u := Walk.cons hadj (p₁.append p₂)
          have hw'_len : c.length + w'.length =
              (Walk.cons hadj (Walk.cons hadj₂ q₂)).length := by
            simp only [w', Walk.length_cons, Walk.length_append] at hsum ⊢
            omega
          have hw'_pos : 1 ≤ w'.length := by simp [w']
          have hc_lt : c.length < (Walk.cons hadj (Walk.cons hadj₂ q₂)).length := by omega
          have hw'_lt : w'.length < (Walk.cons hadj (Walk.cons hadj₂ q₂)).length := by omega
          by_cases hcodd : Odd c.length
          · exact ih c.length hc_lt c rfl hcodd
          · have hw'odd : Odd w'.length := by
              rw [Nat.not_odd_iff_even] at hcodd
              obtain ⟨a, ha⟩ := hcodd
              obtain ⟨b, hb⟩ := hodd
              exact ⟨b - a, by omega⟩
            exact ih w'.length hw'_lt w' rfl hw'odd

private lemma mod_injOn_Ico {m t l : ℕ} (hl : l ≤ m) :
    Set.InjOn (fun i ↦ i % m) (Finset.Ico t (t + l) : Set ℕ) := by
  intro i hi j hj hmod
  simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
  dsimp only at hmod
  have hi_div := (Nat.div_add_mod i m).symm
  have hj_div := (Nat.div_add_mod j m).symm
  have hqi_le : i / m ≤ j / m := by
    by_contra hlt
    have hmul : m * (j / m + 1) ≤ m * (i / m) := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hqj_le : j / m ≤ i / m := by
    by_contra hlt
    have hmul : m * (i / m + 1) ≤ m * (j / m) := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hq_eq : i / m = j / m := le_antisymm hqi_le hqj_le
  rw [hq_eq, hmod] at hi_div
  exact hi_div.trans hj_div.symm

private lemma not_isBipartite_tokenGraph_of_odd_block {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k r : ℕ} {u : V} {p : L.Walk u u} (hp : p.IsCycle) (hodd : Odd p.length)
    (hr1 : 1 ≤ r) (hrm : r < p.length) (hkr : r ≤ k)
    (hk_out : k - r ≤ Fintype.card V - p.length) (hrodd : Odd r) :
    ¬ (tokenGraph L k).IsBipartite := by
  set m := p.length
  have hm3 : 3 ≤ m := hp.three_le_length
  let v : ℕ → V := fun i ↦ p.getVert (i % m)
  have hv_per (i : ℕ) : v (i + m) = v i := by simp [v, Nat.add_mod_right]
  have hv_adj (i : ℕ) : L.Adj (v i) (v (i + 1)) := by
    have hlt : i % m < m := Nat.mod_lt i (by omega)
    have hadj := p.adj_getVert_succ hlt
    by_cases htop : i % m + 1 < m
    · have hmod : (i + 1) % m = i % m + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt htop]
      simpa [v, hmod] using hadj
    · have htop_eq : i % m + 1 = m := by omega
      have hmod : (i + 1) % m = 0 := by
        rw [← Nat.mod_add_mod, htop_eq, Nat.mod_self]
      have hend : p.getVert (i % m + 1) = p.getVert 0 := by
        rw [htop_eq, Walk.getVert_length, Walk.getVert_zero]
      dsimp only [v]
      rw [hmod, ← hend]
      exact hadj
  have hv_inj_mod {i j : ℕ} (h : v i = v j) : i % m = j % m :=
    hp.getVert_injOn' (Nat.le_sub_one_of_lt (Nat.mod_lt i (by omega)))
      (Nat.le_sub_one_of_lt (Nat.mod_lt j (by omega))) h
  have hv_injOn (t l : ℕ) (hl : l ≤ m) : Set.InjOn v (Finset.Ico t (t + l) : Set ℕ) :=
    fun i hi j hj h ↦ mod_injOn_Ico hl hi hj (hv_inj_mod h)
  let C : Finset V := (Finset.Ico 0 m).image v
  have hC_card : C.card = m := by
    rw [Finset.card_image_of_injOn (by simpa using hv_injOn 0 m le_rfl), Nat.card_Ico, Nat.sub_zero]
  have hv_mem_C (i : ℕ) : v i ∈ C := by
    refine Finset.mem_image.mpr
      ⟨i % m, Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.mod_lt i (by omega)⟩, ?_⟩
    simp [v]
  have hrem : k - r ≤ (Finset.univ \ C).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hC_card]
    exact hk_out
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hrem
  have hv_notMem_A (i : ℕ) : v i ∉ A := fun hA ↦
    (Finset.mem_sdiff.mp (hA_sub hA)).2 (hv_mem_C i)
  let holeSet (t j : ℕ) : Finset V := ((Finset.Ico t (t + r + 1)).erase (t + r - j)).image v
  have hhole_card (t j : ℕ) (hj : j ≤ r) : (holeSet t j ∪ A).card = k := by
    have hinj : Set.InjOn v (((Finset.Ico t (t + r + 1)).erase (t + r - j) : Finset ℕ) : Set ℕ) :=
      (hv_injOn t (r + 1) (by omega)).mono (by intro x hx; exact Finset.erase_subset _ _ hx)
    have hmem_I : t + r - j ∈ Finset.Ico t (t + r + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdisj : Disjoint (holeSet t j) A := Finset.disjoint_left.mpr fun x hx hA ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hv_notMem_A i hA
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem hmem_I, Nat.card_Ico, hA_card]
    omega
  let stepCfg (t j : ℕ) (hj : j ≤ r) : {s : Finset V // s.card = k} :=
    ⟨holeSet t j ∪ A, hhole_card t j hj⟩
  have hstep_adj (t j : ℕ) (hj : j < r) :
      (tokenGraph L k).Adj (stepCfg t j hj.le) (stepCfg t (j + 1) (by omega)) := by
    set idx := t + r - (j + 1)
    have hidx1 : t + r - j = idx + 1 := by omega
    have hinj := hv_injOn t (r + 1) (by omega)
    have hidx_I : idx ∈ Finset.Ico t (t + r + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hidx1_I : idx + 1 ∈ Finset.Ico t (t + r + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hv_in : v idx ∈ (stepCfg t j hj.le).1 := by
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨idx, ?_, rfl⟩)
      rw [hidx1]
      exact Finset.mem_erase.mpr ⟨by omega, hidx_I⟩
    have hv1_out : v (idx + 1) ∉ (stepCfg t j hj.le).1 := by
      rw [Finset.mem_union, not_or]
      refine ⟨fun himg ↦ ?_, hv_notMem_A (idx + 1)⟩
      obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp himg
      rw [hidx1] at hz
      have hz_I : z ∈ (Finset.Ico t (t + r + 1) : Set ℕ) := Finset.erase_subset _ _ hz
      have heq := hinj hz_I hidx1_I hzv
      exact (Finset.mem_erase.mp hz).1 heq
    refine tokenGraph_adj_iff_exists_mem.mpr ⟨v idx, hv_in, v (idx + 1), hv1_out, hv_adj idx, ?_⟩
    ext x
    simp only [stepCfg, holeSet, hidx1, Finset.mem_union, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_image]
    constructor
    · rintro ((⟨z, ⟨hz_ne, hz_I⟩, rfl⟩ | hxA))
      · by_cases hzx : z = idx + 1
        · exact Or.inl (congrArg v hzx)
        · exact Or.inr ⟨fun hv_eq ↦ hz_ne (hinj hz_I hidx_I hv_eq), Or.inl ⟨z, ⟨hzx, hz_I⟩, rfl⟩⟩
      · exact Or.inr ⟨fun hv_eq ↦ hv_notMem_A idx (hv_eq ▸ hxA), Or.inr hxA⟩
    · rintro (rfl | ⟨hne, (⟨z, ⟨hz_ne, hz_I⟩, rfl⟩ | hxA)⟩)
      · exact Or.inl ⟨idx + 1, ⟨by omega, hidx1_I⟩, rfl⟩
      · exact Or.inl ⟨z, ⟨fun h ↦ hne (congrArg v h), hz_I⟩, rfl⟩
      · exact Or.inr hxA
  have hwalk_step (t : ℕ) : ∀ (j : ℕ) (hj : j ≤ r),
      ∃ q : (tokenGraph L k).Walk (stepCfg t 0 (Nat.zero_le r)) (stepCfg t j hj), q.length = j := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨.nil, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨q, hq⟩ := ih (by omega)
      exact ⟨q.concat (hstep_adj t j (by omega)), by rw [Walk.length_concat, hq]⟩
  let cfg (t : ℕ) : {s : Finset V // s.card = k} := stepCfg t 0 (Nat.zero_le r)
  have hstep_end (t : ℕ) : stepCfg t r le_rfl = cfg (t + 1) := by
    apply Subtype.ext
    simp only [cfg, stepCfg, holeSet]
    congr 2
    ext z
    simp only [Finset.mem_erase, Finset.mem_Ico]
    omega
  have hwalk_one (t : ℕ) : ∃ q : (tokenGraph L k).Walk (cfg t) (cfg (t + 1)), q.length = r := by
    obtain ⟨q, hq⟩ := hwalk_step t r le_rfl
    exact ⟨q.copy rfl (hstep_end t), by simpa using hq⟩
  have hwalk_iter : ∀ s : ℕ, ∃ q : (tokenGraph L k).Walk (cfg 0) (cfg s), q.length = s * r := by
    intro s
    induction s with
    | zero => exact ⟨.nil, by simp⟩
    | succ s ih =>
      obtain ⟨q₁, hq₁⟩ := ih
      obtain ⟨q₂, hq₂⟩ := hwalk_one s
      refine ⟨q₁.append q₂, ?_⟩
      rw [Walk.length_append, hq₁, hq₂, Nat.succ_mul]
  have hcfg_period : cfg m = cfg 0 := by
    apply Subtype.ext
    simp only [cfg, stepCfg, holeSet, Nat.sub_zero, zero_add]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨hi_ne, hmi, hi_lt⟩, rfl⟩
      refine ⟨i - m, ⟨by omega, Nat.zero_le _, by omega⟩, ?_⟩
      simpa [Nat.sub_add_cancel hmi] using (hv_per (i - m)).symm
    · rintro ⟨j, ⟨hj_ne, -, hj_lt⟩, rfl⟩
      exact ⟨j + m, ⟨by omega, by omega, by omega⟩, hv_per j⟩
  obtain ⟨Q, hQ⟩ := hwalk_iter m
  let P : (tokenGraph L k).Walk (cfg 0) (cfg 0) := Q.copy rfl hcfg_period
  have hPlen : P.length = m * r := by simpa [P] using hQ
  intro hbip
  have heven : Even P.length := (isBipartite_iff_forall_walk_even_length.mp hbip) _ P
  rw [hPlen] at heven
  exact (Nat.not_even_iff_odd.mpr (hodd.mul hrodd)) heven

/-- If `tokenGraph L k` is bipartite for some `1 ≤ k ≤ Fintype.card V - 1`, then `L` is
bipartite. -/
theorem isBipartite_of_isBipartite_tokenGraph {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    (hbip : (tokenGraph L k).IsBipartite) : L.IsBipartite := by
  by_contra hnot_bip
  have hnot_even := mt isBipartite_iff_forall_walk_even_length.mpr hnot_bip
  push Not at hnot_even
  obtain ⟨u₀, w₀, hw₀⟩ := hnot_even
  obtain ⟨u, p, hp, hodd⟩ := exists_isCycle_odd_of_odd_loop w₀.length w₀ rfl hw₀
  set m := p.length
  set n := Fintype.card V
  have hm3 : 3 ≤ m := hp.three_le_length
  have hmn : m ≤ n := by
    have hcard : p.support.tail.toFinset.card = m := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support,
        Nat.add_sub_cancel]
    exact hcard ▸ p.support.tail.toFinset.card_le_univ
  set r := max 1 (k - (n - m))
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hrm : r < m := by omega
  have hkr : r ≤ k := by omega
  have hk_out : k - r ≤ n - m := by omega
  by_cases hrodd : Odd r
  · exact not_isBipartite_tokenGraph_of_odd_block hp hodd hr1 hrm hkr hk_out hrodd hbip
  · have hbip_symm : (tokenGraph L (n - k)).IsBipartite :=
      Colorable.of_hom (tokenGraphSymmIso L (by omega : k ≤ n)).symm.toHom hbip
    have hr'_odd : Odd (m - r) := by
      rw [Nat.not_odd_iff_even] at hrodd
      obtain ⟨a, ha⟩ := hrodd
      obtain ⟨b, hb⟩ := hodd
      exact ⟨b - a, by omega⟩
    exact not_isBipartite_tokenGraph_of_odd_block (k := n - k) (r := m - r)
      hp hodd (by omega) (by omega) (by omega) (by omega) hr'_odd hbip_symm

/-- For `1 ≤ k ≤ Fintype.card V - 1`, `L` is bipartite if and only if `tokenGraph L k` is
bipartite. -/
theorem isBipartite_iff_isBipartite_tokenGraph {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    L.IsBipartite ↔ (tokenGraph L k).IsBipartite :=
  ⟨fun h ↦ isBipartite_tokenGraph h k, isBipartite_of_isBipartite_tokenGraph hk1 hkn⟩

/-! ### 3. Complement Identity and Johnson-Graph Duality -/

/-- For every $k$-configuration `s`, the sum of the degrees of `s` in `tokenGraph L k` and
`tokenGraph Lᶜ k` equals `k * (Fintype.card V - k)`. -/
theorem degree_tokenGraph_add_degree_tokenGraph_compl {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (s : {s : Finset V // s.card = k}) :
    (tokenGraph L k).degree s + (tokenGraph Lᶜ k).degree s = k * (Fintype.card V - k) := by
  rw [degree_tokenGraph_eq_sum L s, degree_tokenGraph_eq_sum Lᶜ s, ← Finset.sum_add_distrib]
  have hterm : ∀ v ∈ s.1,
      (L.neighborFinset v \ s.1).card + (Lᶜ.neighborFinset v \ s.1).card =
        Fintype.card V - k := by
    intro v hv
    have hdisj : Disjoint (L.neighborFinset v \ s.1) (Lᶜ.neighborFinset v \ s.1) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (compl_adj L v w).mp ((mem_neighborFinset Lᶜ v w).mp (Finset.mem_sdiff.mp hw2).1) |>.2
          ((mem_neighborFinset L v w).mp (Finset.mem_sdiff.mp hw1).1)
    have hunion : (L.neighborFinset v \ s.1) ∪ (Lᶜ.neighborFinset v \ s.1) = Finset.univ \ s.1 := by
      ext w
      simp only [Finset.mem_union, Finset.mem_sdiff, mem_neighborFinset, compl_adj, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ h.elim And.right And.right, fun hws ↦
        if hadj : L.Adj v w then Or.inl ⟨hadj, hws⟩
        else Or.inr ⟨⟨fun hvw ↦ hws (hvw ▸ hv), hadj⟩, hws⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, s.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, s.2, smul_eq_mul]

/-- The $k$-particle graph of the complement `Lᶜ` equals the edge-complement of `tokenGraph L k`
inside `johnsonGraph V k`. -/
theorem tokenGraph_compl_eq_sdiff {V : Type*} [DecidableEq V] (L : SimpleGraph V) (k : ℕ) :
    tokenGraph Lᶜ k = johnsonGraph V k \ tokenGraph L k := by
  ext s t
  rw [← tokenGraph_top (V := V) k, sdiff_adj, tokenGraph_adj_iff_sdiff, tokenGraph_adj_iff_sdiff,
    tokenGraph_adj_iff_sdiff]
  constructor
  · rintro ⟨v, w, hsv, htw, hadj_c⟩
    rw [compl_adj] at hadj_c
    refine ⟨⟨v, w, hsv, htw, (top_adj v w).mpr hadj_c.1⟩, ?_⟩
    rintro ⟨v', w', hsv', htw', hadj⟩
    have hv : v' = v := Finset.singleton_inj.mp (hsv'.symm.trans hsv)
    have hw : w' = w := Finset.singleton_inj.mp (htw'.symm.trans htw)
    exact hadj_c.2 (hv ▸ hw ▸ hadj)
  · rintro ⟨⟨v, w, hsv, htw, htop⟩, hnadj⟩
    rw [top_adj] at htop
    exact ⟨v, w, hsv, htw, (compl_adj L v w).mpr ⟨htop, fun hadj ↦ hnadj ⟨v, w, hsv, htw, hadj⟩⟩⟩

/-- Canonical graph isomorphism `tokenGraph Lᶜ k ≃g johnsonGraph V k \ tokenGraph L k` acting as
the identity on $k$-element subsets. -/
def tokenGraphComplIsoJohnsonSdiff {V : Type*} [DecidableEq V] (L : SimpleGraph V) (k : ℕ) :
    tokenGraph Lᶜ k ≃g johnsonGraph V k \ tokenGraph L k where
  toEquiv := Equiv.refl {s : Finset V // s.card = k}
  map_rel_iff' := by
    intro a b
    exact SimpleGraph.ext_iff.mp (tokenGraph_compl_eq_sdiff L k) |>
      fun h ↦ (congrFun (congrFun h a) b).symm.to_iff

@[simp, grind =]
theorem tokenGraphComplIsoJohnsonSdiff_apply {V : Type*} [DecidableEq V] (L : SimpleGraph V)
    (k : ℕ) (s : {s : Finset V // s.card = k}) :
    tokenGraphComplIsoJohnsonSdiff L k s = s := by rfl

@[simp, grind =]
theorem tokenGraphComplIsoJohnsonSdiff_symm_apply {V : Type*} [DecidableEq V] (L : SimpleGraph V)
    (k : ℕ) (s : {s : Finset V // s.card = k}) :
    (tokenGraphComplIsoJohnsonSdiff L k).symm s = s := by rfl

/-- For `1 ≤ k ≤ Fintype.card V - 1`, `tokenGraph Lᶜ k` is isomorphic to the complement of
`tokenGraph L k` inside `johnsonGraph V k`, and `tokenGraph L k` is isomorphic to
`tokenGraph L (Fintype.card V - k)`. -/
theorem nonempty_iso_tokenGraph_compl_and_sub {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    Nonempty (tokenGraph Lᶜ k ≃g johnsonGraph V k \ tokenGraph L k) ∧
      Nonempty (tokenGraph L k ≃g tokenGraph L (Fintype.card V - k)) := by
  have hlt : k < Fintype.card V := by omega
  exact ⟨⟨tokenGraphComplIsoJohnsonSdiff L k⟩, ⟨tokenGraphSymmIso L hlt.le⟩⟩

end Papers.arxiv_2210_11985

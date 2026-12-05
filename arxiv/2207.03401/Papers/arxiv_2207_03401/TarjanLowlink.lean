module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs
public import Papers.arxiv_2207_03401.TarjanLowlinkDefs
import Papers.arxiv_2207_03401.StronglyBiconnectedComponents

/-!
# Correctness of Tarjan's Linear-Time Lowlink Cut-Vertex Separation Algorithm

This file proves the full soundness and completeness of `findCutSepM` (defined and shown to run in
linear time in `Papers.arxiv_2207_03401.TarjanLowlinkDefs`):

* **`findCutSepM_none_isBiconnected`**: On any connected simple graph `U` on `Fin n`, if
  `findCutSepM uadj r` returns `none`, then `IsBiconnected U`.
* **`findCutSepM_some_spec`** and **`not_isBiconnected_of_findCutSepM_some`**: If
  `findCutSepM uadj r` returns `some sep`, then `sep.cutVertex` is a genuine cut vertex separating
  the nonempty DFS-subtree side `A = { x | sep.memSide x = true }` from its nonempty exterior
  outside `{sep.cutVertex}`, with no edges of `U` between them.
* **`not_same_sbc_of_cutSep`** and **`exists_crossing_arc_of_cutSep`**: Every arc crossing `sep`
  is absent from `D` and connects vertices in distinct strongly biconnected components of `D`;
  conversely, every strongly biconnected supergraph `G` contains at least one crossing arc.

## Main results

* `findCutSepM_none_isBiconnected`
* `findCutSepM_some_spec`
* `not_isBiconnected_of_findCutSepM_some`
* `not_same_sbc_of_cutSep`
* `exists_crossing_arc_of_cutSep`

## References

* R. E. Tarjan, *Depth-first search and linear graph algorithms*, SIAM J. Comput. 1(2) (1972),
  146–160.
* Z. Wu and S. Grumbach, *Feasibility of motion planning on acyclic and strongly connected directed
  graphs*, Discrete Appl. Math. 158(9) (2010), 1017–1028.
* Raed Jaberi, *Minimum 2-edge strongly biconnected spanning directed subgraph problem*,
  arXiv:2207.03401 (2022), Section 2.
-/

open TauCeti Cslib.Algorithms.Lean

namespace Papers.arxiv_2207_03401

public section

/-! #### Internal Invariants for `tarjanVisitM` -/

/-- A valid separation witness `(c, w)` stored in a `TarjanState`. -/
private def ValidCutWitness {n : ℕ} (U : SimpleGraph (Fin n)) (s : TarjanState n)
    (c w : Fin n) : Prop :=
  c ∈ s.visited ∧ w ∈ s.visited ∧ c ≠ w ∧
  s.disc c < s.disc w ∧ s.disc w ≤ s.fin w ∧ s.fin w < s.timer ∧
  (∃ z ∈ s.visited, z ≠ c ∧ ¬ (s.disc w ≤ s.disc z ∧ s.disc z ≤ s.fin w)) ∧
  ∀ x ∈ s.visited, s.disc w ≤ s.disc x → s.disc x ≤ s.fin w →
    ∀ y : Fin n, U.Adj x y →
      y ∈ s.visited ∧ ((s.disc w ≤ s.disc y ∧ s.disc y ≤ s.fin w) ∨ y = c)

/-- Monotone state extension relation between two states of Tarjan's DFS relative to `anc`. -/
private structure TarjanExt {n : ℕ} (anc : Finset (Fin n)) (s s' : TarjanState n) : Prop where
  visited_sub : s.visited ⊆ s'.visited
  timer_le : s.timer ≤ s'.timer
  disc_eq : ∀ x ∈ s.visited, s'.disc x = s.disc x
  parent_eq : ∀ x ∈ s.visited, s'.parent x = s.parent x
  fin_eq : ∀ x ∈ s.visited, x ∉ anc → s'.fin x = s.fin x
  low_eq : ∀ x ∈ s.visited, x ∉ anc → s'.low x = s.low x
  new_disc_ge : ∀ x ∈ s'.visited, x ∉ s.visited → s.timer ≤ s'.disc x
  new_disc_lt : ∀ x ∈ s'.visited, x ∉ s.visited → s'.disc x < s'.timer
  no_cut_back : s'.cutWitness = none → s.cutWitness = none

private theorem TarjanExt.refl {n : ℕ} (anc : Finset (Fin n)) (s : TarjanState n) :
    TarjanExt anc s s where
  visited_sub := Finset.Subset.refl _
  timer_le := le_rfl
  disc_eq _ _ := rfl
  parent_eq _ _ := rfl
  fin_eq _ _ _ := rfl
  low_eq _ _ _ := rfl
  new_disc_ge _ hx hnx := absurd hx hnx
  new_disc_lt _ hx hnx := absurd hx hnx
  no_cut_back h := h

private theorem TarjanExt.trans {n : ℕ} {anc : Finset (Fin n)} {s₁ s₂ s₃ : TarjanState n}
    (h12 : TarjanExt anc s₁ s₂) (h23 : TarjanExt anc s₂ s₃) : TarjanExt anc s₁ s₃ where
  visited_sub := h12.visited_sub.trans h23.visited_sub
  timer_le := h12.timer_le.trans h23.timer_le
  disc_eq x hx := (h23.disc_eq x (h12.visited_sub hx)).trans (h12.disc_eq x hx)
  parent_eq x hx := (h23.parent_eq x (h12.visited_sub hx)).trans (h12.parent_eq x hx)
  fin_eq x hx hna := (h23.fin_eq x (h12.visited_sub hx) hna).trans (h12.fin_eq x hx hna)
  low_eq x hx hna := (h23.low_eq x (h12.visited_sub hx) hna).trans (h12.low_eq x hx hna)
  new_disc_ge x hx3 hx1 := by
    by_cases hx2 : x ∈ s₂.visited
    · rw [h23.disc_eq x hx2]; exact h12.new_disc_ge x hx2 hx1
    · exact h12.timer_le.trans (h23.new_disc_ge x hx3 hx2)
  new_disc_lt x hx3 hx1 := by
    by_cases hx2 : x ∈ s₂.visited
    · rw [h23.disc_eq x hx2]; exact (h12.new_disc_lt x hx2 hx1).trans_le h23.timer_le
    · exact h23.new_disc_lt x hx3 hx2
  no_cut_back h := h12.no_cut_back (h23.no_cut_back h)

/-- Structural invariant of Tarjan's lowlink DFS on `U` with active ancestor set `anc` and
root `r`. -/
private structure TarjanInv {n : ℕ} (U : SimpleGraph (Fin n)) (r : Fin n)
    (anc : Finset (Fin n)) (s : TarjanState n) : Prop where
  timer_eq : s.timer = s.visited.card
  anc_sub : anc ⊆ s.visited
  disc_lt : ∀ x ∈ s.visited, s.disc x < s.timer
  disc_inj : ∀ x ∈ s.visited, ∀ y ∈ s.visited, s.disc x = s.disc y → x = y
  closed : ∀ x ∈ s.visited, x ∉ anc → ∀ y : Fin n, U.Adj x y → y ∈ s.visited
  parent_root : r ∈ s.visited → s.parent r = none
  parent_adj : ∀ x ∈ s.visited, ∀ p : Fin n, s.parent x = some p →
    p ∈ s.visited ∧ U.Adj p x ∧ s.disc p < s.disc x
  parent_some : ∀ x ∈ s.visited, x ≠ r → ∃ p : Fin n, s.parent x = some p
  fin_bounds : ∀ x ∈ s.visited, x ∉ anc →
    s.disc x ≤ s.fin x ∧ s.fin x < s.timer
  anc_not_in_finished : ∀ x ∈ s.visited, x ∉ anc → ∀ a ∈ anc,
    ¬ (s.disc x ≤ s.disc a ∧ s.disc a ≤ s.fin x)
  subtree_nest : ∀ x ∈ s.visited, x ∉ anc →
    ∀ y ∈ s.visited, s.disc x ≤ s.disc y → s.disc y ≤ s.fin x →
      y = x ∨ ∃ p ∈ s.visited, s.parent y = some p ∧ s.disc x ≤ s.disc p ∧ s.disc p ≤ s.fin x
  parent_subtree : ∀ x ∈ s.visited, x ∉ anc →
    ∀ y ∈ s.visited, ∀ p : Fin n, s.parent y = some p →
      s.disc x ≤ s.disc p → s.disc p ≤ s.fin x →
      s.disc x ≤ s.disc y ∧ s.disc y ≤ s.fin x
  low_le_disc : ∀ x ∈ s.visited, x ∉ anc → s.low x ≤ s.disc x
  low_le_escape : ∀ x ∈ s.visited, x ∉ anc →
    ∀ y ∈ s.visited, s.disc x ≤ s.disc y → s.disc y ≤ s.fin x →
      ∀ z : Fin n, U.Adj y z →
        ¬ (s.disc x ≤ s.disc z ∧ s.disc z ≤ s.fin x) →
        some z ≠ s.parent y →
        s.low x ≤ s.disc z
  low_witness : ∀ x ∈ s.visited, x ∉ anc → s.low x < s.disc x →
    ∃ a ∈ s.visited, s.disc a = s.low x ∧
      ∃ p : U.Walk x a, ∀ z ∈ p.support,
        z = a ∨ (z ∈ s.visited ∧ s.disc x ≤ s.disc z ∧ s.disc z ≤ s.fin x)
  cut_witness_valid : ∀ c w : Fin n, s.cutWitness = some (c, w) →
    w ∉ anc ∧ ValidCutWitness U s c w
  no_cut_nonroot : s.cutWitness = none →
    ∀ c ∈ s.visited, c ≠ r → c ∉ anc →
      ∀ w ∈ s.visited, s.parent w = some c → w ∉ anc → s.low w < s.disc c

private theorem validCutWitness_mono {n : ℕ} {U : SimpleGraph (Fin n)} {anc : Finset (Fin n)}
    {s s' : TarjanState n} (hext : TarjanExt anc s s') {c w : Fin n}
    (hwa : w ∉ anc) (hw : ValidCutWitness U s c w) :
    ValidCutWitness U s' c w := by
  rcases hw with ⟨hc, hwv, hcw, hlt, hwf, hft, ⟨z, hz, hzc, hznot⟩, hsep⟩
  have hwc : s'.disc c = s.disc c := hext.disc_eq c hc
  have hww : s'.disc w = s.disc w := hext.disc_eq w hwv
  have hwf_eq : s'.fin w = s.fin w := hext.fin_eq w hwv hwa
  exact ⟨hext.visited_sub hc, hext.visited_sub hwv, hcw,
    by rw [hwc, hww]; exact hlt, by rw [hww, hwf_eq]; exact hwf,
    by rw [hwf_eq]; exact lt_of_lt_of_le hft hext.timer_le,
    ⟨z, hext.visited_sub hz, hzc, by rwa [hext.disc_eq z hz, hww, hwf_eq]⟩,
    fun x hx hlo hhi y hxy ↦ by
      have hxs : x ∈ s.visited := by
        by_contra hxn
        have := hext.new_disc_ge x hx hxn
        rw [hwf_eq] at hhi
        omega
      rw [hext.disc_eq x hxs, hww] at hlo
      rw [hext.disc_eq x hxs, hwf_eq] at hhi
      obtain ⟨hy, hys⟩ := hsep x hxs hlo hhi y hxy
      exact ⟨hext.visited_sub hy, by rwa [hext.disc_eq y hy, hww, hwf_eq]⟩⟩

/-- Modifying only `low u` (for active `u ∈ anc`), `rootChildren`, and `cutWitness` preserves
`TarjanInv` and `TarjanExt`. -/
private theorem tarjanInv_modify_active {n : ℕ} {U : SimpleGraph (Fin n)} {r u : Fin n}
    {anc : Finset (Fin n)} {t t' : TarjanState n}
    (hu : u ∈ anc) (hinv : TarjanInv U r anc t)
    (hvis : t'.visited = t.visited) (htim : t'.timer = t.timer)
    (hdisc : t'.disc = t.disc) (hfin : t'.fin = t.fin) (hpar : t'.parent = t.parent)
    (hlow : ∀ x : Fin n, x ≠ u → t'.low x = t.low x)
    (hcw : ∀ c w : Fin n, t'.cutWitness = some (c, w) → w ∉ anc ∧ ValidCutWitness U t' c w)
    (hnone : t'.cutWitness = none → t.cutWitness = none) :
    TarjanInv U r anc t' ∧ TarjanExt anc t t' := by
  have hne : ∀ x : Fin n, x ∉ anc → x ≠ u := fun x hna h ↦ hna (h ▸ hu)
  refine ⟨?_, ?_⟩
  · exact
      { timer_eq := by rw [htim, hvis]; exact hinv.timer_eq
        anc_sub := by rw [hvis]; exact hinv.anc_sub
        disc_lt := by rw [hvis, hdisc, htim]; exact hinv.disc_lt
        disc_inj := by rw [hvis, hdisc]; exact hinv.disc_inj
        closed := by rw [hvis]; exact hinv.closed
        parent_root := by rw [hvis, hpar]; exact hinv.parent_root
        parent_adj := by rw [hvis, hpar, hdisc]; exact hinv.parent_adj
        parent_some := by rw [hvis, hpar]; exact hinv.parent_some
        fin_bounds := by rw [hvis, hdisc, hfin, htim]; exact hinv.fin_bounds
        anc_not_in_finished := by rw [hvis, hdisc, hfin]; exact hinv.anc_not_in_finished
        subtree_nest := by rw [hvis, hdisc, hfin, hpar]; exact hinv.subtree_nest
        parent_subtree := by rw [hvis, hdisc, hfin, hpar]; exact hinv.parent_subtree
        low_le_disc := fun x hx hna ↦ by
          rw [hvis] at hx
          rw [hlow x (hne x hna), hdisc]
          exact hinv.low_le_disc x hx hna
        low_le_escape := fun x hx hna y hy hlo hhi z hyz hnot hpar' ↦ by
          rw [hvis] at hx hy
          rw [hdisc] at hlo hhi hnot ⊢
          rw [hfin] at hhi hnot
          rw [hpar] at hpar'
          rw [hlow x (hne x hna)]
          exact hinv.low_le_escape x hx hna y hy hlo hhi z hyz hnot hpar'
        low_witness := fun x hx hna hlt ↦ by
          rw [hvis] at hx
          rw [hlow x (hne x hna), hdisc] at hlt ⊢
          rw [hvis, hfin]
          exact hinv.low_witness x hx hna hlt
        cut_witness_valid := hcw
        no_cut_nonroot := fun hn c hc hcr hcna w hw hpw hwna ↦ by
          rw [hvis] at hc hw
          rw [hpar] at hpw
          rw [hlow w (hne w hwna), hdisc]
          exact hinv.no_cut_nonroot (hnone hn) c hc hcr hcna w hw hpw hwna }
  · exact
      { visited_sub := hvis ▸ Finset.Subset.refl _
        timer_le := htim ▸ le_rfl
        disc_eq := fun x _ ↦ congrFun hdisc x
        parent_eq := fun x _ ↦ congrFun hpar x
        fin_eq := fun x _ _ ↦ congrFun hfin x
        low_eq := fun x _ hna ↦ hlow x (hne x hna)
        new_disc_ge := fun x hx hnx ↦ absurd (hvis ▸ hx) hnx
        new_disc_lt := fun x hx hnx ↦ absurd (hvis ▸ hx) hnx
        no_cut_back := hnone }

private theorem tarjanVisitM_spec {n : ℕ} {U : SimpleGraph (Fin n)} {uadj : Fin n → List (Fin n)}
    (hadj : ∀ u v : Fin n, v ∈ uadj u ↔ U.Adj u v) (r : Fin n) :
    ∀ (k : ℕ) (p : Option (Fin n)) (u : Fin n) (anc : Finset (Fin n)) (s : TarjanState n),
      TarjanInv U r anc s →
      n - s.visited.card ≤ k →
      (match p with
        | none => u = r ∧ r ∉ s.visited ∧ anc = ∅ ∧ s.visited = ∅ ∧ s.rootChildren = 0
        | some pu => pu ∈ anc ∧ U.Adj pu u ∧ r ∈ s.visited ∧
            ∀ a ∈ anc, s.disc a ≤ s.disc pu) →
      let s' := (tarjanVisitM uadj k p u s).ret
      TarjanInv U r anc s' ∧
      TarjanExt anc s s' ∧
      u ∈ s'.visited ∧
      (u ∉ s.visited →
        s'.disc u = s.timer ∧ s'.fin u = s'.timer - 1 ∧ s'.parent u = p ∧
        ∀ x ∈ s'.visited, x ∉ s.visited → x ≠ u →
          ∃ q ∈ s'.visited, q ∉ s.visited ∧ s'.parent x = some q) ∧
      (p = none → s'.rootChildren = (s'.visited.filter fun w ↦ s'.parent w = some r).card ∧
        (s'.cutWitness = none → s'.rootChildren ≤ 1))
  | 0, p, u, anc, s, hinv, hk, hp => by
    have huniv : s.visited = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
        rw [Fintype.card_fin]; omega))
    rw [tarjanVisitM_zero_ret]
    refine ⟨hinv, TarjanExt.refl anc s, huniv ▸ Finset.mem_univ u,
      fun hnu ↦ absurd (huniv ▸ Finset.mem_univ u) hnu, fun hp0 ↦ ?_⟩
    subst hp0
    exact absurd (huniv ▸ Finset.mem_univ r) hp.2.1
  | k + 1, p, u, anc, s, hinv, hk, hp => by
    by_cases hu : u ∈ s.visited
    · rw [tarjanVisitM_succ_mem_ret uadj k p hu]
      refine ⟨hinv, TarjanExt.refl anc s, hu, fun hnu ↦ absurd hu hnu, fun hp0 ↦ ?_⟩
      subst hp0
      exact absurd hu (by rw [hp.1]; exact hp.2.1)
    · rw [tarjanVisitM_succ_notMem_ret uadj k p hu]
      dsimp only
      let d := s.timer
      let anc' := insert u anc
      let s0 : TarjanState n :=
        { s with
          visited := insert u s.visited
          timer := d + 1
          disc := Function.update s.disc u d
          low := Function.update s.low u d
          parent := Function.update s.parent u p }
      have hr0 : r ∈ s0.visited := by
        cases p with
        | none => rw [← hp.1]; exact Finset.mem_insert_self u s.visited
        | some _ => exact Finset.mem_insert_of_mem hp.2.2.1
      have hne_u_anc : u ∉ anc := fun h ↦ hu (hinv.anc_sub h)
      have hext_s_s0 : TarjanExt anc' s s0 := by
        refine ⟨Finset.subset_insert u s.visited, Nat.le_succ d, ?_, ?_, ?_, ?_, ?_, ?_,
          fun h ↦ h⟩
        · intro x hx
          have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
          simp [s0, Function.update, hxu]
        · intro x hx
          have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
          simp [s0, Function.update, hxu]
        · intro _ _ _; rfl
        · intro x hx _
          have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
          simp [s0, Function.update, hxu]
        · intro x hx hnx
          have hxu : x = u := (Finset.mem_insert.mp hx).resolve_right hnx
          subst x; simp [s0, d]
        · intro x hx hnx
          have hxu : x = u := (Finset.mem_insert.mp hx).resolve_right hnx
          subst x; simp [s0, d]
      have hinv0 : TarjanInv U r anc' s0 := by
        have hfin_old : ∀ x ∈ s0.visited, x ∉ anc' → x ∈ s.visited ∧ x ∉ anc := by
          intro x hx hna
          have hxu : x ≠ u := fun h ↦ hna (h ▸ Finset.mem_insert_self u anc)
          exact ⟨(Finset.mem_insert.mp hx).resolve_left hxu,
            fun h ↦ hna (Finset.mem_insert_of_mem h)⟩
        refine
          { timer_eq := by simp [s0, d, Finset.card_insert_of_notMem hu, hinv.timer_eq]
            anc_sub := Finset.insert_subset_insert u hinv.anc_sub
            disc_lt := fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · simp [s0, d]
              · rw [hext_s_s0.disc_eq x hx']
                exact (hinv.disc_lt x hx').trans (Nat.lt_succ_self d)
            disc_inj := fun x hx y hy hxy ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx' <;>
                rcases Finset.mem_insert.mp hy with rfl | hy'
              · rfl
              · rw [hext_s_s0.disc_eq y hy'] at hxy
                have := hinv.disc_lt y hy'
                simp only [s0, Function.update_self, d] at hxy; omega
              · rw [hext_s_s0.disc_eq x hx'] at hxy
                have := hinv.disc_lt x hx'
                simp only [s0, Function.update_self, d] at hxy; omega
              · rw [hext_s_s0.disc_eq x hx', hext_s_s0.disc_eq y hy'] at hxy
                exact hinv.disc_inj x hx' y hy' hxy
            closed := fun x hx hna y hxy ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              exact Finset.mem_insert_of_mem (hinv.closed x hxs hna' y hxy)
            parent_root := fun _ ↦ by
              cases p with
              | none => rw [← hp.1]; simp [s0]
              | some _ =>
                have hru : r ≠ u := fun h ↦ hu (h ▸ hp.2.2.1)
                simp only [s0, Function.update, hru, ↓reduceDIte]
                exact hinv.parent_root hp.2.2.1
            parent_adj := fun x hx q hq ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · cases p with
                | none => simp [s0] at hq
                | some pu =>
                  simp only [s0, Function.update_self, Option.some.injEq] at hq
                  subst q
                  have hpus : pu ∈ s.visited := hinv.anc_sub hp.1
                  exact ⟨Finset.mem_insert_of_mem hpus, hp.2.1, by
                    rw [hext_s_s0.disc_eq pu hpus]; simp [s0, d, hinv.disc_lt pu hpus]⟩
              · rw [hext_s_s0.parent_eq x hx'] at hq
                obtain ⟨hqs, hadjq, hltq⟩ := hinv.parent_adj x hx' q hq
                exact ⟨Finset.mem_insert_of_mem hqs, hadjq, by
                  rw [hext_s_s0.disc_eq q hqs, hext_s_s0.disc_eq x hx']; exact hltq⟩
            parent_some := fun x hx hxr ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · cases p with
                | none => exact absurd hp.1 hxr
                | some pu => exact ⟨pu, by simp [s0]⟩
              · obtain ⟨q, hq⟩ := hinv.parent_some x hx' hxr
                exact ⟨q, (hext_s_s0.parent_eq x hx').trans hq⟩
            fin_bounds := fun x hx hna ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              obtain ⟨h1, h2⟩ := hinv.fin_bounds x hxs hna'
              rw [hext_s_s0.disc_eq x hxs]
              exact ⟨h1, h2.trans (Nat.lt_succ_self d)⟩
            anc_not_in_finished := fun x hx hna a ha ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              rw [hext_s_s0.disc_eq x hxs]
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · have := (hinv.fin_bounds x hxs hna').2
                simp only [s0, Function.update_self, d]; omega
              · rw [hext_s_s0.disc_eq a (hinv.anc_sub ha')]
                exact hinv.anc_not_in_finished x hxs hna' a ha'
            subtree_nest := fun x hx hna y hy hlo hhi ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              rw [hext_s_s0.disc_eq x hxs] at hlo
              have hys : y ∈ s.visited := by
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · have := (hinv.fin_bounds x hxs hna').2
                  simp only [s0, Function.update_self, d] at hhi; omega
                · exact hy'
              rw [hext_s_s0.disc_eq y hys] at hlo hhi
              rcases hinv.subtree_nest x hxs hna' y hys hlo hhi with rfl | ⟨q, hqs, hq, h1, h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨q, Finset.mem_insert_of_mem hqs,
                  (hext_s_s0.parent_eq y hys).trans hq,
                  by rw [hext_s_s0.disc_eq x hxs, hext_s_s0.disc_eq q hqs]; exact h1,
                  by rw [hext_s_s0.disc_eq q hqs]; exact h2⟩
            parent_subtree := fun x hx hna y hy q hq hlo hhi ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              rw [hext_s_s0.disc_eq x hxs] at hlo ⊢
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exfalso
                cases p with
                | none => simp [s0] at hq
                | some pu =>
                  simp only [s0, Function.update_self, Option.some.injEq] at hq
                  subst q
                  rw [hext_s_s0.disc_eq pu (hinv.anc_sub hp.1)] at hlo hhi
                  exact hinv.anc_not_in_finished x hxs hna' pu hp.1 ⟨hlo, hhi⟩
              · rw [hext_s_s0.parent_eq y hy'] at hq
                have hqs : q ∈ s.visited := (hinv.parent_adj y hy' q hq).1
                rw [hext_s_s0.disc_eq q hqs] at hlo hhi
                rw [hext_s_s0.disc_eq y hy']
                exact hinv.parent_subtree x hxs hna' y hy' q hq hlo hhi
            low_le_disc := fun x hx hna ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              rw [hext_s_s0.low_eq x hxs hna, hext_s_s0.disc_eq x hxs]
              exact hinv.low_le_disc x hxs hna'
            low_le_escape := fun x hx hna y hy hlo hhi z hyz hnotz hpar ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              rw [hext_s_s0.disc_eq x hxs] at hlo hnotz
              have hys : y ∈ s.visited := by
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · have := (hinv.fin_bounds x hxs hna').2
                  simp only [s0, Function.update_self, d] at hhi; omega
                · exact hy'
              rw [hext_s_s0.disc_eq y hys] at hlo hhi
              have hzs : z ∈ s.visited :=
                hinv.closed y hys (fun hya ↦ hinv.anc_not_in_finished x hxs hna' y hya ⟨hlo, hhi⟩)
                  z hyz
              rw [hext_s_s0.disc_eq z hzs] at hnotz ⊢
              rw [hext_s_s0.parent_eq y hys] at hpar
              rw [hext_s_s0.low_eq x hxs hna]
              exact hinv.low_le_escape x hxs hna' y hys hlo hhi z hyz hnotz hpar
            low_witness := fun x hx hna hlt ↦ by
              obtain ⟨hxs, hna'⟩ := hfin_old x hx hna
              rw [hext_s_s0.low_eq x hxs hna, hext_s_s0.disc_eq x hxs] at hlt ⊢
              obtain ⟨a, has, haeq, pw, hpw⟩ := hinv.low_witness x hxs hna' hlt
              refine ⟨a, Finset.mem_insert_of_mem has,
                (hext_s_s0.disc_eq a has).trans haeq, pw, fun z hz ↦ ?_⟩
              rcases hpw z hz with rfl | ⟨hzs, h1, h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨Finset.mem_insert_of_mem hzs,
                  by rw [hext_s_s0.disc_eq z hzs]; exact h1,
                  by rw [hext_s_s0.disc_eq z hzs]; exact h2⟩
            cut_witness_valid := fun c w hcw ↦ by
              obtain ⟨hwna, hval⟩ := hinv.cut_witness_valid c w hcw
              have hwu : w ≠ u := fun h ↦ hu (h ▸ hval.2.1)
              have hwna' : w ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hwu hwna
              exact ⟨hwna', validCutWitness_mono hext_s_s0 hwna' hval⟩
            no_cut_nonroot := fun hnone c hc hcr hcna w hw hpw hwna ↦ by
              obtain ⟨hcs, hcna'⟩ := hfin_old c hc hcna
              obtain ⟨hws, hwna'⟩ := hfin_old w hw hwna
              rw [hext_s_s0.parent_eq w hws] at hpw
              rw [hext_s_s0.low_eq w hws hwna, hext_s_s0.disc_eq c hcs]
              exact hinv.no_cut_nonroot hnone c hcs hcr hcna' w hws hpw hwna' }
      have hk0 : n - s0.visited.card ≤ k := by
        simp only [s0, Finset.card_insert_of_notMem hu]
        have hlt : s.visited.card < n := by
          have := Finset.card_le_univ (insert u s.visited)
          rw [Finset.card_insert_of_notMem hu, Fintype.card_fin] at this
          omega
        omega
      -- Neighbor-loop invariant for `u`.
      have hloop : ∀ (l seen : List (Fin n)) (t : TarjanState n),
          (∀ v ∈ l, U.Adj u v) →
          (∀ v ∈ seen, U.Adj u v ∧ v ∈ t.visited) →
          TarjanInv U r anc' t →
          TarjanExt anc' s0 t →
          r ∈ t.visited →
          n - t.visited.card ≤ k →
          t.low u ≤ d →
          (∀ x ∈ t.visited, x ∉ s0.visited →
            ∃ q ∈ t.visited, q ∉ s.visited ∧ t.parent x = some q) →
          (∀ y ∈ t.visited, d ≤ t.disc y →
            ∀ z : Fin n, U.Adj y z →
              (y = u → z ∈ seen) →
              z ∈ s.visited →
              some z ≠ t.parent y →
              t.low u ≤ t.disc z) →
          (t.low u < d →
            ∃ a ∈ s.visited, t.disc a = t.low u ∧
              ∃ pw : U.Walk u a, ∀ z ∈ pw.support,
                z = a ∨ (z ∈ t.visited ∧ d ≤ t.disc z)) →
          (t.cutWitness = none →
            ∀ w ∈ t.visited, t.parent w = some u → w ∉ anc' → p.isSome → t.low w < d) →
          (p = none →
            t.rootChildren = (t.visited.filter fun w ↦ t.parent w = some r).card ∧
            (t.cutWitness = none → t.rootChildren ≤ 1)) →
          let t' := (tarjanLoopM (tarjanVisitM uadj k (some u)) p u d l t).ret
          TarjanInv U r anc' t' ∧
          TarjanExt anc' t t' ∧
          (∀ v ∈ l, v ∈ t'.visited) ∧
          t'.low u ≤ d ∧
          (∀ x ∈ t'.visited, x ∉ s0.visited →
            ∃ q ∈ t'.visited, q ∉ s.visited ∧ t'.parent x = some q) ∧
          (∀ y ∈ t'.visited, d ≤ t'.disc y →
            ∀ z : Fin n, U.Adj y z →
              (y = u → z ∈ seen ∨ z ∈ l) →
              z ∈ s.visited →
              some z ≠ t'.parent y →
              t'.low u ≤ t'.disc z) ∧
          (t'.low u < d →
            ∃ a ∈ s.visited, t'.disc a = t'.low u ∧
              ∃ pw : U.Walk u a, ∀ z ∈ pw.support,
                z = a ∨ (z ∈ t'.visited ∧ d ≤ t'.disc z)) ∧
          (t'.cutWitness = none →
            ∀ w ∈ t'.visited, t'.parent w = some u → w ∉ anc' → p.isSome → t'.low w < d) ∧
          (p = none →
            t'.rootChildren = (t'.visited.filter fun w ↦ t'.parent w = some r).card ∧
            (t'.cutWitness = none → t'.rootChildren ≤ 1)) := by
        intro l
        induction l with
        | nil =>
          intro seen t _ _ hinvt _ _ _ hlu hnewp hlesc hlwit hnocut hrc
          rw [tarjanLoopM_nil_ret]
          refine ⟨hinvt, TarjanExt.refl anc' t, by simp, hlu, hnewp, ?_, hlwit, hnocut, hrc⟩
          intro y hy hdy z hyz hseen hzs hpar
          exact hlesc y hy hdy z hyz (fun h ↦ (hseen h).resolve_right (by simp)) hzs hpar
        | cons v vs ih =>
          intro seen t hl hseen hinvt hext0t hrt hkt hlu hnewp hlesc hlwit hnocut hrc
          have hUuv : U.Adj u v := hl v (List.mem_cons_self ..)
          have hl' : ∀ w ∈ vs, U.Adj u w := fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)
          have hut : u ∈ t.visited := hext0t.visited_sub (Finset.mem_insert_self u s.visited)
          have hdt_u : t.disc u = d := (hext0t.disc_eq u (Finset.mem_insert_self u s.visited)).trans
            (by simp [s0])
          have hpt_u : t.parent u = p :=
            (hext0t.parent_eq u (Finset.mem_insert_self u s.visited)).trans (by simp [s0])
          by_cases hv : v ∈ t.visited
          · -- Back edge (`v ∈ t.visited`).
            rw [tarjanLoopM_cons_mem_ret _ _ _ _ _ hv]
            set t1 : TarjanState n :=
              if some v ≠ p then
                { t with low := Function.update t.low u (min (t.low u) (t.disc v)) }
              else t
            have ht1_vis : t1.visited = t.visited := by dsimp [t1]; split_ifs <;> rfl
            have ht1_tim : t1.timer = t.timer := by dsimp [t1]; split_ifs <;> rfl
            have ht1_disc : t1.disc = t.disc := by dsimp [t1]; split_ifs <;> rfl
            have ht1_fin : t1.fin = t.fin := by dsimp [t1]; split_ifs <;> rfl
            have ht1_par : t1.parent = t.parent := by dsimp [t1]; split_ifs <;> rfl
            have ht1_rc : t1.rootChildren = t.rootChildren := by dsimp [t1]; split_ifs <;> rfl
            have ht1_cw : t1.cutWitness = t.cutWitness := by dsimp [t1]; split_ifs <;> rfl
            have ht1_low_ne : ∀ x : Fin n, x ≠ u → t1.low x = t.low x := by
              intro x hxu; by_cases h : some v = p <;> simp [t1, h, hxu]
            have ht1_low_u_le : t1.low u ≤ t.low u := by
              by_cases h : some v = p <;> simp [t1, h]
            obtain ⟨hinv1, hext_t_t1⟩ := tarjanInv_modify_active (Finset.mem_insert_self u anc)
              hinvt ht1_vis ht1_tim ht1_disc ht1_fin ht1_par ht1_low_ne
              (fun c w hcw ↦ by
                rw [ht1_cw] at hcw
                obtain ⟨hwna, hval⟩ := hinvt.cut_witness_valid c w hcw
                exact ⟨hwna, by rwa [ValidCutWitness, ht1_vis, ht1_disc, ht1_fin, ht1_tim]⟩)
              (fun h ↦ ht1_cw ▸ h)
            have hseen1 : ∀ w ∈ v :: seen, U.Adj u w ∧ w ∈ t1.visited := by
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact ⟨hUuv, ht1_vis ▸ hv⟩
              · exact ⟨(hseen w hw').1, ht1_vis ▸ (hseen w hw').2⟩
            have hlesc1 : ∀ y ∈ t1.visited, d ≤ t1.disc y →
                ∀ z : Fin n, U.Adj y z → (y = u → z ∈ v :: seen) →
                  z ∈ s.visited → some z ≠ t1.parent y → t1.low u ≤ t1.disc z := by
              intro y hy hdy z hyz hmz hzs hpar
              rw [ht1_vis] at hy; rw [ht1_disc] at hdy ⊢; rw [ht1_par] at hpar
              by_cases hyu : y = u
              · subst y
                rcases List.mem_cons.mp (hmz rfl) with rfl | hzseen
                · rw [hpt_u] at hpar
                  simp [t1, hpar]
                · exact ht1_low_u_le.trans (hlesc u hy hdy z hyz (fun _ ↦ hzseen) hzs hpar)
              · exact ht1_low_u_le.trans
                  (hlesc y hy hdy z hyz (fun h ↦ absurd h hyu) hzs hpar)
            have hlwit1 : t1.low u < d →
                ∃ a ∈ s.visited, t1.disc a = t1.low u ∧
                  ∃ pw : U.Walk u a, ∀ z ∈ pw.support,
                    z = a ∨ (z ∈ t1.visited ∧ d ≤ t1.disc z) := by
              intro hlt
              rw [ht1_disc, ht1_vis]
              by_cases hcond : some v ≠ p
              · have ht1u : t1.low u = min (t.low u) (t.disc v) := by
                  simp [t1, hcond]
                rw [ht1u] at hlt ⊢
                by_cases hmin : t.disc v < t.low u
                · rw [min_eq_right hmin.le]
                  have hvs : v ∈ s.visited := by
                    by_contra hvn
                    have := (hext_s_s0.trans hext0t).new_disc_ge v hv hvn
                    omega
                  refine ⟨v, hvs, rfl, SimpleGraph.Walk.cons hUuv SimpleGraph.Walk.nil, ?_⟩
                  intro z hz
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact Or.inr ⟨hut, hdt_u ▸ le_rfl⟩
                  · exact Or.inl rfl
                · rw [min_eq_left (Nat.le_of_not_lt hmin)]; exact hlwit (by omega)
              · push Not at hcond
                have ht1u : t1.low u = t.low u := by simp [t1, hcond]
                rw [ht1u] at hlt ⊢; exact hlwit hlt
            obtain ⟨hinv', hext', hvs', hlu', hnewp', hlesc', hlwit', hnocut', hrc'⟩ :=
              ih (v :: seen) t1 hl' hseen1 hinv1 (hext0t.trans hext_t_t1) (ht1_vis ▸ hrt)
                (ht1_vis ▸ hkt) (ht1_low_u_le.trans hlu)
                (by rw [ht1_vis, ht1_par]; exact hnewp) hlesc1 hlwit1
                (fun hn w hw hpw hwna hps ↦ by
                  rw [ht1_cw] at hn; rw [ht1_vis] at hw; rw [ht1_par] at hpw
                  rw [ht1_low_ne w (fun h ↦ hwna (h ▸ Finset.mem_insert_self u anc))]
                  exact hnocut hn w hw hpw hwna hps)
                (fun hp0 ↦ by rw [ht1_rc, ht1_vis, ht1_par, ht1_cw]; exact hrc hp0)
            refine ⟨hinv', hext_t_t1.trans hext', ?_, hlu', hnewp', ?_, hlwit', hnocut', hrc'⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hext'.visited_sub (ht1_vis ▸ hv)
              · exact hvs' w hw'
            · intro y hy hdy z hyz hm hzs hpar
              apply hlesc' y hy hdy z hyz _ hzs hpar
              intro hyu
              rcases hm hyu with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem v h1)
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · exact Or.inl (List.mem_cons_self ..)
                · exact Or.inr h2'
          · -- Tree edge `u → v` (`v ∉ t.visited`).
            rw [tarjanLoopM_cons_notMem_ret _ _ _ _ _ hv]
            dsimp only
            have hanc_le : ∀ a ∈ anc', t.disc a ≤ t.disc u := by
              intro a ha
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact le_rfl
              · cases p with
                | none => simp [hp.2.2.1] at ha'
                | some pu =>
                  have hpus : pu ∈ s.visited := hinv.anc_sub hp.1
                  have has : a ∈ s.visited := hinv.anc_sub ha'
                  rw [hext0t.disc_eq a (Finset.mem_insert_of_mem has), hext_s_s0.disc_eq a has,
                    hdt_u]
                  have := hinv.disc_lt pu hpus
                  have := hp.2.2.2 a ha'
                  omega
            obtain ⟨hinv1, hext1, hv1, hvself, -⟩ :=
              tarjanVisitM_spec hadj r k (some u) v anc' t hinvt hkt ⟨Finset.mem_insert_self u anc,
                hUuv, hrt, hanc_le⟩
            obtain ⟨hs1_dv, hs1_fv, hs1_pv, hs1_newp⟩ := hvself hv
            obtain ⟨hrc_eq1, hlow_eq1⟩ :=
              tarjanVisitM_nonroot_preserves_rc_and_low uadj k u v t
            set s1 := (tarjanVisitM uadj k (some u) v t).ret
            have hv_not_anc' : v ∉ anc' := fun h ↦ hv (hinvt.anc_sub h)
            have hs1_disc_u : s1.disc u = d := (hext1.disc_eq u hut).trans hdt_u
            have hs1_low_u : s1.low u = t.low u := hlow_eq1 u hut
            have hs1_lt_uv : d < s1.disc v := by
              have := hinvt.disc_lt u hut; omega
            have hs1_mem_sub : ∀ x ∈ s1.visited,
                (s1.disc v ≤ s1.disc x ∧ s1.disc x ≤ s1.fin v) ↔ x ∉ t.visited := by
              intro x hx
              constructor
              · intro ⟨hlo, _⟩ hxt
                have := hinvt.disc_lt x hxt
                rw [hext1.disc_eq x hxt] at hlo
                omega
              · intro hxt
                have h1 := hext1.new_disc_ge x hx hxt
                have h2 := hext1.new_disc_lt x hx hxt
                omega
            set s2 : TarjanState n := match p with
              | none =>
                { s1 with
                  low := Function.update s1.low u (min (s1.low u) (s1.low v))
                  rootChildren := s1.rootChildren + 1
                  cutWitness := if 2 ≤ s1.rootChildren + 1 then some (u, v) else s1.cutWitness }
              | some _ =>
                { s1 with
                  low := Function.update s1.low u (min (s1.low u) (s1.low v))
                  cutWitness := if d ≤ s1.low v then some (u, v) else s1.cutWitness }
            have hs2_vis : s2.visited = s1.visited := by cases p <;> rfl
            have hs2_tim : s2.timer = s1.timer := by cases p <;> rfl
            have hs2_disc : s2.disc = s1.disc := by cases p <;> rfl
            have hs2_fin : s2.fin = s1.fin := by cases p <;> rfl
            have hs2_par : s2.parent = s1.parent := by cases p <;> rfl
            have hs2_low_ne : ∀ x : Fin n, x ≠ u → s2.low x = s1.low x := by
              intro x hxu; cases p <;> simp [s2, hxu]
            have hs2_low_u : s2.low u = min (t.low u) (s1.low v) := by
              cases p <;> simp [s2, hs1_low_u]
            have hs2_none : s2.cutWitness = none → s1.cutWitness = none := by
              cases p with
              | none =>
                by_cases h2 : 2 ≤ s1.rootChildren + 1 <;> simp [s2, h2]
              | some _ =>
                by_cases hge : d ≤ s1.low v <;> simp [s2, hge]
            have hval_uv : (p = none → 1 ≤ t.rootChildren) → (p.isSome → d ≤ s1.low v) →
                ValidCutWitness U s1 u v := by
              intro hrc_pos hlow_ge
              have huv_ne : u ≠ v := fun h ↦ hv (h ▸ hut)
              have hfinv_b := hinv1.fin_bounds v hv1 hv_not_anc'
              have hex_z : ∃ z ∈ s1.visited, z ≠ u ∧
                  ¬ (s1.disc v ≤ s1.disc z ∧ s1.disc z ≤ s1.fin v) := by
                cases p with
                | none =>
                  have hcard_pos : 0 < (t.visited.filter fun w ↦ t.parent w = some r).card := by
                    have := (hrc rfl).1
                    have := hrc_pos rfl
                    omega
                  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
                  rcases Finset.mem_filter.mp hz with ⟨hzt, hzp⟩
                  have hzu : z ≠ u := by
                    intro heq; subst z
                    rw [hp.1] at hzp
                    have := hinvt.parent_root hrt
                    rw [this] at hzp; simp at hzp
                  exact ⟨z, hext1.visited_sub hzt, hzu,
                    fun h ↦ ((hs1_mem_sub z (hext1.visited_sub hzt)).mp h) hzt⟩
                | some pu =>
                  have hput : pu ∈ t.visited := hinvt.anc_sub (Finset.mem_insert_of_mem hp.1)
                  have hpuu : pu ≠ u := fun h ↦ hne_u_anc (h ▸ hp.1)
                  exact ⟨pu, hext1.visited_sub hput, hpuu,
                    fun h ↦ ((hs1_mem_sub pu (hext1.visited_sub hput)).mp h) hput⟩
              refine ⟨hext1.visited_sub hut, hv1, huv_ne,
                by rw [hs1_disc_u]; exact hs1_lt_uv, hfinv_b.1, hfinv_b.2, hex_z, ?_⟩
              intro x hx hlo hhi y hxy
              have hxnt : x ∉ t.visited := (hs1_mem_sub x hx).mp ⟨hlo, hhi⟩
              have hxna : x ∉ anc' := fun h ↦ hxnt (hinvt.anc_sub h)
              have hy1 : y ∈ s1.visited := hinv1.closed x hx hxna y hxy
              refine ⟨hy1, ?_⟩
              by_cases hyt : y ∈ t.visited
              · by_cases hyu : y = u
                · exact Or.inr hyu
                · exfalso
                  have hya : y ∈ anc' := by
                    by_contra hyna
                    exact hxnt (hinvt.closed y hyt hyna x hxy.symm)
                  have hy_anc : y ∈ anc := (Finset.mem_insert.mp hya).resolve_left hyu
                  cases p with
                  | none => simp [hp.2.2.1] at hy_anc
                  | some pu =>
                    have hys : y ∈ s.visited := hinv.anc_sub hy_anc
                    have hpus : pu ∈ s.visited := hinv.anc_sub hp.1
                    have hdy_lt : s1.disc y < d := by
                      rw [hext1.disc_eq y hyt, hext0t.disc_eq y (Finset.mem_insert_of_mem hys),
                        hext_s_s0.disc_eq y hys]
                      have := hp.2.2.2 y hy_anc
                      have := hinv.disc_lt pu hpus
                      omega
                    have hpar_ne : some y ≠ s1.parent x := by
                      by_cases hxv : x = v
                      · subst x; rw [hs1_pv]; simp [hyu]
                      · obtain ⟨q, _, hqnt, hqx⟩ := hs1_newp x hx hxnt hxv
                        rw [hqx]
                        intro heq
                        exact hqnt (Option.some.inj heq ▸ hyt)
                    have hnot_sub : ¬ (s1.disc v ≤ s1.disc y ∧ s1.disc y ≤ s1.fin v) :=
                      fun h ↦ ((hs1_mem_sub y hy1).mp h) hyt
                    have hlesc_v := hinv1.low_le_escape v hv1 hv_not_anc' x hx hlo hhi y hxy
                      hnot_sub hpar_ne
                    have := hlow_ge rfl
                    omega
              · exact Or.inl ((hs1_mem_sub y hy1).mpr hyt)
            have hs2_cw_valid : ∀ c w : Fin n, s2.cutWitness = some (c, w) →
                w ∉ anc' ∧ ValidCutWitness U s2 c w := by
              intro c w hcw
              rw [ValidCutWitness, hs2_vis, hs2_disc, hs2_fin, hs2_tim]
              cases p with
              | none =>
                simp only [s2] at hcw
                split_ifs at hcw with h2
                · rcases Prod.mk.inj (Option.some.inj hcw) with ⟨rfl, rfl⟩
                  exact ⟨hv_not_anc', hval_uv (fun _ ↦ by omega) (fun h ↦ by simp at h)⟩
                · exact hinv1.cut_witness_valid c w hcw
              | some pu =>
                simp only [s2] at hcw
                split_ifs at hcw with hge
                · rcases Prod.mk.inj (Option.some.inj hcw) with ⟨rfl, rfl⟩
                  exact ⟨hv_not_anc', hval_uv (fun h ↦ by simp at h) (fun _ ↦ hge)⟩
                · exact hinv1.cut_witness_valid c w hcw
            obtain ⟨hinv2, hext_s1_s2⟩ := tarjanInv_modify_active (Finset.mem_insert_self u anc)
              hinv1 hs2_vis hs2_tim hs2_disc hs2_fin hs2_par hs2_low_ne hs2_cw_valid hs2_none
            have hseen2 : ∀ w ∈ v :: seen, U.Adj u w ∧ w ∈ s2.visited := by
              intro w hw
              rw [hs2_vis]
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact ⟨hUuv, hv1⟩
              · exact ⟨(hseen w hw').1, hext1.visited_sub (hseen w hw').2⟩
            have hkt2 : n - s2.visited.card ≤ k := by
              rw [hs2_vis]
              exact (Nat.sub_le_sub_left (Finset.card_le_card hext1.visited_sub) n).trans hkt
            have hnewp2 : ∀ x ∈ s2.visited, x ∉ s0.visited →
                ∃ q ∈ s2.visited, q ∉ s.visited ∧ s2.parent x = some q := by
              intro x hx hxs0
              rw [hs2_vis] at hx
              by_cases hxt : x ∈ t.visited
              · obtain ⟨q, hqt, hqns, hqp⟩ := hnewp x hxt hxs0
                exact ⟨q, hs2_vis ▸ hext1.visited_sub hqt, hqns,
                  by rw [hs2_par, hext1.parent_eq x hxt, hqp]⟩
              · by_cases hxv : x = v
                · subst x
                  exact ⟨u, hs2_vis ▸ hext1.visited_sub hut, hu, by rw [hs2_par, hs1_pv]⟩
                · obtain ⟨q, hq1, hqnt, hqp⟩ := hs1_newp x hx hxt hxv
                  exact ⟨q, hs2_vis ▸ hq1,
                    fun hqs ↦ hqnt (hext0t.visited_sub (Finset.mem_insert_of_mem hqs)),
                    by rw [hs2_par, hqp]⟩
            have hlesc2 : ∀ y ∈ s2.visited, d ≤ s2.disc y →
                ∀ z : Fin n, U.Adj y z → (y = u → z ∈ v :: seen) →
                  z ∈ s.visited → some z ≠ s2.parent y → s2.low u ≤ s2.disc z := by
              intro y hy hdy z hyz hmz hzs hpar
              rw [hs2_vis] at hy; rw [hs2_disc] at hdy ⊢; rw [hs2_par] at hpar
              rw [hs2_low_u]
              have hzt : z ∈ t.visited := hext0t.visited_sub (Finset.mem_insert_of_mem hzs)
              rw [hext1.disc_eq z hzt]
              by_cases hyt : y ∈ t.visited
              · rw [hext1.disc_eq y hyt] at hdy
                rw [hext1.parent_eq y hyt] at hpar
                have hmz' : y = u → z ∈ seen := by
                  intro hyu
                  rcases List.mem_cons.mp (hmz hyu) with rfl | hzs'
                  · exact absurd hzt hv
                  · exact hzs'
                exact (min_le_left _ _).trans (hlesc y hyt hdy z hyz hmz' hzs hpar)
              · have hsub_y := (hs1_mem_sub y hy).mpr hyt
                have hnot_z : ¬ (s1.disc v ≤ s1.disc z ∧ s1.disc z ≤ s1.fin v) :=
                  fun h ↦ ((hs1_mem_sub z (hext1.visited_sub hzt)).mp h) hzt
                have hle_v := hinv1.low_le_escape v hv1 hv_not_anc' y hy hsub_y.1 hsub_y.2 z hyz
                  hnot_z hpar
                rw [hext1.disc_eq z hzt] at hle_v
                exact (min_le_right _ _).trans hle_v
            have hlwit2 : s2.low u < d →
                ∃ a ∈ s.visited, s2.disc a = s2.low u ∧
                  ∃ pw : U.Walk u a, ∀ z ∈ pw.support,
                    z = a ∨ (z ∈ s2.visited ∧ d ≤ s2.disc z) := by
              intro hlt
              rw [hs2_low_u] at hlt ⊢
              rw [hs2_disc, hs2_vis]
              by_cases hmin : s1.low v < t.low u
              · rw [min_eq_right hmin.le]
                have hlt_v : s1.low v < s1.disc v := by omega
                obtain ⟨a, ha1, haeq, qw, hqw⟩ := hinv1.low_witness v hv1 hv_not_anc' hlt_v
                have has : a ∈ s.visited := by
                  by_contra han
                  have := (hext_s_s0.trans (hext0t.trans hext1)).new_disc_ge a ha1 han
                  omega
                refine ⟨a, has, haeq, SimpleGraph.Walk.cons hUuv qw, ?_⟩
                intro z hz
                rw [SimpleGraph.Walk.support_cons] at hz
                rcases List.mem_cons.mp hz with rfl | hzq
                · exact Or.inr ⟨hext1.visited_sub hut, hs1_disc_u ▸ le_rfl⟩
                · rcases hqw z hzq with rfl | ⟨hz1, h1, _⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hz1, by omega⟩
              · rw [min_eq_left (Nat.le_of_not_lt hmin)]
                obtain ⟨a, has, haeq, pw, hpw⟩ := hlwit (by omega)
                have hat : a ∈ t.visited := hext0t.visited_sub (Finset.mem_insert_of_mem has)
                refine ⟨a, has, (hext1.disc_eq a hat).trans haeq, pw, fun z hz ↦ ?_⟩
                rcases hpw z hz with rfl | ⟨hzt, hdz⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hext1.visited_sub hzt, (hext1.disc_eq z hzt).symm ▸ hdz⟩
            have hnocut2 : s2.cutWitness = none →
                ∀ w ∈ s2.visited, s2.parent w = some u → w ∉ anc' → p.isSome → s2.low w < d := by
              intro hnone w hw hpw hwna hps
              rw [hs2_vis] at hw; rw [hs2_par] at hpw
              have hwu : w ≠ u := fun h ↦ hwna (h ▸ Finset.mem_insert_self u anc)
              rw [hs2_low_ne w hwu]
              by_cases hwt : w ∈ t.visited
              · rw [hext1.parent_eq w hwt] at hpw
                rw [hext1.low_eq w hwt hwna]
                exact hnocut (hext1.no_cut_back (hs2_none hnone)) w hwt hpw hwna hps
              · by_cases hwv : w = v
                · subst w
                  cases p with
                  | none => simp at hps
                  | some pu =>
                    by_contra hge
                    push Not at hge
                    simp [s2, hge] at hnone
                · exfalso
                  obtain ⟨q, _, hqnt, hqp⟩ := hs1_newp w hw hwt hwv
                  rw [hpw] at hqp
                  exact hqnt (Option.some.inj hqp ▸ hut)
            have hrc2 : p = none →
                s2.rootChildren = (s2.visited.filter fun w ↦ s2.parent w = some r).card ∧
                (s2.cutWitness = none → s2.rootChildren ≤ 1) := by
              intro hp0
              subst hp0
              have hur : u = r := hp.1
              have hfilt : (s1.visited.filter fun w ↦ s1.parent w = some r) =
                  insert v (t.visited.filter fun w ↦ t.parent w = some r) := by
                ext w
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · intro ⟨hw1, hwp⟩
                  by_cases hwt : w ∈ t.visited
                  · exact Or.inr ⟨hwt, (hext1.parent_eq w hwt).symm.trans hwp⟩
                  · by_cases hwv : w = v
                    · exact Or.inl hwv
                    · exfalso
                      obtain ⟨q, _, hqnt, hqp⟩ := hs1_newp w hw1 hwt hwv
                      rw [hwp] at hqp
                      exact hqnt (Option.some.inj hqp ▸ hrt)
                · rintro (rfl | ⟨hwt, hwp⟩)
                  · exact ⟨hv1, hur ▸ hs1_pv⟩
                  · exact ⟨hext1.visited_sub hwt, (hext1.parent_eq w hwt).trans hwp⟩
              have hvnot : v ∉ t.visited.filter fun w ↦ t.parent w = some r :=
                fun h ↦ hv (Finset.mem_filter.mp h).1
              have hrc_val : s2.rootChildren = t.rootChildren + 1 := by simp [s2, hrc_eq1]
              refine ⟨?_, ?_⟩
              · rw [hs2_vis, hs2_par, hfilt, Finset.card_insert_of_notMem hvnot, hrc_val,
                  (hrc rfl).1]
              · intro hnone
                by_contra hgt
                have h2 : 2 ≤ s1.rootChildren + 1 := by omega
                simp [s2, h2] at hnone
            obtain ⟨hinv', hext', hvs', hlu', hnewp', hlesc', hlwit', hnocut', hrc'⟩ :=
              ih (v :: seen) s2 hl' hseen2 hinv2 (hext0t.trans (hext1.trans hext_s1_s2))
                (hs2_vis ▸ hext1.visited_sub hrt) hkt2
                (by rw [hs2_low_u]; exact (min_le_left _ _).trans hlu)
                hnewp2 hlesc2 hlwit2 hnocut2 hrc2
            cases p <;>
              (refine ⟨hinv', hext1.trans (hext_s1_s2.trans hext'), ?_, hlu', hnewp', ?_,
                hlwit', hnocut', hrc'⟩
               · intro w hw
                 rcases List.mem_cons.mp hw with rfl | hw'
                 · exact hext'.visited_sub (hs2_vis ▸ hv1)
                 · exact hvs' w hw'
               · intro y hy hdy z hyz hm hzs hpar
                 apply hlesc' y hy hdy z hyz _ hzs hpar
                 intro hyu
                 rcases hm hyu with h1 | h2
                 · exact Or.inl (List.mem_cons_of_mem v h1)
                 · rcases List.mem_cons.mp h2 with rfl | h2'
                   · exact Or.inl (List.mem_cons_self ..)
                   · exact Or.inr h2')
      -- Apply `hloop` to `uadj u` starting from `s0`.
      obtain ⟨hinv_end, hext_end, hneis, hlu_end, hnewp_end, hlesc_end, hlwit_end, hnocut_end,
          hrc_end⟩ :=
        hloop (uadj u) [] s0 (fun v hv ↦ (hadj u v).mp hv) (by simp) hinv0
          (TarjanExt.refl anc' s0) hr0 hk0 (by simp [s0])
          (fun x hx hxs0 ↦ absurd hx hxs0)
          (fun y hy hdy z _ hmz _ _ ↦ by
            have hyu : y = u := by
              rcases Finset.mem_insert.mp hy with rfl | hys
              · rfl
              · rw [hext_s_s0.disc_eq y hys] at hdy
                have := hinv.disc_lt y hys; omega
            exact absurd (hmz hyu) (by simp))
          (fun hlt ↦ by simp [s0] at hlt)
          (fun _ w hw hpw hwna _ ↦ by
            have hwu : w ≠ u := fun h ↦ hwna (h ▸ Finset.mem_insert_self u anc)
            have hws : w ∈ s.visited := (Finset.mem_insert.mp hw).resolve_left hwu
            rw [hext_s_s0.parent_eq w hws] at hpw
            exact absurd (hinv.parent_adj w hws u hpw).1 hu)
          (fun hp0 ↦ by
            subst hp0
            have hfilt : (s0.visited.filter fun w ↦ s0.parent w = some r) = ∅ := by
              ext w
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hw
              rcases Finset.mem_insert.mp hw with rfl | hws
              · simp [s0]
              · simp [hp.2.2.2.1] at hws
            rw [hfilt, Finset.card_empty]
            have hrc0 : s0.rootChildren = 0 := hp.2.2.2.2
            exact ⟨hrc0, fun _ ↦ by omega⟩)
      set s1 := (tarjanLoopM (tarjanVisitM uadj k (some u)) p u d (uadj u) s0).ret
      set s2 : TarjanState n := { s1 with fin := Function.update s1.fin u (s1.timer - 1) }
      have hext_s_s1 : TarjanExt anc' s s1 := hext_s_s0.trans hext_end
      have hs1_u : u ∈ s1.visited := hext_end.visited_sub (Finset.mem_insert_self u s.visited)
      have hs1_du : s1.disc u = d :=
        (hext_end.disc_eq u (Finset.mem_insert_self u s.visited)).trans (by simp [s0])
      have hs1_pu : s1.parent u = p :=
        (hext_end.parent_eq u (Finset.mem_insert_self u s.visited)).trans (by simp [s0])
      have hs1_timer_pos : d + 1 ≤ s1.timer := hext_end.timer_le
      have hs2_sub_u : ∀ y ∈ s1.visited,
          (d ≤ s1.disc y ∧ s1.disc y ≤ s1.timer - 1) ↔ y ∉ s.visited := by
        intro y hy
        constructor
        · intro ⟨hlo, _⟩ hys
          have := hinv.disc_lt y hys
          rw [hext_s_s1.disc_eq y hys] at hlo
          omega
        · intro hys
          have h1 := hext_s_s1.new_disc_ge y hy hys
          have h2 := hext_s_s1.new_disc_lt y hy hys
          omega
      have hext_s_s2 : TarjanExt anc s s2 :=
        { visited_sub := hext_s_s1.visited_sub
          timer_le := hext_s_s1.timer_le
          disc_eq := hext_s_s1.disc_eq
          parent_eq := hext_s_s1.parent_eq
          fin_eq := fun x hx hna ↦ by
            have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
            have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
            simp only [s2, Function.update, hxu, ↓reduceDIte]
            exact hext_s_s1.fin_eq x hx hna'
          low_eq := fun x hx hna ↦ by
            have hxu : x ≠ u := fun h ↦ hu (h ▸ hx)
            have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
            exact hext_s_s1.low_eq x hx hna'
          new_disc_ge := hext_s_s1.new_disc_ge
          new_disc_lt := hext_s_s1.new_disc_lt
          no_cut_back := hext_s_s1.no_cut_back }
      have hinv2 : TarjanInv U r anc s2 :=
        { timer_eq := hinv_end.timer_eq
          anc_sub := (Finset.subset_insert u anc).trans hinv_end.anc_sub
          disc_lt := hinv_end.disc_lt
          disc_inj := hinv_end.disc_inj
          closed := fun x hx hna y hxy ↦ by
            by_cases hxu : x = u
            · subst x; exact hneis y ((hadj u y).mpr hxy)
            · exact hinv_end.closed x hx (fun h ↦ (Finset.mem_insert.mp h).elim hxu hna) y hxy
          parent_root := hinv_end.parent_root
          parent_adj := hinv_end.parent_adj
          parent_some := hinv_end.parent_some
          fin_bounds := fun x hx hna ↦ by
            by_cases hxu : x = u
            · subst x; simp only [s2, Function.update_self, hs1_du]; omega
            · have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
              simp only [s2, Function.update, hxu, ↓reduceDIte]
              exact hinv_end.fin_bounds x hx hna'
          anc_not_in_finished := fun x hx hna a ha ↦ by
            by_cases hxu : x = u
            · subst x
              simp only [s2, Function.update_self, hs1_du]
              have has : a ∈ s.visited := hinv.anc_sub ha
              rw [hext_s_s1.disc_eq a has]
              have := hinv.disc_lt a has
              omega
            · have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
              simp only [s2, Function.update, hxu, ↓reduceDIte]
              exact hinv_end.anc_not_in_finished x hx hna' a (Finset.mem_insert_of_mem ha)
          subtree_nest := fun x hx hna y hy hlo hhi ↦ by
            by_cases hxu : x = u
            · subst x
              simp only [s2, Function.update_self, hs1_du] at hlo hhi ⊢
              by_cases hyu : y = u
              · exact Or.inl hyu
              · have hyns : y ∉ s.visited := (hs2_sub_u y hy).mp ⟨hlo, hhi⟩
                have hyns0 : y ∉ s0.visited := by
                  simp only [s0, Finset.mem_insert, not_or]
                  exact ⟨hyu, hyns⟩
                obtain ⟨q, hq1, hqns, hqp⟩ := hnewp_end y hy hyns0
                have hqsub := (hs2_sub_u q hq1).mpr hqns
                exact Or.inr ⟨q, hq1, hqp, hqsub.1, hqsub.2⟩
            · have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
              simp only [s2, Function.update, hxu, ↓reduceDIte] at hhi ⊢
              exact hinv_end.subtree_nest x hx hna' y hy hlo hhi
          parent_subtree := fun x hx hna y hy q hq hlo hhi ↦ by
            by_cases hxu : x = u
            · subst x
              simp only [s2, Function.update_self, hs1_du] at hlo hhi ⊢
              have hq1 : q ∈ s1.visited := (hinv_end.parent_adj y hy q hq).1
              have hqns : q ∉ s.visited := (hs2_sub_u q hq1).mp ⟨hlo, hhi⟩
              have hyns : y ∉ s.visited := by
                intro hys
                rw [hext_s_s1.parent_eq y hys] at hq
                exact hqns (hinv.parent_adj y hys q hq).1
              exact (hs2_sub_u y hy).mpr hyns
            · have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
              simp only [s2, Function.update, hxu, ↓reduceDIte] at hhi ⊢
              exact hinv_end.parent_subtree x hx hna' y hy q hq hlo hhi
          low_le_disc := fun x hx hna ↦ by
            by_cases hxu : x = u
            · subst x; simp only [s2, hs1_du]; exact hlu_end
            · exact hinv_end.low_le_disc x hx (fun h ↦ (Finset.mem_insert.mp h).elim hxu hna)
          low_le_escape := fun x hx hna y hy hlo hhi z hyz hnotz hpar ↦ by
            by_cases hxu : x = u
            · subst x
              simp only [s2, Function.update_self, hs1_du] at hlo hhi hnotz ⊢
              have hz1 : z ∈ s1.visited := by
                by_cases hyu : y = u
                · subst y; exact hneis z ((hadj u z).mpr hyz)
                · have hyns : y ∉ s.visited := (hs2_sub_u y hy).mp ⟨hlo, hhi⟩
                  have hyna' : y ∉ anc' := fun h ↦
                    (Finset.mem_insert.mp h).elim hyu (fun ha ↦ hyns (hinv.anc_sub ha))
                  exact hinv_end.closed y hy hyna' z hyz
              have hzs : z ∈ s.visited := by
                by_contra hzns
                exact hnotz ((hs2_sub_u z hz1).mpr hzns)
              exact hlesc_end y hy hlo z hyz (fun hyu ↦ Or.inr ((hadj u z).mpr (hyu ▸ hyz)))
                hzs hpar
            · have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
              simp only [s2, Function.update, hxu, ↓reduceDIte] at hhi hnotz
              exact hinv_end.low_le_escape x hx hna' y hy hlo hhi z hyz hnotz hpar
          low_witness := fun x hx hna hlt ↦ by
            by_cases hxu : x = u
            · subst x
              simp only [s2, Function.update_self, hs1_du] at hlt ⊢
              obtain ⟨a, has, haeq, pw, hpw⟩ := hlwit_end hlt
              refine ⟨a, hext_s_s1.visited_sub has, haeq, pw, fun z hz ↦ ?_⟩
              rcases hpw z hz with rfl | ⟨hz1, hdz⟩
              · exact Or.inl rfl
              · have := hinv_end.disc_lt z hz1
                exact Or.inr ⟨hz1, hdz, by omega⟩
            · have hna' : x ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hxu hna
              simp only [s2, Function.update, hxu, ↓reduceDIte]
              exact hinv_end.low_witness x hx hna' hlt
          cut_witness_valid := fun c w hcw ↦ by
            obtain ⟨hwna', hval⟩ := hinv_end.cut_witness_valid c w hcw
            have hwu : w ≠ u := fun h ↦ hwna' (h ▸ Finset.mem_insert_self u anc)
            have hwna : w ∉ anc := fun h ↦ hwna' (Finset.mem_insert_of_mem h)
            refine ⟨hwna, ?_⟩
            rcases hval with ⟨hc, hwv, hcw', hlt, hwf, hft, hz, hsep⟩
            simp only [ValidCutWitness, s2, Function.update, hwu, ↓reduceDIte]
            exact ⟨hc, hwv, hcw', hlt, hwf, hft, hz, hsep⟩
          no_cut_nonroot := fun hnone c hc hcr hcna w hw hpw hwna ↦ by
            have hwu : w ≠ u := by
              intro heq; subst w
              cases p with
              | none => rw [hs1_pu] at hpw; simp at hpw
              | some pu =>
                have hca : c ∈ anc := by
                  rw [hs1_pu] at hpw
                  exact Option.some.inj hpw ▸ hp.1
                exact hcna hca
            have hwna' : w ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hwu hwna
            by_cases hcu : c = u
            · subst c
              have hps : p.isSome := by
                cases p with
                | none => exact absurd hp.1 hcr
                | some _ => rfl
              rw [show s2.disc u = d from hs1_du]
              exact hnocut_end hnone w hw hpw hwna' hps
            · have hcna' : c ∉ anc' := fun h ↦ (Finset.mem_insert.mp h).elim hcu hcna
              exact hinv_end.no_cut_nonroot hnone c hc hcr hcna' w hw hpw hwna' }
      refine ⟨hinv2, hext_s_s2, hs1_u, ?_, hrc_end⟩
      · intro _
        refine ⟨hs1_du, by simp, hs1_pu, fun x hx hxns hxu ↦ ?_⟩
        exact hnewp_end x hx (by simp only [s0, Finset.mem_insert, not_or]; exact ⟨hxu, hxns⟩)

/-! #### Public Correctness Theorems for `findCutSepM` -/

private theorem tarjan_subtree_walk {n : ℕ} {U : SimpleGraph (Fin n)} {r : Fin n}
    {s : TarjanState n} (hinv : TarjanInv U r ∅ s) (huniv : s.visited = Finset.univ)
    {x : Fin n} :
    ∀ (m : ℕ) (y : Fin n), s.disc y ≤ m → s.disc x ≤ s.disc y → s.disc y ≤ s.fin x →
      ∃ p : U.Walk x y, ∀ z ∈ p.support, s.disc x ≤ s.disc z ∧ s.disc z ≤ s.fin x := by
  intro m
  induction m with
  | zero =>
    intro y hym hlo hhi
    have hyx : y = x := hinv.disc_inj y (huniv ▸ Finset.mem_univ y) x (huniv ▸ Finset.mem_univ x)
      (by omega)
    subst y
    exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst z; exact ⟨hlo, hhi⟩⟩
  | succ m ih =>
    intro y hym hlo hhi
    rcases hinv.subtree_nest x (huniv ▸ Finset.mem_univ x) (by simp)
        y (huniv ▸ Finset.mem_univ y) hlo hhi with rfl | ⟨q, _, hqp, hqlo, hqhi⟩
    · exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst z; exact ⟨hlo, hhi⟩⟩
    · obtain ⟨_, hadj, hlt⟩ := hinv.parent_adj y (huniv ▸ Finset.mem_univ y) q hqp
      obtain ⟨pw, hpw⟩ := ih q (by omega) hqlo hqhi
      refine ⟨pw.concat hadj, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzp | rfl
      · exact hpw z hzp
      · exact ⟨hlo, hhi⟩

private theorem tarjan_exists_child_subtree {n : ℕ} {U : SimpleGraph (Fin n)} {r : Fin n}
    {s : TarjanState n} (hinv : TarjanInv U r ∅ s) (huniv : s.visited = Finset.univ)
    {c : Fin n} :
    ∀ (m : ℕ) (y : Fin n), s.disc y ≤ m → s.disc c ≤ s.disc y → s.disc y ≤ s.fin c → y ≠ c →
      ∃ w : Fin n, s.parent w = some c ∧ s.disc w ≤ s.disc y ∧ s.disc y ≤ s.fin w := by
  intro m
  induction m with
  | zero =>
    intro y hym hlo _ hyc
    exfalso
    exact hyc (hinv.disc_inj y (huniv ▸ Finset.mem_univ y) c (huniv ▸ Finset.mem_univ c)
      (by omega))
  | succ m ih =>
    intro y hym hlo hhi hyc
    rcases hinv.subtree_nest c (huniv ▸ Finset.mem_univ c) (by simp)
        y (huniv ▸ Finset.mem_univ y) hlo hhi with rfl | ⟨q, _, hqp, hqlo, hqhi⟩
    · exact absurd rfl hyc
    · by_cases hqc : q = c
      · subst q
        exact ⟨y, hqp, le_rfl, (hinv.fin_bounds y (huniv ▸ Finset.mem_univ y) (by simp)).1⟩
      · have hlt := (hinv.parent_adj y (huniv ▸ Finset.mem_univ y) q hqp).2.2
        obtain ⟨w, hwc, hwlo, hwhi⟩ := ih q (by omega) hqlo hqhi hqc
        have hyw := hinv.parent_subtree w (huniv ▸ Finset.mem_univ w) (by simp)
          y (huniv ▸ Finset.mem_univ y) q hqp hwlo hwhi
        exact ⟨w, hwc, hyw.1, hyw.2⟩

/-- If `findCutSepM uadj r` returns `none` on a connected simple graph `U`, then `U` is
biconnected. -/
theorem findCutSepM_none_isBiconnected {n : ℕ} {U : SimpleGraph (Fin n)}
    {uadj : Fin n → List (Fin n)} (hadj : ∀ u v : Fin n, v ∈ uadj u ↔ U.Adj u v)
    (r : Fin n) (hconn : U.Connected) (hnone : (findCutSepM uadj r).ret = none) :
    IsBiconnected U := by
  let s_init : TarjanState n := ⟨∅, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ none, 0, none⟩
  have hinv_init : TarjanInv U r ∅ s_init :=
    ⟨rfl, Finset.Subset.refl _, by simp [s_init], by simp [s_init], by simp [s_init],
      by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init],
      by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init],
      by simp [s_init], by simp [s_init]⟩
  obtain ⟨hinv, -, hr, hrself, hrc⟩ := tarjanVisitM_spec hadj r n none r ∅ s_init
    hinv_init (by simp [s_init]) ⟨rfl, by simp [s_init], rfl, rfl, rfl⟩
  set s := (tarjanVisitM uadj n none r s_init).ret
  obtain ⟨hdisc_r, hfin_r, -, -⟩ := hrself (by simp [s_init])
  have hdisc_r0 : s.disc r = 0 := hdisc_r
  have hcw_none : s.cutWitness = none := by
    rw [findCutSepM_ret] at hnone
    dsimp only at hnone
    change (match s.cutWitness with
      | none => (none : Option (CutSep n))
      | some (c, w) => some (CutSep.mk c (s.disc w) (s.fin w) s.disc)) = none at hnone
    cases hcw : s.cutWitness with
    | none => rfl
    | some cw => rw [hcw] at hnone; simp at hnone
  have huniv : s.visited = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    have hreach : ∀ a b : Fin n, U.Reachable a b → a ∈ s.visited → b ∈ s.visited := by
      intro a b ⟨p⟩ ha
      induction p with
      | nil => exact ha
      | @cons x y _ hxy _ ih => exact ih (hinv.closed x ha (by simp) y hxy)
    exact hreach r v (hconn r v) hr
  have hall_in_r : ∀ x : Fin n, s.disc r ≤ s.disc x ∧ s.disc x ≤ s.fin r := by
    intro x
    have hlt := hinv.disc_lt x (huniv ▸ Finset.mem_univ x)
    omega
  rw [isBiconnected_iff]
  refine ⟨hconn, fun c hcut ↦ ?_⟩
  apply (isCutVertex_iff_not_preconnected hconn).mp hcut
  by_cases hcr : c = r
  · subst c
    obtain ⟨hrc_eq, hrc_le⟩ := hrc rfl
    have hcard_le : (s.visited.filter fun w ↦ s.parent w = some r).card ≤ 1 :=
      hrc_eq ▸ hrc_le hcw_none
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a ≠ r := ha
    have hb' : b ≠ r := hb
    obtain ⟨wa, hwa, hwa_lo, hwa_hi⟩ := tarjan_exists_child_subtree hinv huniv (s.disc a) a
      le_rfl (hall_in_r a).1 (hall_in_r a).2 ha'
    obtain ⟨wb, hwb, hwb_lo, hwb_hi⟩ := tarjan_exists_child_subtree hinv huniv (s.disc b) b
      le_rfl (hall_in_r b).1 (hall_in_r b).2 hb'
    have hw_eq : wa = wb := by
      have hmem_a : wa ∈ s.visited.filter fun w ↦ s.parent w = some r :=
        Finset.mem_filter.mpr ⟨huniv ▸ Finset.mem_univ wa, hwa⟩
      have hmem_b : wb ∈ s.visited.filter fun w ↦ s.parent w = some r :=
        Finset.mem_filter.mpr ⟨huniv ▸ Finset.mem_univ wb, hwb⟩
      exact Finset.card_le_one.mp hcard_le wa hmem_a wb hmem_b
    subst wb
    have hwa_pos : 0 < s.disc wa := by
      have := (hinv.parent_adj wa (huniv ▸ Finset.mem_univ wa) r hwa).2.2
      omega
    obtain ⟨pa, hpa⟩ := tarjan_subtree_walk hinv huniv (s.disc a) a le_rfl hwa_lo hwa_hi
    obtain ⟨pb, hpb⟩ := tarjan_subtree_walk hinv huniv (s.disc b) b le_rfl hwb_lo hwb_hi
    have hreach_a : (U.induce ({r}ᶜ : Set (Fin n))).Reachable ⟨wa, fun h ↦ by
        rw [h] at hwa_pos; omega⟩ ⟨a, ha⟩ := by
      rw [SimpleGraph.reachable_induce_iff]
      exact ⟨pa, fun z hz hzr ↦ by have := (hpa z hz).1; rw [hzr] at this; omega⟩
    have hreach_b : (U.induce ({r}ᶜ : Set (Fin n))).Reachable ⟨wa, fun h ↦ by
        rw [h] at hwa_pos; omega⟩ ⟨b, hb⟩ := by
      rw [SimpleGraph.reachable_induce_iff]
      exact ⟨pb, fun z hz hzr ↦ by have := (hpb z hz).1; rw [hzr] at this; omega⟩
    exact hreach_a.symm.trans hreach_b
  · have hrne : r ∈ ({c}ᶜ : Set (Fin n)) := fun h ↦ hcr h.symm
    have hreach_out : ∀ (m : ℕ) (x : Fin n), s.disc x ≤ m →
        (hnot : ¬ (s.disc c ≤ s.disc x ∧ s.disc x ≤ s.fin c)) →
        (U.induce ({c}ᶜ : Set (Fin n))).Reachable ⟨r, hrne⟩
          ⟨x, fun h ↦ by
            have hfb := (hinv.fin_bounds c (huniv ▸ Finset.mem_univ c) (by simp)).1
            have hxc : x = c := h
            subst hxc
            exact hnot ⟨le_rfl, hfb⟩⟩ := by
      intro m
      induction m with
      | zero =>
        intro x hxm _
        have hxr : x = r := hinv.disc_inj x (huniv ▸ Finset.mem_univ x) r hr (by omega)
        subst x
        exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro x hxm hnot
        by_cases hxr : x = r
        · subst x; exact SimpleGraph.Reachable.refl _
        · obtain ⟨q, hqp⟩ := hinv.parent_some x (huniv ▸ Finset.mem_univ x) hxr
          obtain ⟨_, hadj, hlt⟩ := hinv.parent_adj x (huniv ▸ Finset.mem_univ x) q hqp
          have hqnot : ¬ (s.disc c ≤ s.disc q ∧ s.disc q ≤ s.fin c) := fun hqsub ↦
            hnot (hinv.parent_subtree c (huniv ▸ Finset.mem_univ c) (by simp)
              x (huniv ▸ Finset.mem_univ x) q hqp hqsub.1 hqsub.2)
          exact (ih q (by omega) hqnot).trans
            (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj))
    have hreach_all : ∀ x : Fin n, (hx : x ≠ c) →
        (U.induce ({c}ᶜ : Set (Fin n))).Reachable ⟨r, hrne⟩ ⟨x, hx⟩ := by
      intro x hx
      by_cases hsub : s.disc c ≤ s.disc x ∧ s.disc x ≤ s.fin c
      · obtain ⟨w, hwc, hwlo, hwhi⟩ := tarjan_exists_child_subtree hinv huniv (s.disc x) x
          le_rfl hsub.1 hsub.2 hx
        have hlt_cw : s.disc c < s.disc w :=
          (hinv.parent_adj w (huniv ▸ Finset.mem_univ w) c hwc).2.2
        have hlow_lt_c : s.low w < s.disc c :=
          hinv.no_cut_nonroot hcw_none c (huniv ▸ Finset.mem_univ c) hcr (by simp)
            w (huniv ▸ Finset.mem_univ w) hwc (by simp)
        obtain ⟨a, _, haeq, pwa, hpwa⟩ :=
          hinv.low_witness w (huniv ▸ Finset.mem_univ w) (by simp) (by omega)
        have hanot : ¬ (s.disc c ≤ s.disc a ∧ s.disc a ≤ s.fin c) := by omega
        have hane : a ≠ c := fun h ↦ by rw [h] at haeq; omega
        have hreach_a := hreach_out (s.disc a) a le_rfl hanot
        have hwne : w ≠ c := fun h ↦ by rw [h] at hlt_cw; omega
        have hreach_wa : (U.induce ({c}ᶜ : Set (Fin n))).Reachable ⟨w, hwne⟩ ⟨a, hane⟩ := by
          rw [SimpleGraph.reachable_induce_iff]
          refine ⟨pwa, fun z hz hzc ↦ ?_⟩
          rcases hpwa z hz with rfl | ⟨_, hlo, _⟩
          · exact hane hzc
          · rw [hzc] at hlo; omega
        obtain ⟨pwx, hpwx⟩ := tarjan_subtree_walk hinv huniv (s.disc x) x le_rfl hwlo hwhi
        have hreach_wx : (U.induce ({c}ᶜ : Set (Fin n))).Reachable ⟨w, hwne⟩ ⟨x, hx⟩ := by
          rw [SimpleGraph.reachable_induce_iff]
          exact ⟨pwx, fun z hz hzc ↦ by have := (hpwx z hz).1; rw [hzc] at this; omega⟩
        exact (hreach_a.trans hreach_wa.symm).trans hreach_wx
      · exact hreach_out (s.disc x) x le_rfl hsub
    intro ⟨a, ha⟩ ⟨b, hb⟩
    exact (hreach_all a ha).symm.trans (hreach_all b hb)

/-- If `findCutSepM uadj r` returns `some sep` on a connected simple graph `U`, then `sep` is a
genuine cut-vertex separation of `U`. -/
theorem findCutSepM_some_spec {n : ℕ} {U : SimpleGraph (Fin n)}
    {uadj : Fin n → List (Fin n)} (hadj : ∀ u v : Fin n, v ∈ uadj u ↔ U.Adj u v)
    (r : Fin n) (hconn : U.Connected) {sep : CutSep n}
    (hsome : (findCutSepM uadj r).ret = some sep) :
    sep.memSide sep.cutVertex = false ∧
    (∃ w : Fin n, sep.memSide w = true) ∧
    (∃ z : Fin n, z ≠ sep.cutVertex ∧ sep.memSide z = false) ∧
    ∀ x y : Fin n, U.Adj x y → sep.memSide x = true →
      sep.memSide y = true ∨ y = sep.cutVertex := by
  let s_init : TarjanState n := ⟨∅, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ none, 0, none⟩
  have hinv_init : TarjanInv U r ∅ s_init :=
    ⟨rfl, Finset.Subset.refl _, by simp [s_init], by simp [s_init], by simp [s_init],
      by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init],
      by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init], by simp [s_init],
      by simp [s_init], by simp [s_init]⟩
  obtain ⟨hinv, -, hr, -, -⟩ := tarjanVisitM_spec hadj r n none r ∅ s_init
    hinv_init (by simp [s_init]) ⟨rfl, by simp [s_init], rfl, rfl, rfl⟩
  set s := (tarjanVisitM uadj n none r s_init).ret
  have huniv : s.visited = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    have hreach : ∀ a b : Fin n, U.Reachable a b → a ∈ s.visited → b ∈ s.visited := by
      intro a b ⟨p⟩ ha
      induction p with
      | nil => exact ha
      | @cons x y _ hxy _ ih => exact ih (hinv.closed x ha (by simp) y hxy)
    exact hreach r v (hconn r v) hr
  rw [findCutSepM_ret] at hsome
  dsimp only at hsome
  change (match s.cutWitness with
    | none => none
    | some (c, w) => some ⟨c, s.disc w, s.fin w, s.disc⟩) = some sep at hsome
  cases hcw : s.cutWitness with
  | none => rw [hcw] at hsome; simp at hsome
  | some cw =>
    rcases cw with ⟨c, w⟩
    rw [hcw] at hsome
    simp only [Option.some.injEq] at hsome
    subst sep
    obtain ⟨-, _, _, _, hlt_cw, hwf, _, ⟨z, _, hzc, hznot⟩, hsep⟩ :=
      hinv.cut_witness_valid c w hcw
    refine ⟨?_, ⟨w, ?_⟩, ⟨z, hzc, ?_⟩, ?_⟩
    · rw [Bool.eq_false_iff, ne_eq, CutSep.memSide_eq_true_iff]; dsimp only; omega
    · rw [CutSep.memSide_eq_true_iff]; exact ⟨le_rfl, hwf⟩
    · rw [Bool.eq_false_iff, ne_eq, CutSep.memSide_eq_true_iff]; exact hznot
    · intro x y hxy hx
      rw [CutSep.memSide_eq_true_iff] at hx
      obtain ⟨_, hy | hyc⟩ := hsep x (huniv ▸ Finset.mem_univ x) hx.1 hx.2 y hxy
      · exact Or.inl ((CutSep.memSide_eq_true_iff _ _).mpr hy)
      · exact Or.inr hyc

/-- Whenever `findCutSepM uadj r` returns `some sep`, the graph `U` is not biconnected. -/
theorem not_isBiconnected_of_findCutSepM_some {n : ℕ} {U : SimpleGraph (Fin n)}
    {uadj : Fin n → List (Fin n)} (hadj : ∀ u v : Fin n, v ∈ uadj u ↔ U.Adj u v)
    (r : Fin n) (hconn : U.Connected) {sep : CutSep n}
    (hsome : (findCutSepM uadj r).ret = some sep) :
    ¬ IsBiconnected U := by
  obtain ⟨hnc, ⟨w, hw⟩, ⟨z, hzc, hz⟩, hsep⟩ := findCutSepM_some_spec hadj r hconn hsome
  intro hbc
  have hwc : w ≠ sep.cutVertex := fun h ↦ by rw [h, hnc] at hw; simp at hw
  have hpre : (U.induce ({sep.cutVertex}ᶜ : Set (Fin n))).Preconnected := by
    by_contra hnot
    exact hbc.not_isCutVertex sep.cutVertex
      ((isCutVertex_iff_not_preconnected hconn).mpr hnot)
  obtain ⟨p⟩ := hpre ⟨w, hwc⟩ ⟨z, hzc⟩
  have hstay : ∀ {a b : ({sep.cutVertex}ᶜ : Set (Fin n))},
      (U.induce ({sep.cutVertex}ᶜ : Set (Fin n))).Walk a b →
      sep.memSide a.1 = true → sep.memSide b.1 = true := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      intro hx
      have hxyU : U.Adj x.1 y.1 := SimpleGraph.induce_adj.mp hxy
      rcases hsep x.1 y.1 hxyU hx with hy | hyc
      · exact ih hy
      · exact absurd hyc y.2
  have := hstay p hw
  rw [hz] at this
  simp at this

/-- Any arc `(u, v)` crossing a valid `CutSep` of a strongly connected digraph `D` is absent from
`D` and has endpoints in distinct strongly biconnected components of `D`. -/
theorem not_same_sbc_of_cutSep {n : ℕ} {D : Digraph (Fin n)} {sep : CutSep n}
    (hsep_c : sep.memSide sep.cutVertex = false)
    (hsep_edge : ∀ x y : Fin n, D.toSimpleGraphInclusive.Adj x y →
      sep.memSide x = true → sep.memSide y = true ∨ y = sep.cutVertex)
    (hsc : IsStronglyConnected D) {u v : Fin n}
    (hcross : sep.isCrossing u v = true) :
    ¬ D.Adj u v ∧
    ¬ ∃ B : Set (Fin n), IsStronglyBiconnectedComponent D B ∧ u ∈ B ∧ v ∈ B := by
  let U := D.toSimpleGraphInclusive
  have hcross' := (CutSep.isCrossing_eq_true_iff sep u v).mp hcross
  have hnotAdjU : ¬ U.Adj u v := by
    intro huv
    rcases hcross' with ⟨hu, hv, hvc⟩ | ⟨hv, hu, huc⟩
    · rcases hsep_edge u v huv hu with hv' | hvc'
      · rw [hv] at hv'; simp at hv'
      · exact hvc hvc'
    · rcases hsep_edge v u huv.symm hv with hu' | huc'
      · rw [hu] at hu'; simp at hu'
      · exact huc huc'
  have hne : u ≠ v := by
    rintro rfl
    rcases hcross' with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩ <;> (rw [hu] at hv; simp at hv)
  refine ⟨fun hD ↦ hnotAdjU ⟨hne, Or.inl hD⟩, ?_⟩
  rintro ⟨B, hB, huB, hvB⟩
  have hBlk : U.IsBlock B :=
    (isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc B).mp hB
  have huc : u ≠ sep.cutVertex := by
    rcases hcross' with ⟨hu, _, _⟩ | ⟨_, _, huc⟩
    · intro h; rw [h, hsep_c] at hu; simp at hu
    · exact huc
  have hvc : v ≠ sep.cutVertex := by
    rcases hcross' with ⟨_, _, hvc⟩ | ⟨hv, _, _⟩
    · exact hvc
    · intro h; rw [h, hsep_c] at hv; simp at hv
  obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_forall_mem_support_mem_and_ne
    hBlk.connected hBlk.not_isCutVertex huB hvB huc hvc
  have hstay : ∀ {a b : Fin n} (p : U.Walk a b),
      (∀ z ∈ p.support, z ≠ sep.cutVertex) →
      sep.memSide a = true → sep.memSide b = true := by
    intro a b p
    induction p with
    | nil => intro _ ha; exact ha
    | @cons x y _ hxy _ ih =>
      intro havoid hx
      have hyne : y ≠ sep.cutVertex :=
        havoid y (by simp [SimpleGraph.Walk.support_cons])
      rcases hsep_edge x y hxy hx with hy | hyc
      · exact ih (fun z hz ↦ havoid z (by simp [SimpleGraph.Walk.support_cons, hz])) hy
      · exact absurd hyc hyne
  rcases hcross' with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
  · have := hstay q (fun z hz ↦ (hq z hz).2) hu
    rw [hv] at this; simp at this
  · have := hstay q.reverse (fun z hz ↦ (hq z (by simpa using hz)).2) hv
    rw [hu] at this; simp at this

/-- Whenever `G` is strongly biconnected and `sep` is a valid cut-vertex separation (`c` outside
the side, both side and exterior nonempty), `G` contains at least one arc `(u, v)` with
`sep.isCrossing u v = true`. -/
theorem exists_crossing_arc_of_cutSep {n : ℕ} {G : Digraph (Fin n)} {sep : CutSep n}
    (hG : IsStronglyBiconnected G)
    (hsep_c : sep.memSide sep.cutVertex = false)
    (hside : ∃ w : Fin n, sep.memSide w = true)
    (hext : ∃ z : Fin n, z ≠ sep.cutVertex ∧ sep.memSide z = false) :
    ∃ u v : Fin n, G.Adj u v ∧ sep.isCrossing u v = true := by
  obtain ⟨w, hw⟩ := hside
  obtain ⟨z, hzc, hz⟩ := hext
  have hwc : w ≠ sep.cutVertex := fun h ↦ by rw [h, hsep_c] at hw; simp at hw
  let U := G.toSimpleGraphInclusive
  have hpre : (U.induce ({sep.cutVertex}ᶜ : Set (Fin n))).Preconnected := by
    by_contra hnot
    exact hG.isBiconnected.not_isCutVertex sep.cutVertex
      ((isCutVertex_iff_not_preconnected hG.isBiconnected.connected).mpr hnot)
  obtain ⟨p⟩ := hpre ⟨w, hwc⟩ ⟨z, hzc⟩
  let S : Set ({sep.cutVertex}ᶜ : Set (Fin n)) := { x | sep.memSide x.1 = true }
  obtain ⟨d, -, hdS, hdnS⟩ := p.exists_boundary_dart S hw (by simp [S, hz])
  have hadj : U.Adj d.fst.1 d.snd.1 := SimpleGraph.induce_adj.mp d.adj
  have hfst : sep.memSide d.fst.1 = true := hdS
  have hsnd : sep.memSide d.snd.1 = false := by
    cases h : sep.memSide d.snd.1
    · rfl
    · exact absurd h hdnS
  have hsnd_ne : d.snd.1 ≠ sep.cutVertex := d.snd.2
  rcases hadj.2 with hdir | hrev
  · refine ⟨d.fst.1, d.snd.1, hdir, (CutSep.isCrossing_eq_true_iff sep _ _).mpr
      (Or.inl ⟨hfst, hsnd, hsnd_ne⟩)⟩
  · refine ⟨d.snd.1, d.fst.1, hrev, (CutSep.isCrossing_eq_true_iff sep _ _).mpr
      (Or.inr ⟨hfst, hsnd, hsnd_ne⟩)⟩

end

end Papers.arxiv_2207_03401

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianlorenzo D'Angelo, Esmaeil Delfaraz,
   "Approximation algorithms for Node-weighted Steiner Problems: Digraphs with Additive Prizes
   and Graphs with Submodular Prizes", arXiv:2211.03653, https://arxiv.org/abs/2211.03653.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03653.Defs
public import PaperLib.Combinatorics.Hypergraph.GreedyHittingSet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 & Appendix B: Node-Weighted Directed Steiner Tree (`arXiv:2211.03653`)

Under standard Lean axioms, this module formalizes Section 3.1 (`Summary-Contribution.tex:10-67`),
Section 4 (`DST.tex:1-183`), and Appendix B (`Appendix.tex:61-84`) of Gianlorenzo D'Angelo and
Esmaeil Delfaraz (`arXiv:2211.03653`):

* `dst_guess_bound`: geometric-guessing bound (`DST.tex:22-30`) showing `N ≤ log_{1+ε}(c_M/c_min)+2`
  and existence of a guess `i < N` with `c(T*) ≤ c_min (1+ε)^i < (1+ε) c(T*)`.
* `dst_tree_induces_feasible_lp`: LP relaxation lower bound (`Summary-Contribution.tex:30`,
  `DST.tex:51`).
* `clSpanning_cheap_terminals`: Lemma 4.1 (`\label{clSpanning-Cheap-Terminals}`, `DST.tex:56-75`).
* `clBound_X_t`: Claim 4.1 (`\label{clBound-X-t}`, `DST.tex:92-108`).
* `clHittingSet`, `clHittingSet_two_le`, and `not_clHittingSet_at_one`: Claim 4.2
  (`\label{clHittingSet}`, `DST.tex:110-117`, `Appendix.tex:61-84`) together with the `N = 1`
  boundary counterexample (`ln 1 = 0`).
* `clSpanning_expensive_terminals` and `not_clSpanning_expensive_at_card_one`: Lemma 4.2
  (`\label{clSpanning-Expensive-Terminals}`, `DST.tex:81-169`), proving the exact `|X'| ≤ √n ln n`
  bound for all `n ≥ 1` and the exact `c(T^{EX}) ≤ 2(1+ε)√n ln n · c(T*)` bound for all `n ≥ 2`,
  paired with the `n = 1` boundary counterexample (`ln 1 = 0`).
* `thDSteinerTree`: Theorem 3.1 (`\label{thDSteinerTree}`, `Summary-Contribution.tex:10-12`,
  `DST.tex:174-176`), paired with an intended-domain joint-hypothesis witness `dst_nonvacuous_fin4`.
-/

public section

namespace Papers.arxiv_2211_03653

open PaperLib

section GeometricGuessingAndHittingSet

/-- Geometric-guessing procedure of Section 4 (`DST.tex:22-30`): for any `ε > 0` and
`0 < c_min ≤ c_opt ≤ c_M`, `N = ⌊ln(c_M / c_min) / ln(1 + ε)⌋₊ + 2` satisfies
`N ≤ ln(c_M / c_min) / ln(1 + ε) + 2` and admits an index `i < N` with
`c_opt ≤ c_min * (1 + ε) ^ i < (1 + ε) * c_opt`. -/
theorem dst_guess_bound {ε c_min c_opt c_M : ℝ} (hε : 0 < ε) (hc_min : 0 < c_min)
    (h_lo : c_min ≤ c_opt) (h_hi : c_opt ≤ c_M) :
    ∃ N : ℕ,
      1 ≤ N ∧
      (N : ℝ) ≤ Real.log (c_M / c_min) / Real.log (1 + ε) + 2 ∧
      ∃ i < N, c_opt ≤ c_min * (1 + ε) ^ i ∧ c_min * (1 + ε) ^ i < (1 + ε) * c_opt := by
  classical
  have h1ε : 1 < 1 + ε := by linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have hratio_ge1 : 1 ≤ c_M / c_min := (one_le_div hc_min).mpr (h_lo.trans h_hi)
  have hquot_nn : 0 ≤ Real.log (c_M / c_min) / Real.log (1 + ε) :=
    div_nonneg (Real.log_nonneg hratio_ge1) hlog_pos.le
  let k_max : ℕ := ⌊Real.log (c_M / c_min) / Real.log (1 + ε)⌋₊ + 1
  let N : ℕ := k_max + 1
  have hN_le : (N : ℝ) ≤ Real.log (c_M / c_min) / Real.log (1 + ε) + 2 := by
    have hfl : (⌊Real.log (c_M / c_min) / Real.log (1 + ε)⌋₊ : ℝ) ≤
        Real.log (c_M / c_min) / Real.log (1 + ε) :=
      Nat.floor_le hquot_nn
    dsimp only [N, k_max]
    push_cast
    linarith
  have hk_max_ok : c_opt ≤ c_min * (1 + ε) ^ k_max := by
    have hgt : Real.log (c_M / c_min) / Real.log (1 + ε) < (k_max : ℝ) := by
      dsimp only [k_max]
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul : Real.log (c_M / c_min) < (k_max : ℝ) * Real.log (1 + ε) :=
      (div_lt_iff₀ hlog_pos).mp hgt
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (div_pos (lt_of_lt_of_le hc_min (h_lo.trans h_hi)) hc_min)] at hexp
    have hexp_pow : Real.exp ((k_max : ℝ) * Real.log (1 + ε)) = (1 + ε) ^ k_max := by
      clear * - h1ε_pos
      induction k_max with
      | zero => simp
      | succ m ih =>
        push_cast
        rw [add_mul, one_mul, Real.exp_add, ih, Real.exp_log h1ε_pos, pow_succ]
    rw [hexp_pow, div_lt_iff₀ hc_min, mul_comm] at hexp
    exact h_hi.trans hexp.le
  have hex : ∃ k : ℕ, c_opt ≤ c_min * (1 + ε) ^ k := ⟨k_max, hk_max_ok⟩
  let i : ℕ := Nat.find hex
  have hi_le : i ≤ k_max := Nat.find_min' hex hk_max_ok
  have hi_lt : i < N := Nat.lt_succ_of_le hi_le
  have hi_spec : c_opt ≤ c_min * (1 + ε) ^ i := Nat.find_spec hex
  refine ⟨N, by omega, hN_le, i, hi_lt, hi_spec, ?_⟩
  rcases eq_or_ne i 0 with hi0 | hi_pos
  · rw [hi0, pow_zero, mul_one]
    have hopt_pos : 0 < c_opt := lt_of_lt_of_le hc_min h_lo
    nlinarith
  · obtain ⟨i', hi'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos
    have hprev : c_min * (1 + ε) ^ i' < c_opt :=
      not_le.mp (Nat.find_min hex (by omega : i' < i))
    rw [hi'_eq, pow_succ, ← mul_assoc, mul_comm (c_min * (1 + ε) ^ i') (1 + ε)]
    exact mul_lt_mul_of_pos_left hprev h1ε_pos

/-- **Claim 4.2 (`\label{clHittingSet}`, `DST.tex:110-117`, `Appendix.tex:61-84`)** (`N ≥ 1` sharp
bound): for any finite ground set `V'` of size `M`, nonempty index set `I` of size `N ≥ 1`, and
subsets `X' i ⊆ V'` (`|X' i| ≥ R > 0`), the deterministic greedy hitting set `H ⊆ V'` hits every
`X' i` (`i ∈ I`) and has size at most `(M / R) * ln N + 1`. -/
theorem clHittingSet {α ι : Type*} [DecidableEq α] (V' : Finset α) (I : Finset ι)
    (X' : ι → Finset α) {R : ℝ} (hI : I.Nonempty) (hR : 0 < R)
    (hsub : ∀ i ∈ I, X' i ⊆ V') (hcard : ∀ i ∈ I, R ≤ ((X' i).card : ℝ)) :
    ∃ H ⊆ V',
      (∀ i ∈ I, (H ∩ X' i).Nonempty) ∧
      (H.card : ℝ) ≤ (V'.card : ℝ) / R * Real.log (I.card : ℝ) + 1 := by
  have hcard_inter : ∀ i ∈ I, R ≤ ((X' i ∩ V').card : ℝ) := by
    intro i hi
    rw [Finset.inter_eq_left.mpr (hsub i hi)]
    exact hcard i hi
  refine ⟨Hypergraph.greedyHittingSet V' I X',
    Hypergraph.greedyHittingSet_subset V' I X', ?_,
    Hypergraph.card_greedyHittingSet_le_add_one hI hR hcard_inter⟩
  intro i hi
  have hhit := (Hypergraph.isHittingSetOn_iff.mp
    (Hypergraph.isHittingSetOn_greedyHittingSet (U := V') (I := I) (X := X')
      fun j hj ↦ by
        have hpos : (0 : ℝ) < ((X' j ∩ V').card : ℝ) := lt_of_lt_of_le hR (hcard_inter j hj)
        have hc_pos : 0 < (X' j ∩ V').card := by exact_mod_cast hpos
        exact Finset.card_pos.mp hc_pos)).2 i hi
  exact Finset.inter_comm (X' i) _ ▸ hhit

/-- **Claim 4.2 (`\label{clHittingSet}`, refined `N ≥ 2` bound)**: when `2 ≤ I.card`, the greedy
hitting set satisfies `(H.card : ℝ) ≤ (M / R) * ln(N / 2) + 2`. -/
theorem clHittingSet_two_le {α ι : Type*} [DecidableEq α] (V' : Finset α) (I : Finset ι)
    (X' : ι → Finset α) {R : ℝ} (hI2 : 2 ≤ I.card) (hR : 0 < R)
    (hsub : ∀ i ∈ I, X' i ⊆ V') (hcard : ∀ i ∈ I, R ≤ ((X' i).card : ℝ)) :
    ∃ H ⊆ V',
      (∀ i ∈ I, (H ∩ X' i).Nonempty) ∧
      (H.card : ℝ) ≤ (V'.card : ℝ) / R * Real.log ((I.card : ℝ) / 2) + 2 := by
  have hcard_inter : ∀ i ∈ I, R ≤ ((X' i ∩ V').card : ℝ) := by
    intro i hi
    rw [Finset.inter_eq_left.mpr (hsub i hi)]
    exact hcard i hi
  refine ⟨Hypergraph.greedyHittingSet V' I X',
    Hypergraph.greedyHittingSet_subset V' I X', ?_,
    Hypergraph.card_greedyHittingSet_le_log_div_two_add_two hI2 hR hcard_inter⟩
  intro i hi
  have hhit := (Hypergraph.isHittingSetOn_iff.mp
    (Hypergraph.isHittingSetOn_greedyHittingSet (U := V') (I := I) (X := X')
      fun j hj ↦ by
        have hpos : (0 : ℝ) < ((X' j ∩ V').card : ℝ) := lt_of_lt_of_le hR (hcard_inter j hj)
        have hc_pos : 0 < (X' j ∩ V').card := by exact_mod_cast hpos
        exact Finset.card_pos.mp hc_pos)).2 i hi
  exact Finset.inter_comm (X' i) _ ▸ hhit

/-- Boundary counterexample to the unshifted `(M / R) * ln N` formula of Claim 4.2
(`DST.tex:110-117`) at `N = 1`: for `V' = {0, 1}` (`M = 2`), `I = {0}` (`N = 1`), `X'_0 = {0}`,
and `R = 1`, `(M / R) * ln 1 = 0`, whereas every hitting set is nonempty (`|H| ≥ 1`). -/
theorem not_clHittingSet_at_one :
    let V' : Finset (Fin 2) := Finset.univ
    let I : Finset (Fin 1) := Finset.univ
    let X' : Fin 1 → Finset (Fin 2) := fun _ ↦ {0}
    let R : ℝ := 1
    I.card = 1 ∧
    0 < R ∧
    (∀ i ∈ I, X' i ⊆ V' ∧ R ≤ ((X' i).card : ℝ)) ∧
    ¬ ∃ H ⊆ V', (∀ i ∈ I, (H ∩ X' i).Nonempty) ∧
      (H.card : ℝ) ≤ (V'.card : ℝ) / R * Real.log (I.card : ℝ) := by
  refine ⟨by simp, by norm_num, fun _ _ ↦ ⟨Finset.subset_univ _, by norm_num⟩, ?_⟩
  rintro ⟨H, _, hhit, hcard⟩
  obtain ⟨x, hx⟩ := hhit 0 (Finset.mem_univ 0)
  have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨x, (Finset.mem_inter.mp hx).1⟩
  have hpos_r : (1 : ℝ) ≤ H.card := by exact_mod_cast hpos
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero] at hcard
  linarith

end GeometricGuessingAndHittingSet

section GeneralFlowFrontierLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Suffix-extraction lemma for Claim 4.1 (`DST.tex:97`) and Claim 5.1 (`DRAT+QDRAT.tex:131`):
along any simple path `P : SimpleDirPath D r t` whose vertices lie in `S` and which is not
contained in `U`, the last vertex `w` of `P` outside `U` lies in `S \ U` and reaches `t` via a
simple path in `induceDigraph D (insert w U)`. -/
theorem exists_last_light_hop {D : _root_.Digraph V} {r t : V} (S U : Finset V)
    (P : SimpleDirPath D r t) (hS : P.vertSet ⊆ S)
    (hnotU : ¬ Nonempty (SimpleDirPath (induceDigraph D U) r t)) :
    ∃ w ∈ S \ U, w ∈ P.vertSet ∧
      Nonempty (SimpleDirPath (induceDigraph D (insert w U)) w t) := by
  have hex_notU : ∃ z ∈ P.verts, z ∉ U := by
    by_contra hallU
    push Not at hallU
    have hchU : P.verts.IsChain (induceDigraph D U).Adj := by
      have hlift : ∀ (l : List V), l.IsChain D.Adj → (∀ z ∈ l, z ∈ U) →
          l.IsChain (induceDigraph D U).Adj := by
        intro l hl hu
        induction l with
        | nil => exact List.IsChain.nil
        | cons a rest ih =>
          rcases rest with _ | ⟨b, rest'⟩
          · exact List.isChain_singleton a
          · obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hl
            exact List.isChain_cons_cons.mpr
              ⟨⟨hu a List.mem_cons_self,
                hu b (List.mem_cons_of_mem a List.mem_cons_self), hab⟩,
               ih hrest fun z hz ↦ hu z (List.mem_cons_of_mem a hz)⟩
      exact hlift P.verts P.isChain hallU
    exact hnotU ⟨{
      verts := P.verts
      ne_nil := P.ne_nil
      head_eq := P.head_eq
      getLast_eq := P.getLast_eq
      nodup := P.nodup
      isChain := hchU
    }⟩
  -- Walk `P.verts` to extract the last element `w ∉ U` and suffix `w :: suf` with `suf ⊆ U`.
  have hsplit : ∀ (l : List V) (hl_ne : l ≠ []),
      l.Nodup → l.IsChain D.Adj → (∃ z ∈ l, z ∉ U) →
      ∃ (w : V) (suf : List V),
        w ∈ l ∧ w ∉ U ∧ (∀ z ∈ suf, z ∈ U) ∧
        (w :: suf).Nodup ∧ (w :: suf).IsChain D.Adj ∧
        (w :: suf).getLast (List.cons_ne_nil w suf) = l.getLast hl_ne := by
    intro l
    induction l with
    | nil => intro hl_ne; exact absurd rfl hl_ne
    | cons a rest ih =>
      intro hl_ne hnd hch hex
      by_cases hex_rest : ∃ z ∈ rest, z ∉ U
      · rcases rest with _ | ⟨b, rest'⟩
        · obtain ⟨_, hz, _⟩ := hex_rest
          simp at hz
        · have hne' : b :: rest' ≠ [] := List.cons_ne_nil b rest'
          obtain ⟨w, suf, hw_mem, hw_notU, hsufU, hnd_ws, hch_ws, hlast_ws⟩ :=
            ih hne' (List.nodup_cons.mp hnd).2 (List.isChain_cons_cons.mp hch).2 hex_rest
          refine ⟨w, suf, List.mem_cons_of_mem a hw_mem, hw_notU, hsufU, hnd_ws, hch_ws, ?_⟩
          rw [hlast_ws, List.getLast_cons hne']
      · push Not at hex_rest
        obtain ⟨z, hz_mem, hz_notU⟩ := hex
        have hza : z = a :=
          (List.mem_cons.mp hz_mem).elim id fun hzr ↦ absurd (hex_rest z hzr) hz_notU
        subst z
        exact ⟨a, rest, List.mem_cons_self, hz_notU, hex_rest, hnd, hch, rfl⟩
  obtain ⟨w, suf, hw_l, hw_notU, hsufU, hnd_ws, hch_ws, hlast_ws⟩ :=
    hsplit P.verts P.ne_nil P.nodup P.isChain hex_notU
  have hw_vert : w ∈ P.vertSet := List.mem_toFinset.mpr hw_l
  have hw_diff : w ∈ S \ U := Finset.mem_sdiff.mpr ⟨hS hw_vert, hw_notU⟩
  have hch_ind : (w :: suf).IsChain (induceDigraph D (insert w U)).Adj := by
    have hall_mem : ∀ z ∈ w :: suf, z ∈ insert w U := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact Finset.mem_insert_self z U
      · exact Finset.mem_insert_of_mem (hsufU z hzs)
    have hlift : ∀ (l : List V), l.IsChain D.Adj → (∀ z ∈ l, z ∈ insert w U) →
        l.IsChain (induceDigraph D (insert w U)).Adj := by
      intro l hl hu
      induction l with
      | nil => exact List.IsChain.nil
      | cons x rest ih =>
        rcases rest with _ | ⟨y, rest'⟩
        · exact List.isChain_singleton x
        · obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hl
          exact List.isChain_cons_cons.mpr
            ⟨⟨hu x List.mem_cons_self,
              hu y (List.mem_cons_of_mem x List.mem_cons_self), hxy⟩,
             ih hrest fun z hz ↦ hu z (List.mem_cons_of_mem x hz)⟩
    exact hlift (w :: suf) hch_ws hall_mem
  refine ⟨w, hw_diff, hw_vert, ⟨{
    verts := w :: suf
    ne_nil := List.cons_ne_nil w suf
    head_eq := rfl
    getLast_eq := hlast_ws.trans P.getLast_eq
    nodup := hnd_ws
    isChain := hch_ind
  }⟩⟩

/-- General flow-cut lower bound underlying Claim 4.1 (`DST.tex:92-108`) and Claim 5.1
(`DRAT+QDRAT.tex:127-147`): if total flow `≥ d` reaches `t` from `r`, node capacities satisfy
`∑_{w ∈ P} f_t P ≤ x w` for all `w`, `U = {v | τ ≤ x v}` (`τ > 0`), and `t` is not reachable from
`r` in `D[U]`, then the frontier `X_t` of `S \ U` reaching `t` inside `insert w U` satisfies
`d / τ ≤ X_t.card`. -/
theorem card_frontier_ge_of_flow {D : _root_.Digraph V} {r t : V} {x : V → ℝ}
    {f_t : SimpleDirPath D r t → ℝ} {d τ : ℝ} (hτ : 0 < τ)
    (hf_nn : ∀ P, 0 ≤ f_t P) (hflow : d ≤ ∑ P : SimpleDirPath D r t, f_t P)
    (hcap : ∀ w : V,
      (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet), f_t P) ≤ x w)
    (hnotU : ¬ Nonempty
      (SimpleDirPath (induceDigraph D (Finset.univ.filter fun v ↦ τ ≤ x v)) r t)) :
    let S := Finset.univ.filter fun v ↦ 0 < x v
    let U := Finset.univ.filter fun v ↦ τ ≤ x v
    let X_t := (S \ U).filter fun w ↦
      Nonempty (SimpleDirPath (induceDigraph D (insert w U)) w t)
    d / τ ≤ (X_t.card : ℝ) := by
  classical
  intro S U X_t
  let Pos : Finset (SimpleDirPath D r t) := Finset.univ.filter fun P ↦ 0 < f_t P
  have hsum_pos : ∑ P : SimpleDirPath D r t, f_t P = ∑ P ∈ Pos, f_t P := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases h : 0 < f_t P
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact le_antisymm (not_lt.mp h) (hf_nn P)
  have hPos_sub :
      Pos ⊆ X_t.biUnion (fun w ↦ Finset.univ.filter fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet)
        := by
    intro P hP
    have hfP_pos : 0 < f_t P := (Finset.mem_filter.mp hP).2
    have hPS : P.vertSet ⊆ S := by
      intro z hz
      have hle_z := hcap z
      have hsingle : f_t P ≤
          ∑ Q ∈ Finset.univ.filter (fun Q : SimpleDirPath D r t ↦ z ∈ Q.vertSet), f_t Q :=
        Finset.single_le_sum (fun Q _ ↦ hf_nn Q)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hz⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, lt_of_lt_of_le hfP_pos (hsingle.trans hle_z)⟩
    obtain ⟨w, hw_diff, hwP, hreach_w⟩ := exists_last_light_hop S U P hPS hnotU
    have hwXt : w ∈ X_t := by
      dsimp only [X_t]
      exact Finset.mem_filter.mpr ⟨hw_diff, hreach_w⟩
    exact Finset.mem_biUnion.mpr
      ⟨w, hwXt, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hwP⟩⟩
  have hbi_sum :
      ∑ P ∈ X_t.biUnion (fun w ↦ Finset.univ.filter fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet),
        f_t P ≤
      ∑ w ∈ X_t, ∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet), f_t P := by
    induction X_t using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert ha]
      have hun := Finset.sum_union_inter
        (s₁ := Finset.univ.filter fun P : SimpleDirPath D r t ↦ a ∈ P.vertSet)
        (s₂ := s.biUnion fun w ↦ Finset.univ.filter fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet)
        (f := f_t)
      have hint : 0 ≤ ∑ P ∈
          (Finset.univ.filter fun P : SimpleDirPath D r t ↦ a ∈ P.vertSet) ∩
            (s.biUnion fun w ↦ Finset.univ.filter fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet),
          f_t P := Finset.sum_nonneg fun P _ ↦ hf_nn P
      linarith
  have hd_le_sum_x : d ≤ ∑ w ∈ X_t, x w := by
    calc
      d ≤ ∑ P : SimpleDirPath D r t, f_t P := hflow
      _ = ∑ P ∈ Pos, f_t P := hsum_pos
      _ ≤ ∑ P ∈ X_t.biUnion
            (fun w ↦ Finset.univ.filter fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet), f_t P :=
        Finset.sum_le_sum_of_subset_of_nonneg hPos_sub fun P _ _ ↦ hf_nn P
      _ ≤ ∑ w ∈ X_t,
            ∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r t ↦ w ∈ P.vertSet), f_t P :=
        hbi_sum
      _ ≤ ∑ w ∈ X_t, x w := Finset.sum_le_sum fun w _ ↦ hcap w
  have hsum_x_le : ∑ w ∈ X_t, x w ≤ (X_t.card : ℝ) * τ := by
    calc
      ∑ w ∈ X_t, x w ≤ ∑ _w ∈ X_t, τ := Finset.sum_le_sum fun w hw ↦ by
        dsimp only [X_t] at hw
        have hw_notU : w ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
        have hnot_le : ¬ τ ≤ x w := fun hle ↦
          hw_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩)
        exact (not_le.mp hnot_le).le
      _ = (X_t.card : ℝ) * τ := by simp [nsmul_eq_mul]
  exact (div_le_iff₀ hτ).mpr (hd_le_sum_x.trans hsum_x_le)

end GeneralFlowFrontierLemma

section Section4DirectedSteinerTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Support `S = {v ∈ V | 0 < x v}` of an `LP-DST` solution `x` (`DST.tex:51`). -/
noncomputable def dstSupport (x : V → ℝ) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < x v

/-- Heavy capacity set `U = {v ∈ S | 1 / √n ≤ x v}` (`DST.tex:51`). -/
noncomputable def dstHeavySet (x : V → ℝ) : Finset V :=
  (dstSupport x).filter fun v ↦ 1 / Real.sqrt (Fintype.card V) ≤ x v

/-- Light positive capacity set `U' = S \ U = {v ∈ S | 0 < x v < 1 / √n}` (`DST.tex:85`). -/
noncomputable def dstLightSet (x : V → ℝ) : Finset V :=
  dstSupport x \ dstHeavySet x

/-- Cheap terminals `CH ⊆ K`: terminals reachable from `r` inside `D[U]` (`DST.tex:52`). -/
noncomputable def dstCheapTerminals (I : DSteinerTInstance V) (x : V → ℝ) : Finset V :=
  I.K.filter fun t ↦ Nonempty (SimpleDirPath (induceDigraph I.D (dstHeavySet x)) I.r t)

omit [DecidableEq V] in
theorem mem_dstCheapTerminals_iff {I : DSteinerTInstance V} {x : V → ℝ} {t : V} :
    t ∈ dstCheapTerminals I x ↔
      t ∈ I.K ∧ Nonempty (SimpleDirPath (induceDigraph I.D (dstHeavySet x)) I.r t) := by
  simp [dstCheapTerminals]

/-- Expensive terminals `EX = K \ CH` (`DST.tex:52`). -/
noncomputable def dstExpensiveTerminals (I : DSteinerTInstance V) (x : V → ℝ) : Finset V :=
  I.K \ dstCheapTerminals I x

/-- Frontier set `X_t ⊆ U'` for an expensive terminal `t`: vertices `w ∈ U'` from which `t` is
reachable inside `D[U ∪ {w}]` (`DST.tex:79, 86`). -/
noncomputable def dstFrontierSet (I : DSteinerTInstance V) (x : V → ℝ) (t : V) : Finset V :=
  (dstLightSet x).filter fun w ↦
    Nonempty (SimpleDirPath (induceDigraph I.D (insert w (dstHeavySet x))) w t)

theorem mem_dstFrontierSet_iff {I : DSteinerTInstance V} {x : V → ℝ} {t w : V} :
    w ∈ dstFrontierSet I x t ↔
      w ∈ dstLightSet x ∧
      Nonempty (SimpleDirPath (induceDigraph I.D (insert w (dstHeavySet x))) w t) := by
  classical
  simp [dstFrontierSet]

omit [DecidableEq V] in
private lemma dstHeavySet_eq_univ_filter (I : DSteinerTInstance V) (x : V → ℝ) :
    dstHeavySet x =
      Finset.univ.filter fun v ↦ 1 / Real.sqrt (Fintype.card V) ≤ x v := by
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨I.r⟩
  have hτ_pos : 0 < 1 / Real.sqrt (Fintype.card V) := by positivity
  ext v
  simp only [dstHeavySet, dstSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le hτ_pos h, h⟩⟩

/-- `LP-DST` lower bound (`Summary-Contribution.tex:30`, `DST.tex:51`): every feasible directed
Steiner tree `T_opt` induces a feasible fractional solution `(x, f)` of `LP-DST` with objective
value `∑ v, x v * c v = c(T_opt)`. -/
theorem dst_tree_induces_feasible_lp (I : DSteinerTInstance V)
    (T_opt : Digraph.OutSubtree I.D I.r) (hT : I.IsFeasible T_opt) :
    ∃ (x : V → ℝ) (f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ),
      IsFeasibleDSTLP I x f ∧ ∑ v : V, x v * I.c v = T_opt.weight I.c := by
  classical
  let x : V → ℝ := fun v ↦ if v ∈ T_opt.verts then 1 else 0
  have hex_path : ∀ t ∈ I.K, ∃ P : SimpleDirPath I.D I.r t, P.vertSet ⊆ T_opt.verts :=
    fun t ht ↦ exists_simpleDirPath_in_outSubtree T_opt (hT ht)
  let P_of : ∀ t ∈ I.K, SimpleDirPath I.D I.r t := fun t ht ↦ Classical.choose (hex_path t ht)
  let f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ := fun t P ↦
    if ht : t ∈ I.K then (if P = P_of t ht then 1 else 0) else 0
  refine ⟨x, f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    dsimp only [x]
    by_cases hv : v ∈ T_opt.verts <;> simp [hv]
  · intro t ht P
    dsimp only [f]
    rw [dite_eq_left ht]
    by_cases hP : P = P_of t ht <;> simp [hP]
  · intro t ht
    dsimp only [f]
    have hrew : ∀ P : SimpleDirPath I.D I.r t,
        (if h : t ∈ I.K then if P = P_of t h then (1 : ℝ) else 0 else 0) =
          if P = P_of t ht then 1 else 0 :=
      fun P ↦ dite_eq_left ht
    simp_rw [hrew]
    rw [Finset.sum_eq_single (P_of t ht)]
    · simp
    · intro P _ hne
      exact ite_eq_right hne
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · intro t ht v
    dsimp only [f]
    have hrew : ∀ P : SimpleDirPath I.D I.r t,
        (if h : t ∈ I.K then if P = P_of t h then (1 : ℝ) else 0 else 0) =
          if P = P_of t ht then 1 else 0 :=
      fun P ↦ dite_eq_left ht
    simp_rw [hrew]
    by_cases hvP : v ∈ (P_of t ht).vertSet
    · have hvT : v ∈ T_opt.verts := (Classical.choose_spec (hex_path t ht)) hvP
      have hx1 : x v = 1 := ite_eq_left hvT
      rw [hx1, Finset.sum_eq_single (P_of t ht)]
      · simp
      · intro P _ hne
        exact ite_eq_right hne
      · intro habs
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (P_of t ht), hvP⟩) habs
    · have h0 : (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath I.D I.r t ↦ v ∈ P.vertSet),
          if P = P_of t ht then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun hPP ↦ hvP ?_
        exact hPP ▸ (Finset.mem_filter.mp hP).2
      rw [h0]
      dsimp only [x]
      by_cases hvT : v ∈ T_opt.verts <;> simp [hvT]
  · rw [Digraph.OutSubtree.weight_eq_sum]
    dsimp only [x]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v ↦ v ∈ T_opt.verts) = T_opt.verts := by
      ext v
      simp
    rw [hfilt]

omit [DecidableEq V] in
private lemma sum_heavy_cost_le (I : DSteinerTInstance V) {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) :
    ∑ u ∈ dstHeavySet x, I.c u ≤
      Real.sqrt (Fintype.card V) * ∑ v : V, x v * I.c v := by
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨I.r⟩
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := by positivity
  calc
    ∑ u ∈ dstHeavySet x, I.c u
        ≤ ∑ u ∈ dstHeavySet x, Real.sqrt (Fintype.card V) * (x u * I.c u) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hge : 1 / Real.sqrt (Fintype.card V) ≤ x u := (Finset.mem_filter.mp hu).2
      have h1 : 1 ≤ Real.sqrt (Fintype.card V) * x u := by
        have hm := (div_le_iff₀ hsqrt_pos).mp hge
        linarith
      calc
        I.c u = 1 * I.c u := (one_mul _).symm
        _ ≤ (Real.sqrt (Fintype.card V) * x u) * I.c u :=
          mul_le_mul_of_nonneg_right h1 (I.c_nonneg u)
        _ = Real.sqrt (Fintype.card V) * (x u * I.c u) := by ring
    _ = Real.sqrt (Fintype.card V) * ∑ u ∈ dstHeavySet x, x u * I.c u := by
      rw [Finset.mul_sum]
    _ ≤ Real.sqrt (Fintype.card V) * ∑ v : V, x v * I.c v := by
      refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun v _ _ ↦ mul_nonneg (hx_nn v) (I.c_nonneg v)

/-- **Lemma 4.1 (`\label{clSpanning-Cheap-Terminals}`, `DST.tex:56-75`)**: for any feasible
solution `(x, f)` of `LP-DST` with objective bounded by `T_opt.weight I.c` (`T_opt` any out-subtree
rooted at `I.r`), there exists an out-tree `T_CH` rooted at `I.r` spanning `dstCheapTerminals I x`
with `c(T_CH) ≤ √n · c(T_opt)`. -/
theorem clSpanning_cheap_terminals (I : DSteinerTInstance V) {x : V → ℝ}
    {f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ} (hfeas : IsFeasibleDSTLP I x f)
    (T_opt : Digraph.OutSubtree I.D I.r)
    (hlp_le : ∑ v : V, x v * I.c v ≤ T_opt.weight I.c) :
    ∃ T_CH : Digraph.OutSubtree I.D I.r,
      dstCheapTerminals I x ⊆ T_CH.verts ∧
      T_CH.weight I.c ≤ Real.sqrt (Fintype.card V) * T_opt.weight I.c := by
  have hcard1 : (1 : ℝ) ≤ Fintype.card V := by
    have hp : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨I.r⟩
    exact_mod_cast hp
  have hsqrt1 : 1 ≤ Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hcard1
  rcases (dstCheapTerminals I x).eq_empty_or_nonempty with hCH_empty | hCH_ne
  · refine ⟨Digraph.OutSubtree.singleton I.D I.r, hCH_empty ▸ Finset.empty_subset _, ?_⟩
    have hr_le : I.c I.r ≤ T_opt.weight I.c :=
      Finset.single_le_sum (fun v _ ↦ I.c_nonneg v) T_opt.root_mem
    have hopt_nn : 0 ≤ T_opt.weight I.c := (I.c_nonneg I.r).trans hr_le
    simp only [Digraph.OutSubtree.weight_singleton]
    nlinarith
  · obtain ⟨t₀, ht₀CH⟩ := hCH_ne
    have ht₀K : t₀ ∈ I.K := (mem_dstCheapTerminals_iff.mp ht₀CH).1
    have hr_in_U : I.r ∈ dstHeavySet x := by
      rw [dstHeavySet_eq_univ_filter I x]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ I.r, ?_⟩
      have htot := hfeas.2.2.1 t₀ ht₀K
      have hcap := hfeas.2.2.2 t₀ ht₀K I.r
      have hall : Finset.univ.filter (fun P : SimpleDirPath I.D I.r t₀ ↦ I.r ∈ P.vertSet) =
          Finset.univ :=
        Finset.filter_eq_self.mpr fun P _ ↦ P.start_mem_vertSet
      rw [hall, htot] at hcap
      have hle1 : 1 / Real.sqrt (Fintype.card V) ≤ 1 :=
        div_le_one_of_le₀ hsqrt1 (by positivity)
      exact hle1.trans hcap
    let P_of : ∀ t : {t // t ∈ dstCheapTerminals I x},
        SimpleDirPath (induceDigraph I.D (dstHeavySet x)) I.r t.1 :=
      fun t ↦ Classical.choice (mem_dstCheapTerminals_iff.mp t.2).2
    let V_CH : Finset V :=
      (dstCheapTerminals I x).attach.biUnion fun t ↦
        ((P_of t).mono (induceDigraph_le I.D (dstHeavySet x))).vertSet
    have hr_mem : I.r ∈ V_CH :=
      Finset.mem_biUnion.mpr ⟨⟨t₀, ht₀CH⟩, Finset.mem_attach _ _,
        ((P_of ⟨t₀, ht₀CH⟩).mono (induceDigraph_le I.D (dstHeavySet x))).start_mem_vertSet⟩
    have hV_sub_U : V_CH ⊆ dstHeavySet x := by
      intro z hz
      obtain ⟨t, _, hzt⟩ := Finset.mem_biUnion.mp hz
      let P := P_of t
      have hz_l : z ∈ P.verts := List.mem_toFinset.mp hzt
      rcases hP : P.verts with _ | ⟨a, rest⟩
      · exact absurd hP P.ne_nil
      · rcases rest with _ | ⟨b, rest'⟩
        · have hh := P.head_eq
          simp only [hP, List.mem_singleton, List.head_cons] at hz_l hh
          exact (hz_l.trans hh) ▸ hr_in_U
        · have hch := P.isChain
          rw [hP] at hch hz_l
          have hall : ∀ (rl : List V) (p q : V),
              (p :: q :: rl).IsChain (induceDigraph I.D (dstHeavySet x)).Adj →
              ∀ w ∈ p :: q :: rl, w ∈ dstHeavySet x := by
            intro rl
            induction rl with
            | nil =>
              intro p q hc w hw
              obtain ⟨hpq, _⟩ := List.isChain_cons_cons.mp hc
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hpq.1
              · exact (List.mem_singleton.mp hw') ▸ hpq.2.1
            | cons r₂ rl' ih =>
              intro p q hc w hw
              obtain ⟨hpq, hrest⟩ := List.isChain_cons_cons.mp hc
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hpq.1
              · exact ih q r₂ hrest w hw'
          exact hall rest' a b hch z hz_l
    have hreach : ∀ z ∈ V_CH,
        Relation.ReflTransGen (fun a b ↦ a ∈ V_CH ∧ b ∈ V_CH ∧ I.D.Adj a b) I.r z := by
      intro z hz
      obtain ⟨t, _, hzt⟩ := Finset.mem_biUnion.mp hz
      let P' := (P_of t).mono (induceDigraph_le I.D (dstHeavySet x))
      have hsub : P'.vertSet ⊆ V_CH :=
        Finset.subset_biUnion_of_mem
          (fun s : {t // t ∈ dstCheapTerminals I x} ↦
            ((P_of s).mono (induceDigraph_le I.D (dstHeavySet x))).vertSet)
          (Finset.mem_attach _ t)
      have hrtg := P'.reflTransGen_in_vertSet z hzt
      have hmono : ∀ {a b : V},
          Relation.ReflTransGen (fun u v ↦ u ∈ P'.vertSet ∧ v ∈ P'.vertSet ∧ I.D.Adj u v) a b →
          Relation.ReflTransGen (fun u v ↦ u ∈ V_CH ∧ v ∈ V_CH ∧ I.D.Adj u v) a b := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail ⟨hsub hbc.1, hsub hbc.2.1, hbc.2.2⟩
      exact hmono hrtg
    obtain ⟨T_CH, hT_verts, _⟩ := Digraph.exists_spanning_outSubtree le_rfl hr_mem hreach
    refine ⟨T_CH, ?_, ?_⟩
    · rw [hT_verts]
      intro t ht
      exact Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _,
        ((P_of ⟨t, ht⟩).mono (induceDigraph_le I.D (dstHeavySet x))).end_mem_vertSet⟩
    · calc
        T_CH.weight I.c = ∑ z ∈ V_CH, I.c z := by rw [Digraph.OutSubtree.weight_eq_sum, hT_verts]
        _ ≤ ∑ u ∈ dstHeavySet x, I.c u :=
          Finset.sum_le_sum_of_subset_of_nonneg hV_sub_U fun z _ _ ↦ I.c_nonneg z
        _ ≤ Real.sqrt (Fintype.card V) * ∑ v : V, x v * I.c v :=
          sum_heavy_cost_le I (fun v ↦ (hfeas.1 v).1)
        _ ≤ Real.sqrt (Fintype.card V) * T_opt.weight I.c :=
          mul_le_mul_of_nonneg_left hlp_le (by positivity)

/-- **Claim 4.1 (`\label{clBound-X-t}`, `DST.tex:92-108`)**: for any feasible `LP-DST` solution
`(x, f)` and every expensive terminal `t ∈ dstExpensiveTerminals I x`,
`√n ≤ (dstFrontierSet I x t).card`. -/
theorem clBound_X_t (I : DSteinerTInstance V) {x : V → ℝ}
    {f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ} (hfeas : IsFeasibleDSTLP I x f)
    {t : V} (ht : t ∈ dstExpensiveTerminals I x) :
    Real.sqrt (Fintype.card V) ≤ ((dstFrontierSet I x t).card : ℝ) := by
  classical
  obtain ⟨htK, ht_notCH⟩ := Finset.mem_sdiff.mp ht
  have hnotU : ¬ Nonempty (SimpleDirPath (induceDigraph I.D (dstHeavySet x)) I.r t) :=
    fun h ↦ ht_notCH (mem_dstCheapTerminals_iff.mpr ⟨htK, h⟩)
  have hU_eq := dstHeavySet_eq_univ_filter I x
  rw [hU_eq] at hnotU
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨I.r⟩
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := by positivity
  have hτ_pos : 0 < 1 / Real.sqrt (Fintype.card V) := by positivity
  have hbound := card_frontier_ge_of_flow hτ_pos
    (fun P ↦ (hfeas.2.1 t htK P).1)
    (hfeas.2.2.1 t htK).symm.le
    (hfeas.2.2.2 t htK)
    hnotU
  have hdiv_eq : (1 : ℝ) / (1 / Real.sqrt (Fintype.card V)) = Real.sqrt (Fintype.card V) :=
    one_div_one_div _
  rw [hdiv_eq] at hbound
  have hXt_eq :
      ((Finset.univ.filter fun v ↦ 0 < x v) \
        (Finset.univ.filter fun v ↦ 1 / Real.sqrt (Fintype.card V) ≤ x v)).filter
          (fun w ↦ Nonempty (SimpleDirPath
            (induceDigraph I.D
              (insert w (Finset.univ.filter fun v ↦ 1 / Real.sqrt (Fintype.card V) ≤ x v)))
            w t)) =
      dstFrontierSet I x t := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_dstFrontierSet_iff, dstLightSet, dstSupport, ← hU_eq]
  dsimp only at hbound
  rwa [hXt_eq] at hbound

private lemma dst_hitting_set_card_le (I : DSteinerTInstance V) {x : V → ℝ}
    {f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ} (hfeas : IsFeasibleDSTLP I x f) :
    let EX := dstExpensiveTerminals I x
    let U_all := EX.biUnion (dstFrontierSet I x)
    let X' := Hypergraph.greedyHittingSet U_all EX (dstFrontierSet I x)
    (X'.card : ℝ) ≤ Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) := by
  intro EX U_all X'
  let n := Fintype.card V
  change (X'.card : ℝ) ≤ Real.sqrt n * Real.log n
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨I.r⟩
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  rcases EX.eq_empty_or_nonempty with hEX_empty | hEX_ne
  · have hle0 : X'.card ≤ 0 := by
      have h := Hypergraph.card_greedyHittingSet_le_card U_all EX (dstFrontierSet I x)
      simp only [X', hEX_empty, Finset.card_empty] at h ⊢
      exact h
    have h0 : X'.card = 0 := Nat.eq_zero_of_le_zero hle0
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hn1_r)
  · obtain ⟨t₀, ht₀EX⟩ := hEX_ne
    have ht₀K : t₀ ∈ I.K := (Finset.mem_sdiff.mp ht₀EX).1
    have hsqrt1 : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hn1_r
    have hr_in_U : I.r ∈ dstHeavySet x := by
      rw [dstHeavySet_eq_univ_filter I x]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ I.r, ?_⟩
      have htot := hfeas.2.2.1 t₀ ht₀K
      have hcap := hfeas.2.2.2 t₀ ht₀K I.r
      have hall : Finset.univ.filter (fun P : SimpleDirPath I.D I.r t₀ ↦ I.r ∈ P.vertSet) =
          Finset.univ :=
        Finset.filter_eq_self.mpr fun P _ ↦ P.start_mem_vertSet
      rw [hall, htot] at hcap
      exact (div_le_one_of_le₀ hsqrt1 (by positivity)).trans hcap
    have hU_all_sub : U_all ⊆ Finset.univ.erase I.r := by
      intro w hw
      obtain ⟨t, _, hwt⟩ := Finset.mem_biUnion.mp hw
      have hw_notU : w ∉ dstHeavySet x :=
        (Finset.mem_sdiff.mp (mem_dstFrontierSet_iff.mp hwt).1).2
      exact Finset.mem_erase.mpr ⟨fun hwr ↦ hw_notU (hwr ▸ hr_in_U), Finset.mem_univ w⟩
    have hEX_sub : EX ⊆ Finset.univ.erase I.r := by
      intro t ht
      obtain ⟨htK, ht_notCH⟩ := Finset.mem_sdiff.mp ht
      refine Finset.mem_erase.mpr ⟨fun htr ↦ ht_notCH ?_, Finset.mem_univ t⟩
      subst t
      exact mem_dstCheapTerminals_iff.mpr
        ⟨htK, ⟨SimpleDirPath.refl (induceDigraph I.D (dstHeavySet x)) I.r⟩⟩
    have hU_card_le : U_all.card ≤ n - 1 := by
      have hle := Finset.card_le_card hU_all_sub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ I.r), Finset.card_univ] at hle
    have hEX_card_le : EX.card ≤ n - 1 := by
      have hle := Finset.card_le_card hEX_sub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ I.r), Finset.card_univ] at hle
    have hn_ge3 : 3 ≤ n := by
      have hXt₀_ge : Real.sqrt n ≤ ((dstFrontierSet I x t₀).card : ℝ) :=
        clBound_X_t I hfeas ht₀EX
      have hXt₀_pos : 1 ≤ (dstFrontierSet I x t₀).card := by
        have h1 : (1 : ℝ) ≤ (dstFrontierSet I x t₀).card := hsqrt1.trans hXt₀_ge
        exact_mod_cast h1
      obtain ⟨w₀, hw₀_mem⟩ := Finset.card_pos.mp hXt₀_pos
      have hw₀_Uall : w₀ ∈ U_all := Finset.mem_biUnion.mpr ⟨t₀, ht₀EX, hw₀_mem⟩
      have hn_ge2 : 2 ≤ n := by
        have h1 : 1 ≤ U_all.card := Finset.card_pos.mpr ⟨w₀, hw₀_Uall⟩
        omega
      by_contra hlt3
      have hn2 : n = 2 := by omega
      have herase_card : (Finset.univ.erase I.r).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ I.r), Finset.card_univ]
        change n - 1 = 1
        omega
      obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp herase_card
      have ht₀_eq : t₀ = u₀ := Finset.mem_singleton.mp (hu₀_eq ▸ hEX_sub ht₀EX)
      have hw₀_eq : w₀ = u₀ := Finset.mem_singleton.mp (hu₀_eq ▸ hU_all_sub hw₀_Uall)
      have hw₀_t₀ : w₀ = t₀ := hw₀_eq.trans ht₀_eq.symm
      have ht₀_in_U : t₀ ∈ dstHeavySet x := by
        rw [dstHeavySet_eq_univ_filter I x]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ?_⟩
        have htot := hfeas.2.2.1 t₀ ht₀K
        have hcap := hfeas.2.2.2 t₀ ht₀K t₀
        have hall : Finset.univ.filter (fun P : SimpleDirPath I.D I.r t₀ ↦ t₀ ∈ P.vertSet) =
            Finset.univ :=
          Finset.filter_eq_self.mpr fun P _ ↦ P.end_mem_vertSet
        rw [hall, htot] at hcap
        exact (div_le_one_of_le₀ hsqrt1 (by positivity)).trans hcap
      have hw₀_notU : w₀ ∉ dstHeavySet x :=
        (Finset.mem_sdiff.mp (mem_dstFrontierSet_iff.mp hw₀_mem).1).2
      exact hw₀_notU (hw₀_t₀ ▸ ht₀_in_U)
    have hlog_ge1 : 1 < Real.log n := by
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn_ge3
      have hexp3 : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three h3
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp3
    have hcard_inter : ∀ t ∈ EX,
        Real.sqrt n ≤ ((dstFrontierSet I x t ∩ U_all).card : ℝ) := by
      intro t ht
      have hsub : dstFrontierSet I x t ⊆ U_all :=
        Finset.subset_biUnion_of_mem (dstFrontierSet I x) ht
      rw [Finset.inter_eq_left.mpr hsub]
      exact clBound_X_t I hfeas ht
    by_cases hEX_le1 : EX.card ≤ 1
    · have hX'_le1 : X'.card ≤ 1 :=
        (Hypergraph.card_greedyHittingSet_le_card U_all EX (dstFrontierSet I x)).trans hEX_le1
      have hX'_r : (X'.card : ℝ) ≤ 1 := by exact_mod_cast hX'_le1
      nlinarith
    · have hEX_ge2 : 2 ≤ EX.card := by omega
      by_cases hn3 : n = 3
      · -- At `n = 3`, every `t ∈ EX` has `|X_t| ≥ ⌈√3⌉ = 2`, while `U_all.card ≤ 2`
        -- and `EX.card = 2`.
        have hcard2 : ∀ t ∈ EX, (2 : ℝ) ≤ ((dstFrontierSet I x t ∩ U_all).card : ℝ) := by
          intro t ht
          have hge := hcard_inter t ht
          rw [hn3] at hge
          simp only [Nat.cast_ofNat] at hge
          have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          have hgt1_nat : 1 < (dstFrontierSet I x t ∩ U_all).card := by
            by_contra hle1
            have hle1_r : ((dstFrontierSet I x t ∩ U_all).card : ℝ) ≤ 1 := by
              exact_mod_cast Nat.le_of_not_lt hle1
            linarith
          have hge2_nat : 2 ≤ (dstFrontierSet I x t ∩ U_all).card := by omega
          exact_mod_cast hge2_nat
        have h1step :=
          Hypergraph.card_greedyHittingSet_le_add_one ⟨t₀, ht₀EX⟩ (by norm_num : (0 : ℝ) < 2) hcard2
        have hU2 : (U_all.card : ℝ) ≤ 2 := by
          have : U_all.card ≤ 2 := by omega
          exact_mod_cast this
        have hEX2 : EX.card = 2 := by omega
        have hlog2 := Real.log_two_lt_d9
        have hX'_lt2 : (X'.card : ℝ) < 2 := by
          dsimp only [X']
          rw [hEX2] at h1step
          simp only [Nat.cast_ofNat] at h1step
          have hdiv_le1 : (U_all.card : ℝ) / 2 ≤ 1 := by linarith
          have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_two_gt_d9.le.trans' (by norm_num))
          nlinarith
        have hX'_nat_lt2 : X'.card < 2 := by exact_mod_cast hX'_lt2
        have hX'_le1 : (X'.card : ℝ) ≤ 1 := by
          have : X'.card ≤ 1 := by omega
          exact_mod_cast this
        nlinarith
      · have hn_ge4 : 4 ≤ n := by omega
        have h2step := Hypergraph.card_greedyHittingSet_le_log_div_two_add_two
          hEX_ge2 (by positivity : (0 : ℝ) < Real.sqrt n) hcard_inter
        have hU_r : (U_all.card : ℝ) ≤ (n : ℝ) - 1 := by
          have : U_all.card + 1 ≤ n := by omega
          have hr : (U_all.card : ℝ) + 1 ≤ n := by exact_mod_cast this
          linarith
        have hEX_r : (EX.card : ℝ) ≤ (n : ℝ) - 1 := by
          have : EX.card + 1 ≤ n := by omega
          have hr : (EX.card : ℝ) + 1 ≤ n := by exact_mod_cast this
          linarith
        have hlog2_gt := Real.log_two_gt_d9
        have hlog2_lt := Real.log_two_lt_d9
        by_cases hn_ge9 : 9 ≤ n
        · have hn9_r : (9 : ℝ) ≤ n := by exact_mod_cast hn_ge9
          have hsqrt_ge3 : 3 ≤ Real.sqrt n :=
            Real.le_sqrt_of_sq_le (by linarith)
          have hU_le_n : (U_all.card : ℝ) ≤ n := by linarith
          have hEX_le_n : (EX.card : ℝ) ≤ n := by linarith
          have hex_div_pos : 0 < (EX.card : ℝ) / 2 := by
            have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
            linarith
          have hlog_le : Real.log ((EX.card : ℝ) / 2) ≤ Real.log ((n : ℝ) / 2) :=
            Real.log_le_log hex_div_pos (by linarith)
          have hlog_div_nn : 0 ≤ Real.log ((EX.card : ℝ) / 2) := by
            have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
            exact Real.log_nonneg (by linarith)
          have hdiv_le : (U_all.card : ℝ) / Real.sqrt n ≤ Real.sqrt n := by
            rw [div_le_iff₀ (by positivity)]
            rw [Real.mul_self_sqrt (by positivity)]
            exact hU_le_n
          have hlog_split : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
            Real.log_div (by positivity) (by norm_num)
          have hprod :
              (U_all.card : ℝ) / Real.sqrt n * Real.log ((EX.card : ℝ) / 2) ≤
                Real.sqrt n * (Real.log n - Real.log 2) := by
            calc
              (U_all.card : ℝ) / Real.sqrt n * Real.log ((EX.card : ℝ) / 2)
                  ≤ Real.sqrt n * Real.log ((EX.card : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hdiv_le hlog_div_nn
              _ ≤ Real.sqrt n * Real.log ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
              _ = Real.sqrt n * (Real.log n - Real.log 2) := by rw [hlog_split]
          dsimp only [X']
          nlinarith
        · -- Finite check for `n ∈ {4, 5, 6, 7, 8}` using integer floor of `X'.card`!
          have hn_le8 : n ≤ 8 := by omega
          have hex_div_pos : 0 < (EX.card : ℝ) / 2 := by
            have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
            linarith
          have hlog_div_nn : 0 ≤ Real.log ((EX.card : ℝ) / 2) := by
            have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
            exact Real.log_nonneg (by linarith)
          have hlog_ex_le : Real.log ((EX.card : ℝ) / 2) ≤ Real.log (((n : ℝ) - 1) / 2) :=
            Real.log_le_log hex_div_pos (by linarith)
          have hbound_n :
              (X'.card : ℝ) ≤ ((n : ℝ) - 1) / Real.sqrt n * Real.log (((n : ℝ) - 1) / 2) + 2 := by
            have hn_ge4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
            dsimp only [X']
            calc
              ((Hypergraph.greedyHittingSet U_all EX (dstFrontierSet I x)).card : ℝ)
                  ≤ (U_all.card : ℝ) / Real.sqrt n * Real.log ((EX.card : ℝ) / 2) + 2 := h2step
              _ ≤ ((n : ℝ) - 1) / Real.sqrt n * Real.log ((EX.card : ℝ) / 2) + 2 := by
                have hd : (U_all.card : ℝ) / Real.sqrt n ≤ ((n : ℝ) - 1) / Real.sqrt n :=
                  div_le_div_of_nonneg_right hU_r (Real.sqrt_nonneg _)
                linarith [mul_le_mul_of_nonneg_right hd hlog_div_nn]
              _ ≤ ((n : ℝ) - 1) / Real.sqrt n * Real.log (((n : ℝ) - 1) / 2) + 2 := by
                have hdiv_nn : 0 ≤ ((n : ℝ) - 1) / Real.sqrt n :=
                  div_nonneg (by linarith) (Real.sqrt_nonneg n)
                have hm := mul_le_mul_of_nonneg_left hlog_ex_le hdiv_nn
                linarith
          have hlog4 : Real.log 4 = 2 * Real.log 2 := by
            have h4 : (4 : ℝ) = 2 * 2 := by norm_num
            rw [h4, Real.log_mul (by norm_num) (by norm_num)]
            ring
          interval_cases n
          · -- `n = 4`
            simp only [Nat.cast_ofNat] at hbound_n ⊢
            have hsqrt4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have hlog32 : Real.log ((4 - 1) / 2) ≤ 1 / 2 := by
              have h := Real.log_le_sub_one_of_pos (x := 3 / 2) (by norm_num)
              norm_num at h ⊢
              exact h
            rw [hsqrt4] at hbound_n ⊢
            have hlt3 : (X'.card : ℝ) < 3 := by linarith
            have hnat : X'.card < 3 := by exact_mod_cast hlt3
            have hle2 : (X'.card : ℝ) ≤ 2 := by
              have : X'.card ≤ 2 := by omega
              exact_mod_cast this
            linarith
          · -- `n = 5`
            simp only [Nat.cast_ofNat] at hbound_n ⊢
            have hsqrt5_ge : (2.2 : ℝ) ≤ Real.sqrt 5 :=
              Real.le_sqrt_of_sq_le (by norm_num)
            have h42 : ((5 : ℝ) - 1) / 2 = 2 := by norm_num
            rw [h42] at hbound_n
            have hdiv5 : ((5 : ℝ) - 1) / Real.sqrt 5 ≤ 4 / 2.2 :=
              (div_le_iff₀ (by positivity)).mpr (by linarith)
            have hlt4 : (X'.card : ℝ) < 4 := by nlinarith
            have hnat : X'.card < 4 := by exact_mod_cast hlt4
            have hle3 : (X'.card : ℝ) ≤ 3 := by
              have : X'.card ≤ 3 := by omega
              exact_mod_cast this
            have hlog5 : Real.log 4 ≤ Real.log 5 :=
              Real.log_le_log (by norm_num) (by norm_num)
            nlinarith
          · -- `n = 6`
            simp only [Nat.cast_ofNat] at hbound_n ⊢
            have hsqrt6_ge : (2.4 : ℝ) ≤ Real.sqrt 6 :=
              Real.le_sqrt_of_sq_le (by norm_num)
            have hlog52 : Real.log (((6 : ℝ) - 1) / 2) ≤ 1 / 4 + Real.log 2 := by
              have hrew : ((6 : ℝ) - 1) / 2 = (5 / 4) * 2 := by norm_num
              rw [hrew, Real.log_mul (by norm_num) (by norm_num)]
              linarith [Real.log_le_sub_one_of_pos (x := 5 / 4) (by norm_num)]
            have hdiv6 : ((6 : ℝ) - 1) / Real.sqrt 6 ≤ 5 / 2.4 :=
              (div_le_iff₀ (by positivity)).mpr (by linarith)
            have hnn_log52 : 0 ≤ Real.log (((6 : ℝ) - 1) / 2) :=
              Real.log_nonneg (by norm_num)
            have hlt4 : (X'.card : ℝ) < 4 := by nlinarith
            have hnat : X'.card < 4 := by exact_mod_cast hlt4
            have hle3 : (X'.card : ℝ) ≤ 3 := by
              have : X'.card ≤ 3 := by omega
              exact_mod_cast this
            have hlog6 : Real.log 4 ≤ Real.log 6 :=
              Real.log_le_log (by norm_num) (by norm_num)
            nlinarith
          · -- `n = 7`
            simp only [Nat.cast_ofNat] at hbound_n ⊢
            have hsqrt7_ge : (2.6 : ℝ) ≤ Real.sqrt 7 :=
              Real.le_sqrt_of_sq_le (by norm_num)
            have hlog62 : Real.log (((7 : ℝ) - 1) / 2) ≤ 1 / 2 + Real.log 2 := by
              have hrew : ((7 : ℝ) - 1) / 2 = (3 / 2) * 2 := by norm_num
              rw [hrew, Real.log_mul (by norm_num) (by norm_num)]
              linarith [Real.log_le_sub_one_of_pos (x := 3 / 2) (by norm_num)]
            have hdiv7 : ((7 : ℝ) - 1) / Real.sqrt 7 ≤ 6 / 2.6 :=
              (div_le_iff₀ (by positivity)).mpr (by linarith)
            have hnn_log62 : 0 ≤ Real.log (((7 : ℝ) - 1) / 2) :=
              Real.log_nonneg (by norm_num)
            have hlt5 : (X'.card : ℝ) < 5 := by nlinarith
            have hnat : X'.card < 5 := by exact_mod_cast hlt5
            have hle4 : (X'.card : ℝ) ≤ 4 := by
              have : X'.card ≤ 4 := by omega
              exact_mod_cast this
            have hlog7 : 3 / 7 + Real.log 4 ≤ Real.log 7 := by
              have hrew : (7 : ℝ) = (7 / 4) * 4 := by norm_num
              rw [hrew, Real.log_mul (by norm_num) (by norm_num)]
              have hinv : Real.log (4 / 7) = -Real.log (7 / 4) := by
                rw [show (4 : ℝ) / 7 = (7 / 4)⁻¹ by norm_num, Real.log_inv]
              have h47 := Real.log_le_sub_one_of_pos (x := 4 / 7) (by norm_num)
              linarith
            nlinarith
          · -- `n = 8`
            simp only [Nat.cast_ofNat] at hbound_n ⊢
            have hsqrt8_ge : (2.8 : ℝ) ≤ Real.sqrt 8 :=
              Real.le_sqrt_of_sq_le (by norm_num)
            have hlog72 : Real.log (((8 : ℝ) - 1) / 2) ≤ 3 / 4 + Real.log 2 := by
              have hrew : ((8 : ℝ) - 1) / 2 = (7 / 4) * 2 := by norm_num
              rw [hrew, Real.log_mul (by norm_num) (by norm_num)]
              linarith [Real.log_le_sub_one_of_pos (x := 7 / 4) (by norm_num)]
            have hdiv8 : ((8 : ℝ) - 1) / Real.sqrt 8 ≤ 7 / 2.8 :=
              (div_le_iff₀ (by positivity)).mpr (by linarith)
            have hnn_log72 : 0 ≤ Real.log (((8 : ℝ) - 1) / 2) :=
              Real.log_nonneg (by norm_num)
            have hlt6 : (X'.card : ℝ) < 6 := by nlinarith
            have hnat : X'.card < 6 := by exact_mod_cast hlt6
            have hle5 : (X'.card : ℝ) ≤ 5 := by
              have : X'.card ≤ 5 := by omega
              exact_mod_cast this
            have hlog8 : Real.log 8 = 3 * Real.log 2 := by
              have h8 : (8 : ℝ) = 4 * 2 := by norm_num
              rw [h8, Real.log_mul (by norm_num) (by norm_num), hlog4]
              ring
            nlinarith

/-- **Lemma 4.2 (`\label{clSpanning-Expensive-Terminals}`, `DST.tex:81-169`)**: for `2 ≤ |V|`,
`ε > 0`, any feasible `LP-DST` solution `(x, f)` with objective bounded by `T_opt.weight I.c`, and
root-distance bound `IsBoundedRootDist I.D I.c I.r ((1 + ε) * T_opt.weight I.c)`, there exist a
hitting set `X'` of size `≤ √n ln n` and an out-tree `T_EX` rooted at `I.r` spanning
`dstExpensiveTerminals I x` with `c(T_EX) ≤ 2 (1 + ε) √n ln n · c(T_opt)`. -/
theorem clSpanning_expensive_terminals (I : DSteinerTInstance V) (hcard2 : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) {x : V → ℝ} {f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ}
    (hfeas : IsFeasibleDSTLP I x f) (T_opt : Digraph.OutSubtree I.D I.r)
    (hlp_le : ∑ v : V, x v * I.c v ≤ T_opt.weight I.c)
    (hdist : IsBoundedRootDist I.D I.c I.r ((1 + ε) * T_opt.weight I.c)) :
    ∃ (X' : Finset V) (T_EX : Digraph.OutSubtree I.D I.r),
      (X'.card : ℝ) ≤ Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) ∧
      dstExpensiveTerminals I x ⊆ T_EX.verts ∧
      T_EX.weight I.c ≤
        2 * (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
          T_opt.weight I.c := by
  let EX := dstExpensiveTerminals I x
  let U := dstHeavySet x
  let U_all := EX.biUnion (dstFrontierSet I x)
  let X' := Hypergraph.greedyHittingSet U_all EX (dstFrontierSet I x)
  have hX'_card : (X'.card : ℝ) ≤ Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) :=
    dst_hitting_set_card_le I hfeas
  have hr_le_opt : I.c I.r ≤ T_opt.weight I.c :=
    Finset.single_le_sum (fun v _ ↦ I.c_nonneg v) T_opt.root_mem
  have hopt_nn : 0 ≤ T_opt.weight I.c := (I.c_nonneg I.r).trans hr_le_opt
  have hn2_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
  have hsqrt1 : 1 ≤ Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (Fintype.card V) :=
    Real.log_le_log (by norm_num) hn2_r
  have hlog2_gt := Real.log_two_gt_d9
  rcases EX.eq_empty_or_nonempty with hEX_empty | hEX_ne
  · refine ⟨X', Digraph.OutSubtree.singleton I.D I.r, hX'_card, ?_, ?_⟩
    · change EX ⊆ _
      rw [hEX_empty]
      exact Finset.empty_subset _
    · simp only [Digraph.OutSubtree.weight_singleton]
      have hfactor_ge1 : 1 ≤
        2 * (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) := by
        nlinarith
      calc
        I.c I.r ≤ 1 * T_opt.weight I.c := by linarith
        _ ≤ (2 * (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V)) *
              T_opt.weight I.c :=
          mul_le_mul_of_nonneg_right hfactor_ge1 hopt_nn
  · -- When `EX.Nonempty`, `3 ≤ Fintype.card V` (`ln n > 1`) and `X'` hits every `X_t` (`t ∈ EX`).
    have hhit_mem : ∀ s ∈ EX, (dstFrontierSet I x s ∩ U_all).Nonempty := by
      intro s hs
      have hge := clBound_X_t I hfeas hs
      have hp : (0 : ℝ) < (dstFrontierSet I x s).card := lt_of_lt_of_le (by positivity) hge
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by exact_mod_cast hp)
      exact ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_biUnion.mpr ⟨s, hs, hw⟩⟩⟩
    have hn_ge3 : 3 ≤ Fintype.card V := by
      by_contra hlt3
      have hn2 : Fintype.card V = 2 := by omega
      have h0 : Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) < 1 := by
        rw [hn2]
        simp only [Nat.cast_ofNat]
        have hsq2 : Real.sqrt 2 ≤ 1.4143 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have hlg2 := Real.log_two_lt_d9
        nlinarith [Real.sqrt_nonneg 2]
      obtain ⟨t₀, ht₀⟩ := hEX_ne
      obtain ⟨z, hz⟩ := (Hypergraph.isHittingSetOn_iff.mp
        (Hypergraph.isHittingSetOn_greedyHittingSet hhit_mem)).2 t₀ ht₀
      have hX'_ge1 : 1 ≤ X'.card := Finset.card_pos.mpr ⟨z, (Finset.mem_inter.mp hz).2⟩
      have hX'_ge1_r : (1 : ℝ) ≤ X'.card := by exact_mod_cast hX'_ge1
      linarith
    have hlog_gt1 : 1 < Real.log (Fintype.card V) := by
      have h3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn_ge3
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr
        (lt_of_lt_of_le Real.exp_one_lt_three h3)
    have hhit_all : ∀ t ∈ EX, ∃ w ∈ X',
        Nonempty (SimpleDirPath (induceDigraph I.D (insert w U)) w t) := by
      intro t ht
      obtain ⟨w, hw⟩ := (Hypergraph.isHittingSetOn_iff.mp
        (Hypergraph.isHittingSetOn_greedyHittingSet hhit_mem)).2 t ht
      obtain ⟨hwXt, hwX'⟩ := Finset.mem_inter.mp hw
      exact ⟨w, hwX', (mem_dstFrontierSet_iff.mp hwXt).2⟩
    obtain ⟨t₀, ht₀⟩ := hEX_ne
    obtain ⟨w₀, hw₀X', _⟩ := hhit_all t₀ ht₀
    have hX'_ne : X'.Nonempty := ⟨w₀, hw₀X'⟩
    obtain ⟨T_EX, hT_sub, hT_wt, _⟩ :=
      exists_outSubtree_of_paths_and_local I.c_nonneg hdist X' U EX hhit_all
    refine ⟨X', T_EX, hX'_card, hT_sub, ?_⟩
    have hwt1 := hT_wt hX'_ne
    have hU_wt : ∑ u ∈ U, I.c u ≤ Real.sqrt (Fintype.card V) * T_opt.weight I.c :=
      (sum_heavy_cost_le I (fun v ↦ (hfeas.1 v).1)).trans
        (mul_le_mul_of_nonneg_left hlp_le (Real.sqrt_nonneg _))
    have hF_nn : 0 ≤ (1 + ε) * T_opt.weight I.c := by positivity
    have hterm1 :
        (X'.card : ℝ) * ((1 + ε) * T_opt.weight I.c) ≤
          (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) * T_opt.weight I.c := by
      have hm := mul_le_mul_of_nonneg_right hX'_card hF_nn
      linarith
    have hterm2 :
        Real.sqrt (Fintype.card V) * T_opt.weight I.c ≤
          (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) * T_opt.weight I.c := by
      have hge1 : 1 ≤ (1 + ε) * Real.log (Fintype.card V) := by nlinarith
      have hprod_nn : 0 ≤ Real.sqrt (Fintype.card V) * T_opt.weight I.c := by positivity
      calc
        Real.sqrt (Fintype.card V) * T_opt.weight I.c
            = 1 * (Real.sqrt (Fintype.card V) * T_opt.weight I.c) := (one_mul _).symm
        _ ≤ ((1 + ε) * Real.log (Fintype.card V)) *
              (Real.sqrt (Fintype.card V) * T_opt.weight I.c) :=
          mul_le_mul_of_nonneg_right hge1 hprod_nn
        _ = (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
              T_opt.weight I.c := by ring
    linarith

/-- Boundary counterexample at `|V| = 1` (`ln 1 = 0`) to the literal `2(1+ε)√n ln n · c(T*)` bound
of Lemma 4.2 (`DST.tex:82`): on `Fin 1` with `c 0 = 1`, `K = {0}`, and `ε = 1`, every out-tree `T`
rooted at `0` has `c(T) = 1`, whereas `2(1+ε)√1 ln 1 · c(T*) = 0`. -/
theorem not_clSpanning_expensive_at_card_one :
    let I : DSteinerTInstance (Fin 1) := {
      D := ⊥
      c := fun _ ↦ 1
      c_nonneg := fun _ ↦ by norm_num
      r := 0
      K := {0}
    }
    let T_opt : Digraph.OutSubtree I.D I.r := Digraph.OutSubtree.singleton I.D I.r
    I.IsFeasible T_opt ∧
    IsBoundedRootDist I.D I.c I.r ((1 + 1) * T_opt.weight I.c) ∧
    ¬ ∃ T_EX : Digraph.OutSubtree I.D I.r,
      T_EX.weight I.c ≤
        2 * (1 + 1) * Real.sqrt (Fintype.card (Fin 1)) * Real.log (Fintype.card (Fin 1)) *
          T_opt.weight I.c := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simpa using hx
  · intro v
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst v
    refine ⟨SimpleDirPath.refl _ 0, ?_⟩
    simp
  · rintro ⟨T_EX, hle⟩
    have hr_le : (1 : ℝ) ≤ ∑ _v ∈ T_EX.verts, (1 : ℝ) :=
      Finset.single_le_sum (f := fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ _ ↦ by norm_num) T_EX.root_mem
    change T_EX.weight (fun _ ↦ (1 : ℝ)) ≤ _ at hle
    rw [Digraph.OutSubtree.weight_eq_sum] at hle
    simp only [Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero, zero_mul] at hle
    linarith

/-- **Theorem 3.1 (`\label{thDSteinerTree}`, `Summary-Contribution.tex:10-12`, `DST.tex:174-176`)**:
for any `2 ≤ |V|`, `ε > 0`, feasible `LP-DST` solution `(x, f)` of cost `≤ c(T_opt)` (`T_opt` any
feasible `DSteinerT` solution), and root-distance bound `(1 + ε) * c(T_opt)`, merging `T^{CH}`
and `T^{EX}` yields a feasible directed Steiner tree `T` spanning `I.K` of cost
`c(T) ≤ 4 * (1 + ε) * √n * ln n * c(T_opt)` (and `≤ 3 * (1 + ε) * √n * ln n * c(T_opt)` whenever
`3 ≤ |V|`). -/
theorem thDSteinerTree (I : DSteinerTInstance V) (hcard2 : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) {x : V → ℝ} {f : ∀ t : V, SimpleDirPath I.D I.r t → ℝ}
    (hfeas : IsFeasibleDSTLP I x f) (T_opt : Digraph.OutSubtree I.D I.r)
    (hlp_le : ∑ v : V, x v * I.c v ≤ T_opt.weight I.c)
    (hdist : IsBoundedRootDist I.D I.c I.r ((1 + ε) * T_opt.weight I.c)) :
    ∃ T : Digraph.OutSubtree I.D I.r,
      I.IsFeasible T ∧
      T.weight I.c ≤
        4 * (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
          T_opt.weight I.c ∧
      (3 ≤ Fintype.card V →
        T.weight I.c ≤
          3 * (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
            T_opt.weight I.c) := by
  obtain ⟨T_CH, hCH_sub, hCH_wt⟩ := clSpanning_cheap_terminals I hfeas T_opt hlp_le
  obtain ⟨_, T_EX, _, hEX_sub, hEX_wt⟩ :=
    clSpanning_expensive_terminals I hcard2 hε hfeas T_opt hlp_le hdist
  obtain ⟨T, hT_verts, hT_wt⟩ := merge_outSubtrees T_CH T_EX I.c_nonneg
  have hK_sub : I.K ⊆ T.verts := by
    rw [hT_verts]
    intro t ht
    by_cases htCH : t ∈ dstCheapTerminals I x
    · exact Finset.mem_union_left _ (hCH_sub htCH)
    · exact Finset.mem_union_right _ (hEX_sub (Finset.mem_sdiff.mpr ⟨ht, htCH⟩))
  have hopt_nn : 0 ≤ T_opt.weight I.c :=
    (I.c_nonneg I.r).trans (Finset.single_le_sum (fun v _ ↦ I.c_nonneg v) T_opt.root_mem)
  have hprod_nn : 0 ≤ Real.sqrt (Fintype.card V) * T_opt.weight I.c := by positivity
  have hn2_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
  have hlog2_le : Real.log 2 ≤ Real.log (Fintype.card V) :=
    Real.log_le_log (by norm_num) hn2_r
  have hlog2_gt := Real.log_two_gt_d9
  refine ⟨T, hK_sub, ?_, fun hn3 ↦ ?_⟩
  · have h2log : 1 ≤ 2 * (1 + ε) * Real.log (Fintype.card V) := by nlinarith
    have hCH_le2 :
        Real.sqrt (Fintype.card V) * T_opt.weight I.c ≤
          2 * (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
            T_opt.weight I.c := by
      calc
        Real.sqrt (Fintype.card V) * T_opt.weight I.c
            = 1 * (Real.sqrt (Fintype.card V) * T_opt.weight I.c) := (one_mul _).symm
        _ ≤ (2 * (1 + ε) * Real.log (Fintype.card V)) *
              (Real.sqrt (Fintype.card V) * T_opt.weight I.c) :=
          mul_le_mul_of_nonneg_right h2log hprod_nn
        _ = 2 * (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
              T_opt.weight I.c := by ring
    linarith
  · have h3_r : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
    have hlog_gt1 : 1 < Real.log (Fintype.card V) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le Real.exp_one_lt_three h3_r)
    have h1log : 1 ≤ (1 + ε) * Real.log (Fintype.card V) := by nlinarith
    have hCH_le1 :
        Real.sqrt (Fintype.card V) * T_opt.weight I.c ≤
          (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
            T_opt.weight I.c := by
      calc
        Real.sqrt (Fintype.card V) * T_opt.weight I.c
            = 1 * (Real.sqrt (Fintype.card V) * T_opt.weight I.c) := (one_mul _).symm
        _ ≤ ((1 + ε) * Real.log (Fintype.card V)) *
              (Real.sqrt (Fintype.card V) * T_opt.weight I.c) :=
          mul_le_mul_of_nonneg_right h1log hprod_nn
        _ = (1 + ε) * Real.sqrt (Fintype.card V) * Real.log (Fintype.card V) *
              T_opt.weight I.c := by ring
    linarith

/-- Unconditional joint-hypothesis witness on `Fin 4` demonstrating that all hypotheses of
`thDSteinerTree` are jointly satisfiable on a non-degenerate 4-vertex digraph with multiple
terminals. -/
theorem dst_nonvacuous_fin4 :
    let D : _root_.Digraph (Fin 4) := { Adj := fun u v ↦ u = 0 ∧ v ≠ 0 }
    let I : DSteinerTInstance (Fin 4) := {
      D := D
      c := fun _ ↦ 1
      c_nonneg := fun _ ↦ by norm_num
      r := 0
      K := {1, 2}
    }
    2 ≤ Fintype.card (Fin 4) ∧
    ∃ (T_opt : Digraph.OutSubtree I.D I.r) (x : Fin 4 → ℝ)
      (f : ∀ t : Fin 4, SimpleDirPath I.D I.r t → ℝ),
      I.IsFeasible T_opt ∧
      IsFeasibleDSTLP I x f ∧
      ∑ v : Fin 4, x v * I.c v ≤ T_opt.weight I.c ∧
      IsBoundedRootDist I.D I.c I.r ((1 + 1) * T_opt.weight I.c) ∧
      ∃ T : Digraph.OutSubtree I.D I.r,
        I.IsFeasible T ∧
        T.weight I.c ≤
          3 * (1 + 1) * Real.sqrt (Fintype.card (Fin 4)) * Real.log (Fintype.card (Fin 4)) *
            T_opt.weight I.c := by
  intro D I
  refine ⟨by simp, ?_⟩
  have hreach_all : ∀ v ∈ (Finset.univ : Finset (Fin 4)),
      Relation.ReflTransGen (fun a b ↦ a ∈ Finset.univ ∧ b ∈ Finset.univ ∧ D.Adj a b) 0 v := by
    intro v _
    by_cases hv : v = 0
    · subst v; exact .refl
    · exact .single ⟨Finset.mem_univ _, Finset.mem_univ _, rfl, hv⟩
  obtain ⟨T_opt, hT_verts, _⟩ :=
    Digraph.exists_spanning_outSubtree (D := D) (r := 0) le_rfl (Finset.mem_univ 0) hreach_all
  have hT_feas : I.IsFeasible T_opt := by
    intro t _
    rw [hT_verts]
    exact Finset.mem_univ t
  obtain ⟨x, f, hfeas, hlp_eq⟩ := dst_tree_induces_feasible_lp I T_opt hT_feas
  have hT_wt : T_opt.weight I.c = 4 := by
    rw [Digraph.OutSubtree.weight_eq_sum, hT_verts]
    simp [I]
  have hdist : IsBoundedRootDist I.D I.c I.r ((1 + 1) * T_opt.weight I.c) := by
    intro v
    obtain ⟨P, hP_sub⟩ := exists_simpleDirPath_in_outSubtree T_opt (hT_verts ▸ Finset.mem_univ v)
    refine ⟨P, ?_⟩
    have hle : P.cost I.c ≤ T_opt.weight I.c :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun w _ _ ↦ I.c_nonneg w
    linarith [hT_wt]
  obtain ⟨T, hTf, _, hT3⟩ :=
    thDSteinerTree I (by simp) (by norm_num : (0 : ℝ) < 1) hfeas T_opt hlp_eq.le hdist
  exact ⟨T_opt, x, f, hT_feas, hfeas, hlp_eq.le, hdist, T, hTf, hT3 (by simp)⟩

end Section4DirectedSteinerTree

end Papers.arxiv_2211_03653

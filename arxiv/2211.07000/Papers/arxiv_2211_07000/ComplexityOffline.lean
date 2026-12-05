module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2211_07000.CSRSubroutines
public import Papers.arxiv_2211_07000.Defs

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline Correlation Clustering Time and Space Complexity

This module formalizes Theorem `thm:offline:corr:clustering:complexity:time:space`
(`main.tex:186-190`) of Ali Shakiba, "Online Correlation Clustering for Dynamic Complete
Signed Graphs" (`arXiv:2211.07000`).

Building on Phases 1 and 2 (`computeAgreeCountsProg`, `computeLightnessProg`) and
`countCommonNeighborsProg` from `Papers.arxiv_2211_07000.CSRSubroutines`, this module
implements Phase 3 (`bfsComponentsProg`) and the complete offline `CorrelationClustering`
procedure (`offlineCCProg`) directly in `Cslib.DataStructure.Memory.Prog` on a CSR
adjacency-list layout (`Cslib.Algorithms.WordRAM.DFS.CSRAt`).

Crucially, `offlineCCProg` receives ONLY `(n, offBase, edgeBase, ε)`—never the mathematical
graph `G`—and tests sparsified-graph adjacency on the fly during BFS without storing an
$O(|E^+|)$ edge table, achieving exact $O(|V| + |E^+| + D)$ time and $5|V| = O(|V|)$
working memory beyond the input CSR representation.

## Main definitions

- `bfsExpandVertexProg`, `bfsDrainProg`, `bfsComponentsProg`: Phase 3 BFS connected-component
  computation on $\widetilde{G^+}$ with a single global queue of length `n`.
- `offlineCCProg`: complete RAM realization of offline Algorithm 1.

## Main results

- `thm_offline_corr_clustering_complexity_time_space`: Theorem
  `thm:offline:corr:clustering:complexity:time:space` (`main.tex:187-190`), proving exact
  connected-component equivalence with `sparsifiedGraph G ε` (and exact clustering match with
  `offlineClustering G ε`), `memoryCost ≤ 19 * n + 36 * |E⁺| + 16 * D + 5`, and
  `s'.frontier - s.frontier = 5 * n`.

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022), Section 3 (`thm:offline:corr:clustering:complexity:time:space`).
-/

public section

namespace Papers.arxiv_2211_07000

open Cslib.DataStructure
open Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS

section OfflineBFS

/-- Single BFS vertex expansion step in Phase 3: pops `u = queue[head]`, scans `u`'s CSR
neighbors, tests sparsified-graph adjacency on the fly (checking lightness first and then
`countCommonNeighborsProg`), and enqueues unvisited sparsified neighbors with component ID
`cid`. -/
public noncomputable def bfsExpandVertexProg
    (offBase edgeBase markBase isLightBase compBase queueBase : ℕ)
    (ε : ℝ) (cid head tail : ℕ) : Memory.Prog ℕ :=
  Memory.read (queueBase + head) >>= fun u =>
  Memory.read (isLightBase + u) >>= fun lightU =>
  Memory.read (offBase + u) >>= fun startU =>
  Memory.read (offBase + (u + 1)) >>= fun endU =>
  let degU := endU - startU
  forRangeFoldProg startU degU tail fun idx curTail =>
    Memory.read (edgeBase + idx) >>= fun v =>
    Memory.read (compBase + v) >>= fun cv =>
    if cv ≠ 0 then
      pure curTail
    else
      Memory.read (isLightBase + v) >>= fun lightV =>
      if lightU = 1 ∧ lightV = 1 then
        pure curTail
      else
        Memory.read (offBase + v) >>= fun startV =>
        Memory.read (offBase + (v + 1)) >>= fun endV =>
        let degV := endV - startV
        countCommonNeighborsProg offBase edgeBase markBase u v >>= fun common =>
        let sym := degU + degV - 2 * common
        by
          classical
          exact if ((sym : ℝ) / ((max degU degV : ℕ) : ℝ) < ε) then
            Memory.write (compBase + v) cid >>= fun _ =>
            Memory.write (queueBase + curTail) v >>= fun _ =>
            pure (curTail + 1)
          else
            pure curTail

/-- Bounded BFS queue drain loop: expands `queue[head], queue[head + 1], ...` until
`head = tail` (or `fuel = 0`). -/
public noncomputable def bfsDrainProg
    (offBase edgeBase markBase isLightBase compBase queueBase : ℕ)
    (ε : ℝ) (cid : ℕ) : ℕ → ℕ → ℕ → Memory.Prog (ℕ × ℕ)
  | 0, head, tail => pure (head, tail)
  | fuel + 1, head, tail =>
    if head < tail then
      bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid head tail >>= fun tail' =>
      bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid fuel (head + 1) tail'
    else
      pure (head, tail)

/-- Phase 3 of offline `CorrelationClustering`: assigns connected-component IDs `1, 2, ...`
of $\widetilde{G^+}$ to `compBase + 0 .. compBase + (n - 1)` using a single global BFS queue
of length `n`. -/
public noncomputable def bfsComponentsProg
    (n offBase edgeBase markBase isLightBase compBase queueBase : ℕ)
    (ε : ℝ) : Memory.Prog Unit :=
  forRangeFoldProg 0 n (1, 0, 0) (fun src st =>
    let cid := st.1
    let head := st.2.1
    let tail := st.2.2
    Memory.read (compBase + src) >>= fun c =>
    if c ≠ 0 then
      pure (cid, head, tail)
    else
      Memory.write (compBase + src) cid >>= fun _ =>
      Memory.write (queueBase + tail) src >>= fun _ =>
      bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid (n - head) head (tail + 1) >>= fun res =>
      pure (cid + 1, res.1, res.2)) >>= fun _ =>
  pure ()

/-- Complete RAM implementation of offline `CorrelationClustering` (Algorithm 1,
`thm:offline:corr:clustering:complexity:time:space`): allocates 5 working arrays of length `n`
(`mark`, `agreeCnt`, `isLight`, `compId`, `queue`), executes Phases 1–3 from the CSR graph
at `(offBase, edgeBase)` alone, and returns `compBase`. -/
public noncomputable def offlineCCProg (n offBase edgeBase : ℕ) (ε : ℝ) : Memory.Prog ℕ :=
  Memory.alloc n >>= fun markBase =>
  Memory.alloc n >>= fun agreeCntBase =>
  Memory.alloc n >>= fun isLightBase =>
  Memory.alloc n >>= fun compBase =>
  Memory.alloc n >>= fun queueBase =>
  computeAgreeCountsProg n offBase edgeBase markBase agreeCntBase ε >>= fun _ =>
  computeLightnessProg n offBase agreeCntBase isLightBase ε >>= fun _ =>
  bfsComponentsProg n offBase edgeBase markBase isLightBase compBase queueBase ε >>= fun _ =>
  pure compBase

end OfflineBFS

section OfflineProofs

/-- Per-vertex upper bound on the memory cost of one BFS expansion step. -/
private def vertexBfsCost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  4 + 11 * G.degree u + 4 * ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)

/-- BFS queue & component invariant during Phase 3. -/
private structure BfsQueueInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (compBase queueBase : ℕ) (ε : ℝ) (s₀ : Memory.State)
    (cid head tail : ℕ) (t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  mem_outside : ∀ a, (∀ i < n, a ≠ compBase + i) → (∀ i < n, a ≠ queueBase + i) →
    t.mem a = s₀.mem a
  head_le_tail : head ≤ tail
  tail_le_n : tail ≤ n
  cid_pos : 1 ≤ cid
  queue_lt : ∀ i < tail, t.mem (queueBase + i) < n
  queue_inj : ∀ i < tail, ∀ j < tail, t.mem (queueBase + i) = t.mem (queueBase + j) → i = j
  visited_iff_queued : ∀ x : Fin n,
    0 < t.mem (compBase + x.val) ↔ ∃ i < tail, t.mem (queueBase + i) = x.val
  comp_lt_cid : ∀ x : Fin n, t.mem (compBase + x.val) ≤ cid
  expanded_closed : ∀ i < head, ∀ (hi : t.mem (queueBase + i) < n) (y : Fin n),
    (sparsifiedGraph G ε).Adj ⟨t.mem (queueBase + i), hi⟩ y →
    t.mem (compBase + y.val) = t.mem (compBase + t.mem (queueBase + i))
  comp_sound : ∀ x y : Fin n,
    0 < t.mem (compBase + x.val) → t.mem (compBase + x.val) = t.mem (compBase + y.val) →
    (sparsifiedGraph G ε).Reachable x y
  comp_complete_closed : ∀ x y : Fin n,
    0 < t.mem (compBase + x.val) → t.mem (compBase + x.val) < cid →
    (sparsifiedGraph G ε).Reachable x y →
    t.mem (compBase + y.val) = t.mem (compBase + x.val)

private theorem bfsExpandVertexProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hA : AdjListRepresents adj G)
    {offBase edgeBase markBase isLightBase compBase queueBase : ℕ} {ε : ℝ} {s₀ : Memory.State}
    (hcsr : CSRAt adj offBase edgeBase s₀.mem)
    (hoff_lt : offBase + (n + 1) ≤ markBase)
    (hedge_lt : edgeBase + csrOffset adj n ≤ markBase)
    (hmark_lt : markBase + n ≤ isLightBase)
    (hlight_lt : isLightBase + n ≤ compBase)
    (hcomp_lt : compBase + n ≤ queueBase)
    (hzero : ∀ w < n, s₀.mem (markBase + w) = 0)
    (hlight : ∀ u : Fin n, s₀.mem (isLightBase + u.val) = 1 ↔ IsEpsLight G ε u)
    {cid head tail : ℕ} {t : Memory.State}
    (hinv : BfsQueueInv G compBase queueBase ε s₀ cid head tail t)
    (hlt : head < tail) :
    let u : Fin n := ⟨t.mem (queueBase + head), hinv.queue_lt head hlt⟩
    let tail' := (Memory.spec 0).clientResult t
      (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid head tail)
    let t' := (Memory.spec 0).clientState t
      (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid head tail)
    BfsQueueInv G compBase queueBase ε s₀ cid (head + 1) tail' t' ∧
    tail ≤ tail' ∧
    (∀ i < tail, t'.mem (queueBase + i) = t.mem (queueBase + i)) ∧
    memoryCost (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
      ε cid head tail) t ≤ vertexBfsCost G u := by
  have hdisj_edge : ∀ e < csrOffset adj n, ∀ w < n, edgeBase + e ≠ markBase + w := by
    intro e he w hw; omega
  let u : Fin n := ⟨t.mem (queueBase + head), hinv.queue_lt head hlt⟩
  have hu_vis : 0 < t.mem (compBase + u.val) := (hinv.visited_iff_queued u).mpr ⟨head, hlt, rfl⟩
  have hcsr_t : CSRAt adj offBase edgeBase t.mem := by
    refine ⟨fun x hx => ?_, fun x k hk => ?_⟩
    · rw [hinv.mem_outside _ (fun z hz => by omega) (fun z hz => by omega)]
      exact hcsr.1 x hx
    · have hk_lt : csrOffset adj x.val + k < csrOffset adj n := by
        have h1 := csrOffset_succ adj x.isLt
        simp only [Fin.eta] at h1
        have h2 := csrOffset_mono adj (by omega : x.val + 1 ≤ n)
        omega
      rw [Nat.add_assoc, hinv.mem_outside _ (fun z hz => by omega) (fun z hz => by omega),
        ← Nat.add_assoc]
      exact hcsr.2 x k hk
  have hstartU : t.mem (offBase + u.val) = csrOffset adj u.val := hcsr_t.1 u.val (le_of_lt u.isLt)
  have hendU : t.mem (offBase + (u.val + 1)) = csrOffset adj (u.val + 1) := hcsr_t.1 _ u.isLt
  have hlenU : csrOffset adj (u.val + 1) - csrOffset adj u.val = (adj u).length :=
    csrOffset_sub adj u
  have hdegU : (adj u).length = G.degree u := hA.length_adj_eq_degree u
  have hlightU_eq : t.mem (isLightBase + u.val) = s₀.mem (isLightBase + u.val) :=
    hinv.mem_outside _ (fun z hz => by omega) (fun z hz => by omega)
  let lightU := s₀.mem (isLightBase + u.val)
  let stepBody : ℕ → ℕ → Memory.Prog ℕ := fun idx curTail =>
    Memory.read (edgeBase + idx) >>= fun v =>
    Memory.read (compBase + v) >>= fun cv =>
    if cv ≠ 0 then
      pure curTail
    else
      Memory.read (isLightBase + v) >>= fun lightV =>
      if lightU = 1 ∧ lightV = 1 then
        pure curTail
      else
        Memory.read (offBase + v) >>= fun startV =>
        Memory.read (offBase + (v + 1)) >>= fun endV =>
        let degV := endV - startV
        countCommonNeighborsProg offBase edgeBase markBase u.val v >>= fun common =>
        let sym := (adj u).length + degV - 2 * common
        by
          classical
          exact if ((sym : ℝ) / ((max (adj u).length degV : ℕ) : ℝ) < ε) then
            Memory.write (compBase + v) cid >>= fun _ =>
            Memory.write (queueBase + curTail) v >>= fun _ =>
            pure (curTail + 1)
          else
            pure curTail
  have hloop := forRangeFoldProg_inv (csrOffset adj u.val) (adj u).length tail stepBody
    (fun j curTail st =>
      BfsQueueInv G compBase queueBase ε s₀ cid head curTail st ∧
      tail ≤ curTail ∧
      (∀ i < tail, st.mem (queueBase + i) = t.mem (queueBase + i)) ∧
      (∀ x : Fin n, 0 < t.mem (compBase + x.val) →
        st.mem (compBase + x.val) = t.mem (compBase + x.val)) ∧
      (∀ k < j, ∀ (hk : k < (adj u).length),
        (sparsifiedGraph G ε).Adj u ((adj u)[k]'hk) →
        st.mem (compBase + ((adj u)[k]'hk).val) = st.mem (compBase + u.val)))
    (fun j => if hj : j < (adj u).length then
      11 + 4 * G.degree u + 2 * G.degree ((adj u)[j]'hj) else 0)
    (fun j hj curTail st ⟨hinv_st, htail_le, hq_pres, hcomp_pres, hdone_j⟩ => by
      simp only [hj, ↓reduceDIte]
      let v : Fin n := (adj u)[j]'hj
      have huv : G.Adj u v := (hA.mem_adj_iff u v).mp (List.getElem_mem hj)
      have hcsr_st : CSRAt adj offBase edgeBase st.mem := by
        refine ⟨fun x hx => ?_, fun x k hk => ?_⟩
        · rw [hinv_st.mem_outside _ (fun z hz => by omega) (fun z hz => by omega)]
          exact hcsr.1 x hx
        · have hk_lt : csrOffset adj x.val + k < csrOffset adj n := by
            have h1 := csrOffset_succ adj x.isLt
            simp only [Fin.eta] at h1
            have h2 := csrOffset_mono adj (by omega : x.val + 1 ≤ n)
            omega
          rw [Nat.add_assoc, hinv_st.mem_outside _ (fun z hz => by omega) (fun z hz => by omega),
            ← Nat.add_assoc]
          exact hcsr.2 x k hk
      have hzero_st : ∀ w < n, st.mem (markBase + w) = 0 := fun w hw => by
        rw [hinv_st.mem_outside _ (fun z hz => by omega) (fun z hz => by omega)]
        exact hzero w hw
      have hread_v : st.mem (edgeBase + (csrOffset adj u.val + j)) = v.val := by
        rw [← Nat.add_assoc]; exact hcsr_st.2 u j hj
      have hu_comp_st : st.mem (compBase + u.val) = t.mem (compBase + u.val) :=
        hcomp_pres u hu_vis
      have hu_vis_st : 0 < st.mem (compBase + u.val) := hu_comp_st.symm ▸ hu_vis
      by_cases hcv : st.mem (compBase + v.val) ≠ 0
      · have hst_eq : (Memory.spec 0).clientState st (stepBody (csrOffset adj u.val + j) curTail) =
            st := by
          dsimp only [stepBody]
          rw [clientState_bind_read, hread_v, clientState_bind_read,
            ite_eq_left_of_eq_true _ _ (eq_true hcv), clientState_pure_eq]
        have hres_eq : (Memory.spec 0).clientResult st
            (stepBody (csrOffset adj u.val + j) curTail) = curTail := by
          dsimp only [stepBody]
          rw [clientResult_bind_read, hread_v, clientResult_bind_read,
            ite_eq_left_of_eq_true _ _ (eq_true hcv), clientResult_pure_eq]
        have hcost_st : memoryCost (stepBody (csrOffset adj u.val + j) curTail) st ≤
            11 + 4 * G.degree u + 2 * G.degree v := by
          dsimp only [stepBody]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hread_v,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_left_of_eq_true _ _ (eq_true hcv), memoryCost_pure]
          omega
        refine ⟨?_, hcost_st⟩
        rw [hst_eq, hres_eq]
        refine ⟨hinv_st, htail_le, hq_pres, hcomp_pres, ?_⟩
        intro k hk hkn hadj_uk
        by_cases hkj : k < j
        · exact hdone_j k hkj hkn hadj_uk
        · have hkeq : k = j := by omega
          subst hkeq
          have hv_pos : 0 < st.mem (compBase + v.val) := Nat.pos_of_ne_zero hcv
          have hu_le := hinv_st.comp_lt_cid u
          have hv_le := hinv_st.comp_lt_cid v
          by_cases huc : st.mem (compBase + u.val) < cid
          · exact hinv_st.comp_complete_closed u v hu_vis_st huc (SimpleGraph.Adj.reachable hadj_uk)
          · by_cases hvc : st.mem (compBase + v.val) < cid
            · exact (hinv_st.comp_complete_closed v u hv_pos hvc
                (SimpleGraph.Adj.reachable hadj_uk.symm)).symm
            · dsimp only [v] at hv_le hvc ⊢; omega
      · push Not at hcv
        have hlv_eq : st.mem (isLightBase + v.val) = s₀.mem (isLightBase + v.val) :=
          hinv_st.mem_outside _ (fun z hz => by omega) (fun z hz => by omega)
        by_cases hbothLight : lightU = 1 ∧ s₀.mem (isLightBase + v.val) = 1
        · have hnot_sp : ¬ (sparsifiedGraph G ε).Adj u v := by
            intro hsp
            exact ((sparsifiedGraph_adj ..).mp hsp).2
              ⟨(hlight u).mp hbothLight.1, (hlight v).mp hbothLight.2⟩
          have hst_eq : (Memory.spec 0).clientState st
              (stepBody (csrOffset adj u.val + j) curTail) = st := by
            dsimp only [stepBody]
            rw [clientState_bind_read, hread_v, clientState_bind_read, hcv,
              ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              clientState_bind_read, hlv_eq,
              ite_eq_left_of_eq_true _ _ (eq_true hbothLight), clientState_pure_eq]
          have hres_eq : (Memory.spec 0).clientResult st
              (stepBody (csrOffset adj u.val + j) curTail) = curTail := by
            dsimp only [stepBody]
            rw [clientResult_bind_read, hread_v, clientResult_bind_read, hcv,
              ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              clientResult_bind_read, hlv_eq,
              ite_eq_left_of_eq_true _ _ (eq_true hbothLight), clientResult_pure_eq]
          have hcost_st : memoryCost (stepBody (csrOffset adj u.val + j) curTail) st ≤
              11 + 4 * G.degree u + 2 * G.degree v := by
            dsimp only [stepBody]
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hread_v,
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv,
              ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlv_eq,
              ite_eq_left_of_eq_true _ _ (eq_true hbothLight), memoryCost_pure]
            omega
          refine ⟨?_, hcost_st⟩
          rw [hst_eq, hres_eq]
          refine ⟨hinv_st, htail_le, hq_pres, hcomp_pres, ?_⟩
          intro k hk hkn hadj_uk
          by_cases hkj : k < j
          · exact hdone_j k hkj hkn hadj_uk
          · have hkeq : k = j := by omega
            subst hkeq
            exact absurd hadj_uk hnot_sp
        · have hstartV : st.mem (offBase + v.val) = csrOffset adj v.val :=
            hcsr_st.1 v.val (le_of_lt v.isLt)
          have hendV : st.mem (offBase + (v.val + 1)) = csrOffset adj (v.val + 1) :=
            hcsr_st.1 _ v.isLt
          have hlenV : csrOffset adj (v.val + 1) - csrOffset adj v.val = (adj v).length :=
            csrOffset_sub adj v
          have hdegV : (adj v).length = G.degree v := hA.length_adj_eq_degree v
          have hcc := countCommonNeighborsProg_spec hA hcsr_st hdisj_edge hzero_st u v
          have hiff := isEpsAgreement_of_common_iff (ε := ε) huv
          by_cases hag : IsEpsAgreement G ε u v
          · have hsp : (sparsifiedGraph G ε).Adj u v := by
              rw [sparsifiedGraph_adj]
              refine ⟨hag, fun ⟨hlu, hlv⟩ => hbothLight ⟨(hlight u).mpr hlu, (hlight v).mpr hlv⟩⟩
            have hu_eq_cid : st.mem (compBase + u.val) = cid := by
              have hle := hinv_st.comp_lt_cid u
              by_contra hne
              have hlt_c : st.mem (compBase + u.val) < cid := by omega
              have hv_eq := hinv_st.comp_complete_closed u v hu_vis_st hlt_c
                (SimpleGraph.Adj.reachable hsp)
              omega
            have htail_lt_n : curTail < n := by
              have hcard_le : curTail ≤ (Finset.univ.erase v).card := by
                let f : Fin curTail → Fin n := fun i =>
                  ⟨st.mem (queueBase + i.val), hinv_st.queue_lt i.val i.isLt⟩
                have hf_inj : Function.Injective f := by
                  intro a b hab
                  have hval : st.mem (queueBase + a.val) = st.mem (queueBase + b.val) :=
                    congrArg Fin.val hab
                  exact Fin.ext (hinv_st.queue_inj a.val a.isLt b.val b.isLt hval)
                have hf_mem : ∀ i : Fin curTail, f i ∈ Finset.univ.erase v := by
                  intro i
                  rw [Finset.mem_erase]
                  refine ⟨?_, Finset.mem_univ _⟩
                  intro hfeq
                  have hvi : st.mem (queueBase + i.val) = v.val := congrArg Fin.val hfeq
                  have hpos := (hinv_st.visited_iff_queued v).mpr ⟨i.val, i.isLt, hvi⟩
                  omega
                have hle := Finset.card_le_card_of_injOn (s := Finset.univ)
                  (t := Finset.univ.erase v) f
                  (fun i _ => hf_mem i) (fun a _ b _ h => hf_inj h)
                simpa using hle
              have hcard_er : (Finset.univ.erase v).card = n - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
                  Fintype.card_fin]
              have hv_pos_n : 0 < n := Nat.pos_of_ne_zero (by omega)
              omega
            have hcond_true : (((adj u).length + (adj v).length -
                2 * (G.neighborFinset u ∩ G.neighborFinset v).card : ℕ) : ℝ) /
                ((max (adj u).length (adj v).length : ℕ) : ℝ) < ε := by
              rw [hdegU, hdegV]; exact hiff.mpr hag
            let st' : Memory.State :=
              ⟨Function.update (Function.update st.mem (compBase + v.val) cid)
                (queueBase + curTail) v.val, st.frontier⟩
            have hst_eq : (Memory.spec 0).clientState st
                (stepBody (csrOffset adj u.val + j) curTail) = st' := by
              dsimp only [stepBody]
              rw [clientState_bind_read, hread_v, clientState_bind_read, hcv,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                clientState_bind_read, hlv_eq,
                ite_eq_right_of_eq_false _ _ (eq_false hbothLight),
                clientState_bind_read, hstartV, clientState_bind_read, hendV, hlenV,
                clientState_bind_eq, hcc.1, hcc.2.1]
              classical
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_true),
                clientState_bind_write, clientState_bind_write, clientState_pure_eq]
            have hres_eq : (Memory.spec 0).clientResult st
                (stepBody (csrOffset adj u.val + j) curTail) = curTail + 1 := by
              dsimp only [stepBody]
              rw [clientResult_bind_read, hread_v, clientResult_bind_read, hcv,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                clientResult_bind_read, hlv_eq,
                ite_eq_right_of_eq_false _ _ (eq_false hbothLight),
                clientResult_bind_read, hstartV, clientResult_bind_read, hendV, hlenV,
                clientResult_bind_eq, hcc.1, hcc.2.1]
              classical
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_true),
                clientResult_bind_write, clientResult_bind_write, clientResult_pure_eq]
            have hcost_st : memoryCost (stepBody (csrOffset adj u.val + j) curTail) st ≤
                11 + 4 * G.degree u + 2 * G.degree v := by
              dsimp only [stepBody]
              rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hread_v,
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlv_eq,
                ite_eq_right_of_eq_false _ _ (eq_false hbothLight),
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartV,
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendV,
                hlenV, memoryCost_bind', hcc.1, hcc.2.1]
              classical
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_true),
                memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
                memoryCost_pure]
              have hc := hcc.2.2
              omega
            have hmem_comp : ∀ x : Fin n,
                st'.mem (compBase + x.val) =
                  if x = v then cid else st.mem (compBase + x.val) := by
              intro x
              dsimp only [st']
              rw [Function.update_of_ne (by omega)]
              by_cases hxv : x = v
              · subst hxv; simp [Function.update_self]
              · have hne : compBase + x.val ≠ compBase + v.val := by
                  intro h; exact hxv (Fin.ext (by omega))
                rw [Function.update_of_ne hne]; simp [hxv]
            have hmem_q : ∀ i < curTail + 1,
                st'.mem (queueBase + i) =
                  if i = curTail then v.val else st.mem (queueBase + i) := by
              intro i hi
              dsimp only [st']
              by_cases hic : i = curTail
              · subst hic; simp [Function.update_self]
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                simp [hic]
            have hv_not_q : ∀ i < curTail, st.mem (queueBase + i) ≠ v.val := by
              intro i hi heq
              have hpos := (hinv_st.visited_iff_queued v).mpr ⟨i, hi, heq⟩
              omega
            refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hcost_st⟩
            · rw [hst_eq, hres_eq]
              refine ⟨hinv_st.frontier_eq, ?_, by omega, by omega, hinv_st.cid_pos, ?_, ?_, ?_,
                ?_, ?_, ?_, ?_⟩
              · intro a hc hq
                dsimp only [st']
                rw [Function.update_of_ne (hq curTail htail_lt_n),
                  Function.update_of_ne (hc v.val v.isLt)]
                exact hinv_st.mem_outside a hc hq
              · intro i hi
                rw [hmem_q i hi]
                split_ifs with hic
                · exact v.isLt
                · exact hinv_st.queue_lt i (by omega)
              · intro i hi j' hj' heq
                rw [hmem_q i hi, hmem_q j' hj'] at heq
                split_ifs at heq with h1 h2
                · omega
                · exact absurd heq.symm (hv_not_q j' (by omega))
                · exact absurd heq (hv_not_q i (by omega))
                · exact hinv_st.queue_inj i (by omega) j' (by omega) heq
              · intro x
                rw [hmem_comp x]
                by_cases hxv : x = v
                · subst hxv
                  simp only [↓reduceIte]
                  refine ⟨fun _ => ⟨curTail, Nat.lt_succ_self _,
                    by rw [hmem_q curTail (by omega)]; simp⟩, fun _ => hinv_st.cid_pos⟩
                · simp only [hxv, ↓reduceIte]
                  rw [hinv_st.visited_iff_queued x]
                  constructor
                  · rintro ⟨i, hi, heq⟩
                    exact ⟨i, by omega, by
                      rw [hmem_q i (by omega),
                        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
                      exact heq⟩
                  · rintro ⟨i, hi, heq⟩
                    rw [hmem_q i hi] at heq
                    split_ifs at heq with hic
                    · exact absurd (Fin.ext heq.symm) hxv
                    · exact ⟨i, by omega, heq⟩
              · intro x
                rw [hmem_comp x]
                split_ifs
                · exact le_rfl
                · exact hinv_st.comp_lt_cid x
              · intro i hi hq_lt y hadj_iy
                have hqi : st'.mem (queueBase + i) = st.mem (queueBase + i) := by
                  rw [hmem_q i (by omega)]
                  exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
                have hqi_lt : st.mem (queueBase + i) < n := hinv_st.queue_lt i (by omega)
                have hcomp_i : st.mem (compBase + st.mem (queueBase + i)) =
                    st.mem (compBase + y.val) :=
                  (hinv_st.expanded_closed i hi hqi_lt y (by
                    have : (⟨st'.mem (queueBase + i), hq_lt⟩ : Fin n) =
                        ⟨st.mem (queueBase + i), hqi_lt⟩ := Fin.ext hqi
                    rwa [← this])).symm
                have hpos_i : 0 < st.mem (compBase + st.mem (queueBase + i)) :=
                  (hinv_st.visited_iff_queued ⟨st.mem (queueBase + i), hqi_lt⟩).mpr
                    ⟨i, by omega, rfl⟩
                have hyv : y ≠ v := by intro h; subst h; omega
                have hiv : (⟨st.mem (queueBase + i), hqi_lt⟩ : Fin n) ≠ v := by
                  intro h; exact hv_not_q i (by omega) (congrArg Fin.val h)
                rw [hmem_comp y, ite_eq_right_of_eq_false _ _ (eq_false hyv)]
                have hqi_eq : st'.mem (compBase + st'.mem (queueBase + i)) =
                    st.mem (compBase + st.mem (queueBase + i)) := by
                  rw [hqi]
                  have := hmem_comp ⟨st.mem (queueBase + i), hqi_lt⟩
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hiv)] at this
                  exact this
                rw [hqi_eq, hcomp_i]
              · intro x y hx_pos hxy
                rw [hmem_comp x] at hx_pos hxy
                rw [hmem_comp y] at hxy
                by_cases hxv : x = v <;> by_cases hyv : y = v
                · subst hxv; subst hyv; exact SimpleGraph.Reachable.refl _
                · subst hxv
                  simp only [↓reduceIte, hyv] at hxy
                  have hux : (sparsifiedGraph G ε).Reachable u y :=
                    hinv_st.comp_sound u y hu_vis_st (hu_eq_cid.trans hxy)
                  exact (SimpleGraph.Adj.reachable hsp.symm).trans hux
                · subst hyv
                  simp only [hxv, ↓reduceIte] at hx_pos hxy
                  have hxu : (sparsifiedGraph G ε).Reachable x u :=
                    hinv_st.comp_sound x u hx_pos (hxy.trans hu_eq_cid.symm)
                  exact hxu.trans (SimpleGraph.Adj.reachable hsp)
                · simp only [hxv, hyv, ↓reduceIte] at hx_pos hxy
                  exact hinv_st.comp_sound x y hx_pos hxy
              · intro x y hx_pos hx_lt hreach
                rw [hmem_comp x] at hx_pos hx_lt ⊢
                rw [hmem_comp y]
                have hxv : x ≠ v := by
                  intro h; subst h; simp at hx_lt
                simp only [hxv, ↓reduceIte] at hx_pos hx_lt ⊢
                have hy_eq := hinv_st.comp_complete_closed x y hx_pos hx_lt hreach
                have hyv : y ≠ v := by intro h; subst h; omega
                simp [hyv, hy_eq]
            · rw [hres_eq]; omega
            · rw [hst_eq]
              intro i hi
              rw [hmem_q i (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
              exact hq_pres i hi
            · rw [hst_eq]
              intro x hx_pos
              have hxv : x ≠ v := by
                intro h; subst h
                have := hcomp_pres v hx_pos; omega
              rw [hmem_comp x, ite_eq_right_of_eq_false _ _ (eq_false hxv)]
              exact hcomp_pres x hx_pos
            · rw [hst_eq]
              intro k hk hkn hadj_uk
              have huv_ne : u ≠ v := huv.ne
              have hu_st' : st'.mem (compBase + u.val) = cid := by
                rw [hmem_comp u, ite_eq_right_of_eq_false _ _ (eq_false huv_ne)]
                exact hu_eq_cid
              by_cases hkj : k < j
              · have hprev := hdone_j k hkj hkn hadj_uk
                have hkv : (adj u)[k]'hkn ≠ v := by
                  intro h; rw [h] at hprev; omega
                rw [hmem_comp _, ite_eq_right_of_eq_false _ _ (eq_false hkv), hprev, hu_eq_cid,
                  hu_st']
              · have hkeq : k = j := by omega
                subst hkeq
                rw [hmem_comp v, ite_eq_left_of_eq_true _ _ (eq_true rfl), hu_st']
          · have hcond_false : ¬ ((((adj u).length + (adj v).length -
                2 * (G.neighborFinset u ∩ G.neighborFinset v).card : ℕ) : ℝ) /
                ((max (adj u).length (adj v).length : ℕ) : ℝ) < ε) := by
              rw [hdegU, hdegV]; exact fun h => hag (hiff.mp h)
            have hnot_sp : ¬ (sparsifiedGraph G ε).Adj u v :=
              fun hsp => hag ((sparsifiedGraph_adj ..).mp hsp).1
            have hst_eq : (Memory.spec 0).clientState st
                (stepBody (csrOffset adj u.val + j) curTail) = st := by
              dsimp only [stepBody]
              rw [clientState_bind_read, hread_v, clientState_bind_read, hcv,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                clientState_bind_read, hlv_eq,
                ite_eq_right_of_eq_false _ _ (eq_false hbothLight),
                clientState_bind_read, hstartV, clientState_bind_read, hendV, hlenV,
                clientState_bind_eq, hcc.1, hcc.2.1]
              classical
              rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_false), clientState_pure_eq]
            have hres_eq : (Memory.spec 0).clientResult st
                (stepBody (csrOffset adj u.val + j) curTail) = curTail := by
              dsimp only [stepBody]
              rw [clientResult_bind_read, hread_v, clientResult_bind_read, hcv,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                clientResult_bind_read, hlv_eq,
                ite_eq_right_of_eq_false _ _ (eq_false hbothLight),
                clientResult_bind_read, hstartV, clientResult_bind_read, hendV, hlenV,
                clientResult_bind_eq, hcc.1, hcc.2.1]
              classical
              rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_false), clientResult_pure_eq]
            have hcost_st : memoryCost (stepBody (csrOffset adj u.val + j) curTail) st ≤
                11 + 4 * G.degree u + 2 * G.degree v := by
              dsimp only [stepBody]
              rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hread_v,
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv,
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlv_eq,
                ite_eq_right_of_eq_false _ _ (eq_false hbothLight),
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartV,
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendV,
                hlenV, memoryCost_bind', hcc.1, hcc.2.1]
              classical
              rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_false), memoryCost_pure]
              have hc := hcc.2.2
              omega
            refine ⟨?_, hcost_st⟩
            rw [hst_eq, hres_eq]
            refine ⟨hinv_st, htail_le, hq_pres, hcomp_pres, ?_⟩
            intro k hk hkn hadj_uk
            by_cases hkj : k < j
            · exact hdone_j k hkj hkn hadj_uk
            · have hkeq : k = j := by omega
              subst hkeq
              exact absurd hadj_uk hnot_sp)
    (s := t)
    ⟨hinv, le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => by omega⟩
  obtain ⟨⟨hinv_end, htail_le, hq_pres, _, hdone_all⟩, hcost_end⟩ := hloop
  have hres_full : (Memory.spec 0).clientResult t
      (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid head tail) =
      (Memory.spec 0).clientResult t
        (forRangeFoldProg (csrOffset adj u.val) (adj u).length tail stepBody) := by
    unfold bfsExpandVertexProg
    rw [clientResult_bind_read, clientResult_bind_read, hlightU_eq,
      clientResult_bind_read, hstartU, clientResult_bind_read, hendU, hlenU]
  have hst_full : (Memory.spec 0).clientState t
      (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid head tail) =
      (Memory.spec 0).clientState t
        (forRangeFoldProg (csrOffset adj u.val) (adj u).length tail stepBody) := by
    unfold bfsExpandVertexProg
    rw [clientState_bind_read, clientState_bind_read, hlightU_eq,
      clientState_bind_read, hstartU, clientState_bind_read, hendU, hlenU]
  have hcost_full : memoryCost
      (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid head tail) t ≤ vertexBfsCost G u := by
    unfold bfsExpandVertexProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlightU_eq,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartU,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendU, hlenU]
    have hsum_ub : ∑ j ∈ Finset.range (adj u).length,
        (if hj : j < (adj u).length then
          11 + 4 * G.degree u + 2 * G.degree ((adj u)[j]'hj) else 0) ≤
        11 * G.degree u + 4 * ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
      have h1 : ∑ j ∈ Finset.range (adj u).length,
          (if hj : j < (adj u).length then
            11 + 4 * G.degree u + 2 * G.degree ((adj u)[j]'hj) else 0) ≤
          ∑ j ∈ Finset.range (adj u).length,
            (if hj : j < (adj u).length then
              11 + 4 * (G.degree u + G.degree ((adj u)[j]'hj)) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs <;> omega
      have h2 : ∑ j ∈ Finset.range (adj u).length,
          (if hj : j < (adj u).length then
            11 + 4 * (G.degree u + G.degree ((adj u)[j]'hj)) else 0) =
          ∑ v ∈ G.neighborFinset u, (11 + 4 * (G.degree u + G.degree v)) := by
        rw [sum_range_getElem_eq_sum_toFinset (adj u) (hA.nodup u)
          (fun v => 11 + 4 * (G.degree u + G.degree v))]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp [SimpleGraph.mem_neighborFinset, hA.mem_adj_iff]
      rw [h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree, ← Finset.mul_sum] at h1
      omega
    unfold vertexBfsCost
    change 1 + (1 + (1 + (1 + memoryCost (forRangeFoldProg (csrOffset adj u.val) (adj u).length
      tail stepBody) t))) ≤ _
    omega
  refine ⟨?_, hres_full ▸ htail_le, hst_full ▸ hq_pres, hcost_full⟩
  rw [hres_full, hst_full]
  refine ⟨hinv_end.frontier_eq, hinv_end.mem_outside, by omega, hinv_end.tail_le_n,
    hinv_end.cid_pos, hinv_end.queue_lt, hinv_end.queue_inj, hinv_end.visited_iff_queued,
    hinv_end.comp_lt_cid, ?_, hinv_end.comp_sound, hinv_end.comp_complete_closed⟩
  intro i hi hq_lt y hadj_iy
  by_cases hih : i < head
  · exact hinv_end.expanded_closed i hih hq_lt y hadj_iy
  · have hieq : i = head := by omega
    subst i
    have hq_eq : ((Memory.spec 0).clientState t
        (forRangeFoldProg (csrOffset adj u.val) (adj u).length tail stepBody)).mem
        (queueBase + head) = u.val := hq_pres head hlt
    have huy : (sparsifiedGraph G ε).Adj u y := by
      have : (⟨_, hq_lt⟩ : Fin n) = u := Fin.ext hq_eq
      rwa [← this]
    have hy_mem : y ∈ adj u := (hA.mem_adj_iff u y).mpr (sparsifiedGraph_le G ε huy)
    obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hy_mem
    have hres_k := hdone_all k hk hk (by rwa [hky])
    rw [hky] at hres_k
    simpa only [hq_eq] using hres_k

private theorem bfsDrainProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hA : AdjListRepresents adj G)
    {offBase edgeBase markBase isLightBase compBase queueBase : ℕ} {ε : ℝ} {s₀ : Memory.State}
    (hcsr : CSRAt adj offBase edgeBase s₀.mem)
    (hoff_lt : offBase + (n + 1) ≤ markBase)
    (hedge_lt : edgeBase + csrOffset adj n ≤ markBase)
    (hmark_lt : markBase + n ≤ isLightBase)
    (hlight_lt : isLightBase + n ≤ compBase)
    (hcomp_lt : compBase + n ≤ queueBase)
    (hzero : ∀ w < n, s₀.mem (markBase + w) = 0)
    (hlight : ∀ u : Fin n, s₀.mem (isLightBase + u.val) = 1 ↔ IsEpsLight G ε u)
    (cid : ℕ) (fuel : ℕ) :
    ∀ (head tail : ℕ) (t : Memory.State),
      n - head ≤ fuel →
      BfsQueueInv G compBase queueBase ε s₀ cid head tail t →
      let res := (Memory.spec 0).clientResult t
        (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
          ε cid fuel head tail)
      let t' := (Memory.spec 0).clientState t
        (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
          ε cid fuel head tail)
      BfsQueueInv G compBase queueBase ε s₀ cid res.1 res.2 t' ∧
      res.1 = res.2 ∧
      tail ≤ res.2 ∧
      (∀ i < tail, t'.mem (queueBase + i) = t.mem (queueBase + i)) ∧
      memoryCost (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid fuel head tail) t ≤
        ∑ i ∈ Finset.Ico head res.1,
          if hi : t'.mem (queueBase + i) < n then
            vertexBfsCost G ⟨t'.mem (queueBase + i), hi⟩ else 0 := by
  induction fuel with
  | zero =>
    intro head tail t hfuel hinv
    have hht : head = tail := by have := hinv.head_le_tail; have := hinv.tail_le_n; omega
    subst hht
    exact ⟨hinv, rfl, le_rfl, fun _ _ => rfl, by
      change memoryCost (pure (head, head)) t ≤ ∑ i ∈ Finset.Ico head head, _
      simp [memoryCost_pure]⟩
  | succ fuel ih =>
    intro head tail t hfuel hinv
    by_cases hlt : head < tail
    · have hexp := bfsExpandVertexProg_spec hA hcsr hoff_lt hedge_lt hmark_lt hlight_lt hcomp_lt
        hzero hlight hinv hlt
      set tail₁ := (Memory.spec 0).clientResult t
        (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
          ε cid head tail)
      set t₁ := (Memory.spec 0).clientState t
        (bfsExpandVertexProg offBase edgeBase markBase isLightBase compBase queueBase
          ε cid head tail)
      obtain ⟨hinv₁, htail_le₁, hq_pres₁, hcost₁⟩ := hexp
      have hrec := ih (head + 1) tail₁ t₁ (by omega) hinv₁
      set res₂ := (Memory.spec 0).clientResult t₁
        (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
          ε cid fuel (head + 1) tail₁)
      set t₂ := (Memory.spec 0).clientState t₁
        (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
          ε cid fuel (head + 1) tail₁)
      obtain ⟨hinv₂, heq₂, htail_le₂, hq_pres₂, hcost₂⟩ := hrec
      have hres_eq : (Memory.spec 0).clientResult t
          (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
            ε cid (fuel + 1) head tail) = res₂ := by
        unfold bfsDrainProg
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), clientResult_bind_eq]
      have hst_eq : (Memory.spec 0).clientState t
          (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
            ε cid (fuel + 1) head tail) = t₂ := by
        unfold bfsDrainProg
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), clientState_bind_eq]
      have hhead_lt_res : head < res₂.1 := by omega
      have hq_head : t₂.mem (queueBase + head) = t.mem (queueBase + head) := by
        rw [hq_pres₂ head (by omega), hq_pres₁ head hlt]
      refine ⟨hres_eq ▸ hst_eq ▸ hinv₂, hres_eq ▸ heq₂, hres_eq ▸ le_trans htail_le₁ htail_le₂,
        fun i hi => by rw [hst_eq, hq_pres₂ i (by omega), hq_pres₁ i hi], ?_⟩
      rw [hres_eq, hst_eq]
      simp only [bfsDrainProg, hlt, ↓reduceIte, memoryCost_bind']
      have hsplit : Finset.Ico head res₂.1 = insert head (Finset.Ico (head + 1) res₂.1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hhead_term : (if hi : t₂.mem (queueBase + head) < n then
            vertexBfsCost G ⟨t₂.mem (queueBase + head), hi⟩ else 0) =
          vertexBfsCost G ⟨t.mem (queueBase + head), hinv.queue_lt head hlt⟩ := by
        have hlt_n := hinv.queue_lt head hlt
        simp only [hq_head, hlt_n, ↓reduceDIte]
      rw [hhead_term]
      exact Nat.add_le_add hcost₁ hcost₂
    · have hht : head = tail := by have := hinv.head_le_tail; omega
      subst hht
      have hprog : bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
          ε cid (fuel + 1) head head = pure (head, head) := by
        simp [bfsDrainProg]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hprog]; exact hinv
      · simp only [hprog, clientResult_pure_eq]
      · simp only [hprog, clientResult_pure_eq]; exact le_rfl
      · intro i _; simp only [hprog]; rfl
      · simp only [hprog, clientResult_pure_eq, memoryCost_pure, Finset.Ico_self,
          Finset.sum_empty, le_rfl]

private theorem bfsComponentsProg_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hA : AdjListRepresents adj G)
    {offBase edgeBase markBase isLightBase compBase queueBase : ℕ} {ε : ℝ} {s₀ : Memory.State}
    (hcsr : CSRAt adj offBase edgeBase s₀.mem)
    (hoff_lt : offBase + (n + 1) ≤ markBase)
    (hedge_lt : edgeBase + csrOffset adj n ≤ markBase)
    (hmark_lt : markBase + n ≤ isLightBase)
    (hlight_lt : isLightBase + n ≤ compBase)
    (hcomp_lt : compBase + n ≤ queueBase)
    (hzero_mark : ∀ w < n, s₀.mem (markBase + w) = 0)
    (hzero_comp : ∀ w < n, s₀.mem (compBase + w) = 0)
    (hlight : ∀ u : Fin n, s₀.mem (isLightBase + u.val) = 1 ↔ IsEpsLight G ε u) :
    let s' := (Memory.spec 0).clientState s₀
      (bfsComponentsProg n offBase edgeBase markBase isLightBase compBase queueBase ε)
    s'.frontier = s₀.frontier ∧
    (∀ u v : Fin n, s'.mem (compBase + u.val) = s'.mem (compBase + v.val) ↔
      (sparsifiedGraph G ε).Reachable u v) ∧
    memoryCost (bfsComponentsProg n offBase edgeBase markBase isLightBase compBase queueBase ε)
      s₀ ≤
      7 * n + 11 * ∑ u : Fin n, G.degree u +
        4 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
  let outerBody : ℕ → (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ) := fun src st =>
    let cid := st.1
    let head := st.2.1
    let tail := st.2.2
    Memory.read (compBase + src) >>= fun c =>
    if c ≠ 0 then
      pure (cid, head, tail)
    else
      Memory.write (compBase + src) cid >>= fun _ =>
      Memory.write (queueBase + tail) src >>= fun _ =>
      bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
        ε cid (n - head) head (tail + 1) >>= fun res =>
      pure (cid + 1, res.1, res.2)
  have houter : ∀ k ≤ n,
      let st_k := (Memory.spec 0).clientResult s₀ (forRangeFoldProg 0 k (1, 0, 0) outerBody)
      let t_k := (Memory.spec 0).clientState s₀ (forRangeFoldProg 0 k (1, 0, 0) outerBody)
      BfsQueueInv G compBase queueBase ε s₀ st_k.1 st_k.2.1 st_k.2.2 t_k ∧
      st_k.2.1 = st_k.2.2 ∧
      (∀ x : Fin n, t_k.mem (compBase + x.val) < st_k.1) ∧
      (∀ x : Fin n, x.val < k → 0 < t_k.mem (compBase + x.val)) ∧
      memoryCost (forRangeFoldProg 0 k (1, 0, 0) outerBody) s₀ ≤
        3 * k + ∑ i ∈ Finset.Ico 0 st_k.2.1,
          if hi : t_k.mem (queueBase + i) < n then
            vertexBfsCost G ⟨t_k.mem (queueBase + i), hi⟩ else 0 := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      rw [forRangeFoldProg_zero, clientResult_pure_eq, clientState_pure_eq, memoryCost_pure]
      dsimp only
      rw [Finset.Ico_self, Finset.sum_empty]
      refine ⟨⟨rfl, fun _ _ _ => rfl, le_rfl, Nat.zero_le _, le_rfl,
        fun _ h => by omega, fun _ h => by omega,
        fun x => by simp [hzero_comp x.val x.isLt],
        fun x => by simp [hzero_comp x.val x.isLt],
        fun _ h => by omega,
        fun x _ hx => by simp [hzero_comp x.val x.isLt] at hx,
        fun x _ hx => by simp [hzero_comp x.val x.isLt] at hx⟩,
        rfl, fun x => by simp [hzero_comp x.val x.isLt], fun _ h => by omega, le_rfl⟩
    | succ k ih =>
      obtain ⟨hinv_k, hht_k, hlt_cid_k, hcov_k, hcost_k⟩ := ih (by omega)
      set st_k := (Memory.spec 0).clientResult s₀ (forRangeFoldProg 0 k (1, 0, 0) outerBody)
      set t_k := (Memory.spec 0).clientState s₀ (forRangeFoldProg 0 k (1, 0, 0) outerBody)
      set cid := st_k.1
      set head := st_k.2.1
      set tail := st_k.2.2
      let src : Fin n := ⟨k, hk⟩
      have hsrc_val : src.val = k := rfl
      rw [forRangeFoldProg_snoc 0 k (1, 0, 0) outerBody, Nat.zero_add,
        clientResult_bind_eq, clientState_bind_eq, memoryCost_bind']
      by_cases hc : t_k.mem (compBase + k) ≠ 0
      · have hres1 : (Memory.spec 0).clientResult t_k (outerBody k st_k) = st_k := by
          dsimp only [outerBody]
          rw [clientResult_bind_read, ite_eq_left_of_eq_true _ _ (eq_true hc), clientResult_pure_eq]
        have hst1 : (Memory.spec 0).clientState t_k (outerBody k st_k) = t_k := by
          dsimp only [outerBody]
          rw [clientState_bind_read, ite_eq_left_of_eq_true _ _ (eq_true hc), clientState_pure_eq]
        have hcost1 : memoryCost (outerBody k st_k) t_k = 1 := by
          dsimp only [outerBody]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_left_of_eq_true _ _ (eq_true hc), memoryCost_pure]
        rw [hres1, hst1]
        refine ⟨hinv_k, hht_k, hlt_cid_k, fun x hx => ?_, ?_⟩
        · by_cases hxk : x.val < k
          · exact hcov_k x hxk
          · have : x.val = k := by omega
            rw [this]; exact Nat.pos_of_ne_zero hc
        · change memoryCost (forRangeFoldProg 0 k (1, 0, 0) outerBody) s₀ +
            memoryCost (outerBody k st_k) t_k ≤ _
          rw [hcost1]
          have hck : memoryCost (forRangeFoldProg 0 k (1, 0, 0) outerBody) s₀ ≤
              3 * k + ∑ i ∈ Finset.Ico 0 st_k.2.1,
                if hi : t_k.mem (queueBase + i) < n then
                  vertexBfsCost G ⟨t_k.mem (queueBase + i), hi⟩ else 0 := hcost_k
          omega
      · push Not at hc
        have hc_src : t_k.mem (compBase + src.val) = 0 := hc
        have htail_lt_n : tail < n := by
          have hcard_le : tail ≤ (Finset.univ.erase src).card := by
            let f : Fin tail → Fin n := fun i =>
              ⟨t_k.mem (queueBase + i.val), hinv_k.queue_lt i.val i.isLt⟩
            have hf_inj : Function.Injective f := by
              intro a b hab
              exact Fin.ext (hinv_k.queue_inj a.val a.isLt b.val b.isLt (congrArg Fin.val hab))
            have hf_mem : ∀ i : Fin tail, f i ∈ Finset.univ.erase src := by
              intro i
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro hfeq
              have hpos := (hinv_k.visited_iff_queued src).mpr
                ⟨i.val, i.isLt, congrArg Fin.val hfeq⟩
              omega
            have hle := Finset.card_le_card_of_injOn (s := Finset.univ)
              (t := Finset.univ.erase src) f
              (fun i _ => hf_mem i) (fun a _ b _ h => hf_inj h)
            simpa using hle
          have hcard_er : (Finset.univ.erase src).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ src), Finset.card_univ, Fintype.card_fin]
          omega
        let t_seed : Memory.State :=
          ⟨Function.update (Function.update t_k.mem (compBase + k) cid) (queueBase + tail) k,
           t_k.frontier⟩
        have hseed_comp : ∀ x : Fin n,
            t_seed.mem (compBase + x.val) =
              if x = src then cid else t_k.mem (compBase + x.val) := by
          intro x
          dsimp only [t_seed]
          rw [Function.update_of_ne (by omega)]
          by_cases hxs : x = src
          · subst hxs; rw [hsrc_val, Function.update_self]; simp
          · have hne : compBase + x.val ≠ compBase + k := by
              intro h; exact hxs (Fin.ext (by omega))
            rw [Function.update_of_ne hne]; simp [hxs]
        have hseed_q : ∀ i < tail + 1,
            t_seed.mem (queueBase + i) = if i = tail then k else t_k.mem (queueBase + i) := by
          intro i hi
          dsimp only [t_seed]
          by_cases hit : i = tail
          · subst hit; simp [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [hit]
        have hsrc_not_q : ∀ i < tail, t_k.mem (queueBase + i) ≠ k := by
          intro i hi heq
          have hpos := (hinv_k.visited_iff_queued src).mpr ⟨i, hi, heq.trans hsrc_val.symm⟩
          omega
        have hinv_seed : BfsQueueInv G compBase queueBase ε s₀ cid head (tail + 1) t_seed := by
          refine ⟨hinv_k.frontier_eq, ?_, by omega, by omega, hinv_k.cid_pos, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_⟩
          · intro a hc' hq'
            dsimp only [t_seed]
            rw [Function.update_of_ne (hq' tail htail_lt_n), Function.update_of_ne (hc' k hk)]
            exact hinv_k.mem_outside a hc' hq'
          · intro i hi
            rw [hseed_q i hi]
            split_ifs
            · exact hk
            · exact hinv_k.queue_lt i (by omega)
          · intro i hi j hj heq
            rw [hseed_q i hi, hseed_q j hj] at heq
            split_ifs at heq with h1 h2
            · omega
            · exact absurd heq.symm (hsrc_not_q j (by omega))
            · exact absurd heq (hsrc_not_q i (by omega))
            · exact hinv_k.queue_inj i (by omega) j (by omega) heq
          · intro x
            rw [hseed_comp x]
            by_cases hxs : x = src
            · subst hxs
              simp only [↓reduceIte]
              exact ⟨fun _ => ⟨tail, Nat.lt_succ_self _, by
                rw [hseed_q tail (by omega), hsrc_val]; simp⟩, fun _ => hinv_k.cid_pos⟩
            · simp only [hxs, ↓reduceIte]
              rw [hinv_k.visited_iff_queued x]
              constructor
              · rintro ⟨i, hi, heq⟩
                exact ⟨i, by omega, by
                  rw [hseed_q i (by omega),
                    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
                  exact heq⟩
              · rintro ⟨i, hi, heq⟩
                rw [hseed_q i hi] at heq
                split_ifs at heq
                · exact absurd (Fin.ext (heq.symm.trans hsrc_val.symm)) hxs
                · exact ⟨i, by omega, heq⟩
          · intro x
            rw [hseed_comp x]
            split_ifs
            · exact le_rfl
            · exact hinv_k.comp_lt_cid x
          · intro i hi hq_lt y hadj_iy
            have hqi : t_seed.mem (queueBase + i) = t_k.mem (queueBase + i) := by
              rw [hseed_q i (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
            have hqi_lt : t_k.mem (queueBase + i) < n := hinv_k.queue_lt i (by omega)
            have hcomp_i : t_k.mem (compBase + y.val) =
                t_k.mem (compBase + t_k.mem (queueBase + i)) :=
              hinv_k.expanded_closed i hi hqi_lt y (by
                have : (⟨t_seed.mem (queueBase + i), hq_lt⟩ : Fin n) =
                    ⟨t_k.mem (queueBase + i), hqi_lt⟩ := Fin.ext hqi
                rwa [← this])
            have hpos_i : 0 < t_k.mem (compBase + t_k.mem (queueBase + i)) :=
              (hinv_k.visited_iff_queued ⟨t_k.mem (queueBase + i), hqi_lt⟩).mpr ⟨i, by omega, rfl⟩
            have hys : y ≠ src := by intro h; subst h; omega
            have his : (⟨t_k.mem (queueBase + i), hqi_lt⟩ : Fin n) ≠ src := by
              intro h; exact hsrc_not_q i (by omega) ((congrArg Fin.val h).trans hsrc_val)
            rw [hseed_comp y, ite_eq_right_of_eq_false _ _ (eq_false hys)]
            have hqi_eq : t_seed.mem (compBase + t_seed.mem (queueBase + i)) =
                t_k.mem (compBase + t_k.mem (queueBase + i)) := by
              rw [hqi]
              have := hseed_comp ⟨t_k.mem (queueBase + i), hqi_lt⟩
              rw [ite_eq_right_of_eq_false _ _ (eq_false his)] at this
              exact this
            rw [hqi_eq, hcomp_i]
          · intro x y hx_pos hxy
            rw [hseed_comp x] at hx_pos hxy
            rw [hseed_comp y] at hxy
            by_cases hxs : x = src <;> by_cases hys : y = src
            · subst hxs; subst hys; exact SimpleGraph.Reachable.refl _
            · subst hxs
              simp only [↓reduceIte, hys] at hxy
              have := hlt_cid_k y; omega
            · subst hys
              simp only [hxs, ↓reduceIte] at hxy
              have := hlt_cid_k x; omega
            · simp only [hxs, hys, ↓reduceIte] at hx_pos hxy
              exact hinv_k.comp_sound x y hx_pos hxy
          · intro x y hx_pos hx_lt hreach
            rw [hseed_comp x] at hx_pos hx_lt ⊢
            rw [hseed_comp y]
            have hxs : x ≠ src := by intro h; subst h; simp at hx_lt
            simp only [hxs, ↓reduceIte] at hx_pos hx_lt ⊢
            have hy_eq := hinv_k.comp_complete_closed x y hx_pos hx_lt hreach
            have hys : y ≠ src := by intro h; subst h; omega
            simp [hys, hy_eq]
        have hdrain := bfsDrainProg_spec hA hcsr hoff_lt hedge_lt hmark_lt hlight_lt hcomp_lt
          hzero_mark hlight cid (n - head) head (tail + 1) t_seed le_rfl hinv_seed
        set res_d := (Memory.spec 0).clientResult t_seed
          (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
            ε cid (n - head) head (tail + 1))
        set t_d := (Memory.spec 0).clientState t_seed
          (bfsDrainProg offBase edgeBase markBase isLightBase compBase queueBase
            ε cid (n - head) head (tail + 1))
        obtain ⟨hinv_d, heq_d, htail_le_d, hq_pres_d, hcost_d⟩ := hdrain
        have hclosed_all : ∀ x y : Fin n, 0 < t_d.mem (compBase + x.val) →
            (sparsifiedGraph G ε).Reachable x y →
            t_d.mem (compBase + y.val) = t_d.mem (compBase + x.val) := by
          intro x y hx_pos hreach
          rcases hreach with ⟨p⟩
          induction p with
          | nil => rfl
          | @cons a b c hab pbc ih_p =>
            obtain ⟨i, hi, hqi⟩ := (hinv_d.visited_iff_queued a).mp hx_pos
            have hi_head : i < res_d.1 := heq_d.symm ▸ hi
            have hqi_lt : t_d.mem (queueBase + i) < n := hinv_d.queue_lt i hi
            have hab' : (sparsifiedGraph G ε).Adj ⟨t_d.mem (queueBase + i), hqi_lt⟩ b := by
              have : (⟨t_d.mem (queueBase + i), hqi_lt⟩ : Fin n) = a := Fin.ext hqi
              rwa [this]
            have hcb : t_d.mem (compBase + b.val) = t_d.mem (compBase + a.val) := by
              simpa only [hqi] using hinv_d.expanded_closed i hi_head hqi_lt b hab'
            exact (ih_p (hcb.symm ▸ hx_pos)).trans hcb
        have hres1 : (Memory.spec 0).clientResult t_k (outerBody k st_k) =
            (cid + 1, res_d.1, res_d.2) := by
          dsimp only [outerBody]
          rw [clientResult_bind_read, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            clientResult_bind_write, clientResult_bind_write, clientResult_bind_eq,
            clientResult_pure_eq]
        have hst1 : (Memory.spec 0).clientState t_k (outerBody k st_k) = t_d := by
          dsimp only [outerBody]
          rw [clientState_bind_read, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            clientState_bind_write, clientState_bind_write, clientState_bind_eq,
            clientState_pure_eq]
        have hcost1 : memoryCost (outerBody k st_k) t_k ≤
            3 + ∑ i ∈ Finset.Ico head res_d.1,
              if hi : t_d.mem (queueBase + i) < n then
                vertexBfsCost G ⟨t_d.mem (queueBase + i), hi⟩ else 0 := by
          dsimp only [outerBody]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_pure]
          change 1 + (1 + (1 + (memoryCost (bfsDrainProg offBase edgeBase markBase isLightBase
            compBase queueBase ε cid (n - head) head (tail + 1)) t_seed + 0))) ≤ _
          omega
        rw [hres1, hst1]
        refine ⟨⟨hinv_d.frontier_eq, hinv_d.mem_outside, hinv_d.head_le_tail, hinv_d.tail_le_n,
          by omega, hinv_d.queue_lt, hinv_d.queue_inj, hinv_d.visited_iff_queued,
          fun x => Nat.le_succ_of_le (hinv_d.comp_lt_cid x),
          hinv_d.expanded_closed, hinv_d.comp_sound,
          fun x y hx _ hr => hclosed_all x y hx hr⟩,
          heq_d, fun x => Nat.lt_succ_of_le (hinv_d.comp_lt_cid x), ?_, ?_⟩
        · intro x hx
          by_cases hxk : x.val < k
          · obtain ⟨i, hi, hqi⟩ := (hinv_k.visited_iff_queued x).mp (hcov_k x hxk)
            refine (hinv_d.visited_iff_queued x).mpr ⟨i, by omega, ?_⟩
            rw [hq_pres_d i (by omega), hseed_q i (by omega),
              ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hqi]
          · have hxeq : x = src := Fin.ext (by omega)
            subst hxeq
            refine (hinv_d.visited_iff_queued src).mpr ⟨tail, by omega, ?_⟩
            rw [hq_pres_d tail (Nat.lt_succ_self _), hseed_q tail (Nat.lt_succ_self _), hsrc_val]
            simp
        · have hq_agree : ∀ i ∈ Finset.Ico 0 head,
              t_d.mem (queueBase + i) = t_k.mem (queueBase + i) := by
            intro i hi
            rw [Finset.mem_Ico] at hi
            rw [hq_pres_d i (by omega), hseed_q i (by omega),
              ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          have hsum_eq : (∑ i ∈ Finset.Ico 0 head,
                if hi : t_k.mem (queueBase + i) < n then
                  vertexBfsCost G ⟨t_k.mem (queueBase + i), hi⟩ else 0) =
              ∑ i ∈ Finset.Ico 0 head,
                if hi : t_d.mem (queueBase + i) < n then
                  vertexBfsCost G ⟨t_d.mem (queueBase + i), hi⟩ else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hq_agree i hi]
          have hhead_le_res : head ≤ res_d.1 := by omega
          have hsum_split : (∑ i ∈ Finset.Ico 0 head,
                if hi : t_d.mem (queueBase + i) < n then
                  vertexBfsCost G ⟨t_d.mem (queueBase + i), hi⟩ else 0) +
              (∑ i ∈ Finset.Ico head res_d.1,
                if hi : t_d.mem (queueBase + i) < n then
                  vertexBfsCost G ⟨t_d.mem (queueBase + i), hi⟩ else 0) =
              ∑ i ∈ Finset.Ico 0 res_d.1,
                if hi : t_d.mem (queueBase + i) < n then
                  vertexBfsCost G ⟨t_d.mem (queueBase + i), hi⟩ else 0 :=
            Finset.sum_Ico_consecutive _ (Nat.zero_le head) hhead_le_res
          change memoryCost (forRangeFoldProg 0 k (1, 0, 0) outerBody) s₀ +
            memoryCost (outerBody k st_k) t_k ≤
            3 * (k + 1) + ∑ i ∈ Finset.Ico 0 res_d.1,
              if hi : t_d.mem (queueBase + i) < n then
                vertexBfsCost G ⟨t_d.mem (queueBase + i), hi⟩ else 0
          have hck : memoryCost (forRangeFoldProg 0 k (1, 0, 0) outerBody) s₀ ≤
              3 * k + ∑ i ∈ Finset.Ico 0 head,
                if hi : t_k.mem (queueBase + i) < n then
                  vertexBfsCost G ⟨t_k.mem (queueBase + i), hi⟩ else 0 := hcost_k
          omega
  obtain ⟨hinv_n, hht_n, hlt_cid_n, hcov_n, hcost_n⟩ := houter n le_rfl
  set st_n := (Memory.spec 0).clientResult s₀ (forRangeFoldProg 0 n (1, 0, 0) outerBody)
  set t_n := (Memory.spec 0).clientState s₀ (forRangeFoldProg 0 n (1, 0, 0) outerBody)
  have hst_eq : (Memory.spec 0).clientState s₀
      (bfsComponentsProg n offBase edgeBase markBase isLightBase compBase queueBase ε) = t_n := by
    unfold bfsComponentsProg
    rw [clientState_bind_eq, clientState_pure_eq]
  have hcost_eq : memoryCost
      (bfsComponentsProg n offBase edgeBase markBase isLightBase compBase queueBase ε) s₀ =
      memoryCost (forRangeFoldProg 0 n (1, 0, 0) outerBody) s₀ := by
    unfold bfsComponentsProg
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  refine ⟨hst_eq ▸ hinv_n.frontier_eq, ?_, ?_⟩
  · rw [hst_eq]
    intro u v
    have hu_pos : 0 < t_n.mem (compBase + u.val) := hcov_n u u.isLt
    exact ⟨fun heq => hinv_n.comp_sound u v hu_pos heq,
      fun hr => (hinv_n.comp_complete_closed u v hu_pos (hlt_cid_n u) hr).symm⟩
  · rw [hcost_eq]
    have hsum_le : (∑ i ∈ Finset.Ico 0 st_n.2.1,
          if hi : t_n.mem (queueBase + i) < n then
            vertexBfsCost G ⟨t_n.mem (queueBase + i), hi⟩ else 0) ≤
        ∑ u : Fin n, vertexBfsCost G u := by
      have hlen_le : st_n.2.1 ≤ n := hht_n.symm ▸ hinv_n.tail_le_n
      by_cases hn : n = 0
      · have h0 : st_n.2.1 = 0 := by omega
        rw [h0, Finset.Ico_self, Finset.sum_empty]
        exact Nat.zero_le _
      · let f : ℕ → Fin n := fun i =>
          if hi : i < st_n.2.1 then ⟨t_n.mem (queueBase + i), hinv_n.queue_lt i (hht_n ▸ hi)⟩
          else ⟨0, Nat.pos_of_ne_zero hn⟩
        have hrewrite : (∑ i ∈ Finset.Ico 0 st_n.2.1,
              if hi : t_n.mem (queueBase + i) < n then
                vertexBfsCost G ⟨t_n.mem (queueBase + i), hi⟩ else 0) =
            ∑ i ∈ Finset.Ico 0 st_n.2.1, vertexBfsCost G (f i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < st_n.2.1 := (Finset.mem_Ico.mp hi).2
          have hq_lt : t_n.mem (queueBase + i) < n := hinv_n.queue_lt i (hht_n ▸ hi_lt)
          simp only [f, hi_lt, hq_lt, ↓reduceDIte]
        rw [hrewrite]
        have hinj : Set.InjOn f (Finset.Ico 0 st_n.2.1 : Set ℕ) := by
          intro i hi j hj heq
          have hi_lt : i < st_n.2.1 := (Finset.mem_Ico.mp hi).2
          have hj_lt : j < st_n.2.1 := (Finset.mem_Ico.mp hj).2
          simp only [f, hi_lt, hj_lt, ↓reduceDIte, Fin.mk.injEq] at heq
          exact hinv_n.queue_inj i (hht_n ▸ hi_lt) j (hht_n ▸ hj_lt) heq
        rw [← Finset.sum_image hinj]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hsum_v : ∑ u : Fin n, vertexBfsCost G u =
        4 * n + 11 * ∑ u : Fin n, G.degree u +
          4 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
      simp_rw [vertexBfsCost]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    omega

/-- Theorem `thm:offline:corr:clustering:complexity:time:space` (`main.tex:187-190`):
Running `offlineCCProg n offBase edgeBase ε` on any CSR adjacency-list representation of
$G^+$ (`CSRAt adj offBase edgeBase s.mem` laid out below `s.frontier`):
1. computes exact connected-component IDs of $\widetilde{G^+}$ matching `offlineClustering G ε`;
2. runs in time $O(|V| + |E^+| + D)$ (`memoryCost ≤ 19 * |V| + 36 * |E^+| + 16 * D + 5`),
   where $D = \sum_{e = \{u, v\} \in E^+} (\deg_{G^+}(u) + \deg_{G^+}(v))$;
3. uses $O(|V|)$ working memory (`s'.frontier - s.frontier = 5 * |V|`) beyond the input
   graph representation. -/
public theorem thm_offline_corr_clustering_complexity_time_space
    {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hA : AdjListRepresents adj G)
    {offBase edgeBase : ℕ} {s : Memory.State} (ε : ℝ)
    (hcsr : CSRAt adj offBase edgeBase s.mem)
    (hoff_lt : offBase + (n + 1) ≤ s.frontier)
    (hedge_lt : edgeBase + csrOffset adj n ≤ s.frontier) :
    let compBase := (Memory.spec 0).clientResult s (offlineCCProg n offBase edgeBase ε)
    let s' := (Memory.spec 0).clientState s (offlineCCProg n offBase edgeBase ε)
    (∀ u v : Fin n, s'.mem (compBase + u.val) = s'.mem (compBase + v.val) ↔
      (sparsifiedGraph G ε).Reachable u v) ∧
    ({ C : Set (Fin n) | ∃ u : Fin n,
        C = { w : Fin n | s'.mem (compBase + w.val) = s'.mem (compBase + u.val) } } =
      offlineClustering G ε) ∧
    memoryCost (offlineCCProg n offBase edgeBase ε) s ≤
      19 * n + 36 * G.edgeFinset.card +
        16 * (∑ e ∈ G.edgeFinset, edgeDegSum G e) + 5 ∧
    s'.frontier - s.frontier = 5 * n := by
  let b0 := s.frontier
  let s1 := (Memory.spec 0).clientState s (Memory.alloc n)
  let s2 := (Memory.spec 0).clientState s1 (Memory.alloc n)
  let s3 := (Memory.spec 0).clientState s2 (Memory.alloc n)
  let s4 := (Memory.spec 0).clientState s3 (Memory.alloc n)
  let s5 := (Memory.spec 0).clientState s4 (Memory.alloc n)
  have hfr1 : s1.frontier = b0 + n := by
    dsimp only [s1, b0]; rw [clientState_alloc_eq]
  have hfr2 : s2.frontier = b0 + 2 * n := by
    dsimp only [s2]; rw [clientState_alloc_eq]; dsimp only; omega
  have hfr3 : s3.frontier = b0 + 3 * n := by
    dsimp only [s3]; rw [clientState_alloc_eq]; dsimp only; omega
  have hfr4 : s4.frontier = b0 + 4 * n := by
    dsimp only [s4]; rw [clientState_alloc_eq]; dsimp only; omega
  have hfr5 : s5.frontier = b0 + 5 * n := by
    dsimp only [s5]; rw [clientState_alloc_eq]; dsimp only; omega
  have hmem_step : ∀ (t : Memory.State) (a : ℕ),
      ((Memory.spec 0).clientState t (Memory.alloc n)).mem a =
        if t.frontier ≤ a ∧ a < t.frontier + n then 0 else t.mem a := by
    intro t a; rw [clientState_alloc_eq]
  have hmem5_lt : ∀ a < b0, s5.mem a = s.mem a := by
    intro a ha
    change ((Memory.spec 0).clientState s4 (Memory.alloc n)).mem a = s.mem a
    rw [hmem_step, hfr4, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s3 (Memory.alloc n)).mem a = s.mem a
    rw [hmem_step, hfr3, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s2 (Memory.alloc n)).mem a = s.mem a
    rw [hmem_step, hfr2, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s1 (Memory.alloc n)).mem a = s.mem a
    rw [hmem_step, hfr1, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s (Memory.alloc n)).mem a = s.mem a
    rw [hmem_step, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hcsr5 : CSRAt adj offBase edgeBase s5.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hmem5_lt _ (by omega)]; exact hcsr.1 u hu
    · have hk_lt : csrOffset adj u.val + k < csrOffset adj n := by
        have h1 := csrOffset_succ adj u.isLt
        simp only [Fin.eta] at h1
        have h2 := csrOffset_mono adj (by omega : u.val + 1 ≤ n)
        omega
      rw [Nat.add_assoc, hmem5_lt _ (by omega), ← Nat.add_assoc]
      exact hcsr.2 u k hk
  have hzero_mark5 : ∀ w < n, s5.mem (b0 + w) = 0 := by
    intro w hw
    change ((Memory.spec 0).clientState s4 (Memory.alloc n)).mem (b0 + w) = 0
    rw [hmem_step, hfr4, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s3 (Memory.alloc n)).mem (b0 + w) = 0
    rw [hmem_step, hfr3, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s2 (Memory.alloc n)).mem (b0 + w) = 0
    rw [hmem_step, hfr2, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s1 (Memory.alloc n)).mem (b0 + w) = 0
    rw [hmem_step, hfr1, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s (Memory.alloc n)).mem (b0 + w) = 0
    rw [hmem_step, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  have hzero_comp5 : ∀ w < n, s5.mem (b0 + 3 * n + w) = 0 := by
    intro w hw
    change ((Memory.spec 0).clientState s4 (Memory.alloc n)).mem (b0 + 3 * n + w) = 0
    rw [hmem_step, hfr4, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change ((Memory.spec 0).clientState s3 (Memory.alloc n)).mem (b0 + 3 * n + w) = 0
    rw [hmem_step, hfr3, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  have hp1 := computeAgreeCountsProg_spec hA hcsr5 (ε := ε)
    (offBase := offBase) (edgeBase := edgeBase) (markBase := b0) (agreeCntBase := b0 + n)
    hoff_lt hedge_lt (by omega) hzero_mark5
  set s6 := (Memory.spec 0).clientState s5
    (computeAgreeCountsProg n offBase edgeBase b0 (b0 + n) ε)
  obtain ⟨hfr6, hout6, hagree6, hcost6⟩ := hp1
  have hcsr6 : CSRAt adj offBase edgeBase s6.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hout6 _ (fun z hz => by omega)]; exact hcsr5.1 u hu
    · have hk_lt : csrOffset adj u.val + k < csrOffset adj n := by
        have h1 := csrOffset_succ adj u.isLt
        simp only [Fin.eta] at h1
        have h2 := csrOffset_mono adj (by omega : u.val + 1 ≤ n)
        omega
      rw [Nat.add_assoc, hout6 _ (fun z hz => by omega), ← Nat.add_assoc]
      exact hcsr5.2 u k hk
  have hp2 := computeLightnessProg_spec hA hcsr6 (ε := ε)
    (offBase := offBase) (edgeBase := edgeBase) (agreeCntBase := b0 + n) (isLightBase := b0 + 2 * n)
    (by omega) (by omega) hagree6
  set s7 := (Memory.spec 0).clientState s6
    (computeLightnessProg n offBase (b0 + n) (b0 + 2 * n) ε)
  obtain ⟨hfr7, hout7, hlight7, hcost7⟩ := hp2
  have hcsr7 : CSRAt adj offBase edgeBase s7.mem := by
    refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
    · rw [hout7 _ (fun z hz => by omega)]; exact hcsr6.1 u hu
    · have hk_lt : csrOffset adj u.val + k < csrOffset adj n := by
        have h1 := csrOffset_succ adj u.isLt
        simp only [Fin.eta] at h1
        have h2 := csrOffset_mono adj (by omega : u.val + 1 ≤ n)
        omega
      rw [Nat.add_assoc, hout7 _ (fun z hz => by omega), ← Nat.add_assoc]
      exact hcsr6.2 u k hk
  have hzero_mark7 : ∀ w < n, s7.mem (b0 + w) = 0 := fun w hw => by
    rw [hout7 _ (fun z hz => by omega), hout6 _ (fun z hz => by omega)]
    exact hzero_mark5 w hw
  have hzero_comp7 : ∀ w < n, s7.mem (b0 + 3 * n + w) = 0 := fun w hw => by
    rw [hout7 _ (fun z hz => by omega), hout6 _ (fun z hz => by omega)]
    exact hzero_comp5 w hw
  have hp3 := bfsComponentsProg_spec hA hcsr7 (ε := ε)
    (offBase := offBase) (edgeBase := edgeBase) (markBase := b0)
    (isLightBase := b0 + 2 * n) (compBase := b0 + 3 * n) (queueBase := b0 + 4 * n)
    hoff_lt hedge_lt (by omega) (by omega) (by omega) hzero_mark7 hzero_comp7 hlight7
  set s8 := (Memory.spec 0).clientState s7
    (bfsComponentsProg n offBase edgeBase b0 (b0 + 2 * n) (b0 + 3 * n) (b0 + 4 * n) ε)
  obtain ⟨hfr8, hcomp8, hcost8⟩ := hp3
  have hres_all : (Memory.spec 0).clientResult s (offlineCCProg n offBase edgeBase ε) =
      b0 + 3 * n := by
    unfold offlineCCProg
    rw [clientResult_bind_eq, clientResult_alloc_eq,
      clientResult_bind_eq, clientResult_alloc_eq,
      clientResult_bind_eq, clientResult_alloc_eq,
      clientResult_bind_eq, clientResult_alloc_eq,
      clientResult_bind_eq, clientResult_alloc_eq,
      clientResult_bind_eq, clientResult_bind_eq, clientResult_bind_eq, clientResult_pure_eq]
    exact hfr3
  have hst_all : (Memory.spec 0).clientState s (offlineCCProg n offBase edgeBase ε) = s8 := by
    unfold offlineCCProg
    rw [clientState_bind_eq, clientResult_alloc_eq,
      clientState_bind_eq, clientResult_alloc_eq,
      clientState_bind_eq, clientResult_alloc_eq,
      clientState_bind_eq, clientResult_alloc_eq,
      clientState_bind_eq, clientResult_alloc_eq]
    change (Memory.spec 0).clientState s5
      (computeAgreeCountsProg n offBase edgeBase b0 s1.frontier ε >>= fun _ =>
        computeLightnessProg n offBase s1.frontier s2.frontier ε >>= fun _ =>
        bfsComponentsProg n offBase edgeBase b0 s2.frontier s3.frontier s4.frontier ε >>= fun _ =>
        pure s3.frontier) = s8
    rw [hfr1, hfr2, hfr3, hfr4, clientState_bind_eq, clientState_bind_eq, clientState_bind_eq,
      clientState_pure_eq]
  have hcost_all : memoryCost (offlineCCProg n offBase edgeBase ε) s ≤
      19 * n + 36 * G.edgeFinset.card +
        16 * (∑ e ∈ G.edgeFinset, edgeDegSum G e) + 5 := by
    unfold offlineCCProg
    rw [memoryCost_bind', memoryCost_alloc, clientResult_alloc_eq,
      memoryCost_bind', memoryCost_alloc, clientResult_alloc_eq,
      memoryCost_bind', memoryCost_alloc, clientResult_alloc_eq,
      memoryCost_bind', memoryCost_alloc, clientResult_alloc_eq,
      memoryCost_bind', memoryCost_alloc, clientResult_alloc_eq]
    change (n + 1) + ((n + 1) + ((n + 1) + ((n + 1) + ((n + 1) +
      memoryCost
        (computeAgreeCountsProg n offBase edgeBase b0 s1.frontier ε >>= fun _ =>
          computeLightnessProg n offBase s1.frontier s2.frontier ε >>= fun _ =>
          bfsComponentsProg n offBase edgeBase b0 s2.frontier s3.frontier s4.frontier ε >>=
          fun _ => pure s3.frontier) s5)))) ≤ _
    rw [hfr1, hfr2, hfr3, hfr4, memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure]
    change (n + 1) + ((n + 1) + ((n + 1) + ((n + 1) + ((n + 1) +
      (memoryCost (computeAgreeCountsProg n offBase edgeBase b0 (b0 + n) ε) s5 +
        (memoryCost (computeLightnessProg n offBase (b0 + n) (b0 + 2 * n) ε) s6 +
          (memoryCost (bfsComponentsProg n offBase edgeBase b0 (b0 + 2 * n) (b0 + 3 * n)
            (b0 + 4 * n) ε) s7 + 0))))))) ≤ _
    have hdeg_sum : ∑ u : Fin n, G.degree u = 2 * G.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hD := sum_sum_add_degree_eq_two_mul_edgeDegSum G
    omega
  have hreach_all : ∀ u v : Fin n,
      ((Memory.spec 0).clientState s (offlineCCProg n offBase edgeBase ε)).mem
          ((Memory.spec 0).clientResult s (offlineCCProg n offBase edgeBase ε) + u.val) =
        ((Memory.spec 0).clientState s (offlineCCProg n offBase edgeBase ε)).mem
          ((Memory.spec 0).clientResult s (offlineCCProg n offBase edgeBase ε) + v.val) ↔
        (sparsifiedGraph G ε).Reachable u v := by
    rw [hres_all, hst_all]; exact hcomp8
  refine ⟨hreach_all, ?_, hcost_all, ?_⟩
  · ext C
    simp only [Set.mem_ofPred_eq, mem_offlineClustering_iff]
    constructor <;> rintro ⟨u, rfl⟩
    · refine ⟨u, ?_⟩
      ext w
      simp only [Set.mem_ofPred_eq]
      exact (hreach_all w u).trans ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
    · refine ⟨u, ?_⟩
      ext w
      simp only [Set.mem_ofPred_eq]
      exact ((hreach_all w u).trans ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩).symm
  · rw [hst_all, hfr8, hfr7, hfr6, hfr5]; omega

end OfflineProofs

end Papers.arxiv_2211_07000

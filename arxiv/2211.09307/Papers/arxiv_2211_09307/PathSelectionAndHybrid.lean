module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Martina Cardone,
   Christina Fragouli, "Proactive Resilient Transmission and Scheduling Mechanisms for mmWave
   Networks", arXiv:2211.09307 (v1), https://arxiv.org/abs/2211.09307. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2211_09307.Defs
public import Papers.arxiv_2211_09307.LPProperties

import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Path Selection Algorithms and Remark 8

Formalization of Section IV.A and the Appendix path-selection algorithms of `arXiv:2211.09307v1`
under standard Lean axioms:
- Path average rate `C_p * S_p`, Algorithm 4 (`select_best_path`, ), and soundness.
- Algorithm 3 (`path_selection`, ): termination, `|P_s| ≤ 5N`, validity, distinctness.
- Example 5 (Fig. 1, ): suboptimality of `select_best_path`.
- Remark 8: Part 1 optimality under equal capacities + Dijkstra log-weight equivalence; Part 2
  4-node counterexample refuting the literal equal-blockage claim + sharp repairs (`q = 0`,
  equal-hop / layered networks).
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators Papers.arxiv_2211_09307
open TauCeti

universe u

/-! ### Section 1: Path average packet rate and walk-level quantities -/

section WalkMetrics
variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
private theorem ereal_coe_min (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) :=
  (le_total a b).elim (fun h ↦ by rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.2 h)])
    (fun h ↦ by rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.2 h)])
private theorem ereal_coe_mul_le_mul {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hp
  · simp
  · induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos hp]; exact bot_le
    | top => rw [top_le_iff.1 hxy]
    | coe rx => induction y with
      | bot => exact absurd hxy (not_le.2 (EReal.bot_lt_coe rx))
      | top => rw [EReal.coe_mul_top_of_pos hp]; exact le_top
      | coe ry =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hxy) hp.le
private theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ v : Fin 4, P v := fun v ↦ by fin_cases v <;> first | exact h0 | exact h1 | exact h2 | exact h3
private theorem fin5_forall {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ v : Fin 5, P v := fun v ↦ by
  fin_cases v <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
private theorem arrowWalk_comp_cons_comp {s x y t : Fin (N + 2)} (w₁ : ArrowWalk Q s x)
    (e : Q x y) (w₂ : ArrowWalk Q y t) :
    w₁.comp (((ArrowWalk.nil x).cons e).comp w₂) = (w₁.cons e).comp w₂ := by
  induction w₂ with | nil => rfl | cons _ e' ih => exact congrArg (·.cons e') ih
/-- Simple directed quiver induced by an adjacency relation `adj` on `Fin (N + 2)`. -/
abbrev SimpleQuiver {N : ℕ} (adj : Fin (N + 2) → Fin (N + 2) → Prop)
    (u v : Fin (N + 2)) : Type := PLift (adj u v)
/-- Average packet rate `C_p * S_p` of a simple source-to-destination path `p`. -/
@[expose] noncomputable def pathAvgRate (G : FD121Network Q) (p : SimplePath Q) : ℝ :=
  pathCap G p * pathSuccessProb G p
theorem pathAvgRate_def (G : FD121Network Q) (p : SimplePath Q) :
    pathAvgRate G p = pathCap G p * pathSuccessProb G p := rfl
theorem pathAvgRate_nonneg (G : FD121Network Q) (p : SimplePath Q) : 0 ≤ pathAvgRate G p :=
  mul_nonneg (pathCap_pos G p).le (pathSuccessProb_nonneg G p)
/-- Success probability `∏_{e ∈ w} (1 - p_e)` of an arbitrary directed walk `w`. -/
@[expose] def walkSuccessProb (G : FD121Network Q) {s t : Fin (N + 2)}
    (w : ArrowWalk Q s t) : ℝ := (w.arrows.map fun a ↦ 1 - G.blockProb a.2.2).prod
@[simp] theorem walkSuccessProb_cons (G : FD121Network Q) {s t x : Fin (N + 2)}
    (w : ArrowWalk Q s t) (e : Q t x) :
    walkSuccessProb G (w.cons e) = walkSuccessProb G w * (1 - G.blockProb e) := by
  simp [walkSuccessProb]
private theorem walkSuccessProb_nonneg (G : FD121Network Q) {s t : Fin (N + 2)}
    (w : ArrowWalk Q s t) : 0 ≤ walkSuccessProb G w :=
  List.prod_nonneg fun _ hx ↦ by
    rcases List.mem_map.1 hx with ⟨a, _, rfl⟩; linarith [G.blockProb_le_one a.2.2]
private theorem walkSuccessProb_le_one (G : FD121Network Q) {s t : Fin (N + 2)}
    (w : ArrowWalk Q s t) : walkSuccessProb G w ≤ 1 := by
  induction w with
  | nil => simp [walkSuccessProb]
  | cons w e ih =>
    rw [walkSuccessProb_cons]
    nlinarith [G.blockProb_le_one e, G.blockProb_nonneg e, walkSuccessProb_nonneg G w]
private theorem walkSuccessProb_eq_one_of_zero (G : FD121Network Q)
    (h0 : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = 0) {s t : Fin (N + 2)}
    (w : ArrowWalk Q s t) : walkSuccessProb G w = 1 := by
  induction w with | nil => simp [walkSuccessProb] | cons w e ih => simp [ih, h0 e]
private theorem walkSuccessProb_eq_pow (G : FD121Network Q) {q : ℝ}
    (hq : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = q) {s t : Fin (N + 2)}
    (w : ArrowWalk Q s t) : walkSuccessProb G w = (1 - q) ^ w.arrows.length := by
  induction w with
  | nil => simp [walkSuccessProb]
  | cons w e ih =>
    rw [walkSuccessProb_cons, ih, hq e, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, pow_succ]
/-- Extended-real bottleneck capacity of a walk (`⊤` on the empty walk). -/
@[expose] noncomputable def walkCapEReal (G : FD121Network Q) {s t : Fin (N + 2)}
    (w : ArrowWalk Q s t) : EReal :=
  if h : w.arrows = [] then ⊤ else ((w.bottleneck G.cap h : ℝ) : EReal)
private theorem walkCapEReal_cons (G : FD121Network Q) {s t x : Fin (N + 2)}
    (w : ArrowWalk Q s t) (e : Q t x) :
    walkCapEReal G (w.cons e) = min (walkCapEReal G w) (G.cap e : EReal) := by
  have hne : (w.cons e).arrows ≠ [] := by simp
  have he_mem : (⟨t, x, e⟩ : Edge Q) ∈ (w.cons e).arrows := by
    rw [ArrowWalk.arrows_cons]; exact List.mem_append_right _ (List.mem_singleton_self _)
  rw [walkCapEReal, dite_eq_right hne]; by_cases hw : w.arrows = []
  · rw [walkCapEReal, dite_eq_left hw, min_eq_right le_top]; congr 1
    refine le_antisymm (ArrowWalk.bottleneck_le he_mem) (ArrowWalk.le_bottleneck_iff.2 fun a h ↦ ?_)
    simp only [ArrowWalk.arrows_cons, hw, List.nil_append, List.mem_singleton] at h; subst h; rfl
  · rw [walkCapEReal, dite_eq_right hw, ← ereal_coe_min]; congr 1
    refine le_antisymm (le_min (ArrowWalk.le_bottleneck_iff.2 fun a ha ↦ ArrowWalk.bottleneck_le
        (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha))
      (ArrowWalk.bottleneck_le he_mem)) (ArrowWalk.le_bottleneck_iff.2 fun a ha ↦ by
        rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
        exact ha.elim (fun h ↦ (min_le_left _ _).trans (ArrowWalk.bottleneck_le h))
          (fun h ↦ h ▸ min_le_right _ _))
/-- Extended-real walk score (`⊤` on empty walk, `walkCap * walkSuccessProb` otherwise). -/
@[expose] noncomputable def walkScore (G : FD121Network Q) {s t : Fin (N + 2)}
    (w : ArrowWalk Q s t) : EReal :=
  if h : w.arrows = [] then ⊤ else ((w.bottleneck G.cap h * walkSuccessProb G w : ℝ) : EReal)
private theorem walkScore_eq_pathAvgRate (G : FD121Network Q) (p : SimplePath Q) :
    walkScore G p.walk = (pathAvgRate G p : EReal) := by
  rw [walkScore, dite_eq_right p.arrows_ne_nil, pathAvgRate_def, pathCap_def]; rfl
private theorem walkScore_nonneg (G : FD121Network Q) {s t : Fin (N + 2)} (w : ArrowWalk Q s t) :
    (0 : EReal) ≤ walkScore G w := by
  rw [walkScore]; split_ifs with h
  · exact le_top
  · exact EReal.coe_le_coe_iff.2 (mul_nonneg
      (ArrowWalk.lt_bottleneck_iff.2 fun a _ ↦ G.cap_pos a.2.2).le (walkSuccessProb_nonneg G w))
private theorem walkScore_comp_le_left (G : FD121Network Q) {s t x : Fin (N + 2)}
    (w₁ : ArrowWalk Q s t) (w₂ : ArrowWalk Q t x) : walkScore G (w₁.comp w₂) ≤ walkScore G w₁ := by
  by_cases h₁ : w₁.arrows = []
  · rw [show walkScore G w₁ = ⊤ from dite_eq_left h₁]; exact le_top
  · have h₁₂ : (w₁.comp w₂).arrows ≠ [] := by
      rw [ArrowWalk.arrows_comp]; exact List.append_ne_nil_of_left_ne_nil h₁ _
    rw [walkScore, dite_eq_right h₁₂, walkScore, dite_eq_right h₁, EReal.coe_le_coe_iff]
    exact mul_le_mul (ArrowWalk.le_bottleneck_iff.2 fun a ha ↦ ArrowWalk.bottleneck_le
        (by rw [ArrowWalk.arrows_comp]; exact List.mem_append_left _ ha))
      (by rw [walkSuccessProb, ArrowWalk.arrows_comp, List.map_append, List.prod_append]
          exact mul_le_of_le_one_right (walkSuccessProb_nonneg G w₁) (walkSuccessProb_le_one G w₂))
      (walkSuccessProb_nonneg G _) (ArrowWalk.lt_bottleneck_iff.2 fun a _ ↦ G.cap_pos a.2.2).le
private theorem pathCap_eq_of_mem (G : FD121Network Q) (p : SimplePath Q) (c : ℝ)
    (a₀ : Edge Q) (ha₀ : a₀ ∈ p.walk.arrows) (hc : G.cap a₀.2.2 = c)
    (hle : ∀ a ∈ p.walk.arrows, c ≤ G.cap a.2.2) : pathCap G p = c :=
  le_antisymm (hc ▸ pathCap_le_cap G p ha₀) ((le_pathCap_iff G p).2 hle)
end WalkMetrics

/-! ### Section 2: Algorithm 4 (`select_best_path`, ) and soundness -/
section SelectBestPath
variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
/-- Predicate holding when `u → v` exists in `Q` and has not been removed in `removed`. -/
@[expose] def HasActiveEdge (Q : Fin (N + 2) → Fin (N + 2) → Type u)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) (u v : Fin (N + 2)) : Prop :=
  Nonempty (Q u v) ∧ (u, v) ∉ removed
/-- Internal state of the best-path selection procedure. -/
@[ext] structure PathSelState (N : ℕ) where
  /-- Set of settled (visited) vertices `K`. -/
  K : Finset (Fin (N + 2))
  /-- Current best average-rate score `weight[v]`. -/
  weight : Fin (N + 2) → EReal
  /-- Bottleneck capacity `capacity[v]` of the stored path to `v`. -/
  capacity : Fin (N + 2) → EReal
  /-- Success probability `success[v]` of the stored path to `v`. -/
  success : Fin (N + 2) → ℝ
  /-- Predecessor pointer `previous[v]` along the stored path to `v`. -/
  previous : Fin (N + 2) → Option (Fin (N + 2))
/-- Initial state of the best-path selection procedure. -/
@[expose] noncomputable def initPathSelState (N : ℕ) : PathSelState N :=
  ⟨∅, fun v ↦ if v = sourceNode N then ⊤ else ⊥, fun v ↦ if v = sourceNode N then ⊤ else ⊥,
    fun _ ↦ 1, fun _ ↦ none⟩
/-- Candidate success probability `a = success[u] * (1 - p_{v,u})` when relaxing edge `e`. -/
@[expose] def relaxSuccess (G : FD121Network Q) (st : PathSelState N)
    {u v : Fin (N + 2)} (e : Q u v) : ℝ := st.success u * (1 - G.blockProb e)
/-- Candidate bottleneck capacity `b = min(capacity[u], ℓ_{v,u})` when relaxing edge `e`. -/
@[expose] noncomputable def relaxCap (G : FD121Network Q) (st : PathSelState N)
    {u v : Fin (N + 2)} (e : Q u v) : EReal := min (st.capacity u) (G.cap e : EReal)
/-- Candidate average-rate score `a * b` when relaxing edge `e`. -/
@[expose] noncomputable def relaxWeight (G : FD121Network Q) (st : PathSelState N)
    {u v : Fin (N + 2)} (e : Q u v) : EReal := (relaxSuccess G st e : EReal) * relaxCap G st e

private noncomputable def maxWeightSet {N : ℕ} (K : Finset (Fin (N + 2)))
    (weight : Fin (N + 2) → EReal) (hne : (Finset.univ \ K).Nonempty) : Finset (Fin (N + 2)) :=
  (Finset.univ \ K).filter fun v ↦ weight v = (Finset.univ \ K).sup' hne weight
private theorem maxWeightSet_nonempty {K : Finset (Fin (N + 2))} {weight : Fin (N + 2) → EReal}
    {hne : (Finset.univ \ K).Nonempty} : (maxWeightSet K weight hne).Nonempty := by
  classical
  obtain ⟨v, hv, hvw⟩ := Finset.exists_mem_eq_sup' hne weight
  exact ⟨v, Finset.mem_filter.2 ⟨hv, hvw.symm⟩⟩
/-- Deterministic choice of `u ∉ K` maximizing `weight u` (ties broken by smallest index). -/
noncomputable def pickMaxUnvisited {N : ℕ} (K : Finset (Fin (N + 2)))
    (weight : Fin (N + 2) → EReal) (hne : (Finset.univ \ K).Nonempty) : Fin (N + 2) :=
  (maxWeightSet K weight hne).min' maxWeightSet_nonempty
private theorem pickMaxUnvisited_notMem {K : Finset (Fin (N + 2))} {weight : Fin (N + 2) → EReal}
    {hne : (Finset.univ \ K).Nonempty} : pickMaxUnvisited K weight hne ∉ K := by
  classical exact (Finset.mem_sdiff.1 (Finset.mem_filter.1
    (Finset.min'_mem (maxWeightSet K weight hne) maxWeightSet_nonempty)).1).2
private theorem le_weight_pickMaxUnvisited {K : Finset (Fin (N + 2))} {weight : Fin (N + 2) → EReal}
    {hne : (Finset.univ \ K).Nonempty} {v : Fin (N + 2)} (hv : v ∉ K) :
    weight v ≤ weight (pickMaxUnvisited K weight hne) := by
  classical
  have hm := Finset.mem_filter.1 (Finset.min'_mem (maxWeightSet K weight hne) maxWeightSet_nonempty)
  change weight v ≤ weight ((maxWeightSet K weight hne).min' maxWeightSet_nonempty)
  rw [hm.2]; exact Finset.le_sup' weight (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩)
private theorem pickMaxUnvisited_eq_of_min_max {K : Finset (Fin (N + 2))}
    {weight : Fin (N + 2) → EReal} {hne : (Finset.univ \ K).Nonempty} {u : Fin (N + 2)}
    (hu : u ∉ K) (hmax : ∀ v, v ∉ K → weight v ≤ weight u)
    (hmin : ∀ v, v ∉ K → weight v = weight u → u ≤ v) : pickMaxUnvisited K weight hne = u := by
  classical
  have hsup : (Finset.univ \ K).sup' hne weight = weight u :=
    le_antisymm (Finset.sup'_le _ _ fun v hv ↦ hmax v (Finset.mem_sdiff.1 hv).2)
      (Finset.le_sup' weight (Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hu⟩))
  unfold pickMaxUnvisited
  refine le_antisymm (Finset.min'_le _ u
      (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hu⟩, hsup.symm⟩)) ?_
  have hf := Finset.mem_filter.1 (Finset.min'_mem (maxWeightSet K weight hne) maxWeightSet_nonempty)
  exact hmin _ (Finset.mem_sdiff.1 hf.1).2 (hf.2.trans hsup)
private noncomputable def relaxVertex (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) (st : PathSelState N)
    (K' : Finset (Fin (N + 2))) (u v : Fin (N + 2)) :
    EReal × EReal × ℝ × Option (Fin (N + 2)) :=
  @dite _ (v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q removed u v) (Classical.propDecidable _)
    (fun hv ↦ let e : Q u v := Classical.choice hv.2.2.1; let w := relaxWeight G st e
      @ite _ (st.weight v < w) (Classical.propDecidable _)
        (w, relaxCap G st e, relaxSuccess G st e, some u)
        (st.weight v, st.capacity v, st.success v, st.previous v))
    (fun _ ↦ (st.weight v, st.capacity v, st.success v, st.previous v))
/-- Single relaxation iteration of the best-path selection loop. -/
noncomputable def selectBestPathStep (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) (st : PathSelState N) : PathSelState N :=
  if hne : (Finset.univ \ st.K).Nonempty then
    let u := pickMaxUnvisited st.K st.weight hne; let K' := insert u st.K
    ⟨K', fun v ↦ (relaxVertex G removed st K' u v).1, fun v ↦ (relaxVertex G removed st K' u v).2.1,
      fun v ↦ (relaxVertex G removed st K' u v).2.2.1,
      fun v ↦ (relaxVertex G removed st K' u v).2.2.2⟩
  else st
/-- Execute all `N + 2` iterations of the best-path selection loop avoiding `removed`. -/
noncomputable def selectBestPathRun (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) : PathSelState N :=
  (selectBestPathStep G removed)^[N + 2] (initPathSelState N)
/-- Reconstruct a directed walk from `sourceNode N` to `v` by following `prev` backwards. -/
noncomputable def reconstructWalkAux (Q : Fin (N + 2) → Fin (N + 2) → Type u)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) (prev : Fin (N + 2) → Option (Fin (N + 2))) :
    ℕ → (v : Fin (N + 2)) → Option (ArrowWalk Q (sourceNode N) v)
  | 0, v => if h : v = sourceNode N then
      some (h.symm ▸ (ArrowWalk.nil (sourceNode N) : ArrowWalk Q (sourceNode N) (sourceNode N)))
    else none
  | fuel + 1, v => if h : v = sourceNode N then
      some (h.symm ▸ (ArrowWalk.nil (sourceNode N) : ArrowWalk Q (sourceNode N) (sourceNode N)))
    else match prev v with
      | none => none
      | some u => @dite _ (HasActiveEdge Q removed u v) (Classical.propDecidable _)
          (fun he ↦ match reconstructWalkAux Q removed prev fuel u with
            | none => none | some w => some (w.cons (Classical.choice he.1))) (fun _ ↦ none)
/-- Reconstruct a simple source-to-destination path from the predecessor map `prev`. -/
noncomputable def reconstructPath (Q : Fin (N + 2) → Fin (N + 2) → Type u)
    (removed : Finset (Fin (N + 2) × Fin (N + 2)))
    (prev : Fin (N + 2) → Option (Fin (N + 2))) : Option (SimplePath Q) :=
  match reconstructWalkAux Q removed prev (N + 2) (destNode N) with
  | none => none
  | some w => @dite _ w.IsPath (Classical.propDecidable _) (fun hw ↦ some ⟨w, hw⟩) (fun _ ↦ none)
/-- Best-path selection procedure restricted to active edges avoiding `removed`. -/
@[expose] noncomputable def selectBestPathOn (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) : Option (SimplePath Q) :=
  reconstructPath Q removed (selectBestPathRun G removed).previous
/-- Best-path selection procedure on the full network `G`. -/
@[expose] noncomputable def selectBestPath (G : FD121Network Q) : Option (SimplePath Q) :=
  selectBestPathOn G ∅
theorem selectBestPath_def (G : FD121Network Q) : selectBestPath G = selectBestPathOn G ∅ := rfl
private structure StateInv (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) (st : PathSelState N) : Prop where
  source_weight : st.weight (sourceNode N) = ⊤
  source_cap : st.capacity (sourceNode N) = ⊤
  source_succ : st.success (sourceNode N) = 1
  source_prev : st.previous (sourceNode N) = none
  source_mem_of_nonempty : st.K.Nonempty → sourceNode N ∈ st.K
  bot_prev : ∀ v, st.weight v = ⊥ → st.previous v = none
  bot_closed : (∃ y ∈ st.K, st.weight y = ⊥) → ∀ z, z ∉ st.K → st.weight z = ⊥
  edge_reach : ∀ x ∈ st.K, ∀ y, HasActiveEdge Q removed x y → st.weight x ≠ ⊥ → st.weight y ≠ ⊥
  walk_witness : ∀ v, st.weight v ≠ ⊥ →
    ∃ w : ArrowWalk Q (sourceNode N) v, w.IsPath ∧
      (∀ a ∈ w.arrows, (a.1, a.2.1) ∉ removed ∧ st.previous a.2.1 = some a.1 ∧ a.1 ∈ st.K) ∧
      (∀ x ∈ w.vertices, x ≠ v → x ∈ st.K) ∧ st.weight v = walkScore G w ∧
      st.capacity v = walkCapEReal G w ∧ st.success v = walkSuccessProb G w
private theorem relaxVertex_of_not_cond (G : FD121Network Q) (rem) (st : PathSelState N)
    {K' u v} (h : ¬ (v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q rem u v)) :
    relaxVertex G rem st K' u v = (st.weight v, st.capacity v, st.success v, st.previous v) := by
  classical exact dite_eq_right h
private theorem relaxVertex_of_mem (G : FD121Network Q) (rem) (st : PathSelState N) {K' u v}
    (hv : v ∈ K') :
    relaxVertex G rem st K' u v = (st.weight v, st.capacity v, st.success v, st.previous v) :=
  relaxVertex_of_not_cond G rem st fun hc ↦ hc.1 hv
private theorem relaxVertex_of_not_adj {adj : Fin (N + 2) → Fin (N + 2) → Prop}
    (G : FD121Network (SimpleQuiver adj)) (rem) (st : PathSelState N) {K' u v} (h : ¬ adj u v) :
    relaxVertex G rem st K' u v = (st.weight v, st.capacity v, st.success v, st.previous v) :=
  relaxVertex_of_not_cond G rem st fun hc ↦ h hc.2.2.1.some.down
private theorem relaxVertex_of_lt [∀ x y, Subsingleton (Q x y)] (G : FD121Network Q) (rem)
    (st : PathSelState N) {K' u v} (hv : v ∉ K') (hwu : st.weight u ≠ ⊥) (e : Q u v)
    (hrem : (u, v) ∉ rem) (hlt : st.weight v < relaxWeight G st e) :
    relaxVertex G rem st K' u v =
      (relaxWeight G st e, relaxCap G st e, relaxSuccess G st e, some u) := by
  classical
  have hc : v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q rem u v := ⟨hv, hwu, ⟨⟨e⟩, hrem⟩⟩
  unfold relaxVertex
  rw [dite_eq_left hc, Subsingleton.elim (Classical.choice hc.2.2.1) e, ite_eq_left hlt]
private theorem relax_coe [∀ x y, Subsingleton (Q x y)] (G : FD121Network Q)
    (st : PathSelState N) {K' u v} (hv : v ∉ K') (hwu : st.weight u ≠ ⊥) (e : Q u v)
    (cu ce : ℝ) {c s w : ℝ} (hcu : st.capacity u = (cu : EReal)) (hce : G.cap e = ce)
    (hc : min cu ce = c) (hs : relaxSuccess G st e = s) (hw : s * c = w)
    (hlt : st.weight v < (w : EReal)) :
    relaxVertex G ∅ st K' u v = ((w : EReal), (c : EReal), s, some u) := by
  have hrc : relaxCap G st e = (c : EReal) := by rw [relaxCap, hcu, hce, ← ereal_coe_min, hc]
  have hrw : relaxWeight G st e = (w : EReal) := by rw [relaxWeight, hs, hrc, ← EReal.coe_mul, hw]
  rw [relaxVertex_of_lt G ∅ st hv hwu e (Finset.notMem_empty _) (hrw ▸ hlt), hrw, hrc, hs]
private theorem relax_init [∀ x y, Subsingleton (Q x y)] (G : FD121Network Q) {v : Fin (N + 2)}
    (hv : v ≠ 0) (e : Q 0 v) {c s w : ℝ} (hc : G.cap e = c) (hs : 1 - G.blockProb e = s)
    (hw : s * c = w) :
    relaxVertex G ∅ (initPathSelState N) {0} 0 v = ((w : EReal), (c : EReal), s, some 0) := by
  have hrc : relaxCap G (initPathSelState N) e = (c : EReal) := by
    simp [relaxCap, initPathSelState, sourceNode_def, hc]
  have hrs : relaxSuccess G (initPathSelState N) e = s := by
    simp [relaxSuccess, initPathSelState, hs]
  have hrw : relaxWeight G (initPathSelState N) e = (w : EReal) := by
    rw [relaxWeight, hrs, hrc, ← EReal.coe_mul, hw]
  rw [relaxVertex_of_lt G ∅ _ (by simpa using hv) (by simp [initPathSelState, sourceNode_def]) e
    (Finset.notMem_empty _) (by rw [hrw]; simp [initPathSelState, sourceNode_def, hv]),
    hrw, hrc, hrs]
private theorem relaxVertex_of_ge [∀ x y, Subsingleton (Q x y)] (G : FD121Network Q) (rem)
    (st : PathSelState N) {K' u v} (hv : v ∉ K') (hwu : st.weight u ≠ ⊥) (e : Q u v)
    (hrem : (u, v) ∉ rem) (hle : relaxWeight G st e ≤ st.weight v) :
    relaxVertex G rem st K' u v = (st.weight v, st.capacity v, st.success v, st.previous v) := by
  classical
  have hc : v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q rem u v := ⟨hv, hwu, ⟨⟨e⟩, hrem⟩⟩
  unfold relaxVertex
  rw [dite_eq_left hc, Subsingleton.elim (Classical.choice hc.2.2.1) e, ite_eq_right (not_lt.2 hle)]
private theorem le_relaxVertex_fst (G : FD121Network Q) (rem) (st : PathSelState N) (K' u v) :
    st.weight v ≤ (relaxVertex G rem st K' u v).1 := by
  classical
  unfold relaxVertex
  by_cases hc : v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q rem u v
  · rw [dite_eq_left hc]; by_cases hlt : st.weight v < relaxWeight G st (Classical.choice hc.2.2.1)
    · rw [ite_eq_left hlt]; exact hlt.le
    · rw [ite_eq_right hlt]
  · rw [dite_eq_right hc]
private theorem selectBestPathStep_of_pick (G : FD121Network Q) (rem) (st : PathSelState N)
    {hne : (Finset.univ \ st.K).Nonempty} {u : Fin (N + 2)}
    (hu : pickMaxUnvisited st.K st.weight hne = u) : selectBestPathStep G rem st =
      ⟨insert u st.K, fun v ↦ (relaxVertex G rem st (insert u st.K) u v).1,
        fun v ↦ (relaxVertex G rem st (insert u st.K) u v).2.1,
        fun v ↦ (relaxVertex G rem st (insert u st.K) u v).2.2.1,
        fun v ↦ (relaxVertex G rem st (insert u st.K) u v).2.2.2⟩ := by
  unfold selectBestPathStep; rw [dite_eq_left hne]; simp only [hu]
private theorem selectBestPathStep_of_not_nonempty (G : FD121Network Q) (rem) (st : PathSelState N)
    (hne : ¬ (Finset.univ \ st.K).Nonempty) : selectBestPathStep G rem st = st := by
  unfold selectBestPathStep; exact dite_eq_right hne
private theorem step_eq_of_relax (G : FD121Network Q) (st st' : PathSelState N) {u : Fin (N + 2)}
    (hu : u ∉ st.K) (hmax : ∀ v, v ∉ st.K → st.weight v ≤ st.weight u)
    (hmin : ∀ v, v ∉ st.K → st.weight v = st.weight u → u ≤ v) (hK : insert u st.K = st'.K)
    (hV : ∀ v, relaxVertex G ∅ st (insert u st.K) u v =
      (st'.weight v, st'.capacity v, st'.success v, st'.previous v)) :
    selectBestPathStep G ∅ st = st' := by
  rw [selectBestPathStep_of_pick G ∅ st (hne := ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hu⟩⟩)
    (pickMaxUnvisited_eq_of_min_max hu hmax hmin)]
  exact PathSelState.ext hK (funext fun v ↦ congrArg Prod.fst (hV v))
    (funext fun v ↦ congrArg (fun x ↦ x.2.1) (hV v))
    (funext fun v ↦ congrArg (fun x ↦ x.2.2.1) (hV v))
    (funext fun v ↦ congrArg (fun x ↦ x.2.2.2) (hV v))
private theorem step_eq_of_init (G : FD121Network Q) (st' : PathSelState N) (hK : {0} = st'.K)
    (hV : ∀ v, relaxVertex G ∅ (initPathSelState N) {0} 0 v =
      (st'.weight v, st'.capacity v, st'.success v, st'.previous v)) :
    selectBestPathStep G ∅ (initPathSelState N) = st' :=
  step_eq_of_relax G (initPathSelState N) st' (u := 0) (by simp [initPathSelState])
    (fun v _ ↦ by simp [initPathSelState, sourceNode_def]) (fun v _ _ ↦ Fin.zero_le v) hK hV
private theorem step_eq_of_single {adj : Fin (N + 2) → Fin (N + 2) → Prop}
    (G : FD121Network (SimpleQuiver adj)) (st st' : PathSelState N) {u v₀ : Fin (N + 2)}
    (hu : u ∉ st.K) (hmax : ∀ v, v ∉ st.K → st.weight v ≤ st.weight u)
    (hmin : ∀ v, v ∉ st.K → st.weight v = st.weight u → u ≤ v) (hK : insert u st.K = st'.K)
    (hother : ∀ v, v ≠ v₀ → (v ∈ insert u st.K ∨ ¬ adj u v) ∧
      (st.weight v, st.capacity v, st.success v, st.previous v) =
      (st'.weight v, st'.capacity v, st'.success v, st'.previous v))
    (hupd : relaxVertex G ∅ st (insert u st.K) u v₀ =
      (st'.weight v₀, st'.capacity v₀, st'.success v₀, st'.previous v₀)) :
    selectBestPathStep G ∅ st = st' :=
  step_eq_of_relax G st st' hu hmax hmin hK fun v ↦
    if hv : v = v₀ then hv ▸ hupd else let ⟨hc, heq⟩ := hother v hv
      (hc.elim (relaxVertex_of_mem G ∅ st) (relaxVertex_of_not_adj G ∅ st)).trans heq
private theorem selectBestPathRun_K_eq_univ (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) :
    (selectBestPathRun G removed).K = Finset.univ := by
  have hcard : ∀ k, ((selectBestPathStep G removed)^[k] (initPathSelState N)).K.card =
      min k (N + 2) := fun k ↦ by
    induction k with
    | zero => simp [initPathSelState]
    | succ k ih =>
      rw [Function.iterate_succ_apply']; set st := (selectBestPathStep G removed)^[k] _
      by_cases hne : (Finset.univ \ st.K).Nonempty
      · rw [selectBestPathStep_of_pick G removed st (hne := hne) rfl,
          Finset.card_insert_of_notMem pickMaxUnvisited_notMem]
        have hlt : st.K.card < N + 2 := by
          simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
            fun (h : st.K = Finset.univ) ↦ let ⟨x, hx⟩ := hne
              (Finset.mem_sdiff.1 hx).2 (h ▸ Finset.mem_univ x)⟩)
        omega
      · rw [selectBestPathStep_of_not_nonempty G removed st hne]
        have hu : st.K = Finset.univ := Finset.eq_univ_iff_forall.2 fun x ↦ by
          by_contra hx; exact hne ⟨x, Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩⟩
        rw [hu, Finset.card_univ, Fintype.card_fin] at ih ⊢; omega
  apply Finset.eq_univ_of_card; rw [selectBestPathRun, hcard, min_self, Fintype.card_fin]
private theorem walkScore_cons_eq_relaxWeight (G : FD121Network Q) (st : PathSelState N)
    {u v : Fin (N + 2)} (w : ArrowWalk Q (sourceNode N) u) (e : Q u v)
    (hcap : st.capacity u = walkCapEReal G w) (hsucc : st.success u = walkSuccessProb G w) :
    relaxWeight G st e = walkScore G (w.cons e) := by
  have hne : (w.cons e).arrows ≠ [] := by simp
  have hrcap : relaxCap G st e = (((w.cons e).bottleneck G.cap hne : ℝ) : EReal) := by
    rw [relaxCap, hcap, ← walkCapEReal_cons, walkCapEReal, dite_eq_right hne]
  rw [relaxWeight, relaxSuccess, hsucc, hrcap, walkScore, dite_eq_right hne,
    walkSuccessProb_cons, ← EReal.coe_mul, mul_comm]
private theorem stateInv_step (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) {st : PathSelState N}
    (hinv : StateInv G removed st) : StateInv G removed (selectBestPathStep G removed st) := by
  classical
  by_cases hne : (Finset.univ \ st.K).Nonempty
  · set u := pickMaxUnvisited st.K st.weight hne; set K' := insert u st.K
    rw [selectBestPathStep_of_pick G removed st (hne := hne) rfl]
    have hu_notMem : u ∉ st.K := pickMaxUnvisited_notMem
    have h0_mem : sourceNode N ∈ K' := by
      by_cases hK : st.K.Nonempty
      · exact Finset.mem_insert_of_mem (hinv.source_mem_of_nonempty hK)
      · exact (pickMaxUnvisited_eq_of_min_max (fun h ↦ hK ⟨sourceNode N, h⟩)
          (fun _ _ ↦ hinv.source_weight ▸ le_top) (fun v _ _ ↦ Fin.zero_le v)) ▸
            Finset.mem_insert_self u st.K
    have hfix : ∀ w ∈ K', relaxVertex G removed st K' u w =
        (st.weight w, st.capacity w, st.success w, st.previous w) :=
      fun _ hw ↦ relaxVertex_of_mem G removed st hw
    have htgt : ∀ {z} (w : ArrowWalk Q (sourceNode N) z) {a}, a ∈ w.arrows → a.2.1 ∈ w.vertices :=
      fun {_} w {_} ha ↦ by
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, ha, rfl⟩)
    refine ⟨by dsimp only; rw [hfix _ h0_mem, hinv.source_weight],
      by dsimp only; rw [hfix _ h0_mem, hinv.source_cap],
      by dsimp only; rw [hfix _ h0_mem, hinv.source_succ],
      by dsimp only; rw [hfix _ h0_mem, hinv.source_prev], fun _ ↦ h0_mem, ?_, ?_, ?_, ?_⟩
    · intro v hv; dsimp only at hv ⊢; unfold relaxVertex at hv ⊢
      by_cases hc : v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q removed u v
      · rw [dite_eq_left hc] at hv ⊢
        by_cases hlt : st.weight v < relaxWeight G st (Classical.choice hc.2.2.1)
        · rw [ite_eq_left hlt] at hv; exact absurd hv (ne_of_gt (bot_le.trans_lt hlt))
        · rw [ite_eq_right hlt] at hv ⊢; exact hinv.bot_prev v hv
      · rw [dite_eq_right hc] at hv ⊢; exact hinv.bot_prev v hv
    · intro ⟨y, hyK', hy_bot⟩ z hzK'; dsimp only at hyK' hy_bot hzK' ⊢
      have hu_bot : st.weight u = ⊥ := by
        rw [hfix y hyK'] at hy_bot; dsimp only at hy_bot
        exact (Finset.mem_insert.1 hyK').elim (fun h ↦ by subst h; exact hy_bot)
          (fun hyK ↦ hinv.bot_closed ⟨y, hyK, hy_bot⟩ u hu_notMem)
      have hz_bot : st.weight z = ⊥ := le_antisymm ((le_weight_pickMaxUnvisited fun h ↦
        hzK' (Finset.mem_insert_of_mem h)).trans hu_bot.le) bot_le
      rw [relaxVertex_of_not_cond G removed st (fun hc ↦ hc.2.1 hu_bot), hz_bot]
    · intro x hxK' y hact hx_ne; dsimp only at hxK' hx_ne ⊢; rw [hfix x hxK'] at hx_ne
      rcases Finset.mem_insert.1 hxK' with rfl | hxK
      · by_cases hyK' : y ∈ K'
        · rw [hfix y hyK']; exact (Finset.mem_insert.1 hyK').elim (fun h ↦ by rw [h]; exact hx_ne)
            (fun hyK hy_bot ↦ hx_ne (hinv.bot_closed ⟨y, hyK, hy_bot⟩ u hu_notMem))
        · have hc : y ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q removed u y := ⟨hyK', hx_ne, hact⟩
          obtain ⟨wu, _, _, _, _, hwu_cap, hwu_succ⟩ := hinv.walk_witness u hx_ne
          have hpos : (⊥ : EReal) < relaxWeight G st (Classical.choice hc.2.2.1) :=
            (walkScore_cons_eq_relaxWeight G st wu _ hwu_cap hwu_succ) ▸
              (EReal.bot_lt_coe 0).trans_le (walkScore_nonneg G _)
          unfold relaxVertex; rw [dite_eq_left hc]
          by_cases hlt : st.weight y < relaxWeight G st (Classical.choice hc.2.2.1)
          · rw [ite_eq_left hlt]; exact ne_of_gt hpos
          · rw [ite_eq_right hlt]; intro hbot; dsimp only at hbot; rw [hbot] at hlt; exact hlt hpos
      · exact fun hy_bot ↦ hinv.edge_reach x hxK y hact hx_ne
          (le_antisymm (hy_bot ▸ le_relaxVertex_fst G removed st K' u y) bot_le)
    · intro v hv; dsimp only at hv ⊢
      by_cases hupd : ∃ hcond : v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q removed u v,
          st.weight v < relaxWeight G st (Classical.choice hcond.2.2.1)
      · rcases hupd with ⟨hcond, hlt⟩; set e : Q u v := Classical.choice hcond.2.2.1
        have hrv : relaxVertex G removed st K' u v =
            (relaxWeight G st e, relaxCap G st e, relaxSuccess G st e, some u) := by
          unfold relaxVertex; rw [dite_eq_left hcond, ite_eq_left hlt]
        obtain ⟨wu, hwu_p, hwu_arr, hwu_v, _, hwu_c, hwu_s⟩ := hinv.walk_witness u hcond.2.1
        have hwu_sub : ∀ x ∈ wu.vertices, x ∈ K' := fun x hx ↦
          if hxu : x = u then hxu ▸ Finset.mem_insert_self u st.K
          else Finset.mem_insert_of_mem (hwu_v x hx hxu)
        have hp_cons : (wu.cons e).IsPath := by
          rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
            List.nodup_append]
          refine ⟨(ArrowWalk.isPath_def wu).1 hwu_p, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩
          rw [List.mem_singleton.1 hy] at hxy; subst hxy; exact hcond.1 (hwu_sub x hx)
        refine ⟨wu.cons e, hp_cons, fun a ha ↦ ?_, fun x hx hxv ↦ ?_,
          by rw [hrv]; exact walkScore_cons_eq_relaxWeight G st wu e hwu_c hwu_s,
          by rw [hrv, relaxCap, hwu_c, walkCapEReal_cons],
          by rw [hrv, relaxSuccess, hwu_s, walkSuccessProb_cons]⟩
        · rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · obtain ⟨hr, hp, hxK⟩ := hwu_arr a ha
            exact ⟨hr, by rw [hfix _ (hwu_sub _ (htgt wu ha)), hp], Finset.mem_insert_of_mem hxK⟩
          · exact ⟨hcond.2.2.2, by rw [hrv], Finset.mem_insert_self u st.K⟩
        · rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hx
          exact hx.elim (hwu_sub x) (fun h ↦ absurd h hxv)
      · have hrv : relaxVertex G removed st K' u v =
            (st.weight v, st.capacity v, st.success v, st.previous v) := by
          unfold relaxVertex; by_cases hc : v ∉ K' ∧ st.weight u ≠ ⊥ ∧ HasActiveEdge Q removed u v
          · rw [dite_eq_left hc, ite_eq_right (fun hlt ↦ hupd ⟨hc, hlt⟩)]
          · rw [dite_eq_right hc]
        rw [hrv] at hv ⊢
        obtain ⟨wv, hwv_p, hwv_arr, hwv_v, hwv_w, hwv_c, hwv_s⟩ := hinv.walk_witness v hv
        refine ⟨wv, hwv_p, fun a ha ↦ ?_,
          fun x hx hxv ↦ Finset.mem_insert_of_mem (hwv_v x hx hxv), hwv_w, hwv_c, hwv_s⟩
        obtain ⟨hr, hp, hxK⟩ := hwv_arr a ha; refine ⟨hr, ?_, Finset.mem_insert_of_mem hxK⟩
        by_cases hyv : a.2.1 = v
        · rw [hyv, hrv, ← hyv, hp]
        · rw [hfix _ (Finset.mem_insert_of_mem (hwv_v _ (htgt wv ha) hyv)), hp]
  · rw [selectBestPathStep_of_not_nonempty G removed st hne]; exact hinv
private theorem stateInv_iter (G : FD121Network Q) (rem) (k : ℕ) :
    StateInv G rem ((selectBestPathStep G rem)^[k] (initPathSelState N)) := by
  induction k with
  | zero =>
    refine ⟨by simp [initPathSelState], by simp [initPathSelState], rfl, rfl,
      by simp [initPathSelState], fun _ _ ↦ rfl, by simp [initPathSelState],
      fun _ hx ↦ by simp [initPathSelState] at hx, fun v hv ↦ ?_⟩
    obtain rfl : v = sourceNode N := by by_contra hne; simp [initPathSelState, hne] at hv
    exact ⟨ArrowWalk.nil (sourceNode N), ArrowWalk.isPath_nil _, by simp, by simp,
      by simp [initPathSelState, walkScore], by simp [initPathSelState, walkCapEReal],
      by simp [initPathSelState, walkSuccessProb]⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact stateInv_step G rem ih
private theorem stateInv_run (G : FD121Network Q) (rem) :
    StateInv G rem (selectBestPathRun G rem) := stateInv_iter G rem (N + 2)
private theorem reconstructWalkAux_eq_some [∀ u v, Subsingleton (Q u v)] (rem)
    (prev : Fin (N + 2) → Option (Fin (N + 2))) {v : Fin (N + 2)} (w : ArrowWalk Q (sourceNode N) v)
    (hpath : w.IsPath) (harr : ∀ a ∈ w.arrows, (a.1, a.2.1) ∉ rem ∧ prev a.2.1 = some a.1)
    {fuel : ℕ} (hfuel : w.arrows.length ≤ fuel) : reconstructWalkAux Q rem prev fuel v =
      some w := by
  classical
  induction w generalizing fuel with
  | nil => cases fuel <;> simp [reconstructWalkAux]
  | @cons u v w e ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hv_ne : v ≠ sourceNode N := fun hEq ↦ hpath.target_notMem_vertices_of_cons (by
        rw [hEq, ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self)
      obtain ⟨hrem, hprev⟩ := harr ⟨u, v, e⟩ (by
        rw [ArrowWalk.arrows_cons]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have ih_eq := ih hpath.of_cons (fun a ha ↦ harr a (by
        rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)) (fuel := fuel) (by
          rw [ArrowWalk.arrows_cons, List.length_append, List.length_singleton] at hfuel; omega)
      have hact : HasActiveEdge Q rem u v := ⟨⟨e⟩, hrem⟩
      unfold reconstructWalkAux; rw [dite_eq_right hv_ne, hprev]; dsimp only
      rw [dite_eq_left hact, ih_eq]; dsimp only; congr 2; exact Subsingleton.elim _ _
private theorem selectBestPath_eq_of_run [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q)
    {st : PathSelState N} (hrun : selectBestPathRun G ∅ = st) (p : SimplePath Q)
    (harr : ∀ a ∈ p.walk.arrows, st.previous a.2.1 = some a.1) : selectBestPath G = some p := by
  classical
  have hrec := reconstructWalkAux_eq_some ∅ st.previous p.walk p.isPath
    (fun a ha ↦ ⟨Finset.notMem_empty _, harr a ha⟩) (fuel := N + 2)
    (by rw [ArrowWalk.length_arrows]; exact p.length_le)
  unfold selectBestPath selectBestPathOn reconstructPath
  rw [hrun, hrec]; dsimp only; rw [dite_eq_left p.isPath]
private theorem selectBestPathOn_eq_some_of_ne_bot [∀ u v, Subsingleton (Q u v)]
    (G : FD121Network Q) (rem) (hne : (selectBestPathRun G rem).weight (destNode N) ≠ ⊥) :
    ∃ p : SimplePath Q, selectBestPathOn G rem = some p ∧
      (∀ a ∈ p.walk.arrows, (a.1, a.2.1) ∉ rem) ∧
      (selectBestPathRun G rem).weight (destNode N) = (pathAvgRate G p : EReal) := by
  classical
  obtain ⟨w, hw_p, hw_arr, _, hw_w, _, _⟩ := (stateInv_run G rem).walk_witness _ hne
  have hrec := reconstructWalkAux_eq_some rem (selectBestPathRun G rem).previous w hw_p
    (fun a ha ↦ ⟨(hw_arr a ha).1, (hw_arr a ha).2.1⟩) (fuel := N + 2)
    (by rw [ArrowWalk.length_arrows]; exact (SimplePath.mk w hw_p).length_le)
  refine ⟨⟨w, hw_p⟩, ?_, fun a ha ↦ (hw_arr a ha).1, hw_w.trans (walkScore_eq_pathAvgRate G ⟨w,
    hw_p⟩)⟩
  unfold selectBestPathOn reconstructPath; rw [hrec]; dsimp only; rw [dite_eq_left hw_p]
/-- Soundness of `selectBestPathOn`: any reconstructed path avoids `removed` and its average
packet rate equals the final destination `weight`. -/
theorem selectBestPathOn_sound [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q)
    (removed : Finset (Fin (N + 2) × Fin (N + 2))) {p : SimplePath Q}
    (hp : selectBestPathOn G removed = some p) : (∀ a ∈ p.walk.arrows, (a.1, a.2.1) ∉ removed) ∧
    (selectBestPathRun G removed).weight (destNode N) = (pathAvgRate G p : EReal) := by
  have hne : (selectBestPathRun G removed).weight (destNode N) ≠ ⊥ := fun hbot ↦ by
    have hprev := (stateInv_run G removed).bot_prev (destNode N) hbot
    unfold selectBestPathOn reconstructPath at hp
    have hrec : reconstructWalkAux Q removed (selectBestPathRun G removed).previous
        (N + 2) (destNode N) = none := by
      unfold reconstructWalkAux; rw [dite_eq_right (sourceNode_ne_destNode N).symm, hprev]
    rw [hrec] at hp; cases hp
  obtain ⟨q, hq, hav, hw⟩ := selectBestPathOn_eq_some_of_ne_bot G removed hne
  cases hp.symm.trans hq; exact ⟨hav, hw⟩
theorem selectBestPath_weight_eq [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q)
    {p : SimplePath Q} (hp : selectBestPath G = some p) :
    (selectBestPathRun G ∅).weight (destNode N) = (pathAvgRate G p : EReal) :=
  (selectBestPathOn_sound G ∅ hp).2
/-- `selectBestPathOn G removed` returns a path iff `destNode N` is reachable avoiding `removed`. -/
theorem selectBestPathOn_isSome_iff_exists_path [∀ u v, Subsingleton (Q u v)]
    (G : FD121Network Q) (removed : Finset (Fin (N + 2) × Fin (N + 2))) :
    (selectBestPathOn G removed).isSome ↔
      ∃ p : SimplePath Q, ∀ a ∈ p.walk.arrows, (a.1, a.2.1) ∉ removed := by
  refine ⟨fun h ↦ let ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
    ⟨p, (selectBestPathOn_sound G removed hp).1⟩, fun ⟨p, hp⟩ ↦ ?_⟩
  have hinv := stateInv_run G removed
  have hwalk : ∀ {v : Fin (N + 2)} (w : ArrowWalk Q (sourceNode N) v),
      (∀ a ∈ w.arrows, (a.1, a.2.1) ∉ removed) →
      (selectBestPathRun G removed).weight v ≠ ⊥ := fun w hw ↦ by
    induction w with
    | nil => rw [hinv.source_weight]; exact top_ne_bot
    | @cons x y w e ih =>
      exact hinv.edge_reach x (by rw [selectBestPathRun_K_eq_univ]; exact Finset.mem_univ x) y
        ⟨⟨e⟩, hw ⟨x, y, e⟩ (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_right _ (by simp))⟩
        (ih fun a ha ↦ hw a (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha))
  obtain ⟨q, hq, _, _⟩ := selectBestPathOn_eq_some_of_ne_bot G removed (hwalk p.walk hp)
  simp [hq]
end SelectBestPath
/-! ### Section 3: Algorithm 3 (`pathSelectionAlg`, ) -/
section PathSelectionAlg
variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
/-- Average link packet rate `ℓ_{j,i} (1 - p_{j,i})` used for bottleneck edge removal. -/
@[expose] def edgeAvgRate (G : FD121Network Q) (a : Edge Q) : ℝ :=
  G.cap a.2.2 * (1 - G.blockProb a.2.2)
/-- Selects an edge of minimum `edgeAvgRate` from a nonempty edge list. -/
noncomputable def minAvgRateEdgeAux (G : FD121Network Q) : (l : List (Edge Q)) → l ≠ [] → Edge Q
  | [a], _ => a
  | a :: b :: t, _ =>
    let m := minAvgRateEdgeAux G (b :: t) (List.cons_ne_nil _ _)
    @ite _ (edgeAvgRate G a ≤ edgeAvgRate G m) (Classical.propDecidable _) a m
theorem minAvgRateEdgeAux_mem (G : FD121Network Q) :
    ∀ (l : List (Edge Q)) (hne : l ≠ []), minAvgRateEdgeAux G l hne ∈ l
  | [a], _ => List.mem_singleton_self a
  | a :: b :: t, _ => by
    classical
    unfold minAvgRateEdgeAux; dsimp only; split_ifs
    exacts [List.mem_cons_self,
      List.mem_cons_of_mem a (minAvgRateEdgeAux_mem G (b :: t) (List.cons_ne_nil _ _))]
theorem minAvgRateEdgeAux_le (G : FD121Network Q) :
    ∀ (l : List (Edge Q)) (hne : l ≠ []) (a : Edge Q),
      a ∈ l → edgeAvgRate G (minAvgRateEdgeAux G l hne) ≤ edgeAvgRate G a
  | [x], _, a, ha => by rw [List.mem_singleton.1 ha]; exact le_rfl
  | x :: y :: t, _, a, ha => by
    classical
    unfold minAvgRateEdgeAux; dsimp only
    have ih := minAvgRateEdgeAux_le G (y :: t) (List.cons_ne_nil _ _)
    split_ifs with hle
    · exact (List.mem_cons.1 ha).elim (· ▸ le_rfl) (fun m ↦ hle.trans (ih a m))
    · exact (List.mem_cons.1 ha).elim (fun h ↦ by subst h; linarith) (ih a)
/-- Endpoint pair `(u, v)` of the minimum-average-rate edge along simple path `p`. -/
noncomputable def minAvgRateEdge (G : FD121Network Q) (p : SimplePath Q) :
    Fin (N + 2) × Fin (N + 2) :=
  let a := minAvgRateEdgeAux G p.walk.arrows p.arrows_ne_nil; (a.1, a.2.1)
/-- Iterative greedy loop of Algorithm 3, selecting up to `k` paths while
removing the minimum-average-rate link after each selection. -/
noncomputable def pathSelectionLoop (G : FD121Network Q) :
    ℕ → Finset (Fin (N + 2) × Fin (N + 2)) → List (SimplePath Q)
  | 0, _ => []
  | k + 1, removed => match selectBestPathOn G removed with
    | none => []
    | some p => p :: pathSelectionLoop G k (insert (minAvgRateEdge G p) removed)
/-- Ordered list of at most `5N` paths returned by Algorithm 3. -/
@[expose] noncomputable def pathSelectionList (G : FD121Network Q) : List (SimplePath Q) :=
  pathSelectionLoop G (5 * N) ∅
/-- Finite set `P_s` of at most `5N` paths returned by Algorithm 3. -/
@[expose] noncomputable def pathSelectionAlg (G : FD121Network Q) : Finset (SimplePath Q) :=
  @List.toFinset _ (Classical.decEq _) (pathSelectionList G)
private theorem pathSelectionLoop_avoids [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q) :
    ∀ (k : ℕ) (rem : Finset (Fin (N + 2) × Fin (N + 2))) {p : SimplePath Q},
      p ∈ pathSelectionLoop G k rem → ∀ a ∈ p.walk.arrows, (a.1, a.2.1) ∉ rem
  | 0, _, _, hp => by simp [pathSelectionLoop] at hp
  | k + 1, rem, p, hp => by
    unfold pathSelectionLoop at hp; cases h : selectBestPathOn G rem with
    | none => simp [h] at hp
    | some q =>
      rw [h] at hp; rcases List.mem_cons.1 hp with rfl | htail
      · exact (selectBestPathOn_sound G rem h).1
      · exact fun a ha hm ↦ pathSelectionLoop_avoids G k _ htail a ha (Finset.mem_insert_of_mem hm)
theorem pathSelectionList_length_le (G : FD121Network Q) :
    (pathSelectionList G).length ≤ 5 * N := by
  have h : ∀ k rem, (pathSelectionLoop G k rem).length ≤ k := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ le_rfl
    | succ k ih =>
      intro rem; unfold pathSelectionLoop
      cases selectBestPathOn G rem with | none => simp | some _ => exact Nat.succ_le_succ (ih _)
  exact h (5 * N) ∅
theorem pathSelectionList_nodup [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q) :
    (pathSelectionList G).Nodup := by
  have h : ∀ k rem, (pathSelectionLoop G k rem).Nodup := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ List.nodup_nil
    | succ k ih =>
      intro rem; unfold pathSelectionLoop; cases hs : selectBestPathOn G rem with
      | none => exact List.nodup_nil
      | some p =>
        rw [List.nodup_cons]; refine ⟨fun hp_mem ↦ ?_, ih _⟩
        exact pathSelectionLoop_avoids G k _ hp_mem
          (minAvgRateEdgeAux G p.walk.arrows p.arrows_ne_nil)
          (minAvgRateEdgeAux_mem G p.walk.arrows p.arrows_ne_nil) (Finset.mem_insert_self _ _)
  exact h (5 * N) ∅
theorem pathSelectionAlg_card_le (G : FD121Network Q) : (pathSelectionAlg G).card ≤ 5 * N := by
  classical exact (List.toFinset_card_le _).trans (pathSelectionList_length_le G)
theorem pathSelectionAlg_card_eq_length [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q) :
    (pathSelectionAlg G).card = (pathSelectionList G).length := by
  classical exact List.toFinset_card_of_nodup (pathSelectionList_nodup G)
end PathSelectionAlg
/-! ### Section 4: Example 5 (`bare_jrnl_new_sample4.tex:440-444`, Fig. 1) -/
section Example5
/-- Adjacency predicate for the 5-node Example 5 network (Fig. 1). -/
@[expose] def ex5Adj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)
/-- Link capacities for the Example 5 network (`bare_jrnl_new_sample4.tex:442`). -/
@[expose] def ex5Cap (u v : Fin 5) : ℝ :=
  if u = 0 ∧ v = 1 then 10 else if u = 0 ∧ v = 2 then 10 else if u = 2 ∧ v = 3 then 6 else 1
/-- Link blockage probabilities for the Example 5 network (`p_{3,2} = 1/2`, others `0`). -/
@[expose] noncomputable def ex5BlockProb (u v : Fin 5) : ℝ :=
  if u = 2 ∧ v = 3 then 1 / 2 else 0
/-- Five-node FD 1-2-1 network with source `0`, destination `4`, and one lossy link `2 → 3`. -/
@[expose] noncomputable def ex5Net : FD121Network (SimpleQuiver ex5Adj) where
  cap {u v} _ := ex5Cap u v
  cap_pos {u v} _ := by unfold ex5Cap; split_ifs <;> norm_num
  blockProb {u v} _ := ex5BlockProb u v
  blockProb_nonneg {u v} _ := by unfold ex5BlockProb; split_ifs <;> norm_num
  blockProb_le_one {u v} _ := by unfold ex5BlockProb; split_ifs <;> norm_num
/-- Optimal path `p_1 : 0 → 1 → 3 → 4` in `ex5Net`. -/
@[expose] def ex5Path1 : SimplePath (SimpleQuiver ex5Adj) :=
  ⟨((((ArrowWalk.nil (sourceNode 3) : ArrowWalk (SimpleQuiver ex5Adj) (sourceNode 3)
    (sourceNode 3)).cons (PLift.up (by simp [ex5Adj, sourceNode_def]))).cons
    (PLift.up (by simp [ex5Adj]) : SimpleQuiver ex5Adj 1 3)).cons
    (PLift.up (by simp [ex5Adj, destNode_def]) : SimpleQuiver ex5Adj 3 (destNode 3))),
    by rw [ArrowWalk.isPath_def]; simp [sourceNode_def, destNode_def]⟩
/-- Suboptimal path `p_2 : 0 → 2 → 3 → 4` selected by Algorithm 4 in `ex5Net`. -/
@[expose] def ex5Path2 : SimplePath (SimpleQuiver ex5Adj) :=
  ⟨((((ArrowWalk.nil (sourceNode 3) : ArrowWalk (SimpleQuiver ex5Adj) (sourceNode 3)
    (sourceNode 3)).cons (PLift.up (by simp [ex5Adj, sourceNode_def]))).cons
    (PLift.up (by simp [ex5Adj]) : SimpleQuiver ex5Adj 2 3)).cons
    (PLift.up (by simp [ex5Adj, destNode_def]) : SimpleQuiver ex5Adj 3 (destNode 3))),
    by rw [ArrowWalk.isPath_def]; simp [sourceNode_def, destNode_def]⟩
private theorem arrowWalk_cons_ext {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    [∀ u v, Subsingleton (Q u v)] {s t x : Fin (N + 2)} {w₁ w₂ : ArrowWalk Q s t}
    (hw : w₁ = w₂) (e₁ e₂ : Q t x) : w₁.cons e₁ = w₂.cons e₂ := by
  subst hw; rw [Subsingleton.elim e₁ e₂]
private theorem mem_arrows_cons2 {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    {s x t : Fin (N + 2)} {e₁ : Q s x} {e₂ : Q x t} {a : Edge Q}
    (ha : a ∈ (((ArrowWalk.nil s).cons e₁).cons e₂).arrows) : a = ⟨s, x, e₁⟩ ∨ a = ⟨x, t, e₂⟩ := by
  simpa using ha
private theorem mem_arrows_cons3 {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    {s x y t : Fin (N + 2)} {e₁ : Q s x} {e₂ : Q x y} {e₃ : Q y t} {a : Edge Q}
    (ha : a ∈ ((((ArrowWalk.nil s).cons e₁).cons e₂).cons e₃).arrows) :
    a = ⟨s, x, e₁⟩ ∨ a = ⟨x, y, e₂⟩ ∨ a = ⟨y, t, e₃⟩ := by simpa using ha
theorem ex5_pathCap_p1 : pathCap ex5Net ex5Path1 = 1 :=
  pathCap_eq_of_mem ex5Net ex5Path1 1 ⟨3, destNode 3, PLift.up (by simp [ex5Adj, destNode_def])⟩
    (by simp [ex5Path1]) (by norm_num [ex5Net, ex5Cap, destNode_def]) fun a ha ↦ by
      rcases mem_arrows_cons3 ha with rfl | rfl | rfl <;>
        norm_num [ex5Net, ex5Cap, sourceNode_def, destNode_def]
theorem ex5_pathCap_p2 : pathCap ex5Net ex5Path2 = 1 :=
  pathCap_eq_of_mem ex5Net ex5Path2 1 ⟨3, destNode 3, PLift.up (by simp [ex5Adj, destNode_def])⟩
    (by simp [ex5Path2]) (by norm_num [ex5Net, ex5Cap, destNode_def]) fun a ha ↦ by
      rcases mem_arrows_cons3 ha with rfl | rfl | rfl <;>
        norm_num [ex5Net, ex5Cap, sourceNode_def, destNode_def]
theorem ex5_pathAvgRate_p1 : pathAvgRate ex5Net ex5Path1 = 1 := by
  rw [pathAvgRate_def, ex5_pathCap_p1, pathSuccessProb_def]
  simp [ex5Path1, ex5Net, ex5BlockProb, sourceNode_def, destNode_def]
theorem ex5_pathAvgRate_p2 : pathAvgRate ex5Net ex5Path2 = 1 / 2 := by
  rw [pathAvgRate_def, ex5_pathCap_p2, pathSuccessProb_def]
  simp [ex5Path2, ex5Net, ex5BlockProb, sourceNode_def, destNode_def]; norm_num
/-- Every simple `0 → 4` path in `ex5Net` is either `ex5Path1` or `ex5Path2`. -/
theorem ex5_all_paths (p : SimplePath (SimpleQuiver ex5Adj)) : p = ex5Path1 ∨ p = ex5Path2 := by
  cases hw : p.walk with
  | @cons u3 _ w3 e34 =>
    obtain rfl : u3 = 3 := by simpa [ex5Adj, destNode_def] using e34.down
    cases w3 with
    | @cons u2 _ w2 e23 =>
      rcases (by simpa [ex5Adj] using e23.down : u2 = 1 ∨ u2 = 2) with rfl | rfl <;> cases w2 with
      | @cons u1 _ w1 e12 =>
        obtain rfl : u1 = 0 := by simpa [ex5Adj] using e12.down
        cases w1 with
        | nil => first
          | (left; exact SimplePath.ext (hw.trans
              (arrowWalk_cons_ext (arrowWalk_cons_ext (arrowWalk_cons_ext rfl _ _) _ _) _ _)))
          | (right; exact SimplePath.ext (hw.trans
              (arrowWalk_cons_ext (arrowWalk_cons_ext (arrowWalk_cons_ext rfl _ _) _ _) _ _)))
        | cons _ e0 => exfalso; have h := e0.down; simp [ex5Adj] at h
theorem ex5_p1_strictly_optimal :
    pathAvgRate ex5Net ex5Path2 < pathAvgRate ex5Net ex5Path1 ∧
    ∀ p : SimplePath (SimpleQuiver ex5Adj), pathAvgRate ex5Net p ≤ pathAvgRate ex5Net ex5Path1 :=
  ⟨by rw [ex5_pathAvgRate_p1, ex5_pathAvgRate_p2]; norm_num, fun p ↦
    (ex5_all_paths p).elim (fun h ↦ h ▸ le_rfl)
      (fun h ↦ by rw [h, ex5_pathAvgRate_p1, ex5_pathAvgRate_p2]; norm_num)⟩
/-- On `ex5Net`, `selectBestPath` returns the strictly suboptimal path `ex5Path2`. -/
theorem ex5_selectBestPath : selectBestPath ex5Net = some ex5Path2 := by
  classical
  let e (r : ℝ) : EReal := r
  let st1 : PathSelState 3 := ⟨{0}, ![⊤, e 10, e 10, ⊥, ⊥], ![⊤, e 10, e 10, ⊥, ⊥],
    ![1, 1, 1, 1, 1], ![none, some 0, some 0, none, none]⟩
  let st2 : PathSelState 3 := ⟨{1, 0}, ![⊤, e 10, e 10, e 1, ⊥], ![⊤, e 10, e 10, e 1, ⊥],
    ![1, 1, 1, 1, 1], ![none, some 0, some 0, some 1, none]⟩
  let st3 : PathSelState 3 := ⟨{2, 1, 0}, ![⊤, e 10, e 10, e 3, ⊥], ![⊤, e 10, e 10, e 6, ⊥],
    ![1, 1, 1, 1 / 2, 1], ![none, some 0, some 0, some 2, none]⟩
  let st4 : PathSelState 3 := ⟨{3, 2, 1, 0}, ![⊤, e 10, e 10, e 3, e (1 / 2)],
    ![⊤, e 10, e 10, e 6, e 1], ![1, 1, 1, 1 / 2, 1 / 2], ![none, some 0, some 0, some 2, some 3]⟩
  let st5 : PathSelState 3 := { st4 with K := {4, 3, 2, 1, 0} }
  have h1 : selectBestPathStep ex5Net ∅ (initPathSelState 3) = st1 :=
    step_eq_of_init ex5Net st1 rfl <| fin5_forall
      (by rw [relaxVertex_of_mem _ _ _ (by simp)]; simp [initPathSelState, sourceNode_def, st1])
      (relax_init ex5Net (by decide) (PLift.up (by simp [ex5Adj])) (by simp [ex5Net, ex5Cap])
        (by simp [ex5Net, ex5BlockProb, st1]) (by simp [st1]))
      (relax_init ex5Net (by decide) (PLift.up (by simp [ex5Adj])) (by simp [ex5Net, ex5Cap])
        (by simp [ex5Net, ex5BlockProb, st1]) (by simp [st1]))
      (by rw [relaxVertex_of_not_adj _ _ _ (by simp [ex5Adj])]; simp [initPathSelState,
        sourceNode_def, st1])
      (by rw [relaxVertex_of_not_adj _ _ _ (by simp [ex5Adj])]; simp [initPathSelState,
        sourceNode_def, st1])
  have h2 : selectBestPathStep ex5Net ∅ st1 = st2 :=
    step_eq_of_single ex5Net st1 st2 (u := 1) (v₀ := 3) (by simp [st1])
      (fun v hv ↦ by fin_cases v <;> simp_all [st1])
      (fun v hv hEq ↦ by fin_cases v <;> simp_all [st1]) rfl
      (fun v hv ↦ by fin_cases v <;> simp_all [st1, st2, ex5Adj])
      (relax_coe ex5Net st1 (by simp [st1]) (by simp [st1, e]) (PLift.up (by simp [ex5Adj]))
        10 1 (by simp [st1, e]) (by simp [ex5Net, ex5Cap]) (by norm_num)
        (by simp [relaxSuccess, st1, st2, ex5Net, ex5BlockProb]) (by simp [st2])
        (by simp only [st1, Matrix.cons_val]; exact EReal.bot_lt_coe _))
  have h3 : selectBestPathStep ex5Net ∅ st2 = st3 :=
    step_eq_of_single ex5Net st2 st3 (u := 2) (v₀ := 3) (by simp [st2])
      (fun v hv ↦ by fin_cases v <;> first | (simp [st2] at hv; done) | (simp [st2]; done) |
        (change ((1 : ℝ) : EReal) ≤ ((10 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num))
      (fun v hv _ ↦ by fin_cases v <;> simp_all [st2]) rfl
      (fun v hv ↦ by fin_cases v <;> simp_all [st2, st3, ex5Adj])
      (relax_coe ex5Net st2 (by simp [st2]) (by simp [st2, e]) (PLift.up (by simp [ex5Adj]))
        10 6 (by simp [st2, e]) (by simp [ex5Net, ex5Cap]) (by norm_num)
        (by simp [relaxSuccess, st2, st3, ex5Net, ex5BlockProb]; norm_num) (by simp [st3]; norm_num)
        (by simp only [st2, e, Matrix.cons_val, EReal.coe_lt_coe_iff]; norm_num))
  have h4 : selectBestPathStep ex5Net ∅ st3 = st4 :=
    step_eq_of_single ex5Net st3 st4 (u := 3) (v₀ := 4) (by simp [st3])
      (fun v hv ↦ by fin_cases v <;> simp_all [st3])
      (fun v hv _ ↦ by fin_cases v <;> simp_all [st3]) rfl
      (fun v hv ↦ by fin_cases v <;> simp_all [st3, st4])
      (relax_coe ex5Net st3 (by simp [st3]) (by simp [st3, e]) (PLift.up (by simp [ex5Adj]))
        6 1 (by simp [st3, e]) (by simp [ex5Net, ex5Cap]) (by norm_num)
        (by simp [relaxSuccess, st3, st4, ex5Net, ex5BlockProb]) (by simp [st4])
        (by simp only [st3, Matrix.cons_val]; exact EReal.bot_lt_coe _))
  have h5 : selectBestPathStep ex5Net ∅ st4 = st5 :=
    step_eq_of_relax ex5Net st4 st5 (u := 4) (by simp [st4])
      (fun v hv ↦ by fin_cases v <;> simp_all [st4])
      (fun v hv _ ↦ by fin_cases v <;> simp_all [st4]) rfl
      fun v ↦ relaxVertex_of_mem _ _ _ (by fin_cases v <;> simp [st4])
  refine selectBestPath_eq_of_run ex5Net (st := st5) (by
    simp only [selectBestPathRun, Function.iterate_succ_apply, Function.iterate_zero, id_eq,
      h1, h2, h3, h4, h5]) ex5Path2 fun a ha ↦ ?_
  rcases mem_arrows_cons3 ha with rfl | rfl | rfl <;> simp [st5, st4, sourceNode_def, destNode_def]
/-- On `ex5Net`, `pathSelectionAlg` returns `{ex5Path2}` after removing link `3 → 4`. -/
theorem ex5_pathSelectionAlg : pathSelectionAlg ex5Net = {ex5Path2} := by
  let e34 : Edge (SimpleQuiver ex5Adj) := ⟨3, destNode 3, PLift.up (by simp [ex5Adj, destNode_def])⟩
  have hmin : minAvgRateEdge ex5Net ex5Path2 = (3, destNode 3) := by
    set a := minAvgRateEdgeAux ex5Net ex5Path2.walk.arrows ex5Path2.arrows_ne_nil
    have ha : a ∈ ex5Path2.walk.arrows := minAvgRateEdgeAux_mem ex5Net _ _
    have hle : edgeAvgRate ex5Net a ≤ edgeAvgRate ex5Net e34 :=
      minAvgRateEdgeAux_le ex5Net _ _ e34 (by simp [ex5Path2, e34])
    rcases mem_arrows_cons3 ha with h | h | h
    · rw [h] at hle; norm_num [edgeAvgRate, ex5Net, ex5Cap, ex5BlockProb, sourceNode_def,
        destNode_def, e34] at hle
    · rw [h] at hle; norm_num [edgeAvgRate, ex5Net, ex5Cap, ex5BlockProb, destNode_def, e34] at hle
    · unfold minAvgRateEdge; change (a.1, a.2.1) = (3, destNode 3); rw [h]
  have hnone : selectBestPathOn ex5Net {(3, destNode 3)} = none := by
    rw [Option.eq_none_iff_forall_not_mem]; intro p hp
    have hav := (selectBestPathOn_sound ex5Net {(3, destNode 3)} hp).1
    exact (ex5_all_paths p).elim (fun h ↦ hav e34 (by simp [h, ex5Path1, e34]) (by simp [e34]))
      (fun h ↦ hav e34 (by simp [h, ex5Path2, e34]) (by simp [e34]))
  have hlist : pathSelectionList ex5Net = [ex5Path2] := by
    change pathSelectionLoop ex5Net 15 ∅ = [ex5Path2]; unfold pathSelectionLoop
    rw [show selectBestPathOn ex5Net ∅ = some ex5Path2 from ex5_selectBestPath]; dsimp only
    rw [hmin]; unfold pathSelectionLoop
    rw [show insert ((3 : Fin 5), destNode 3) ∅ = {((3 : Fin 5), destNode 3)} from rfl, hnone]
  classical simp [pathSelectionAlg, hlist]
theorem selectBestPath_not_always_optimal :
    ∃ (N : ℕ) (Q : Fin (N + 2) → Fin (N + 2) → Type) (_ : ∀ u v, Subsingleton (Q u v))
      (G : FD121Network Q) (p_sel p_opt : SimplePath Q),
      selectBestPath G = some p_sel ∧ pathAvgRate G p_sel < pathAvgRate G p_opt :=
  ⟨3, SimpleQuiver ex5Adj, inferInstance, ex5Net, ex5Path2, ex5Path1,
    ex5_selectBestPath, ex5_p1_strictly_optimal.1⟩
end Example5
/-! ### Section 5: Remark 8 (Equal capacities optimality, Part 2 counterexample & sharp repairs) -/
section Remark8
variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
private structure OptInv (G : FD121Network Q) (st : PathSelState N) : Prop where
  relaxed : ∀ x ∈ st.K, ∀ y, y ∉ st.K → ∀ (e : Q x y), st.weight x ≠ ⊥ →
    relaxWeight G st e ≤ st.weight y
  settled : ∀ x ∈ st.K, ∀ (w : ArrowWalk Q (sourceNode N) x), walkScore G w ≤ st.weight x
private theorem selectBestPath_optimal_of_dom [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q)
    (hdom : ∀ (st : PathSelState N) ⦃x y : Fin (N + 2)⦄ (e : Q x y)
      (w₁ wx : ArrowWalk Q (sourceNode N) x),
      st.weight x = walkScore G wx → st.capacity x = walkCapEReal G wx →
      st.success x = walkSuccessProb G wx → walkScore G w₁ ≤ st.weight x →
      walkScore G (w₁.cons e) ≤ relaxWeight G st e)
    {p_sel : SimplePath Q} (hsel : selectBestPath G = some p_sel) (p : SimplePath Q) :
    pathAvgRate G p ≤ pathAvgRate G p_sel := by
  classical
  have hopt_iter : ∀ k, OptInv G ((selectBestPathStep G ∅)^[k] (initPathSelState N)) := fun k ↦ by
    induction k with
    | zero => exact ⟨fun _ hx ↦ by simp [initPathSelState] at hx,
        fun _ hx ↦ by simp [initPathSelState] at hx⟩
    | succ k ih =>
      set st := (selectBestPathStep G ∅)^[k] (initPathSelState N)
      have hinv := stateInv_iter G ∅ k; rw [Function.iterate_succ_apply']
      by_cases hne : (Finset.univ \ st.K).Nonempty
      · set u := pickMaxUnvisited st.K st.weight hne
        have hu_notMem : u ∉ st.K := pickMaxUnvisited_notMem
        rw [selectBestPathStep_of_pick G ∅ st (hne := hne) rfl]
        have hfix : ∀ v ∈ insert u st.K, relaxVertex G ∅ st (insert u st.K) u v =
            (st.weight v, st.capacity v, st.success v, st.previous v) :=
          fun _ hv ↦ relaxVertex_of_mem G ∅ st hv
        have hu_settled : ∀ (w : ArrowWalk Q (sourceNode N) u), walkScore G w ≤ st.weight u :=
          fun w ↦ by
            by_cases h0K : sourceNode N ∈ st.K
            · obtain ⟨x, y, e, he_mem, hxK, hyK⟩ :=
                ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := (st.K : Set _))
                  w h0K hu_notMem
              obtain ⟨w₁, w₂, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_mem
              have hw₁_le : walkScore G w₁ ≤ st.weight x := ih.settled x hxK w₁
              have hx_ne : st.weight x ≠ ⊥ :=
                ne_of_gt ((EReal.bot_lt_coe 0).trans_le ((walkScore_nonneg G w₁).trans hw₁_le))
              obtain ⟨wx, _, _, _, hwx_w, hwx_c, hwx_s⟩ := hinv.walk_witness x hx_ne
              calc walkScore G (w₁.comp (((ArrowWalk.nil x).cons e).comp w₂))
                  = walkScore G ((w₁.cons e).comp w₂) := by rw [arrowWalk_comp_cons_comp]
                _ ≤ walkScore G (w₁.cons e) := walkScore_comp_le_left G (w₁.cons e) w₂
                _ ≤ relaxWeight G st e := hdom st e w₁ wx hwx_w hwx_c hwx_s hw₁_le
                _ ≤ st.weight y := ih.relaxed x hxK y hyK e hx_ne
                _ ≤ st.weight u := le_weight_pickMaxUnvisited hyK
            · have hu_top : st.weight u = ⊤ :=
                top_le_iff.1 (by rw [← hinv.source_weight]; exact le_weight_pickMaxUnvisited h0K)
              rw [hu_top]; exact le_top
        refine ⟨fun x hxK' y hyK' e hx_ne ↦ ?_, fun x hxK' w ↦ ?_⟩
        · dsimp only at hxK' hyK' hx_ne ⊢; rw [hfix x hxK'] at hx_ne
          rw [show relaxWeight G _ e = relaxWeight G st e by
            unfold relaxWeight relaxSuccess relaxCap; dsimp only; rw [hfix x hxK']]
          rcases Finset.mem_insert.1 hxK' with rfl | hxK
          · by_cases hlt : st.weight y < relaxWeight G st e
            · rw [relaxVertex_of_lt G ∅ st hyK' hx_ne e (Finset.notMem_empty _) hlt]
            · rw [relaxVertex_of_ge G ∅ st hyK' hx_ne e (Finset.notMem_empty _) (not_lt.1 hlt)]
              exact not_lt.1 hlt
          · exact (ih.relaxed x hxK y (fun h ↦ hyK' (Finset.mem_insert_of_mem h)) e hx_ne).trans
              (le_relaxVertex_fst G ∅ st (insert u st.K) u y)
        · dsimp only at hxK' ⊢; rw [hfix x hxK']
          rcases Finset.mem_insert.1 hxK' with rfl | hxK
          · exact hu_settled w
          · exact ih.settled x hxK w
      · rw [selectBestPathStep_of_not_nonempty G ∅ st hne]; exact ih
  have hle : (pathAvgRate G p : EReal) ≤ (selectBestPathRun G ∅).weight (destNode N) := by
    rw [← walkScore_eq_pathAvgRate]
    exact (hopt_iter (N + 2)).settled (destNode N)
      ((selectBestPathRun_K_eq_univ G ∅) ▸ Finset.mem_univ _) p.walk
  rw [selectBestPath_weight_eq G hsel, EReal.coe_le_coe_iff] at hle; exact hle
/-! #### Remark 8, Part 1: Equal link capacities -/
/-- Additive Dijkstra path weight `∑ -log(1 - p_{j,i})` along the edges of `p` (Remark 8). -/
@[expose] noncomputable def dijkstraLogWeight (G : FD121Network Q) (p : SimplePath Q) : ℝ :=
  (p.walk.arrows.map fun a ↦ -Real.log (1 - G.blockProb a.2.2)).sum
theorem dijkstraLogWeight_def (G : FD121Network Q) (p : SimplePath Q) :
    dijkstraLogWeight G p = (p.walk.arrows.map fun a ↦ -Real.log (1 - G.blockProb a.2.2)).sum := rfl
theorem dijkstraLogWeight_nonneg (G : FD121Network Q)
    (hlt : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e < 1) (p : SimplePath Q) :
    0 ≤ dijkstraLogWeight G p :=
  List.sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
    exact neg_nonneg.2 (Real.log_nonpos (by linarith [hlt a.2.2])
      (by linarith [G.blockProb_nonneg a.2.2]))
theorem dijkstraLogWeight_eq_neg_log_successProb (G : FD121Network Q)
    (hlt : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e < 1) (p : SimplePath Q) :
    dijkstraLogWeight G p = -Real.log (pathSuccessProb G p) := by
  rw [dijkstraLogWeight_def, pathSuccessProb_def]
  have haux : ∀ l : List (Edge Q), (l.map fun a ↦ -Real.log (1 - G.blockProb a.2.2)).sum =
      -Real.log (l.map fun a ↦ 1 - G.blockProb a.2.2).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, ih]
      rw [Real.log_mul (by linarith [hlt a.2.2]) (List.prod_ne_zero fun hm ↦ by
        rcases List.mem_map.1 hm with ⟨b, _, hb⟩; linarith [hlt b.2.2])]; ring
  exact haux p.walk.arrows
theorem remark8_part1_avgRate_le_iff_successProb_le (G : FD121Network Q) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) (p₁ p₂ : SimplePath Q) :
    pathAvgRate G p₁ ≤ pathAvgRate G p₂ ↔ pathSuccessProb G p₁ ≤ pathSuccessProb G p₂ := by
  rw [pathAvgRate_def, pathAvgRate_def, pathCap_eq_const G hm, pathCap_eq_const G hm]
  exact mul_le_mul_iff_right₀ hm_pos
theorem remark8_part1_le_iff_dijkstraLogWeight_ge (G : FD121Network Q) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) (hlt : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e < 1)
    (p₁ p₂ : SimplePath Q) :
    pathAvgRate G p₁ ≤ pathAvgRate G p₂ ↔ dijkstraLogWeight G p₂ ≤ dijkstraLogWeight G p₁ := by
  rw [remark8_part1_avgRate_le_iff_successProb_le G hm_pos hm,
    dijkstraLogWeight_eq_neg_log_successProb G hlt, dijkstraLogWeight_eq_neg_log_successProb G hlt,
    neg_le_neg_iff]
  have hpos : ∀ p : SimplePath Q, 0 < pathSuccessProb G p := fun p ↦ by
    rw [pathSuccessProb_def]; refine List.prod_pos fun _ hx ↦ ?_
    rcases List.mem_map.1 hx with ⟨a, _, rfl⟩; linarith [hlt a.2.2]
  exact (Real.log_le_log_iff (hpos p₁) (hpos p₂)).symm
/-- When all link capacities equal `m > 0`, `selectBestPath` achieves the exact maximum average
packet rate over all simple source-to-destination paths. -/
theorem selectBestPath_optimal_of_const_cap [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q)
    {m : ℝ} (hm_pos : 0 < m) (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) :
    ∀ {p_sel : SimplePath Q}, selectBestPath G = some p_sel →
      ∀ p : SimplePath Q, pathAvgRate G p ≤ pathAvgRate G p_sel :=
  fun hsel p ↦ selectBestPath_optimal_of_dom G (fun st x y e w₁ wx hwx_w hwx_c hwx_s hw₁_le ↦ by
    have hne_cons : (w₁.cons e).arrows ≠ [] := by simp
    have hbn : ∀ {s t : Fin (N + 2)} (w : ArrowWalk Q s t) (hw : w.arrows ≠ []),
        w.bottleneck G.cap hw = m := fun w hw ↦ by
      obtain ⟨a, _, hEq⟩ := ArrowWalk.exists_mem_bottleneck_eq (c := G.cap) (p := w) (hne := hw)
      rw [hEq, hm]
    have hrcap : relaxCap G st e = (m : EReal) := by
      rw [relaxCap, hwx_c, hm e]; by_cases hwx_nil : wx.arrows = []
      · rw [walkCapEReal, dite_eq_left hwx_nil, min_eq_right le_top]
      · rw [walkCapEReal, dite_eq_right hwx_nil, hbn wx hwx_nil, min_self]
    rw [walkScore, dite_eq_right hne_cons, hbn _ hne_cons, walkSuccessProb_cons,
      relaxWeight, relaxSuccess, hrcap, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hs_le : walkSuccessProb G w₁ ≤ st.success x := by
      by_cases hwx_nil : wx.arrows = []
      · rw [hwx_s, show walkSuccessProb G wx = 1 by rw [walkSuccessProb, hwx_nil]; simp]
        exact walkSuccessProb_le_one G w₁
      · by_cases hw₁_nil : w₁.arrows = []
        · rw [walkScore, dite_eq_left hw₁_nil] at hw₁_le
          have htop : walkScore G wx = ⊤ := top_le_iff.1 (hwx_w ▸ hw₁_le)
          rw [walkScore, dite_eq_right hwx_nil] at htop; exact absurd htop (EReal.coe_ne_top _)
        · rw [walkScore, dite_eq_right hw₁_nil, hwx_w, walkScore, dite_eq_right hwx_nil,
            hbn w₁ hw₁_nil, hbn wx hwx_nil, EReal.coe_le_coe_iff] at hw₁_le
          rw [hwx_s]; exact le_of_mul_le_mul_left hw₁_le hm_pos
    have hmul := mul_le_mul_of_nonneg_right hs_le (sub_nonneg.2 (G.blockProb_le_one e)); nlinarith)
    hsel p
/-! #### Remark 8, Part 2: Counterexample to the literal equal-blockage claim -/
/-- Adjacency predicate for the 4-node Remark 8 equal-blockage counterexample network. -/
@[expose] def rem8CounterAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
/-- Link capacities for the 4-node Remark 8 equal-blockage counterexample network. -/
@[expose] def rem8CounterCap (u v : Fin 4) : ℝ :=
  if u = 0 ∧ v = 2 then 2 else if u = 0 ∧ v = 1 then 5 else if u = 1 ∧ v = 2 then 5 else 3
/-- Four-node network with unequal capacities and constant blockage probability `1/2`. -/
@[expose] noncomputable def rem8CounterNet : FD121Network (SimpleQuiver rem8CounterAdj) where
  cap {u v} _ := rem8CounterCap u v
  cap_pos {u v} _ := by unfold rem8CounterCap; split_ifs <;> norm_num
  blockProb {_ _} _ := (1 / 2 : ℝ)
  blockProb_nonneg {_ _} _ := by norm_num
  blockProb_le_one {_ _} _ := by norm_num
/-- Two-hop path `0 → 2 → 3` in `rem8CounterNet`. -/
@[expose] def rem8CounterPath1 : SimplePath (SimpleQuiver rem8CounterAdj) :=
  ⟨(((ArrowWalk.nil (sourceNode 2) : ArrowWalk (SimpleQuiver rem8CounterAdj) (sourceNode 2)
    (sourceNode 2)).cons (PLift.up (by simp [rem8CounterAdj, sourceNode_def]))).cons
    (PLift.up (by simp [rem8CounterAdj, destNode_def]) : SimpleQuiver _ 2 (destNode 2))),
    by rw [ArrowWalk.isPath_def]; simp [sourceNode_def, destNode_def]⟩
/-- Three-hop path `0 → 1 → 2 → 3` in `rem8CounterNet`. -/
@[expose] def rem8CounterPath2 : SimplePath (SimpleQuiver rem8CounterAdj) :=
  ⟨((((ArrowWalk.nil (sourceNode 2) : ArrowWalk (SimpleQuiver rem8CounterAdj) (sourceNode 2)
    (sourceNode 2)).cons (PLift.up (by simp [rem8CounterAdj, sourceNode_def]))).cons
    (PLift.up (by simp [rem8CounterAdj]) : SimpleQuiver rem8CounterAdj 1 2)).cons
    (PLift.up (by simp [rem8CounterAdj, destNode_def]) : SimpleQuiver _ 2 (destNode 2))),
    by rw [ArrowWalk.isPath_def]; simp [sourceNode_def, destNode_def]⟩
theorem rem8CounterNet_standing_hyps :
    (∀ u v (e : SimpleQuiver rem8CounterAdj u v), rem8CounterNet.blockProb e = 1 / 2) ∧
    (∃ (u₁ v₁ u₂ v₂ : Fin 4) (e₁ : SimpleQuiver rem8CounterAdj u₁ v₁)
      (e₂ : SimpleQuiver rem8CounterAdj u₂ v₂), rem8CounterNet.cap e₁ ≠ rem8CounterNet.cap e₂) ∧
    rem8CounterPath1 ≠ rem8CounterPath2 := by
  refine ⟨fun _ _ _ ↦ rfl,
    ⟨0, 2, 0, 1, PLift.up (by simp [rem8CounterAdj]), PLift.up (by simp [rem8CounterAdj]),
      by norm_num [rem8CounterNet, rem8CounterCap]⟩, fun h ↦ ?_⟩
  have hv := congrArg (fun p : SimplePath (SimpleQuiver rem8CounterAdj) ↦ p.walk.arrows.length) h
  simp [rem8CounterPath1, rem8CounterPath2] at hv
theorem rem8Counter_pathCap_p1 : pathCap rem8CounterNet rem8CounterPath1 = 2 :=
  pathCap_eq_of_mem rem8CounterNet rem8CounterPath1 2
    ⟨sourceNode 2, 2, PLift.up (by simp [rem8CounterAdj, sourceNode_def])⟩
    (by simp [rem8CounterPath1]) (by norm_num [rem8CounterNet, rem8CounterCap, sourceNode_def])
    fun a ha ↦ by
      rcases mem_arrows_cons2 ha with rfl | rfl <;>
        norm_num [rem8CounterNet, rem8CounterCap, sourceNode_def, destNode_def]
theorem rem8Counter_pathCap_p2 : pathCap rem8CounterNet rem8CounterPath2 = 3 :=
  pathCap_eq_of_mem rem8CounterNet rem8CounterPath2 3
    ⟨2, destNode 2, PLift.up (by simp [rem8CounterAdj, destNode_def])⟩
    (by simp [rem8CounterPath2]) (by norm_num [rem8CounterNet, rem8CounterCap, destNode_def])
    fun a ha ↦ by
      rcases mem_arrows_cons3 ha with rfl | rfl | rfl <;>
        norm_num [rem8CounterNet, rem8CounterCap, sourceNode_def, destNode_def]
theorem rem8Counter_pathAvgRate_p1 : pathAvgRate rem8CounterNet rem8CounterPath1 = 1 / 2 := by
  rw [pathAvgRate_def, rem8Counter_pathCap_p1, pathSuccessProb_def]
  simp [rem8CounterPath1, rem8CounterNet]; norm_num
theorem rem8Counter_pathAvgRate_p2 : pathAvgRate rem8CounterNet rem8CounterPath2 = 3 / 8 := by
  rw [pathAvgRate_def, rem8Counter_pathCap_p2, pathSuccessProb_def]
  simp [rem8CounterPath2, rem8CounterNet]; norm_num
theorem rem8Counter_widest_not_optimal :
    pathCap rem8CounterNet rem8CounterPath1 < pathCap rem8CounterNet rem8CounterPath2 ∧
    pathAvgRate rem8CounterNet rem8CounterPath2 < pathAvgRate rem8CounterNet rem8CounterPath1 := by
  rw [rem8Counter_pathCap_p1, rem8Counter_pathCap_p2,
    rem8Counter_pathAvgRate_p1, rem8Counter_pathAvgRate_p2]; constructor <;> norm_num
/-- Every simple `0 → 3` path in `rem8CounterNet` is either `rem8CounterPath1` or
`rem8CounterPath2`. -/
theorem rem8Counter_all_paths (p : SimplePath (SimpleQuiver rem8CounterAdj)) :
    p = rem8CounterPath1 ∨ p = rem8CounterPath2 := by
  cases hw : p.walk with
  | @cons u2 _ w2 e23 =>
    obtain rfl : u2 = 2 := by simpa [rem8CounterAdj, destNode_def] using e23.down
    cases w2 with
    | @cons u1 _ w1 e12 =>
      rcases (by simpa [rem8CounterAdj] using e12.down : u1 = 0 ∨ u1 = 1) with rfl | rfl
      · cases w1 with
        | nil =>
          left; exact SimplePath.ext (hw.trans
            (arrowWalk_cons_ext (arrowWalk_cons_ext rfl _ _) _ _))
        | cons _ e0 => exfalso; have h := e0.down; simp [rem8CounterAdj] at h
      · cases w1 with
        | @cons u0 _ w0 e01 =>
          obtain rfl : u0 = 0 := by simpa [rem8CounterAdj] using e01.down
          cases w0 with
          | nil =>
            right; exact SimplePath.ext (hw.trans
              (arrowWalk_cons_ext (arrowWalk_cons_ext (arrowWalk_cons_ext rfl _ _) _ _) _ _))
          | cons _ e0 => exfalso; have h := e0.down; simp [rem8CounterAdj] at h
/-- `rem8CounterPath2` achieves the global maximum path capacity on `rem8CounterNet`. -/
theorem rem8Counter_widest (p : SimplePath (SimpleQuiver rem8CounterAdj)) :
    pathCap rem8CounterNet p ≤ pathCap rem8CounterNet rem8CounterPath2 :=
  (rem8Counter_all_paths p).elim
    (fun h ↦ by rw [h]; exact rem8Counter_widest_not_optimal.1.le)
    (fun h ↦ h ▸ le_rfl)
/-- `rem8CounterPath1` achieves the global maximum average packet rate on `rem8CounterNet`. -/
theorem rem8Counter_avgOpt (p : SimplePath (SimpleQuiver rem8CounterAdj)) :
    pathAvgRate rem8CounterNet p ≤ pathAvgRate rem8CounterNet rem8CounterPath1 :=
  (rem8Counter_all_paths p).elim
    (fun h ↦ h ▸ le_rfl)
    (fun h ↦ by rw [h]; exact rem8Counter_widest_not_optimal.2.le)
/-- In `rem8CounterNet`, `selectBestPath` selects the suboptimal 3-hop path. -/
theorem rem8Counter_selectBestPath : selectBestPath rem8CounterNet = some rem8CounterPath2 := by
  classical
  let e (r : ℝ) : EReal := r
  let st1 : PathSelState 2 := ⟨{0}, ![⊤, e (5 / 2), e 1, ⊥], ![⊤, e 5, e 2, ⊥],
    ![1, 1 / 2, 1 / 2, 1], ![none, some 0, some 0, none]⟩
  let st2 : PathSelState 2 := ⟨{1, 0}, ![⊤, e (5 / 2), e (5 / 4), ⊥], ![⊤, e 5, e 5, ⊥],
    ![1, 1 / 2, 1 / 4, 1], ![none, some 0, some 1, none]⟩
  let st3 : PathSelState 2 := ⟨{2, 1, 0}, ![⊤, e (5 / 2), e (5 / 4), e (3 / 8)],
    ![⊤, e 5, e 5, e 3], ![1, 1 / 2, 1 / 4, 1 / 8], ![none, some 0, some 1, some 2]⟩
  let st4 : PathSelState 2 := { st3 with K := {3, 2, 1, 0} }
  have h1 : selectBestPathStep rem8CounterNet ∅ (initPathSelState 2) = st1 :=
    step_eq_of_init rem8CounterNet st1 rfl <| fin4_forall
      (by rw [relaxVertex_of_mem _ _ _ (by simp)]; simp [initPathSelState, sourceNode_def, st1])
      (relax_init rem8CounterNet (by decide) (PLift.up (by simp [rem8CounterAdj]))
        (by simp [rem8CounterNet, rem8CounterCap]) (by simp [rem8CounterNet, st1]; norm_num)
        (by simp [st1]; norm_num))
      (relax_init rem8CounterNet (by decide) (PLift.up (by simp [rem8CounterAdj]))
        (by simp [rem8CounterNet, rem8CounterCap]) (by simp [rem8CounterNet, st1]; norm_num)
        (by simp [st1]))
      (by rw [relaxVertex_of_not_adj _ _ _ (by simp [rem8CounterAdj])]
          simp [initPathSelState, sourceNode_def, st1])
  have h2 : selectBestPathStep rem8CounterNet ∅ st1 = st2 :=
    step_eq_of_single rem8CounterNet st1 st2 (u := 1) (v₀ := 2) (by simp [st1])
      (fun v hv ↦ by fin_cases v <;> first | (simp [st1] at hv; done) | (simp [st1]; done) |
        (change ((1 : ℝ) : EReal) ≤ ((5 / 2 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num))
      (fun v hv _ ↦ by fin_cases v <;> simp_all [st1]) rfl
      (fun v hv ↦ by fin_cases v <;> simp_all [st1, st2, rem8CounterAdj])
      (relax_coe rem8CounterNet st1 (by simp [st1]) (by simp [st1, e])
        (PLift.up (by simp [rem8CounterAdj])) 5 5 (by simp [st1, e])
        (by simp [rem8CounterNet, rem8CounterCap]) (by norm_num)
        (by simp only [relaxSuccess, st1, st2, rem8CounterNet, Matrix.cons_val]; norm_num)
        (by simp [st2]; norm_num)
        (by simp only [st1, e, Matrix.cons_val, EReal.coe_lt_coe_iff]; norm_num))
  have h3 : selectBestPathStep rem8CounterNet ∅ st2 = st3 :=
    step_eq_of_single rem8CounterNet st2 st3 (u := 2) (v₀ := 3) (by simp [st2])
      (fun v hv ↦ by fin_cases v <;> simp_all [st2])
      (fun v hv _ ↦ by fin_cases v <;> simp_all [st2]) rfl
      (fun v hv ↦ by fin_cases v <;> simp_all [st2, st3])
      (relax_coe rem8CounterNet st2 (by simp [st2]) (by simp [st2, e])
        (PLift.up (by simp [rem8CounterAdj])) 5 3 (by simp [st2, e])
        (by simp [rem8CounterNet, rem8CounterCap]) (by norm_num)
        (by simp only [relaxSuccess, st2, st3, rem8CounterNet, Matrix.cons_val]; norm_num)
        (by simp [st3]; norm_num)
        (by simp only [st2, Matrix.cons_val]; exact EReal.bot_lt_coe _))
  have h4 : selectBestPathStep rem8CounterNet ∅ st3 = st4 :=
    step_eq_of_relax rem8CounterNet st3 st4 (u := 3) (by simp [st3])
      (fun v hv ↦ by fin_cases v <;> simp_all [st3])
      (fun v hv _ ↦ by fin_cases v <;> simp_all [st3]) rfl
      fun v ↦ relaxVertex_of_mem _ _ _ (by fin_cases v <;> simp [st3])
  refine selectBestPath_eq_of_run rem8CounterNet (st := st4) (by
    simp only [selectBestPathRun, Function.iterate_succ_apply, Function.iterate_zero, id_eq,
      h1, h2, h3, h4]) rem8CounterPath2 fun a ha ↦ ?_
  rcases mem_arrows_cons3 ha with rfl | rfl | rfl <;> simp [st4, st3, sourceNode_def, destNode_def]
/-- Disproof of Remark 8, Part 2 (widest-path `argmax` need not maximize average packet rate) under
all standing and local hypotheses (`0 < N`, equal link blockage probabilities `0 < q < 1`, and
distinct link capacities). -/
theorem disproof_remark8_part2_widest_path_equiv :
    ¬ (∀ (N : ℕ) (_ : 0 < N) (Q : Fin (N + 2) → Fin (N + 2) → Type)
        [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q) (q : ℝ),
        0 < q ∧ q < 1 →
        (∀ u v (e : Q u v), G.blockProb e = q) →
        (∃ (u₁ v₁ u₂ v₂ : Fin (N + 2)) (e₁ : Q u₁ v₁) (e₂ : Q u₂ v₂),
          G.cap e₁ ≠ G.cap e₂) →
        ∀ p_w : SimplePath Q, (∀ p, pathCap G p ≤ pathCap G p_w) →
          ∀ p : SimplePath Q, pathAvgRate G p ≤ pathAvgRate G p_w) := fun h ↦ by
  linarith [h 2 (by decide) (SimpleQuiver rem8CounterAdj) rem8CounterNet (1 / 2)
    (by norm_num) rem8CounterNet_standing_hyps.1 rem8CounterNet_standing_hyps.2.1
    rem8CounterPath2 rem8Counter_widest rem8CounterPath1,
    rem8Counter_widest_not_optimal.2]

/-- Disproof of Remark 8, Part 2 (average-rate `argmax` need not be a widest path) under all
standing and local hypotheses (`0 < N`, equal link blockage probabilities `0 < q < 1`, and distinct
link capacities). -/
theorem disproof_remark8_part2_avg_opt_not_widest :
    ¬ (∀ (N : ℕ) (_ : 0 < N) (Q : Fin (N + 2) → Fin (N + 2) → Type)
        [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q) (q : ℝ),
        0 < q ∧ q < 1 →
        (∀ u v (e : Q u v), G.blockProb e = q) →
        (∃ (u₁ v₁ u₂ v₂ : Fin (N + 2)) (e₁ : Q u₁ v₁) (e₂ : Q u₂ v₂),
          G.cap e₁ ≠ G.cap e₂) →
        ∀ p_opt : SimplePath Q, (∀ p, pathAvgRate G p ≤ pathAvgRate G p_opt) →
          ∀ p : SimplePath Q, pathCap G p ≤ pathCap G p_opt) := fun h ↦ by
  linarith [h 2 (by decide) (SimpleQuiver rem8CounterAdj) rem8CounterNet (1 / 2)
    (by norm_num) rem8CounterNet_standing_hyps.1 rem8CounterNet_standing_hyps.2.1
    rem8CounterPath1 rem8Counter_avgOpt rem8CounterPath2,
    rem8Counter_widest_not_optimal.1]

/-- Disproof of Remark 8, Part 2 (optimality of `select_best_path`) under all standing and local
hypotheses (`0 < N`, equal link blockage probabilities `0 < q < 1`, and distinct link
capacities). -/
theorem disproof_remark8_part2_selectBestPath_optimal :
    ¬ (∀ (N : ℕ) (_ : 0 < N) (Q : Fin (N + 2) → Fin (N + 2) → Type)
        [∀ u v, Subsingleton (Q u v)] (G : FD121Network Q) (q : ℝ),
        0 < q ∧ q < 1 →
        (∀ u v (e : Q u v), G.blockProb e = q) →
        (∃ (u₁ v₁ u₂ v₂ : Fin (N + 2)) (e₁ : Q u₁ v₁) (e₂ : Q u₂ v₂),
          G.cap e₁ ≠ G.cap e₂) →
        ∀ p_sel : SimplePath Q, selectBestPath G = some p_sel →
          ∀ p : SimplePath Q, pathAvgRate G p ≤ pathAvgRate G p_sel) := fun h ↦ by
  linarith [h 2 (by decide) (SimpleQuiver rem8CounterAdj) rem8CounterNet (1 / 2)
    (by norm_num) rem8CounterNet_standing_hyps.1 rem8CounterNet_standing_hyps.2.1
    rem8CounterPath2 rem8Counter_selectBestPath rem8CounterPath1,
    rem8Counter_widest_not_optimal.2]

/-! #### Remark 8, Part 2: Sharp repairs -/
theorem remark8_part2_repair_zero_blockProb_equiv (G : FD121Network Q)
    (h0 : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = 0) (p₁ p₂ : SimplePath Q) :
    pathAvgRate G p₁ ≤ pathAvgRate G p₂ ↔ pathCap G p₁ ≤ pathCap G p₂ := by
  simp [pathAvgRate_def, pathSuccessProb_eq_one_of_zero_blockProb G h0]
theorem selectBestPath_optimal_of_zero_blockProb [∀ u v, Subsingleton (Q u v)]
    (G : FD121Network Q) (h0 : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = 0) :
    ∀ {p_sel : SimplePath Q}, selectBestPath G = some p_sel →
      (∀ p : SimplePath Q, pathAvgRate G p ≤ pathAvgRate G p_sel) ∧
      (∀ p : SimplePath Q, pathCap G p ≤ pathCap G p_sel) := fun hsel ↦ by
  have hws : ∀ {s t : Fin (N + 2)} (w : ArrowWalk Q s t), walkScore G w = walkCapEReal G w :=
    fun w ↦ by rw [walkScore, walkCapEReal]; split_ifs; · rfl
               · rw [walkSuccessProb_eq_one_of_zero G h0, mul_one]
  have havg : ∀ p : SimplePath Q, pathAvgRate G p ≤ pathAvgRate G _ :=
    selectBestPath_optimal_of_dom G (fun st x y e w₁ wx hwx_w hwx_c hwx_s hw₁_le ↦ by
      have hcap_le : walkCapEReal G w₁ ≤ st.capacity x := by
        rwa [← hws w₁, hwx_c, ← hws wx, ← hwx_w]
      have hsucc1 : relaxSuccess G st e = 1 := by
        rw [relaxSuccess, hwx_s, walkSuccessProb_eq_one_of_zero G h0, h0 e]; ring
      rw [hws (w₁.cons e), walkCapEReal_cons, relaxWeight, hsucc1, EReal.coe_one, one_mul,
        relaxCap]; exact min_le_min_right _ hcap_le) hsel
  exact ⟨havg, fun p ↦ (remark8_part2_repair_zero_blockProb_equiv G h0 p _).1 (havg p)⟩
theorem remark8_part2_repair_equal_length_equiv (G : FD121Network Q) {q : ℝ} (hq_lt : q < 1)
    (hq : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = q) {p₁ p₂ : SimplePath Q}
    (hlen : p₁.walk.length = p₂.walk.length) :
    pathAvgRate G p₁ ≤ pathAvgRate G p₂ ↔ pathCap G p₁ ≤ pathCap G p₂ := by
  rw [pathAvgRate_def, pathAvgRate_def, pathSuccessProb_eq_pow_of_const_blockProb G hq p₁,
    pathSuccessProb_eq_pow_of_const_blockProb G hq p₂, hlen]
  exact mul_le_mul_iff_left₀ (pow_pos (by linarith) _)
/-- Layered quiver predicate: every directed edge increments vertex layer by `1` from the source. -/
@[expose] def IsLayeredQuiver (Q : Fin (N + 2) → Fin (N + 2) → Type u)
    (layer : Fin (N + 2) → ℕ) : Prop :=
  layer (sourceNode N) = 0 ∧ ∀ ⦃u v : Fin (N + 2)⦄, Nonempty (Q u v) → layer v = layer u + 1
theorem walk_length_eq_layer {layer : Fin (N + 2) → ℕ} (hlay : IsLayeredQuiver Q layer)
    {v : Fin (N + 2)} (w : ArrowWalk Q (sourceNode N) v) : w.arrows.length = layer v := by
  induction w with
  | nil => rw [ArrowWalk.arrows_nil, List.length_nil, hlay.1]
  | @cons u v w e ih =>
    rw [ArrowWalk.arrows_cons, List.length_append, List.length_singleton, ih, hlay.2 ⟨e⟩]
theorem selectBestPath_optimal_of_const_blockProb_layered [∀ u v, Subsingleton (Q u v)]
    (G : FD121Network Q) {q : ℝ} (hq_lt : q < 1) (hq : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = q)
    {layer : Fin (N + 2) → ℕ} (hlay : IsLayeredQuiver Q layer) :
    ∀ {p_sel : SimplePath Q}, selectBestPath G = some p_sel →
      (∀ p : SimplePath Q, pathAvgRate G p ≤ pathAvgRate G p_sel) ∧
      (∀ p : SimplePath Q, pathCap G p ≤ pathCap G p_sel) := fun hsel ↦ by
  have havg : ∀ p : SimplePath Q, pathAvgRate G p ≤ pathAvgRate G _ :=
    selectBestPath_optimal_of_dom G (fun st x y e w₁ wx hwx_w hwx_c hwx_s hw₁_le ↦ by
      have hw₁_len := walk_length_eq_layer hlay w₁; have hwx_len := walk_length_eq_layer hlay wx
      have hcap_le : walkCapEReal G w₁ ≤ st.capacity x := by
        rw [hwx_c]; by_cases hwx_nil : wx.arrows = []
        · rw [show walkCapEReal G wx = ⊤ from dite_eq_left hwx_nil]; exact le_top
        · have hw₁_ne : w₁.arrows ≠ [] := fun hnil ↦
            hwx_nil (List.eq_nil_of_length_eq_zero (by rw [hwx_len, ← hw₁_len, hnil]; rfl))
          rw [walkScore, dite_eq_right hw₁_ne, hwx_w, walkScore, dite_eq_right hwx_nil,
            walkSuccessProb_eq_pow G hq w₁, walkSuccessProb_eq_pow G hq wx, hw₁_len, hwx_len,
            EReal.coe_le_coe_iff] at hw₁_le
          rw [walkCapEReal, dite_eq_right hw₁_ne, walkCapEReal, dite_eq_right hwx_nil,
            EReal.coe_le_coe_iff]; exact le_of_mul_le_mul_right hw₁_le (pow_pos (by linarith) _)
      have hne_cons : (w₁.cons e).arrows ≠ [] := by simp
      have hsucc_eq : relaxSuccess G st e = walkSuccessProb G (w₁.cons e) := by
        rw [relaxSuccess, hwx_s, walkSuccessProb_cons, walkSuccessProb_eq_pow G hq wx,
          walkSuccessProb_eq_pow G hq w₁, hwx_len, hw₁_len]
      have hws_cons : walkScore G (w₁.cons e) =
          (walkSuccessProb G (w₁.cons e) : EReal) * walkCapEReal G (w₁.cons e) := by
        rw [walkScore, dite_eq_right hne_cons, walkCapEReal, dite_eq_right hne_cons,
          ← EReal.coe_mul, mul_comm]
      rw [hws_cons, relaxWeight, hsucc_eq]
      exact ereal_coe_mul_le_mul (walkSuccessProb_nonneg G _)
        (by rw [walkCapEReal_cons, relaxCap]; exact min_le_min_right _ hcap_le)) hsel
  refine ⟨havg, fun p ↦ (remark8_part2_repair_equal_length_equiv G hq_lt hq ?_).1 (havg p)⟩
  rw [← ArrowWalk.length_arrows, ← ArrowWalk.length_arrows,
    walk_length_eq_layer hlay p.walk, walk_length_eq_layer hlay _]
/-- Unequal link capacities on `ex5Adj` (`2` on the `1`-branch, `5` on the `2`-branch, `6` on
`3 → 4`) witnessing `IsLayeredQuiver` and `selectBestPath_optimal_of_const_blockProb_layered`. -/
@[expose] def layeredWitnessCap (u v : Fin 5) : ℝ :=
  if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 3 then 2 else if u = 3 ∧ v = 4 then 6 else 5
/-- Five-node layered FD 1-2-1 network with unequal capacities and constant blockage probability
`q = 1/2`. -/
@[expose] noncomputable def layeredWitnessNet : FD121Network (SimpleQuiver ex5Adj) where
  cap {u v} _ := layeredWitnessCap u v
  cap_pos {u v} _ := by unfold layeredWitnessCap; split_ifs <;> norm_num
  blockProb {_ _} _ := (1 / 2 : ℝ)
  blockProb_nonneg {_ _} _ := by norm_num
  blockProb_le_one {_ _} _ := by norm_num
/-- Non-vacuity witness for `IsLayeredQuiver` and
`selectBestPath_optimal_of_const_blockProb_layered`: `layeredWitnessNet` is a 5-node layered
network (`layer = ![0, 1, 1, 2, 3]`) with unequal link capacities (`2 ≠ 5`) and constant blockage
probability `q = 1/2 ∈ (0, 1)` on which `selectBestPath` returns a path maximizing both average
packet rate and bottleneck capacity. -/
theorem selectBestPath_layered_nonvacuous :
    ∃ (layer : Fin 5 → ℕ) (p_sel : SimplePath (SimpleQuiver ex5Adj)),
      IsLayeredQuiver (SimpleQuiver ex5Adj) layer ∧
      (∀ u v (e : SimpleQuiver ex5Adj u v), layeredWitnessNet.blockProb e = 1 / 2) ∧
      (∃ (u₁ v₁ u₂ v₂ : Fin 5) (e₁ : SimpleQuiver ex5Adj u₁ v₁)
        (e₂ : SimpleQuiver ex5Adj u₂ v₂),
        layeredWitnessNet.cap e₁ ≠ layeredWitnessNet.cap e₂) ∧
      selectBestPath layeredWitnessNet = some p_sel ∧
      (∀ p : SimplePath (SimpleQuiver ex5Adj),
        pathAvgRate layeredWitnessNet p ≤ pathAvgRate layeredWitnessNet p_sel) ∧
      (∀ p : SimplePath (SimpleQuiver ex5Adj),
        pathCap layeredWitnessNet p ≤ pathCap layeredWitnessNet p_sel) := by
  let layer : Fin 5 → ℕ := ![0, 1, 1, 2, 3]
  have hlay : IsLayeredQuiver (SimpleQuiver ex5Adj) layer := by
    refine ⟨by simp [layer, sourceNode_def], fun u v ⟨e⟩ ↦ ?_⟩
    rcases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [layer]
  have hsome : (selectBestPath layeredWitnessNet).isSome :=
    (selectBestPathOn_isSome_iff_exists_path layeredWitnessNet ∅).2
      ⟨ex5Path1, fun _ _ ↦ Finset.notMem_empty _⟩
  obtain ⟨p_sel, hsel⟩ := Option.isSome_iff_exists.1 hsome
  have hopt := selectBestPath_optimal_of_const_blockProb_layered layeredWitnessNet
    (q := 1 / 2) (by norm_num) (fun _ _ _ ↦ rfl) hlay hsel
  exact ⟨layer, p_sel, hlay, fun _ _ _ ↦ rfl,
    ⟨0, 1, 0, 2, PLift.up (by simp [ex5Adj]), PLift.up (by simp [ex5Adj]),
      by norm_num [layeredWitnessNet, layeredWitnessCap]⟩,
    hsel, hopt.1, hopt.2⟩
end Remark8

end Papers.arxiv_2211_09307

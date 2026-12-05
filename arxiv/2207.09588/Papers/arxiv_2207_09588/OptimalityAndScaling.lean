module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09588.Defs
public import Papers.arxiv_2207_09588.Invariants
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.Combinatorial.ShortestPath

/-!
# AWPC Suboptimality, Epsilon-Scaling in DAGs, and Section 4 Variants

Bellman equations, Sec. 3.2 erratum (`sec32_zeroCycle_and_priceDiff_erratum`), positive-cycle
repair (`awpc_init_shortestDist_posCycles`), discrepancy/`ε`-CS bounds, DAG `ε`-scaling, and
Sec. 4 variants (`multiOrigin_splice`, `reverse_auction_duality`, `MultiContractStep`,
`multiContractStep_witness`).

## Source correspondence & errata
`Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
Sec. 3.2 (L411-438, Eqs. (3.2)-(3.5)), Sec. 3.3 (L448-459), Sec. 3.3.1 (L465-496, Eqs. (3.6)-
(3.7)), Sec. 4.1 (L663), Sec. 4.2 (L665-670), Sec. 4.5 (L681-686).
Erratum: Sec. 3.2 (L415-416) claims `p₀ = d^*`, `ε > 0` gives pure extensions and `p_s - p_t = L_P`;
rule (a) sets `p_s = d^*_s + ε`, zero cycles allow contractions, and positive cycles repair it.
-/

public section
namespace Papers.arxiv_2207_09588
open TauCeti

section ShortestDistances
variable {V : Type*}

private lemma walkWeight_eq_addWeight {D : Digraph V} (a : V → V → ℝ) {u v : V}
    (w : ArrowWalk D.AdjHom u v) :
    walkWeight a w = @Quiver.Path.addWeight V ⟨D.AdjHom⟩ ℝ _ (arcWeight (D := D) a) u v w := by
  let _ : Quiver V := ⟨D.AdjHom⟩; induction w with | nil => simp | cons _ _ ih => simp [ih]
private lemma finite_adjHom {D : Digraph V} (u v : V) : Finite (D.AdjHom u v) :=
  @Finite.of_subsingleton _ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
private lemma nnc_cons {D : Digraph V} {a : V → V → ℝ} (h : NonnegCycleWeights D a) :
    @Quiver.IsConservativeWeight V ⟨D.AdjHom⟩ ℝ _ _ (arcWeight (D := D) a) :=
  (nonnegCycleWeights_iff_isConservativeWeight D a).mp h

/-- Shortest-path distance from node `i` to destination `t` in `WithTop ℝ`. -/
noncomputable def shortestDistTo (D : Digraph V) (a : V → V → ℝ) (t i : V) : WithTop ℝ :=
  @Quiver.shortestPathDist V ⟨D.AdjHom⟩ ℝ _ _ (arcWeight (D := D) a) i t
lemma shortestDistTo_def (D : Digraph V) (a : V → V → ℝ) (t i : V) : shortestDistTo D a t i =
    @Quiver.shortestPathDist V ⟨D.AdjHom⟩ ℝ _ _ (arcWeight (D := D) a) i t := by
  unfold shortestDistTo; rfl
theorem shortestDistTo_self {D : Digraph V} {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) (t : V) : shortestDistTo D a t t = 0 := by
  let _ : Quiver V := ⟨D.AdjHom⟩; exact (nnc_cons hcyc).shortestPathDist_self t
theorem shortestDistTo_le_addWeight [Finite V] {D : Digraph V} {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {i t : V} (w : ArrowWalk D.AdjHom i t) :
    shortestDistTo D a t i ≤ (walkWeight a w : WithTop ℝ) := by
  let _ : Quiver V := ⟨D.AdjHom⟩; let _ : ∀ u v : V, Finite (u ⟶ v) := finite_adjHom
  rw [shortestDistTo_def, walkWeight_eq_addWeight]
  exact (nnc_cons hcyc).shortestPathDist_le_addWeight w
theorem shortestDistTo_ne_top_iff [Finite V] {D : Digraph V} {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {i t : V} :
    shortestDistTo D a t i ≠ ⊤ ↔ Nonempty (ArrowWalk D.AdjHom i t) := by
  let _ : Quiver V := ⟨D.AdjHom⟩; let _ : ∀ u v : V, Finite (u ⟶ v) := finite_adjHom
  exact (nnc_cons hcyc).shortestPathDist_ne_top_iff
private lemma exists_opt_walk [Finite V] {D : Digraph V} {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {i t : V} (hne : shortestDistTo D a t i ≠ ⊤) :
    ∃ p : ArrowWalk D.AdjHom i t, (walkWeight a p : WithTop ℝ) = shortestDistTo D a t i := by
  let _ : Quiver V := ⟨D.AdjHom⟩; let _ := Fintype.ofFinite V
  let _ : ∀ u v : V, Finite (u ⟶ v) := finite_adjHom
  obtain ⟨p, -, -, hp⟩ := (nnc_cons hcyc).exists_lt_card_addWeight_eq_shortestPathDist
    ((shortestDistTo_ne_top_iff hcyc).mp hne)
  exact ⟨p, by simpa [walkWeight_eq_addWeight, shortestDistTo_def] using hp⟩
theorem shortestDistTo_le_add [Finite V] {D : Digraph V} {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {i j t : V} (hij : D.Adj i j) :
    shortestDistTo D a t i ≤ (a i j : WithTop ℝ) + shortestDistTo D a t j := by
  let _ : Quiver V := ⟨D.AdjHom⟩; by_cases hj : shortestDistTo D a t j = ⊤; · simp [hj]
  obtain ⟨q, hq⟩ := exists_opt_walk hcyc hj
  simpa [walkWeight_comp, walkWeight_cons, walkWeight_nil, WithTop.coe_add, hq] using
    shortestDistTo_le_addWeight hcyc (((ArrowWalk.nil i).cons ⟨hij⟩).comp q)

/-- Bellman attainment for `i ≠ t` and finite distance (Sec. 3.2, L414). -/
theorem shortestDistTo_bellman_exists [Finite V] {D : Digraph V} {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {i t : V} (hit : i ≠ t) (hne : shortestDistTo D a t i ≠ ⊤) :
    ∃ j : V, D.Adj i j ∧ shortestDistTo D a t i = (a i j : WithTop ℝ) + shortestDistTo D a t j := by
  let _ : Quiver V := ⟨D.AdjHom⟩; obtain ⟨p, hp⟩ := exists_opt_walk hcyc hne
  obtain ⟨j, p₁, p₂, hp_eq, hp₁⟩ := p.exists_eq_comp_of_le_length (n := 1)
    (by cases p with | nil => exact absurd rfl hit | cons => simp)
  rcases p₁ with _ | ⟨_ | _, e⟩ <;> simp at hp₁
  refine ⟨j, e.down, le_antisymm (shortestDistTo_le_add hcyc e.down) ?_⟩
  rw [← hp, hp_eq, walkWeight_comp, walkWeight_cons, walkWeight_nil, zero_add, WithTop.coe_add]
  exact add_le_add le_rfl (shortestDistTo_le_addWeight hcyc p₂)

/-- Bellman optimality equation in GLB form for `i ≠ t` (Sec. 3.2, L414). -/
theorem shortestDistTo_bellman_isGLB [Finite V] {D : Digraph V} {a : V → V → ℝ}
    (hcyc : NonnegCycleWeights D a) {i t : V} (hit : i ≠ t) :
    IsGLB (Set.range fun j : {j : V // D.Adj i j} ↦
      (a i j.1 : WithTop ℝ) + shortestDistTo D a t j.1) (shortestDistTo D a t i) := by
  refine ⟨by rintro _ ⟨⟨j, hij⟩, rfl⟩; exact shortestDistTo_le_add hcyc hij, fun y hy ↦ ?_⟩
  by_cases hne : shortestDistTo D a t i = ⊤; · exact hne ▸ le_top
  obtain ⟨j, hij, hj⟩ := shortestDistTo_bellman_exists hcyc hit hne
  exact hj.symm ▸ hy ⟨⟨j, hij⟩, rfl⟩
end ShortestDistances

section SuboptimalityAndEpsCS
variable {V : Type*}

/-- Along any `IsAWPCRun`, destination price `p_t` stays equal to `p₀ t`. -/
theorem IsAWPCRun.price_target_eq {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq) (m : ℕ) :
    (seq m).price t = (p₀ t : WithTop ℝ) := by
  have st : ∀ {x y : AuctionIterate D s}, AWPCStep D a ε s t x y → y.price t = x.price t :=
    fun h ↦ by cases h <;> simp [Function.update_of_ne ‹_ ≠ t›.symm]
  rw [isAWPCRun_iff] at hrun; induction m with
  | zero => rw [hrun.1]
  | succ m ih => exact (hrun.2 m).elim (fun ⟨_, h⟩ ↦ h ▸ ih) fun h ↦ (st h).trans ih

/-- Along any `IsModAWPCRun`, destination price `p_t` stays equal to `p₀ t`. -/
theorem IsModAWPCRun.price_target_eq {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq) (m : ℕ) :
    (seq m).price t = (p₀ t : WithTop ℝ) := by
  have st : ∀ {x y : AuctionIterate D s}, ModAWPCStep D a ε s t x y → y.price t = x.price t :=
    fun h ↦ by cases h <;> simp [Function.update_of_ne ‹_ ≠ t›.symm]
  rw [isModAWPCRun_iff] at hrun; induction m with
  | zero => rw [hrun.1]
  | succ m ih => exact (hrun.2 m).elim (fun ⟨_, h⟩ ↦ h ▸ ih) fun h ↦ (st h).trans ih

/-- Total arc discrepancy `∑_{(i, j) ∈ w} r_{ij}` along a directed walk `w` (Eqs. (3.3)-(3.4)). -/
def walkDiscrepancy {D : Digraph V} (a : V → V → ℝ) (p : V → ℝ) :
    ∀ {u v : V}, ArrowWalk D.AdjHom u v → ℝ
  | _, _, .nil _ => 0
  | _, v, .cons (t := mid) q _ => walkDiscrepancy a p q + arcDiscrepancy a p mid v
@[simp, grind =] lemma walkDiscrepancy_nil {D : Digraph V} (a : V → V → ℝ) (p : V → ℝ) (u : V) :
    walkDiscrepancy a p (ArrowWalk.nil u : ArrowWalk D.AdjHom u u) = 0 := by
  unfold walkDiscrepancy; rfl
@[simp, grind =] lemma walkDiscrepancy_cons {D : Digraph V} (a : V → V → ℝ) (p : V → ℝ)
    {u mid v : V} (q : ArrowWalk D.AdjHom u mid) (e : D.AdjHom mid v) :
    walkDiscrepancy a p (q.cons e) = walkDiscrepancy a p q + arcDiscrepancy a p mid v := by
  conv_lhs => unfold walkDiscrepancy
@[simp, grind =] lemma walkDiscrepancy_comp {D : Digraph V} (a : V → V → ℝ) (p : V → ℝ)
    {u v w : V} (q₁ : ArrowWalk D.AdjHom u v) (q₂ : ArrowWalk D.AdjHom v w) :
    walkDiscrepancy a p (q₁.comp q₂) = walkDiscrepancy a p q₁ + walkDiscrepancy a p q₂ := by
  induction q₂ with | nil => simp | cons _ _ ih => simp [ih, add_assoc]
theorem walkDiscrepancy_nonneg {D : Digraph V} (a : V → V → ℝ) (p : V → ℝ) {u v : V}
    (w : ArrowWalk D.AdjHom u v) : 0 ≤ walkDiscrepancy a p w := by
  induction w with | nil => simp | @cons m _ _ _ ih =>
    rw [walkDiscrepancy_cons]; exact add_nonneg ih (arcDiscrepancy_nonneg _ _ m _)
private lemma wd_le_mul {D : Digraph V} (a : V → V → ℝ) (p : V → ℝ) {u v : V}
    (w : ArrowWalk D.AdjHom u v) {b : ℝ}
    (hb : ∀ {x y : V} (e : D.AdjHom x y), ⟨x, y, e⟩ ∈ w.arrows → arcDiscrepancy a p x y ≤ b) :
    walkDiscrepancy a p w ≤ (w.length : ℝ) * b := by
  induction w with | nil => simp | @cons m x q e ih =>
    have := ih fun e' he' ↦ hb e' (by simp [ArrowWalk.arrows_cons, he'])
    have := hb e (by simp [ArrowWalk.arrows_cons])
    simp only [walkDiscrepancy_cons, Quiver.Path.length_cons, Nat.cast_add, Nat.cast_one]
    linarith
private lemma nodup_len_le [Fintype V] {D : Digraph V} {s t : V} (w : ArrowWalk D.AdjHom s t)
    (hw : w.vertices.Nodup) : (w.length : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  have : (w.length : ℝ) + 1 ≤ Fintype.card V := by
    exact_mod_cast Quiver.Path.length_lt_card_of_nodup_vertices hw
  linarith

/-- If `TopClosed D p` and `p v ≠ ⊤`, every vertex on any walk `q : u → v` has finite price. -/
theorem topClosed_ne_top_of_walk {D : Digraph V} {p : V → WithTop ℝ} (htop : TopClosed D p)
    {u v : V} (q : ArrowWalk D.AdjHom u v) (hv : p v ≠ ⊤) : ∀ x ∈ q.vertices, p x ≠ ⊤ := by
  induction q with | nil => simpa using hv | @cons m y q₀ e ih =>
    have hm : p m ≠ ⊤ := fun h ↦ hv ((topClosed_iff D p).mp htop h e.down)
    intro x hx; simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx; exact hx.elim (fun h ↦ ih hm x h) (fun h ↦ h ▸ hv)

/-- Eq. (3.2) (`\pathineq`): under `ModDownhillPathProperty a p w`, `walkWeight a w ≤ p_s - p_t`. -/
theorem walkWeight_le_price_diff {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {s t : V} {w : ArrowWalk D.AdjHom s t} (hw : ModDownhillPathProperty a p w)
    {ps pt : ℝ} (hps : p s = (ps : WithTop ℝ)) (hpt : p t = (pt : WithTop ℝ)) :
    walkWeight a w ≤ ps - pt := by
  have h := hw.telescoping; rw [hps, hpt, ← WithTop.coe_add, WithTop.coe_le_coe] at h; linarith
theorem walkWeight_le_price_diff_of_downhill {D : Digraph V} {a : V → V → ℝ}
    {p : V → WithTop ℝ} {s t : V} {w : ArrowWalk D.AdjHom s t}
    (hw : DownhillPathProperty a p w) {ps pt : ℝ} (hps : p s = (ps : WithTop ℝ))
    (hpt : p t = (pt : WithTop ℝ)) : walkWeight a w ≤ ps - pt :=
  walkWeight_le_price_diff hw.to_modDownhill hps hpt

/-- Eq. (3.3) (`\suboptineq`): discrepancy suboptimality bound. -/
theorem suboptimality_discrepancy_bound {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    (pf : V → ℝ) {s t : V} {w wHat : ArrowWalk D.AdjHom s t}
    (hw : ModDownhillPathProperty a p w) (hp : ∀ x ∈ wHat.vertices, p x = (pf x : WithTop ℝ)) :
    walkWeight a w ≤ walkWeight a wHat + walkDiscrepancy a pf wHat := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  have hdiff : ∀ {u v : V} (r : ArrowWalk D.AdjHom u v),
      pf u - pf v ≤ walkWeight a r + walkDiscrepancy a pf r := fun r ↦ by
    induction r with | nil => simp | @cons m x _ _ ih =>
      have := sub_le_arcDiscrepancy a pf m x
      simp only [walkWeight_cons, walkDiscrepancy_cons]; linarith
  exact (walkWeight_le_price_diff hw (hp s (Quiver.Path.start_mem_vertices wHat))
    (hp t (Quiver.Path.end_mem_vertices wHat))).trans (hdiff wHat)

/-- Eq. (3.5) (`\suboptineqtwo`): simple-path discrepancy bound. -/
theorem suboptimality_simple_path_bound [Fintype V] {D : Digraph V} {a : V → V → ℝ}
    {p : V → WithTop ℝ} (pf : V → ℝ) {s t : V} {w wHat : ArrowWalk D.AdjHom s t}
    (hw : ModDownhillPathProperty a p w) (hwHat : wHat.IsPath)
    (hp : ∀ x ∈ wHat.vertices, p x = (pf x : WithTop ℝ))
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ ⦃i j : V⦄, D.Adj i j → arcDiscrepancy a pf i j ≤ b) :
    walkWeight a w ≤ walkWeight a wHat + ((Fintype.card V : ℝ) - 1) * b := by
  have := suboptimality_discrepancy_bound pf hw hp
  have := wd_le_mul a pf wHat (b := b) fun e _ ↦ hb e.down
  have := nodup_len_le wHat ((ArrowWalk.isPath_def wHat).mp hwHat); nlinarith

/-- Under `EpsCS a ε p w`, `TopClosed D p`, `p t ≠ ⊤`, `0 ≤ ε`, and `NonnegCycleWeights D a`,
any walk `wHat` satisfies the `(card V - 1) * ε` bound (Sec. 3.3, L452-455). -/
theorem EpsCS.suboptimality_bound [Fintype V] {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {p : V → WithTop ℝ} (htop : TopClosed D p) {s t : V}
    {w : ArrowWalk D.AdjHom s t} (hcs : EpsCS a ε p w) (hpt : p t ≠ ⊤)
    (hcyc : NonnegCycleWeights D a) (wHat : ArrowWalk D.AdjHom s t) :
    walkWeight a w ≤ walkWeight a wHat + ((Fintype.card V : ℝ) - 1) * ε := by
  let _ : Quiver V := ⟨D.AdjHom⟩; rw [epsCS_iff] at hcs
  obtain ⟨w', hw'_nd, _, hw'_wt⟩ := (nnc_cons hcyc).exists_nodup_vertices_addWeight_le wHat
  have : walkWeight a w' ≤ walkWeight a wHat := by simpa [walkWeight_eq_addWeight] using hw'_wt
  classical
  let pf : V → ℝ := fun x ↦ if hx : p x = ⊤ then 0 else (p x).untop hx
  have hp_eq : ∀ x ∈ w'.vertices, p x = (pf x : WithTop ℝ) := fun x hx ↦ by
    simp only [pf, topClosed_ne_top_of_walk htop w' hpt x hx, ↓reduceDIte, WithTop.coe_untop]
  have := wd_le_mul a pf w' fun {x y} e he ↦ by
    obtain ⟨_, w₂, hw_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
    have hy : y ∈ w'.vertices := by
      rw [hw_eq]; simp [Quiver.Path.vertices_comp, Quiver.Path.start_mem_vertices]
    have harc := hcs.1 x y e.down
    rw [hp_eq x (ArrowWalk.source_mem_vertices_of_mem_arrows w' he), hp_eq y hy,
      ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at harc
    rw [arcDiscrepancy_apply]; exact max_le hε (by linarith)
  have := nodup_len_le w' hw'_nd; have := suboptimality_discrepancy_bound pf hcs.2 hp_eq; nlinarith

/-- Terminating `IsModAWPCRun` yields a simple walk within `(card V - 1) * ε` of optimal. -/
theorem modAWPC_eps_optimal_of_term [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {a : V → V → ℝ} (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V}
    {p₀ : V → ℝ} (hp₀ : ∀ i j : V, D.Adj i j → p₀ i ≤ a i j + p₀ j + ε)
    {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq) {m : ℕ}
    (hm : (seq m).term = t) : (seq m).walk.IsPath ∧ ∀ wHat : ArrowWalk D.AdjHom s t,
      walkWeight a (seq m).walk ≤ walkWeight a wHat + ((Fintype.card V : ℝ) - 1) * ε := by
  obtain ⟨hcs, hpath, htop⟩ := hrun.invariant hloop hcyc hε hp₀ m
  have hpt : (seq m).price t ≠ ⊤ := by rw [hrun.price_target_eq m]; exact WithTop.coe_ne_top
  refine ⟨hpath, fun wHat ↦ ?_⟩
  have h : ∀ {u} (w : ArrowWalk D.AdjHom s u), u = t → EpsCS a ε (seq m).price w →
      walkWeight a w ≤ walkWeight a wHat + ((Fintype.card V : ℝ) - 1) * ε := by
    rintro _ w rfl hc; exact hc.suboptimality_bound hε htop hpt hcyc wHat
  exact h (seq m).walk hm hcs

/-- When `(card V - 1) * ε` is strictly below the optimality gap, `IsModAWPCRun` is exact. -/
theorem modAWPC_optimal_of_small_eps [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {a : V → V → ℝ} (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 ≤ ε) {s t : V}
    {p₀ : V → ℝ} (hp₀ : ∀ i j : V, D.Adj i j → p₀ i ≤ a i j + p₀ j + ε)
    {seq : ℕ → AuctionIterate D s} (hrun : IsModAWPCRun a ε s t p₀ seq) {m : ℕ}
    (hm : (seq m).term = t) (wStar : ArrowWalk D.AdjHom s t)
    (hmin : ∀ w : ArrowWalk D.AdjHom s t, walkWeight a wStar ≤ walkWeight a w)
    (hgap : ∀ w : ArrowWalk D.AdjHom s t, w.IsPath → walkWeight a wStar < walkWeight a w →
      ((Fintype.card V : ℝ) - 1) * ε < walkWeight a w - walkWeight a wStar) :
    ∀ w : ArrowWalk D.AdjHom s t, walkWeight a (seq m).walk ≤ walkWeight a w := by
  obtain ⟨hpath, hbound⟩ := modAWPC_eps_optimal_of_term hloop hcyc hε hp₀ hrun hm
  have hle : ∀ {u} (w : ArrowWalk D.AdjHom s u), u = t → w.IsPath →
      (∀ wHat : ArrowWalk D.AdjHom s t,
        walkWeight a w ≤ walkWeight a wHat + ((Fintype.card V : ℝ) - 1) * ε) →
      walkWeight a w ≤ walkWeight a wStar := by
    rintro _ w rfl hp hb; by_contra hlt; push Not at hlt; linarith [hgap w hp hlt, hb wStar]
  exact fun w ↦ (hle (seq m).walk hm hpath hbound).trans (hmin w)
end SuboptimalityAndEpsCS

section Sec32ErratumAndRepairProof
variable {V : Type*}

private def eG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
private def eW (u v : Fin 4) : ℝ := if u = 1 ∧ v = 3 then 1 else 0
private def eP (v : Fin 4) : ℝ := if v = 3 then 0 else 1
private def e01 : eG.AdjHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
private def e12 : eG.AdjHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private def e21 : eG.AdjHom 2 1 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
private def e13 : eG.AdjHom 1 3 := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
private lemma eCyc : NonnegCycleWeights eG eW := by
  let _ : Quiver (Fin 4) := ⟨eG.AdjHom⟩
  exact (nonnegCycleWeights_iff_isConservativeWeight eG eW).mpr
    (Quiver.isConservativeWeight_of_nonneg fun _ _ _ ↦ by
      rw [arcWeight_apply]; dsimp [eW]; split_ifs <;> linarith)
private lemma eW0 {x y : Fin 4} (r : ArrowWalk eG.AdjHom x y) (h3 : 3 ∉ r.vertices) :
    walkWeight eW r = 0 := by
  induction r with | nil => simp | @cons m _ q _ ih =>
    simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, not_or] at h3
    rw [walkWeight_cons, ih h3.1, zero_add]; dsimp [eW]; simp [Ne.symm h3.2]
private lemma ePred3 {m : Fin 4} (e : eG.AdjHom m 3) : m = 1 := by
  rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ <;> first | exact rfl | cases h
private lemma eP_eq (v : Fin 4) : (eP v : WithTop ℝ) = shortestDistTo eG eW 3 v := by
  let _ : Quiver (Fin 4) := ⟨eG.AdjHom⟩
  have hn : ∀ {x y : Fin 4} (q : ArrowWalk eG.AdjHom x y), 0 ≤ walkWeight eW q := fun q ↦ by
    induction q with | nil => simp | cons _ _ ih =>
      rw [walkWeight_cons]; exact add_nonneg ih (by dsimp [eW]; split_ifs <;> linarith)
  have hge : ∀ {u : Fin 4}, u ≠ 3 → ∀ w : ArrowWalk eG.AdjHom u 3, 1 ≤ walkWeight eW w := by
    rintro u hu (_ | ⟨q, e⟩); · exact (hu rfl).elim
    obtain rfl := ePred3 e; have := hn q
    rw [walkWeight_cons, show eW 1 3 = 1 from rfl]; linarith
  have h3 (u : Fin 4) (hu : u ≠ 3) (w0 : ArrowWalk eG.AdjHom u 3) (hw0 : walkWeight eW w0 = 1) :
      (eP u : WithTop ℝ) = shortestDistTo eG eW 3 u := Eq.symm (Quiver.shortestPathDist_eq_of_isGLB
    (IsLeast.isGLB ⟨⟨w0, by dsimp; rw [← walkWeight_eq_addWeight, hw0]; simp [eP, hu]⟩, by
      rintro _ ⟨w, rfl⟩; dsimp; rw [← walkWeight_eq_addWeight]
      exact WithTop.coe_le_coe.mpr (by simpa [eP, hu] using hge hu w)⟩))
  fin_cases v <;> first
    | exact h3 0 (by decide) (((ArrowWalk.nil 0).cons e01).cons e13) (by simp [eW])
    | exact h3 1 (by decide) ((ArrowWalk.nil 1).cons e13) (by simp [eW])
    | exact h3 2 (by decide) (((ArrowWalk.nil 2).cons e21).cons e13) (by simp [eW])
    | simp [eP, shortestDistTo_self eCyc]

/-- **Section 3.2 (L415-416) Erratum & Counterexample**: on a 4-vertex loopless digraph with
`p₀ = d^*` and any `ε > 0`, (1) every terminating `IsAWPCRun` yields `walkWeight + ε ≤ p_s - p_t`,
and (2) some valid `IsAWPCRun` executes a contraction before terminating at `t`. -/
theorem sec32_zeroCycle_and_priceDiff_erratum {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Digraph (Fin 4)) (a : Fin 4 → Fin 4 → ℝ) (p₀ : Fin 4 → ℝ),
      D.IsLoopless ∧ NonnegCycleWeights D a ∧ Nonempty (ArrowWalk D.AdjHom 0 3) ∧
      (∀ v : Fin 4, (p₀ v : WithTop ℝ) = shortestDistTo D a 3 v) ∧
      (∀ (seq : ℕ → AuctionIterate D 0) (m : ℕ), IsAWPCRun a ε 0 3 p₀ seq → (seq m).term = 3 →
        ∀ (ps pt : ℝ), (seq m).price 0 = (ps : WithTop ℝ) → (seq m).price 3 = (pt : WithTop ℝ) →
        walkWeight a (seq m).walk + ε ≤ ps - pt) ∧
      (∃ seq : ℕ → AuctionIterate D 0, IsAWPCRun a ε 0 3 p₀ seq ∧
        (seq 3).walk.length < (seq 2).walk.length ∧ (seq 4).term = 3) := by
  have hloop : eG.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [eG] at hv
  have hadj0 : ∀ k, eG.Adj 0 k → k = 1 := fun k hk ↦ by fin_cases k <;> simp [eG] at hk ⊢
  have hadj2 : ∀ k, eG.Adj 2 k → k = 1 := fun k hk ↦ by fin_cases k <;> simp [eG] at hk ⊢
  have hadj1 : ∀ k, eG.Adj 1 k → k = 2 ∨ k = 3 := fun k hk ↦ by fin_cases k <;> simp [eG] at hk ⊢
  have hw01 : eW 0 1 = 0 := rfl; have hw12 : eW 1 2 = 0 := rfl; have hw21 : eW 2 1 = 0 := rfl
  have hw13 : eW 1 3 = 1 := rfl; have hi0 : eP 0 = 1 := rfl; have hi1 : eP 1 = 1 := rfl
  have hi2 : eP 2 = 1 := rfl; have hi3 : eP 3 = 0 := rfl
  refine ⟨eG, eW, eP, hloop, eCyc, ⟨((ArrowWalk.nil 0).cons e01).cons e13⟩, eP_eq, ?_, ?_⟩
  · intro seq m hrun hmterm ps pt hps hpt
    have hrun' := (isAWPCRun_iff eW ε 0 3 eP seq).mp hrun
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hrun'.1] at hmterm
    have hp1 : ((1 + ε : ℝ) : WithTop ℝ) ≤ (seq 1).price 0 := by
      have hst := (hrun'.2 0).resolve_left fun ⟨ht, _⟩ ↦ by rw [hrun'.1] at ht; cases ht
      rw [hrun'.1] at hst; generalize hres : seq (0 + 1) = it1 at hst; cases hst with
      | deadendOrigin _ _ hs => exact absurd e01.down (hs 1)
      | extendOrigin _ _ hj _ =>
        rcases hadj0 _ ((isMinSucc_iff _ _ _ _ _).mp hj).1 with rfl
        rw [AuctionIterate.mkWalk_price, Function.update_self]
        exact le_max_of_le_right
          (by dsimp only; rw [hw01, hi1, WithTop.coe_zero, zero_add, ← WithTop.coe_add])
    have hps_ge : 1 + ε ≤ ps := WithTop.coe_le_coe.mp (hps ▸ hp1.trans
      (hrun.price_mono_of_le hloop eCyc hε.le (Nat.succ_le_of_lt hm0) 0))
    have hpt0 : pt = 0 :=
      WithTop.coe_inj.mp (by simpa [hi3] using hpt.symm.trans (hrun.price_target_eq m))
    have hw1 : ∀ {u} (w : ArrowWalk eG.AdjHom 0 u), u = 3 → w.IsPath → walkWeight eW w = 1 := by
      rintro _ w rfl hw; cases w with | @cons _ _ q e =>
        obtain rfl := ePred3 e
        simp [walkWeight_cons, eW0 q hw.target_notMem_vertices_of_cons, hw13]
    linarith [hw1 (seq m).walk hmterm
      ((awpcInvariant_iff _ _).mp (hrun.invariant hloop eCyc hε.le m)).2.1]
  · let p0 : Fin 4 → WithTop ℝ := fun v ↦ (eP v : WithTop ℝ)
    let p1 := Function.update p0 0 (max (p0 0) ((eW 0 1 : WithTop ℝ) + p0 1 + (ε : WithTop ℝ)))
    let p2 := Function.update p1 1 (p1 0 + ((-eW 0 1 : ℝ) : WithTop ℝ))
    let p3 := Function.update p2 2 ((eW 2 1 : WithTop ℝ) + p2 1 + (ε : WithTop ℝ))
    let p4 := Function.update p3 1 (p3 0 + ((-eW 0 1 : ℝ) : WithTop ℝ))
    let w1 := (ArrowWalk.nil 0).cons e01
    let errSeq : ℕ → AuctionIterate eG 0
      | 0 => .init eG 0 eP | 1 => .mkWalk w1 p1 | 2 => .mkWalk (w1.cons e12) p2
      | 3 => .mkWalk w1 p3 | _ + 4 => .mkWalk (w1.cons e13) p4
    have h10 : p1 0 = ((1 + ε : ℝ) : WithTop ℝ) := by
      simp only [p1, Function.update_self, p0, hw01, hi0, hi1, WithTop.coe_zero, zero_add]
      rw [← WithTop.coe_add]; exact max_eq_right (WithTop.coe_le_coe.mpr (by linarith))
    obtain ⟨h12, h13, h21, h30, h33⟩ : p1 2 = ((1 : ℝ) : WithTop ℝ) ∧
        p1 3 = ((0 : ℝ) : WithTop ℝ) ∧ p2 1 = ((1 + ε : ℝ) : WithTop ℝ) ∧
        p3 0 = ((1 + ε : ℝ) : WithTop ℝ) ∧ p3 3 = ((0 : ℝ) : WithTop ℝ) :=
      ⟨by simp [p1, p0, hi2], by simp [p1, p0, hi3], by simp [p2, h10, hw01],
       by simp [p3, p2, h10], by simp [p3, p2, p1, p0, hi3]⟩
    have h32 : p3 2 = ((1 + 2 * ε : ℝ) : WithTop ℝ) := by
      simp only [p3, Function.update_self, hw21, h21, WithTop.coe_zero, zero_add,
        ← WithTop.coe_add, WithTop.coe_inj]; ring
    refine ⟨errSeq, (isAWPCRun_iff _ _ _ _ _ errSeq).mpr ⟨rfl, fun m ↦ ?_⟩,
      by simp [errSeq, w1], rfl⟩
    rcases m with _ | _ | _ | _ | k
    · exact Or.inr (.extendOrigin p0 (by decide) ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨e01.down, fun k hk ↦ by rcases hadj0 k hk with rfl; exact le_rfl⟩) e01)
    · refine Or.inr (.extend p1 (.nil 0) e01 (by decide) ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨e12.down, fun k hk ↦ (hadj1 k hk).elim (fun h ↦ h ▸ le_rfl) fun h ↦ by
          rw [h, h12, h13, hw12, hw13, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
          linarith⟩) e12 ?_)
      rw [h10, h12, hw01, hw12, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]; linarith
    · exact Or.inr (.contract p2 w1 e12 (by decide) ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨e21.down, fun k hk ↦ by rcases hadj2 k hk with rfl; exact le_rfl⟩)
        (by simp [h21, hw12, hw21]))
    · refine Or.inr (.extend p3 (.nil 0) e01 (by decide) ((isMinSucc_iff _ _ _ _ _).mpr
        ⟨e13.down, fun k hk ↦ (hadj1 k hk).elim (fun h ↦ by
          rw [h, h32, h33, hw12, hw13, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
          linarith) fun h ↦ h ▸ le_rfl⟩) e13 ?_)
      rw [h30, h33, hw01, hw13, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]; linarith
    · exact Or.inl ⟨rfl, rfl⟩

private lemma nnc_of_pos {D : Digraph V} {a : V → V → ℝ}
    (hpos : ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 < c.length → 0 < walkWeight a c) :
    NonnegCycleWeights D a := (nonnegCycleWeights_iff D a).mpr fun u c ↦ by
  let _ : Quiver V := ⟨D.AdjHom⟩
  cases c with | nil => simp | cons q e => exact (hpos u (q.cons e) (by simp)).le
private lemma allLevel_ne_top {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {s v : V} {w : ArrowWalk D.AdjHom s v} (hw : AllLevel a p w) (hs : p s ≠ ⊤) :
    ∀ x ∈ w.vertices, p x ≠ ⊤ := fun x hx hpx ↦ by
  let _ : Quiver V := ⟨D.AdjHom⟩
  obtain ⟨_, _, h⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices w hx
  have htel := ((h ▸ hw).of_comp_left).telescoping; rw [hpx, add_top] at htel; exact hs htel
private lemma pc_lt {D : Digraph V} {a : V → V → ℝ}
    (hpos : ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 < c.length → 0 < walkWeight a c)
    {s n t y : V} {w : ArrowWalk D.AdjHom s n} (hall : AllLevel a (shortestDistTo D a t) w)
    (hs : shortestDistTo D a t s ≠ ⊤) (hny : D.Adj n y) (hy : y ∈ w.vertices) :
    shortestDistTo D a t n < (a n y : WithTop ℝ) + shortestDistTo D a t y := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  obtain ⟨_, w₂, hw_eq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices w hy
  have hcyc := hpos y (w₂.cons ⟨hny⟩) (by simp); rw [walkWeight_cons] at hcyc
  have htel := ((hw_eq ▸ hall).of_comp_right).telescoping
  obtain ⟨dy, hdy⟩ := WithTop.ne_top_iff_exists.mp (allLevel_ne_top hall hs y hy)
  obtain ⟨dn, hdn⟩ := WithTop.ne_top_iff_exists.mp
    (allLevel_ne_top hall hs n (Quiver.Path.end_mem_vertices w))
  rw [← hdy, ← hdn, ← WithTop.coe_add, WithTop.coe_inj] at htel
  rw [← hdy, ← hdn, ← WithTop.coe_add, WithTop.coe_lt_coe]; linarith
private lemma pc_off [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hpos : ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 < c.length → 0 < walkWeight a c)
    {ε : ℝ} (hε : 0 < ε) {s t n j : V} {p : V → WithTop ℝ} {p₀ : V → ℝ}
    {w : ArrowWalk D.AdjHom s n} (hall : AllLevel a (shortestDistTo D a t) w)
    (hs : shortestDistTo D a t s ≠ ⊤) (hnt : n ≠ t)
    (hp₀ : ∀ v : V, Nonempty (ArrowWalk D.AdjHom s v) → (p₀ v : WithTop ℝ) = shortestDistTo D a t v)
    (hp_in : ∀ x ∈ w.vertices, x ≠ n → p x = shortestDistTo D a t x + (ε : WithTop ℝ))
    (hp_out : ∀ x, x ∉ w.vertices → p x = (p₀ x : WithTop ℝ)) (hj : IsMinSucc D a p n j) :
    j ∉ w.vertices ∧ (a n j : WithTop ℝ) + shortestDistTo D a t j = shortestDistTo D a t n := by
  let _ : Quiver V := ⟨D.AdjHom⟩; rw [isMinSucc_iff] at hj; have hcyc := nnc_of_pos hpos
  obtain ⟨k, hnk, hk_eq⟩ := shortestDistTo_bellman_exists hcyc hnt
    (allLevel_ne_top hall hs n (Quiver.Path.end_mem_vertices w))
  have hk_out : k ∉ w.vertices := fun hkw ↦ lt_irrefl _ (hk_eq ▸ pc_lt hpos hall hs hnk hkw)
  have hj_le : (a n j : WithTop ℝ) + p j ≤ shortestDistTo D a t n :=
    (hj.2 k hnk).trans (by rw [hp_out k hk_out, hp₀ k ⟨w.cons ⟨hnk⟩⟩, ← hk_eq])
  have hj_out : j ∉ w.vertices := fun hjw ↦ by
    obtain ⟨dj, hdj⟩ := WithTop.ne_top_iff_exists.mp (allLevel_ne_top hall hs j hjw)
    have hle : shortestDistTo D a t j ≤ shortestDistTo D a t j + (ε : WithTop ℝ) := by
      rw [← hdj, ← WithTop.coe_add, WithTop.coe_le_coe]; linarith
    exact not_lt_of_ge ((add_le_add le_rfl (hle.trans_eq
      (hp_in j hjw (hloop.ne_of_adj hj.1).symm).symm)).trans hj_le) (pc_lt hpos hall hs hj.1 hjw)
  rw [hp_out j hj_out, hp₀ j ⟨w.cons ⟨hj.1⟩⟩] at hj_le
  exact ⟨hj_out, le_antisymm hj_le (shortestDistTo_le_add hcyc hj.1)⟩
private def InitP {V : Type*} {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) (it : AuctionIterate D s) (m : ℕ) : Prop :=
  it.walk.length = m ∧ AllLevel a (shortestDistTo D a t) it.walk ∧
    it.price it.term = shortestDistTo D a t it.term ∧
    (∀ x ∈ it.walk.vertices, x ≠ it.term → it.price x = shortestDistTo D a t x + (ε : WithTop ℝ)) ∧
    (∀ x, x ∉ it.walk.vertices → it.price x = (p₀ x : WithTop ℝ))
private lemma initP_ext [DecidableEq V] {D : Digraph V} (hloop : D.IsLoopless)
    {a : V → V → ℝ} {ε : ℝ} {s t n j : V} {p₀ : V → ℝ} {p : V → WithTop ℝ}
    {w : ArrowWalk D.AdjHom s n} (e' : D.AdjHom n j) {m : ℕ} {val : WithTop ℝ}
    (hP : InitP a ε s t p₀ (AuctionIterate.mkWalk w p) m) (hj_out : j ∉ w.vertices)
    (hj_eq : (a n j : WithTop ℝ) + shortestDistTo D a t j = shortestDistTo D a t n)
    (hp₀j : (p₀ j : WithTop ℝ) = shortestDistTo D a t j)
    (hval : val = shortestDistTo D a t n + (ε : WithTop ℝ)) :
    InitP a ε s t p₀ (AuctionIterate.mkWalk (w.cons e') (Function.update p n val)) (m + 1) ∧
      (w.cons e').length = w.length + 1 := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  dsimp only [InitP, AuctionIterate.mkWalk_walk, AuctionIterate.mkWalk_term,
    AuctionIterate.mkWalk_price] at hP ⊢; rcases hP with ⟨hlen, hall, -, hp_in, hp_out⟩
  have hmem : ∀ x, x ∈ (w.cons e').vertices ↔ x ∈ w.vertices ∨ x = j := fun x ↦ by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
  refine ⟨⟨by simp [hlen], (allLevel_cons _ _ _ _).mpr ⟨hall, by simp [isLevel_iff, hj_eq]⟩,
    by rw [Function.update_of_ne (hloop.ne_of_adj e'.down).symm, hp_out j hj_out, hp₀j],
    fun x hx hxj ↦ ((hmem x).mp hx).elim (fun hxw ↦ by
      by_cases hxn : x = n; · subst hxn; rw [Function.update_self, hval]
      rw [Function.update_of_ne hxn]; exact hp_in x hxw hxn) (fun h ↦ absurd h hxj),
    fun x hx ↦ by
      have hx1 : x ∉ w.vertices := fun h ↦ hx ((hmem x).mpr (Or.inl h))
      rw [Function.update_of_ne fun h : x = n ↦ hx1 (h ▸ Quiver.Path.end_mem_vertices w)]
      exact hp_out x hx1⟩, by simp⟩
private lemma pc_step [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ}
    (hpos : ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 < c.length → 0 < walkWeight a c)
    {ε : ℝ} (hε : 0 < ε) {s t : V} {p₀ : V → ℝ}
    (hp₀ : ∀ v : V, Nonempty (ArrowWalk D.AdjHom s v) → (p₀ v : WithTop ℝ) = shortestDistTo D a t v)
    (hs : shortestDistTo D a t s ≠ ⊤) {it it' : AuctionIterate D s} {m : ℕ}
    (hP : InitP a ε s t p₀ it m) (hne : it.term ≠ t) (hstep : AWPCStep D a ε s t it it') :
    InitP a ε s t p₀ it' (m + 1) ∧ it'.walk.length = it.walk.length + 1 := by
  let _ : Quiver V := ⟨D.AdjHom⟩; have ⟨_, hall, hterm_p, hp_in, hp_out⟩ := hP
  cases hstep with
  | @extendOrigin p _ j hj e _ =>
    simp only [AuctionIterate.mkWalk_walk, AuctionIterate.mkWalk_term] at *
    obtain ⟨hj_out, hj_eq⟩ := pc_off hloop hpos hε hall hs hne hp₀ hp_in hp_out hj
    obtain ⟨ds, hds⟩ := WithTop.ne_top_iff_exists.mp hs
    refine initP_ext hloop e hP hj_out hj_eq (hp₀ j ⟨(ArrowWalk.nil s).cons e⟩) ?_
    rw [hterm_p, hp_out j hj_out, hp₀ j ⟨(ArrowWalk.nil s).cons e⟩, hj_eq, ← hds, ← WithTop.coe_add]
    exact max_eq_right (WithTop.coe_le_coe.mpr (by linarith))
  | @deadendOrigin _ _ hsink _ | @deadendContract _ _ _ _ _ _ hsink _ =>
    obtain ⟨k, hnk, -⟩ := shortestDistTo_bellman_exists (nnc_of_pos hpos) hne
      (allLevel_ne_top hall hs _ (Quiver.Path.end_mem_vertices _))
    exact absurd hnk (hsink _)
  | @contract p u n j q e _ hj hcond _ =>
    simp only [AuctionIterate.mkWalk_walk, AuctionIterate.mkWalk_term] at *
    obtain ⟨hj_out, hj_eq⟩ := pc_off hloop hpos hε hall hs hne hp₀ hp_in hp_out hj
    have hup := ((isLevel_iff _ _ _ _).mp ((allLevel_cons _ _ _ _).mp hall).2).symm
    have hu : u ∈ (q.cons e).vertices := by simp [Quiver.Path.end_mem_vertices]
    obtain ⟨du, hdu⟩ := WithTop.ne_top_iff_exists.mp (allLevel_ne_top hall hs u hu)
    rw [hp_in u hu (hloop.ne_of_adj e.down), hp_out j hj_out,
      hp₀ j ⟨(q.cons e).cons ⟨((isMinSucc_iff _ _ _ _ _).mp hj).1⟩⟩,
      add_assoc, hj_eq, hup, ← hdu, ← WithTop.coe_add, WithTop.coe_le_coe] at hcond; linarith
  | @extend p u n j q e _ hj e' _ _ =>
    simp only [AuctionIterate.mkWalk_walk, AuctionIterate.mkWalk_term] at *
    obtain ⟨hj_out, hj_eq⟩ := pc_off hloop hpos hε hall hs hne hp₀ hp_in hp_out hj
    have hup := ((isLevel_iff _ _ _ _).mp ((allLevel_cons _ _ _ _).mp hall).2).symm
    obtain ⟨dn, hdn⟩ := WithTop.ne_top_iff_exists.mp
      (allLevel_ne_top hall hs n (Quiver.Path.end_mem_vertices (q.cons e)))
    refine initP_ext hloop e' hP hj_out hj_eq (hp₀ j ⟨(q.cons e).cons e'⟩) ?_
    rw [hp_in u (by simp [Quiver.Path.end_mem_vertices]) (hloop.ne_of_adj e.down), ← hup, ← hdn,
      ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring

/-- **Sharp repair of Section 3.2 (L415-416)**: under strictly positive cycle weights, `s ≠ t`,
`t` reachable from `s`, `ε > 0`, and `p₀ = d^*` on `s`-reachable vertices, EVERY `IsAWPCRun`
terminates in `0 < m < Fintype.card V` pure extensions with a shortest path and `p_s = L_P + ε`. -/
theorem awpc_init_shortestDist_posCycles [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {a : V → V → ℝ}
    (hpos : ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 < c.length → 0 < walkWeight a c)
    {ε : ℝ} (hε : 0 < ε) {s t : V} (hst : s ≠ t)
    (hreach : Nonempty (ArrowWalk D.AdjHom s t)) {p₀ : V → ℝ}
    (hp₀ : ∀ v : V, Nonempty (ArrowWalk D.AdjHom s v) → (p₀ v : WithTop ℝ) = shortestDistTo D a t v)
    {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq) :
    ∃ m : ℕ, 0 < m ∧ m < Fintype.card V ∧ (seq m).term = t ∧
      (∀ r < m, (seq r).term ≠ t ∧ (seq (r + 1)).walk.length = (seq r).walk.length + 1) ∧
      (walkWeight a (seq m).walk : WithTop ℝ) = shortestDistTo D a t s ∧
      (seq m).price s = ((walkWeight a (seq m).walk + ε : ℝ) : WithTop ℝ) ∧
      (seq m).price t = 0 := by
  classical
  let _ : Quiver V := ⟨D.AdjHom⟩; have hrun' := (isAWPCRun_iff a ε s t p₀ seq).mp hrun
  have hcyc := nnc_of_pos hpos
  have hs_ne : shortestDistTo D a t s ≠ ⊤ := (shortestDistTo_ne_top_iff hcyc).mpr hreach
  have hP0 : InitP a ε s t p₀ (seq 0) 0 := by
    rw [hrun'.1]; refine ⟨rfl, by simp, hp₀ s ⟨.nil s⟩, fun x hx hxs ↦ ?_, fun _ _ ↦ rfl⟩
    simp only [AuctionIterate.init_walk, AuctionIterate.init_term, ArrowWalk.vertices_nil,
      List.mem_singleton] at hx; exact absurd hx hxs
  have hstepP : ∀ m, InitP a ε s t p₀ (seq m) m → (seq m).term ≠ t →
      InitP a ε s t p₀ (seq (m + 1)) (m + 1) ∧
      (seq (m + 1)).walk.length = (seq m).walk.length + 1 := fun m hmP hmne ↦
    pc_step hloop hpos hε hp₀ hs_ne hmP hmne ((hrun'.2 m).resolve_left fun ⟨ht, _⟩ ↦ hmne ht)
  have hcard : ∀ k : ℕ, (seq k).walk.length < Fintype.card V := fun k ↦
    Quiver.Path.length_lt_card_of_nodup_vertices ((ArrowWalk.isPath_def _).mp
      ((awpcInvariant_iff _ _).mp (hrun.invariant hloop hcyc hε.le k)).2.1)
  have hP_of : ∀ k, (∀ r < k, (seq r).term ≠ t) → InitP a ε s t p₀ (seq k) k := fun k hk ↦ by
    induction k with | zero => exact hP0 | succ k ih =>
      exact (hstepP k (ih fun r hr ↦ hk r (Nat.lt_succ_of_lt hr)) (hk k (Nat.lt_succ_self k))).1
  have hex : ∃ m : ℕ, (seq m).term = t := by
    by_contra hno; push Not at hno
    have := (hP_of (Fintype.card V) fun r _ ↦ hno r).1; have := hcard (Fintype.card V); omega
  let m := Nat.find hex; have hm_term : (seq m).term = t := Nat.find_spec hex
  have hm_lt : ∀ r < m, (seq r).term ≠ t := fun r hr ↦ Nat.find_min hex hr
  have hm_P : InitP a ε s t p₀ (seq m) m := hP_of m hm_lt
  have htel : (walkWeight a (seq m).walk : WithTop ℝ) = shortestDistTo D a t s := by
    have h : ∀ {u} (w : ArrowWalk D.AdjHom s u), u = t → AllLevel a (shortestDistTo D a t) w →
        (walkWeight a w : WithTop ℝ) = shortestDistTo D a t s := by
      rintro _ w rfl hall; simpa [shortestDistTo_self hcyc] using hall.telescoping.symm
    exact h (seq m).walk hm_term hm_P.2.1
  have hp_s : (seq m).price s = ((walkWeight a (seq m).walk + ε : ℝ) : WithTop ℝ) := by
    rw [hm_P.2.2.2.1 s (Quiver.Path.start_mem_vertices _) (hm_term.symm ▸ hst),
      WithTop.coe_add, htel]
  have hp_t : (seq m).price t = 0 := by
    simpa [hm_term, shortestDistTo_self hcyc] using hm_P.2.2.1
  refine ⟨m, Nat.pos_of_ne_zero fun h0 ↦ hst (by simpa [h0, hrun'.1] using hm_term),
    by have := hm_P.1; have := hcard m; omega, hm_term, fun r hr ↦ ⟨hm_lt r hr,
    (hstepP r (hP_of r fun k hk ↦ hm_lt k (hk.trans hr)) (hm_lt r hr)).2⟩, htel, hp_s, hp_t⟩
end Sec32ErratumAndRepairProof

section DAGScaling
variable {V : Type*}

private noncomputable def dagRelax [Fintype V] (D : Digraph V) (a : V → V → ℝ) (ε' : ℝ)
    (base : V → ℝ) (cond : V → V → Prop) (σ : V ≃ Fin (Fintype.card V)) : V → ℝ := by
  classical
  exact WellFounded.fix (InvImage.wf (fun v : V ↦ (σ v).1) Nat.lt_wfRel.wf) fun v rec ↦
    let P := Finset.univ.filter fun u ↦ D.Adj u v ∧ cond u v
    if h : P.Nonempty then max (base v) (P.sup' h fun u ↦
      if hu : (σ u).1 < (σ v).1 then rec u hu - a u v - ε' else base v) else base v
private lemma dagRelax_eq [Fintype V] {D : Digraph V} {a : V → V → ℝ} {ε' : ℝ} {base : V → ℝ}
    {cond : V → V → Prop} {σ : V ≃ Fin (Fintype.card V)} (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (v : V) : (base v ≤ dagRelax D a ε' base cond σ v) ∧ (∀ u, D.Adj u v → cond u v →
      dagRelax D a ε' base cond σ u - a u v - ε' ≤ dagRelax D a ε' base cond σ v) ∧
    (∀ q, base v ≤ q → (∀ u, D.Adj u v → cond u v →
      dagRelax D a ε' base cond σ u - a u v - ε' ≤ q) → dagRelax D a ε' base cond σ v ≤ q) := by
  classical
  have hfix : dagRelax D a ε' base cond σ v =
      let P := Finset.univ.filter fun u ↦ D.Adj u v ∧ cond u v
      if h : P.Nonempty then max (base v) (P.sup' h fun u ↦
        if _ : (σ u).1 < (σ v).1 then dagRelax D a ε' base cond σ u - a u v - ε' else base v)
      else base v := by rw [dagRelax, WellFounded.fix_eq]
  rw [hfix]; dsimp only; split_ifs with hne
  · refine ⟨le_max_left _ _, fun u huv hc ↦ le_max_of_le_right ?_, fun q hq hp ↦
      max_le hq (Finset.sup'_le _ _ fun u hu ↦ ?_)⟩
    · have hmem : u ∈ Finset.univ.filter fun x ↦ D.Adj x v ∧ cond x v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, hc⟩
      have hsup := Finset.le_sup' (f := fun u ↦ if _ : (σ u).1 < (σ v).1 then
        dagRelax D a ε' base cond σ u - a u v - ε' else base v) hmem
      split_ifs at hsup with hlt <;>
        (first | exact hsup | exact absurd (Fin.lt_def.mp (hσ huv)) hlt)
    · have hu' := (Finset.mem_filter.mp hu).2; split_ifs with hlt <;>
        (first | exact hp u hu'.1 hu'.2 | exact absurd (Fin.lt_def.mp (hσ hu'.1)) hlt)
  · exact ⟨le_rfl, fun u huv hc ↦
      absurd ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, hc⟩⟩ hne, fun _ hq _ ↦ hq⟩
private lemma dagRelax_le [Fintype V] {D : Digraph V} {a : V → V → ℝ} {ε' : ℝ} {base sol : V → ℝ}
    {cond : V → V → Prop} {σ : V ≃ Fin (Fintype.card V)} (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (hb : ∀ v, base v ≤ sol v) (hs : ∀ x y, D.Adj x y → cond x y → sol x ≤ a x y + sol y + ε')
    (v : V) : dagRelax D a ε' base cond σ v ≤ sol v := by
  suffices h : ∀ k : ℕ, ∀ x : V, (σ x).1 = k → dagRelax D a ε' base cond σ x ≤ sol x from
    h (σ v).1 v rfl
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
    intro x hkx; refine (dagRelax_eq hσ x).2.2 (sol x) (hb x) fun u hux hc ↦ ?_
    have := ih (σ u).1 (hkx ▸ hσ hux) u rfl; have := hs u x hux hc; linarith

/-- Canonical topological-order `ε'`-scaling prices on a finite acyclic digraph `D`
(Sec. 3.3.1, Eqs. (3.6)-(3.7)): pointwise minimal `p' ≥ p` with `p' i ≤ a i j + p' j + ε'`. -/
noncomputable def dagScalePrices [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (a : V → V → ℝ) (ε' : ℝ) (p : V → ℝ) : V → ℝ :=
  dagRelax D a ε' p (fun _ _ ↦ True) (Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc).choose
theorem dagScalePrices_ge [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) (a : V → V → ℝ)
    (ε' : ℝ) (p : V → ℝ) (v : V) : p v ≤ dagScalePrices hacyc a ε' p v :=
  (dagRelax_eq (a := a) (ε' := ε') (base := p) (cond := fun _ _ ↦ True)
    (Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc).choose_spec v).1
theorem dagScalePrices_epsCS [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) (a : V → V → ℝ)
    (ε' : ℝ) (p : V → ℝ) {i j : V} (hij : D.Adj i j) :
    dagScalePrices hacyc a ε' p i ≤ a i j + dagScalePrices hacyc a ε' p j + ε' := by
  have := (dagRelax_eq (a := a) (ε' := ε') (base := p) (cond := fun _ _ ↦ True)
    (Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc).choose_spec j).2.1 i hij trivial
  unfold dagScalePrices; linarith
theorem dagScalePrices_minimal [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) (a : V → V → ℝ)
    (ε' : ℝ) (p q : V → ℝ) (hpq : ∀ v, p v ≤ q v)
    (hq : ∀ i j, D.Adj i j → q i ≤ a i j + q j + ε') (v : V) :
    dagScalePrices hacyc a ε' p v ≤ q v :=
  dagRelax_le (Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc).choose_spec hpq
    (fun x y hxy _ ↦ hq x y hxy) v
theorem dagScalePrices_sub_le [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) (a : V → V → ℝ)
    {ε ε' : ℝ} (hε : ε' ≤ ε) {p : V → ℝ}
    (hp : ∀ i j, D.Adj i j → p i ≤ a i j + p j + ε) (v : V) :
    dagScalePrices hacyc a ε' p v - p v ≤ ((Fintype.card V : ℝ) - 1) * (ε - ε') := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  have hmin := dagScalePrices_minimal hacyc a ε' p (fun u ↦ p u + ((σ u).1 : ℝ) * (ε - ε'))
    (fun u ↦ le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hε)))
    (fun i j hij ↦ by
      have h1 : ((σ i).1 : ℝ) + 1 ≤ ((σ j).1 : ℝ) := by exact_mod_cast hσ hij
      have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hε); have := hp i j hij; linarith) v
  have hn : ((σ v).1 : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast (σ v).isLt
  have := mul_le_mul_of_nonneg_right (by linarith : ((σ v).1 : ℝ) ≤ Fintype.card V - 1)
    (sub_nonneg.mpr hε); linarith

private noncomputable def bBase (a : V → V → ℝ) (ε' : ℝ) (q : V → ℝ) (i j v : V) : ℝ := by
  classical
  exact if v = j then max (q j) (q i - a i j - ε') else q v

/-- One arc-fixing and descendant-propagation step of the Section 3.3.1 backward DAG `ε`-scaling
algorithm (L484-494). -/
noncomputable def dagBackwardScaleStep [Fintype V] (D : Digraph V) (a : V → V → ℝ) (ε' : ℝ)
    (σ : V ≃ Fin (Fintype.card V)) (q : V → ℝ) (i j : V) : V → ℝ :=
  dagRelax D a ε' (bBase a ε' q i j) (fun u _ ↦ Relation.ReflTransGen D.Adj j u) σ
private lemma not_reach [Fintype V] {D : Digraph V} {σ : V ≃ Fin (Fintype.card V)}
    (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) {i j : V} (hij : D.Adj i j) :
    ¬ Relation.ReflTransGen D.Adj j i := fun hji ↦ by
  have hle : ∀ x, Relation.ReflTransGen D.Adj j x → σ j ≤ σ x := fun x hzx ↦ by
    induction hzx with | refl => exact le_rfl | tail _ hxy ih => exact le_trans ih (hσ hxy).le
  exact not_lt_of_ge (hle i hji) (hσ hij)
private lemma step_props [Fintype V] {D : Digraph V} (a : V → V → ℝ) (ε' : ℝ)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (q : V → ℝ) {i j : V} (hij : D.Adj i j) :
    (∀ v, q v ≤ dagBackwardScaleStep D a ε' σ q i j v) ∧
      (∀ v, ¬ Relation.ReflTransGen D.Adj j v → dagBackwardScaleStep D a ε' σ q i j v = q v) ∧
      (dagBackwardScaleStep D a ε' σ q i j i ≤
        a i j + dagBackwardScaleStep D a ε' σ q i j j + ε') ∧
      (∀ x y, D.Adj x y → Relation.ReflTransGen D.Adj j x →
        dagBackwardScaleStep D a ε' σ q i j x ≤
          a x y + dagBackwardScaleStep D a ε' σ q i j y + ε') := by
  classical
  simp only [dagBackwardScaleStep]
  have hs := fun v ↦ dagRelax_eq (a := a) (ε' := ε') (base := bBase a ε' q i j)
    (cond := fun u _ ↦ Relation.ReflTransGen D.Adj j u) hσ v
  have heq : ∀ v, ¬ Relation.ReflTransGen D.Adj j v →
      dagRelax D a ε' (bBase a ε' q i j) (fun u _ ↦ Relation.ReflTransGen D.Adj j u) σ v = q v :=
    fun v hnot ↦ have hne : v ≠ j := fun h ↦ hnot (h ▸ .refl)
      le_antisymm ((hs v).2.2 (q v) (by simp [bBase, hne]) fun u huv hju ↦
        absurd (hju.tail huv) hnot) (by simpa [bBase, hne] using (hs v).1)
  refine ⟨fun v ↦ by
    have hb := (hs v).1; dsimp [bBase] at hb; split_ifs at hb with hvj
    · subst hvj; exact (le_max_left _ _).trans hb
    · exact hb, heq, ?_, fun x y hxy hjx ↦ by have := (hs y).2.1 x hxy hjx; linarith⟩
  rw [heq i (not_reach hσ hij)]; have hb := (hs j).1; simp only [bBase, ↓reduceIte] at hb
  have := (le_max_right (q j) (q i - a i j - ε')).trans hb; linarith
private lemma step_le [Fintype V] {D : Digraph V} {a : V → V → ℝ} {ε' : ℝ}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) {q sol : V → ℝ}
    (hq : ∀ v, q v ≤ sol v) (hsol : ∀ x y, D.Adj x y → sol x ≤ a x y + sol y + ε')
    {i j : V} (hij : D.Adj i j) (v : V) : dagBackwardScaleStep D a ε' σ q i j v ≤ sol v := by
  classical
  refine dagRelax_le hσ (fun x ↦ ?_) (fun x y hxy _ ↦ hsol x y hxy) v
  dsimp [bBase]; split_ifs with hx
  · rw [hx]; have := hsol i j hij; have := hq i; have := hq j; exact max_le ‹_› (by linarith)
  · exact hq x

/-- Reverse-topological backward scaling pass on a finite acyclic digraph `D`. -/
noncomputable def dagBackwardScale [Fintype V] (D : Digraph V) (a : V → V → ℝ) (ε' : ℝ)
    (σ : V ≃ Fin (Fintype.card V)) (p : V → ℝ) : ℕ → V → ℝ
  | 0 => p
  | r + 1 => by
    classical
    exact if hr : r < Fintype.card V then
      let i := σ.symm ⟨Fintype.card V - 1 - r, by omega⟩
      (Finset.univ.filter (D.Adj i)).toList.foldl
        (fun acc j ↦ dagBackwardScaleStep D a ε' σ acc i j) (dagBackwardScale D a ε' σ p r)
    else dagBackwardScale D a ε' σ p r
private lemma foldl_ok [Fintype V] {D : Digraph V} {a : V → V → ℝ} {ε' : ℝ}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    {sol : V → ℝ} (hsol : ∀ x y, D.Adj x y → sol x ≤ a x y + sol y + ε')
    (i : V) (L : List V) (hL : ∀ j ∈ L, D.Adj i j) (S : Finset V) (q : V → ℝ)
    (hq_sol : ∀ v, q v ≤ sol v)
    (hq_hi : ∀ x y, D.Adj x y → (σ i).1 < (σ x).1 → q x ≤ a x y + q y + ε')
    (hq_S : ∀ j ∈ S, D.Adj i j → q i ≤ a i j + q j + ε') :
    let q' := L.foldl (fun acc j ↦ dagBackwardScaleStep D a ε' σ acc i j) q
    (∀ v, q v ≤ q' v) ∧ (∀ v, q' v ≤ sol v) ∧
      (∀ x y, D.Adj x y → (σ i).1 < (σ x).1 → q' x ≤ a x y + q' y + ε') ∧
      (∀ j, (j ∈ S ∨ j ∈ L) → D.Adj i j → q' i ≤ a i j + q' j + ε') := by
  classical
  induction L generalizing S q with
  | nil => exact ⟨fun _ ↦ le_rfl, hq_sol, hq_hi, fun j hj ↦ hq_S j (hj.resolve_right (by simp))⟩
  | cons j L' ih =>
    have hij : D.Adj i j := hL j (by simp)
    obtain ⟨hq₁_ge, hq₁_eq, hq₁_arc, hq₁_desc⟩ := step_props a ε' σ hσ q hij
    let q₁ := dagBackwardScaleStep D a ε' σ q i j
    obtain ⟨hge, hsol', hhi', hS'⟩ := ih (fun x hx ↦ hL x (by simp [hx])) (insert j S) q₁
      (step_le hσ hq_sol hsol hij) (fun x y hxy hix ↦ by
        by_cases hr : Relation.ReflTransGen D.Adj j x; · exact hq₁_desc x y hxy hr
        rw [show q₁ x = q x from hq₁_eq x hr]; have := hq_hi x y hxy hix; have := hq₁_ge y
        linarith)
      (fun j' hj' hij' ↦ (Finset.mem_insert.mp hj').elim (fun h ↦ h ▸ hq₁_arc) fun hjS ↦ by
        rw [show q₁ i = q i from hq₁_eq i (not_reach hσ hij)]; have := hq_S j' hjS hij'
        have := hq₁_ge j'; linarith)
    exact ⟨fun v ↦ (hq₁_ge v).trans (hge v), hsol', hhi', fun j' hj' hij' ↦ hS' j'
      (hj'.elim (fun h ↦ Or.inl (Finset.mem_insert_of_mem h)) fun h ↦
        (List.mem_cons.mp h).elim (fun h' ↦ Or.inl (h' ▸ Finset.mem_insert_self _ _)) Or.inr)
      hij'⟩

/-- **Exact equivalence of backward DAG `ε`-scaling and canonical topological DP** (Sec. 3.3.1). -/
theorem dagBackwardScale_eq_dagScalePrices [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    (a : V → V → ℝ) (ε' : ℝ) (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) (p : V → ℝ) :
    dagBackwardScale D a ε' σ p (Fintype.card V) = dagScalePrices hacyc a ε' p := by
  classical
  let sol := dagScalePrices hacyc a ε' p
  have hsol : ∀ x y, D.Adj x y → sol x ≤ a x y + sol y + ε' :=
    fun _ _ hxy ↦ dagScalePrices_epsCS hacyc a ε' p hxy
  have hfold : ∀ r ≤ Fintype.card V, let q := dagBackwardScale D a ε' σ p r
      (∀ v, p v ≤ q v) ∧ (∀ v, q v ≤ sol v) ∧
        (∀ x y, D.Adj x y → Fintype.card V - r ≤ (σ x).1 → q x ≤ a x y + q y + ε') := by
    intro r hr; induction r with
    | zero => exact ⟨fun _ ↦ le_rfl, fun v ↦ dagScalePrices_ge hacyc a ε' p v,
        fun x _ _ hkx ↦ absurd hkx (by have := (σ x).isLt; omega)⟩
    | succ r ih =>
      obtain ⟨ih_ge, ih_sol, ih_hi⟩ := ih (Nat.le_of_succ_le hr)
      have hr' : r < Fintype.card V := by omega
      let i := σ.symm ⟨Fintype.card V - 1 - r, by omega⟩
      have hi_val : (σ i).1 = Fintype.card V - 1 - r := by simp [i]
      obtain ⟨hge, hsol', hhi', hS'⟩ := foldl_ok hσ hsol i (Finset.univ.filter (D.Adj i)).toList
        (fun j hj ↦ by simpa using hj) ∅ _ ih_sol (fun x y hxy hix ↦ ih_hi x y hxy (by omega))
        (by simp)
      simp only [dagBackwardScale, hr', ↓reduceDIte]
      refine ⟨fun v ↦ (ih_ge v).trans (hge v), hsol', fun x y hxy hkx ↦ ?_⟩
      rcases eq_or_lt_of_le (show Fintype.card V - (r + 1) ≤ (σ x).1 from hkx) with h_eq | h_lt
      · have hxi : x = i := σ.injective (Fin.ext (by omega))
        subst hxi; exact hS' y (Or.inr (by simpa using hxy)) hxy
      · exact hhi' x y hxy (by omega)
  obtain ⟨hge, hsol', hall⟩ := hfold (Fintype.card V) le_rfl; ext v
  exact le_antisymm (hsol' v)
    (dagScalePrices_minimal hacyc a ε' p _ hge (fun x y hxy ↦ hall x y hxy (by omega)) v)
end DAGScaling

section Sec4Variants
variable {V : Type*}

private lemma path_comp {D : Digraph V} {u m v : V} {p₁ : ArrowWalk D.AdjHom u m}
    {p₂ : ArrowWalk D.AdjHom m v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ x ∈ p₁.vertices, x ∈ p₂.vertices → x = m) : (p₁.comp p₂).IsPath := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  rw [ArrowWalk.isPath_def, ArrowWalk.vertices_comp, List.nodup_append]
  have h1 := (ArrowWalk.isPath_def _).mp hp₁
  have hm : m ∉ p₁.vertices.dropLast := by
    have hsp : p₁.vertices.dropLast ++ [m] = p₁.vertices := by simp
    rw [← hsp, List.nodup_append] at h1; exact fun h ↦ h1.2.2 m h m (by simp) rfl
  refine ⟨h1.sublist (List.dropLast_sublist _), (ArrowWalk.isPath_def _).mp hp₂, fun x hx y hy hxy ↦
    ?_⟩; subst hxy; exact hm (hdisj x (List.mem_of_mem_dropLast hx) hy ▸ hx)

/-- **Section 4.1 (L663) Multi-origin path splicing**. -/
theorem multiOrigin_splice {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {o₁ o₂ t n₁ : V} (P₁ : ArrowWalk D.AdjHom o₁ t) (P₂ : ArrowWalk D.AdjHom o₂ n₁)
    (h₁ : ModDownhillPathProperty a p P₁) (h₂ : ModDownhillPathProperty a p P₂)
    (hp₁ : P₁.IsPath) (hp₂ : P₂.IsPath) (hn₁ : n₁ ∈ P₁.vertices)
    (hfirst : ∀ x ∈ P₂.vertices, x ∈ P₁.vertices → x = n₁) :
    ∃ (Q₁ : ArrowWalk D.AdjHom o₁ n₁) (R₁ : ArrowWalk D.AdjHom n₁ t),
      P₁ = Q₁.comp R₁ ∧ ModDownhillPathProperty a p (P₂.comp R₁) ∧
      (P₂.comp R₁).IsPath ∧ walkWeight a (P₂.comp R₁) = walkWeight a P₂ + walkWeight a R₁ := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  obtain ⟨Q₁, R₁, hP₁⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices P₁ hn₁
  refine ⟨Q₁, R₁, hP₁, h₂.comp (hP₁ ▸ h₁).of_comp_right,
    path_comp hp₂ (hP₁ ▸ hp₁).of_comp_right fun x hx2 hxR ↦
      hfirst x hx2 (by rw [hP₁, ArrowWalk.vertices_comp, List.mem_append]; exact Or.inr hxR),
    walkWeight_comp a P₂ R₁⟩

/-- Reverses a directed walk in `D` into a directed walk in `D.reverse`. -/
def reverseWalk {D : Digraph V} :
    ∀ {u v : V}, ArrowWalk D.AdjHom u v → ArrowWalk D.reverse.AdjHom v u
  | _, _, .nil u => .nil u
  | _, _, .cons q e => ((ArrowWalk.nil _).cons ⟨e.down⟩).comp (reverseWalk q)
@[simp] lemma reverseWalk_nil {D : Digraph V} (u : V) :
    reverseWalk (D := D) (ArrowWalk.nil u) = ArrowWalk.nil u := by unfold reverseWalk; rfl
@[simp] lemma reverseWalk_cons {D : Digraph V} {u mid v : V} (q : ArrowWalk D.AdjHom u mid)
    (e : D.AdjHom mid v) :
    reverseWalk (q.cons e) = ((ArrowWalk.nil v).cons ⟨e.down⟩).comp (reverseWalk q) := by
  conv_lhs => unfold reverseWalk
@[simp] lemma reverseWalk_vertices {D : Digraph V} {u v : V} (w : ArrowWalk D.AdjHom u v) :
    (reverseWalk w).vertices = w.vertices.reverse := by
  induction w with | nil => simp | cons _ _ ih =>
    rw [reverseWalk_cons, ArrowWalk.vertices_nil_cons_comp, ih, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]
@[simp] lemma reverseWalk_isPath_iff {D : Digraph V} {u v : V} (w : ArrowWalk D.AdjHom u v) :
    (reverseWalk w).IsPath ↔ w.IsPath := by
  rw [ArrowWalk.isPath_def, ArrowWalk.isPath_def, reverseWalk_vertices, List.nodup_reverse]
@[simp] lemma walkWeight_reverseWalk {D : Digraph V} (a : V → V → ℝ) {u v : V}
    (w : ArrowWalk D.AdjHom u v) :
    walkWeight (fun i j ↦ a j i) (reverseWalk w) = walkWeight a w := by
  induction w with | nil => simp | cons _ _ ih => simp [ih, add_comm]
private def rWalkB {D : Digraph V} :
    ∀ {u v : V}, ArrowWalk D.reverse.AdjHom u v → ArrowWalk D.AdjHom v u
  | _, _, .nil u => .nil u
  | _, _, .cons q e => ((ArrowWalk.nil _).cons ⟨e.down⟩).comp (rWalkB q)
private lemma rWalkB_ok {D : Digraph V} (a : V → V → ℝ) (pf : V → ℝ) {u v : V}
    (w : ArrowWalk D.reverse.AdjHom u v) :
    (rWalkB w).vertices = w.vertices.reverse ∧ ((rWalkB w).IsPath ↔ w.IsPath) ∧
      walkWeight a (rWalkB w) = walkWeight (fun i j ↦ a j i) w ∧
      (ModDownhillPathProperty (fun i j ↦ a j i) (fun x ↦ ((-pf x : ℝ) : WithTop ℝ)) w ↔
        ModDownhillPathProperty a (fun x ↦ (pf x : WithTop ℝ)) (rWalkB w)) := by
  let _ : Quiver V := ⟨D.reverse.AdjHom⟩
  induction w with
  | nil => simp [rWalkB]
  | @cons mid x q e ih =>
    have hc : rWalkB (q.cons e) = ((ArrowWalk.nil x).cons ⟨e.down⟩).comp (rWalkB q) := by
      conv_lhs => unfold rWalkB
    have hv : (rWalkB (q.cons e)).vertices = (q.cons e).vertices.reverse := by
      rw [hc, ArrowWalk.vertices_nil_cons_comp, ih.1, Quiver.Path.vertices_cons,
        List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have ha : IsLevelOrDownhill (fun i j ↦ a j i) (fun v ↦ ((-pf v : ℝ) : WithTop ℝ)) mid x ↔
        IsLevelOrDownhill a (fun v ↦ (pf v : WithTop ℝ)) x mid := by
      simp only [isLevelOrDownhill_iff, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    refine ⟨hv, by rw [ArrowWalk.isPath_def, ArrowWalk.isPath_def, hv, List.nodup_reverse],
      by rw [hc, walkWeight_comp, walkWeight_cons, walkWeight_nil, zero_add, ih.2.2.1,
        walkWeight_cons, add_comm], ?_⟩; rw [hc, modDownhillPathProperty_cons]
    exact ⟨fun ⟨hq, he⟩ ↦ ((modDownhillPathProperty_cons _ _ _ _).mpr
        ⟨(modDownhillPathProperty_nil _ _ _).mpr trivial, ha.mp he⟩).comp (ih.2.2.2.mp hq),
      fun h ↦ ⟨ih.2.2.2.mpr h.of_comp_right,
        ha.mpr ((modDownhillPathProperty_cons _ _ _ _).mp h.of_comp_left).2⟩⟩

/-- **Section 4.2 (L665-670) Forward/Reverse Auction Duality**. -/
theorem reverse_auction_duality {D : Digraph V} (a : V → V → ℝ) (pf : V → ℝ) (ε : ℝ)
    {s m t : V} (P_fwd : ArrowWalk D.AdjHom s m) (P_rev : ArrowWalk D.reverse.AdjHom t m)
    (hfwd : ModDownhillPathProperty a (fun v ↦ (pf v : WithTop ℝ)) P_fwd)
    (hrev : ModDownhillPathProperty (fun i j ↦ a j i) (fun v ↦ ((-pf v : ℝ) : WithTop ℝ)) P_rev)
    (hp_fwd : P_fwd.IsPath) (hp_rev : P_rev.IsPath)
    (hmeet : ∀ x ∈ P_fwd.vertices, x ∈ P_rev.vertices → x = m) :
    (D.reverse.IsLoopless ↔ D.IsLoopless) ∧
    (NonnegCycleWeights D.reverse (fun i j ↦ a j i) ↔ NonnegCycleWeights D a) ∧
    (∃ P_back : ArrowWalk D.AdjHom m t, let P := P_fwd.comp P_back
     ModDownhillPathProperty a (fun v ↦ (pf v : WithTop ℝ)) P ∧ P.IsPath ∧
     walkWeight a P = walkWeight a P_fwd + walkWeight (fun i j ↦ a j i) P_rev ∧
     walkWeight a P ≤ pf s - pf t ∧
     ((∀ i j, D.Adj i j → pf i ≤ a i j + pf j + ε) →
       EpsCS a ε (fun v ↦ (pf v : WithTop ℝ)) P)) := by
  have hcyc : NonnegCycleWeights D.reverse (fun i j ↦ a j i) ↔ NonnegCycleWeights D a := by
    rw [nonnegCycleWeights_iff, nonnegCycleWeights_iff]
    exact ⟨fun h u c ↦ by simpa [walkWeight_reverseWalk] using h u (reverseWalk c),
      fun h u c ↦ by simpa [(rWalkB_ok a pf c).2.2.1] using h u (rWalkB c)⟩
  obtain ⟨hvert, hpath, hwt, hmod⟩ := rWalkB_ok a pf P_rev; have hP := hfwd.comp (hmod.mp hrev)
  refine ⟨Digraph.isLoopless_reverse_iff, hcyc, rWalkB P_rev, hP,
    path_comp hp_fwd (hpath.mpr hp_rev) fun x hx1 hx2 ↦
      hmeet x hx1 (by simpa [hvert, List.mem_reverse] using hx2),
    by rw [walkWeight_comp, hwt], walkWeight_le_price_diff hP rfl rfl,
    fun harc ↦ (epsCS_iff _ _ _ _).mpr ⟨fun i j hij ↦ by exact_mod_cast harc i j hij, hP⟩⟩

/-- Best downstream value `min_{j : D.Adj i j} (a i j + p j)` in `WithTop ℝ`. -/
noncomputable def bestOut [Finite V] (D : Digraph V) (a : V → V → ℝ) (p : V → WithTop ℝ)
    (i : V) : WithTop ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact (Finset.univ.filter fun j : V ↦ D.Adj i j).inf fun j ↦ (a i j : WithTop ℝ) + p j

/-- Second-best downstream value `min_{j ≠ k : D.Adj i j} (a i j + p j)` in `WithTop ℝ`
(Sec. 4.5, L683-685). -/
noncomputable def secondBestVal [Finite V] (D : Digraph V) (a : V → V → ℝ) (p : V → WithTop ℝ)
    (i k : V) : WithTop ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact (Finset.univ.filter fun j : V ↦ D.Adj i j ∧ j ≠ k).inf fun j ↦ (a i j : WithTop ℝ) + p j
private lemma bo_le [Finite V] (D : Digraph V) (a : V → V → ℝ) (p : V → WithTop ℝ)
    {i j : V} (hij : D.Adj i j) : bestOut D a p i ≤ (a i j : WithTop ℝ) + p j := by
  classical
  let _ := Fintype.ofFinite V; unfold bestOut; exact Finset.inf_le (by simp [hij])

/-- Updating neighbor `y` of `x` gives `min (secondBestVal D a p x y) (a x y + val)`. -/
theorem bestOut_update_eq_min_secondBestVal [Finite V] (D : Digraph V) (a : V → V → ℝ)
    (p : V → WithTop ℝ) {x y : V} (hxy : D.Adj x y) (val : WithTop ℝ) [DecidableEq V] :
    bestOut D a (Function.update p y val) x =
      min (secondBestVal D a p x y) ((a x y : WithTop ℝ) + val) := by
  classical
  let _ := Fintype.ofFinite V; refine le_antisymm (le_min ?_ ?_) ?_
  · unfold secondBestVal; exact Finset.le_inf fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simpa [Function.update_of_ne hj.2] using bo_le D a (Function.update p y val) hj.1
  · simpa [Function.update_self] using bo_le D a (Function.update p y val) hxy
  · unfold bestOut; refine Finset.le_inf fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hjy : j = y
    · subst hjy; simp only [Function.update_self]; exact min_le_right _ _
    · simp only [Function.update_of_ne hjy]; unfold secondBestVal
      exact (min_le_left _ _).trans (Finset.inf_le (by simp [hj, hjy]))

/-- Simultaneous backward suffix contraction sequence along a positive-length suffix `r`
(Sec. 4.5, L681-686). -/
inductive MultiContractSuffix [Finite V] (D : Digraph V) (a : V → V → ℝ) (ε : ℝ) (t : V) :
    ∀ {u v : V}, ArrowWalk D.AdjHom u v → (V → WithTop ℝ) → (V → WithTop ℝ) → Prop
  | single {u v : V} (e : D.AdjHom u v) (p : V → WithTop ℝ) (hvt : v ≠ t)
      (hcond : p u ≤ (a u v : WithTop ℝ) + bestOut D a p v) [DecidableEq V] :
      MultiContractSuffix D a ε t ((ArrowWalk.nil u).cons e) p
        (Function.update p v (bestOut D a p v + (ε : WithTop ℝ)))
  | step {u w v : V} (r : ArrowWalk D.AdjHom u w) (hr : 0 < r.length)
      (e : D.AdjHom w v) (p p' : V → WithTop ℝ) (hvt : v ≠ t)
      (hcond : p w ≤ (a w v : WithTop ℝ) + bestOut D a p v) [DecidableEq V]
      (hrest : MultiContractSuffix D a ε t r
        (Function.update p v (bestOut D a p v + (ε : WithTop ℝ))) p') :
      MultiContractSuffix D a ε t (r.cons e) p p'

/-- One multi-node suffix contraction step on `AuctionIterate D s` (Sec. 4.5, L681-686). -/
def MultiContractStep [Finite V] (D : Digraph V) (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (it it' : AuctionIterate D s) : Prop :=
  ∃ (u v : V) (q : ArrowWalk D.AdjHom s u) (r : ArrowWalk D.AdjHom u v)
    (p p' : V → WithTop ℝ), it = AuctionIterate.mkWalk (q.comp r) p ∧
    it' = AuctionIterate.mkWalk q p' ∧ MultiContractSuffix D a ε t r p p'
theorem MultiContractSuffix.step_cond_secondBestVal [Finite V] {D : Digraph V} {a : V → V → ℝ}
    {w v : V} (e : D.AdjHom w v) (p : V → WithTop ℝ) (ε : ℝ) [DecidableEq V] :
    bestOut D a (Function.update p v (bestOut D a p v + (ε : WithTop ℝ))) w =
      min (secondBestVal D a p w v)
        ((a w v : WithTop ℝ) + (bestOut D a p v + (ε : WithTop ℝ))) :=
  bestOut_update_eq_min_secondBestVal D a p e.down _
private lemma sc_pres [Finite V] {D : Digraph V} (hloop : D.IsLoopless) {a : V → V → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {s u v : V} (q : ArrowWalk D.AdjHom s u) (e : D.AdjHom u v)
    {p : V → WithTop ℝ} (hmod : ModDownhillPathProperty a p (q.cons e))
    (hpath : (q.cons e).IsPath) (htop : TopClosed D p)
    (hcond : p u ≤ (a u v : WithTop ℝ) + bestOut D a p v) [DecidableEq V] :
    ModDownhillPathProperty a (Function.update p v (bestOut D a p v + (ε : WithTop ℝ))) q ∧
      q.IsPath ∧ TopClosed D (Function.update p v (bestOut D a p v + (ε : WithTop ℝ))) ∧
      ∀ z : V, p z ≤ Function.update p v (bestOut D a p v + (ε : WithTop ℝ)) z := by
  have hmod' := (modDownhillPathProperty_cons _ _ _ _).mp hmod
  have hmono : ∀ z, p z ≤ Function.update p v (bestOut D a p v + (ε : WithTop ℝ)) z := fun z ↦ by
    by_cases hz : z = v
    · subst hz; simp only [Function.update_self]
      have h1 := ((isLevelOrDownhill_iff _ _ _ _).mp hmod'.2).trans hcond
      exact ((WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp h1).trans
        (le_add_of_nonneg_right (WithTop.coe_le_coe.mpr hε))
    · simp [Function.update_of_ne hz]
  rw [topClosed_iff] at htop ⊢
  refine ⟨hmod'.1.of_eqOn_vertices fun x hx ↦
    Function.update_of_ne (ne_of_mem_of_not_mem hx hpath.target_notMem_vertices_of_cons) _ _,
    hpath.of_cons, fun x y hx hxy ↦ ?_, hmono⟩
  by_cases hy : y = v
  · subst hy; refine top_unique ((htop ?_ hxy).ge.trans (hmono y))
    by_cases hxv : x = y; · exact absurd (hxv ▸ hxy) (hloop.not_adj_self y)
    rwa [Function.update_of_ne hxv] at hx
  · rw [Function.update_of_ne hy]; by_cases hxv : x = v
    · subst hxv; simp only [Function.update_self, WithTop.add_eq_top] at hx
      have hle := bo_le D a p hxy
      rw [hx.resolve_right WithTop.coe_ne_top, top_le_iff, WithTop.add_eq_top] at hle
      exact hle.resolve_left WithTop.coe_ne_top
    · rw [Function.update_of_ne hxv] at hx; exact htop hx hxy

/-- `MultiContractStep` preserves `ModDownhillPathProperty`, path simplicity (`IsPath`),
`TopClosed`, and price monotonicity (Sec. 4.5, L681-686). -/
theorem MultiContractStep.preserve [Finite V] {D : Digraph V} (hloop : D.IsLoopless)
    {a : V → V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {s t : V} {it it' : AuctionIterate D s}
    (hmod : ModDownhillPathProperty a it.price it.walk) (hpath : it.walk.IsPath)
    (htop : TopClosed D it.price) (hstep : MultiContractStep D a ε s t it it') :
    ModDownhillPathProperty a it'.price it'.walk ∧ it'.walk.IsPath ∧
      TopClosed D it'.price ∧ ∀ z : V, it.price z ≤ it'.price z := by
  have hsuf : ∀ {u v : V} {r : ArrowWalk D.AdjHom u v} {p p' : V → WithTop ℝ},
      MultiContractSuffix D a ε t r p p' → ∀ (q : ArrowWalk D.AdjHom s u),
      ModDownhillPathProperty a p (q.comp r) → (q.comp r).IsPath → TopClosed D p →
      ModDownhillPathProperty a p' q ∧ q.IsPath ∧ TopClosed D p' ∧ ∀ z, p z ≤ p' z := by
    intro u v r p p' hsuf; induction hsuf with
    | single e p _ hcond => intro q hm hp ht; exact sc_pres hloop hε q e hm hp ht hcond
    | step r _ e p p' _ hcond _ ih =>
      intro q hm hp ht
      obtain ⟨hm₁, hp₁, ht₁, hmn₁⟩ := sc_pres hloop hε (q.comp r) e hm hp ht hcond
      obtain ⟨hm₂, hp₂, ht₂, hmn₂⟩ := ih q hm₁ hp₁ ht₁
      exact ⟨hm₂, hp₂, ht₂, fun z ↦ (hmn₁ z).trans (hmn₂ z)⟩
  rcases hstep with ⟨u, v, q, r, p, p', rfl, rfl, hs⟩; exact hsuf hs q hmod hpath htop

/-- Non-degenerate 3-node witness instantiating `MultiContractStep` and
`MultiContractStep.preserve` on the directed path `0 → 1 → 2`. -/
theorem multiContractStep_witness :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    let a : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let p : Fin 3 → WithTop ℝ := ![(2 : ℝ), (1 : ℝ), (0 : ℝ)]
    let w : ArrowWalk D.AdjHom 0 1 := (ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩
    ∃ it' : AuctionIterate D 0,
      MultiContractStep D a 1 0 2 (AuctionIterate.mkWalk w p) it' ∧
      ModDownhillPathProperty a it'.price it'.walk ∧ it'.walk.IsPath ∧
      TopClosed D it'.price ∧ ∀ z : Fin 3, p z ≤ it'.price z := by
  intro D a p w
  have hloop : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D] at hv
  have hbo : bestOut D a p 1 = ((1 : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · simpa [a, p] using bo_le D a p (show D.Adj 1 2 from Or.inr ⟨rfl, rfl⟩)
    · unfold bestOut
      refine Finset.le_inf fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj2 : j = 2 := by
        dsimp only [D] at hj
        rcases hj with ⟨h1, _⟩ | ⟨_, rfl⟩
        · exact absurd h1 (by decide)
        · rfl
      subst hj2
      simp [a, p]
  have hcond : p 0 ≤ (a 0 1 : WithTop ℝ) + bestOut D a p 1 := by
    rw [hbo]; simp [a, p]; norm_num
  let p' := Function.update p 1 (bestOut D a p 1 + ((1 : ℝ) : WithTop ℝ))
  let it' : AuctionIterate D 0 := AuctionIterate.mkWalk (.nil 0) p'
  have hstep : MultiContractStep D a 1 0 2 (AuctionIterate.mkWalk w p) it' :=
    ⟨0, 1, .nil 0, w, p, p', rfl, rfl,
      MultiContractSuffix.single (⟨Or.inl ⟨rfl, rfl⟩⟩ : D.AdjHom 0 1) p (by decide) hcond⟩
  have hmod : ModDownhillPathProperty a p w := by
    rw [modDownhillPathProperty_cons]
    refine ⟨by simp, ?_⟩
    rw [isLevelOrDownhill_iff]
    simp [a, p]; norm_num
  have hpath : w.IsPath := by rw [ArrowWalk.isPath_def]; simp [w]
  have htop : TopClosed D p := (topClosed_iff D p).mpr fun x y hx _ ↦ by
    fin_cases x <;> simp [p] at hx
  exact ⟨it', hstep, MultiContractStep.preserve hloop zero_le_one hmod hpath htop hstep⟩

end Sec4Variants
end Papers.arxiv_2207_09588

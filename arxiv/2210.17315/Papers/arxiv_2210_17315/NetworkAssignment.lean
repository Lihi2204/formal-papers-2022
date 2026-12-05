module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mozhgan Pourmoradnasseri, Kaveh Khoshkhah,
   Amnir Hadachi, "Real-Time Calibration of Disaggregated Traffic Demand", arXiv:2210.17315,
   https://arxiv.org/abs/2210.17315. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform

/-!
# Transportation Networks, Logit Route Choice, Assignment Matrices, and Seed Demand Scaling

This module formalizes the mathematical foundations of the network traffic model, bi-level dynamic
origin-destination estimation (DODE) objectives, stochastic logit route choice, uniform-departure
sensor crossing probabilities, network assignment matrices, and seed origin-destination (OD) demand
scaling from Mozhgan Pourmoradnasseri, Kaveh Khoshkhah, and Amnir Hadachi, *Real-Time Calibration
of Disaggregated Traffic Demand* (`arXiv:2210.17315v1`), under standard Lean axioms:

1. **Transportation networks, directed-walk routes, and sensor arrival times**:
   directed road links `LinkArc D` of a digraph `D : Digraph V`, ordered arc sequences `walkLinks`,
   additive route travel times `routeTravelTime` (with equivalence to list summation and
   `Quiver.Path.addWeight`, positivity, monotonicity, and continuity), prefix exit times
   `prefixExitTime`, extended sensor arrival times `sensorArrivalTime : ... → ℝ≥0∞` attaining `⊤`
   precisely when a sensor link does not lie on the route, and capacity-bounded route-database
   updates `insertRouteBounded`.
2. **Simultaneous and sequential bi-level DODE objectives**:
   the Euclidean-norm discrepancy objectives `simultaneousDodeObjective` across `Fin T` time frames
   and `sequentialDodeObjective` within a single time frame, their non-negativity and exact
   zero-characterization, exact single-frame agreement for `T = 1`, and temporal subadditivity
   bounding the simultaneous objective by the sum of sequential single-frame objectives.
3. **Logit route choice, uniform-departure sensor crossing law, and assignment matrices**:
   multinomial logit route probabilities `logitRouteProb` via `Finset.softmax` (simplex
   normalization, uniform `γ = 0` specialization, shift invariance, strict decrease under cost
   increases when `γ < 0`, and continuity), sensor crossing probabilities `sensorCrossingProb`
   together with their exact measure-theoretic derivation from a uniform departure time
   `MeasureTheory.pdf.IsUniform δ (Set.Icc 0 Δ) P MeasureTheory.volume`, OD-to-sensor assignment
   entries `assignmentEntry`, and the concrete digraph-induced `networkAssignmentMatrix` with unit
   interval bounds and continuity on the non-negative link travel-time cone.
4. **Expected sensor hits and initial (seed) OD demand scaling**:
   expected sensor hits `expectedSensorHits`, the total-count scaling factor `seedScaleFactor`, and
   the scaled prior demand vector `initialOdDemand`, establishing positivity criteria, exact total
   sensor-count conservation and scalar uniqueness, total demand normalization, continuity away from
   zero expected hits, and a concrete multi-route network benchmark on `Fin 3`.

## Main declarations

- `Papers.arxiv_2210_17315.LinkArc`, `Papers.arxiv_2210_17315.card_linkArc_eq_arcCount`,
  `Papers.arxiv_2210_17315.walkLinks`, `Papers.arxiv_2210_17315.routeTravelTime`,
  `Papers.arxiv_2210_17315.prefixExitTime`, `Papers.arxiv_2210_17315.sensorArrivalTime`,
  `Papers.arxiv_2210_17315.insertRouteBounded`: directed road links, route travel times, sensor
  arrival times in `ℝ≥0∞`, and bounded route-set insertion.
- `Papers.arxiv_2210_17315.simultaneousDodeObjective`,
  `Papers.arxiv_2210_17315.sequentialDodeObjective`,
  `Papers.arxiv_2210_17315.simultaneousDodeObjective_le_sum_sequential`: simultaneous and
  sequential DODE upper-level objectives and temporal subadditivity.
- `Papers.arxiv_2210_17315.logitRouteProb`, `Papers.arxiv_2210_17315.sensorCrossingProb`,
  `Papers.arxiv_2210_17315.measure_uniform_departure_crossing_le_toReal`,
  `Papers.arxiv_2210_17315.measure_uniform_departure_crossing_lt_toReal`,
  `Papers.arxiv_2210_17315.assignmentEntry`, `Papers.arxiv_2210_17315.networkAssignmentMatrix`,
  `Papers.arxiv_2210_17315.continuousOn_networkAssignmentMatrix`: logit route choice, uniform
  departure crossing law, and continuous network assignment matrix.
- `Papers.arxiv_2210_17315.expectedSensorHits`, `Papers.arxiv_2210_17315.seedScaleFactor`,
  `Papers.arxiv_2210_17315.initialOdDemand`,
  `Papers.arxiv_2210_17315.sum_mulVec_initialOdDemand_eq`,
  `Papers.arxiv_2210_17315.existsUnique_smul_sum_mulVec_eq`,
  `Papers.arxiv_2210_17315.continuousAt_initialOdDemand`: seed OD scaling, exact total sensor
  count conservation, uniqueness, and continuity.

## Source correspondence

- `main.tex`, Section 2 (, lines 186–225):
  network graph $\mathcal{G} = (\mathcal{N}, \mathcal{L})$ (`LinkArc`), simultaneous bi-level
  formulation (, `simultaneousDodeObjective`), and sequential single-frame
  formulation (, `sequentialDodeObjective`).
- `main.tex`, Section 3.1 (,
  , lines 239–252): normalized OD distribution, route travel times
  $\theta_i$ (`routeTravelTime`), origin-to-sensor travel times $\theta_{ik}$ with
  $\theta_{ik} = \infty$ off route (`prefixExitTime`, `sensorArrivalTime`,
  `sensorArrivalTime_eq_top_iff`), and bounded route-database growth with cap $\rho$
  (`insertRouteBounded`).
- `main.tex`, Section 3.2 (lines 254–275): multinomial logit route
  choice (, `logitRouteProb`), uniform-departure sensor crossing probability
  (, `sensorCrossingProb`, `measure_uniform_departure_crossing_le_toReal`,
  `measure_uniform_departure_crossing_lt_toReal`), and OD-to-sensor assignment probabilities
  (, `assignmentEntry`, `networkAssignmentMatrix`).
- `main.tex`, Section 3.3 (, lines 277–297):
  expected sensor hits $s = \sum_m \eta_m \sum_k \alpha_{mk}$ (`expectedSensorHits`), scaling
  factor $\sigma = (\sum_k \tilde{c}_k) / s$ (`seedScaleFactor`), and initial OD demand
  $\tilde{\mathbf{X}} = \sigma \cdot \mathbf{N}$ (`initialOdDemand`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2210_17315

/-! ### 1. Transportation Network, Directed-Walk Routes, and Sensor Arrival Times -/

section NetworkAndRoutes

/-- A directed road link (arc) of a transportation network `D : Digraph V`, represented as an
ordered pair of endpoints `e : V × V` witnessing `D.Adj e.1 e.2`. -/
def LinkArc {V : Type*} (D : Digraph V) : Type _ := {e : V × V // D.Adj e.1 e.2}
/-- Definitional unfolding of `LinkArc`. -/
lemma LinkArc.def {V : Type*} (D : Digraph V) : LinkArc D = {e : V × V // D.Adj e.1 e.2} := rfl
/-- Extensionality for directed network links `LinkArc D`. -/
@[ext] theorem LinkArc.ext {V : Type*} {D : Digraph V} {a b : LinkArc D} (h : a.1 = b.1) :
    a = b := Subtype.ext h
/-- Equality of `LinkArc` constructors reduces to equality of endpoint pairs. -/
@[simp] theorem LinkArc.mk_eq_mk {V : Type*} {D : Digraph V} {a b : V × V}
    {ha : D.Adj a.1 a.2} {hb : D.Adj b.1 b.2} :
    @Eq (LinkArc D) ⟨a, ha⟩ ⟨b, hb⟩ ↔ a = b :=
  ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ LinkArc.ext h⟩
/-- Decidable equality on `LinkArc D` inherited from `DecidableEq V`. -/
instance instDecidableEqLinkArc {V : Type*} [DecidableEq V] (D : Digraph V) :
    DecidableEq (LinkArc D) := inferInstanceAs (DecidableEq {e : V × V // D.Adj e.1 e.2})
/-- Finite enumeration of `LinkArc D` on a finite vertex set with decidable adjacency. -/
instance instFintypeLinkArc {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype (LinkArc D) := inferInstanceAs (Fintype {e : V × V // D.Adj e.1 e.2})
/-- Finiteness of `LinkArc D` on any finite vertex type. -/
instance instFiniteLinkArc {V : Type*} [Finite V] (D : Digraph V) : Finite (LinkArc D) :=
  inferInstanceAs (Finite {e : V × V // D.Adj e.1 e.2})
/-- The number of directed links `LinkArc D` equals `D.arcCount`. -/
theorem card_linkArc_eq_arcCount {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype.card (LinkArc D) = D.arcCount := by
  change Fintype.card {e : V × V // D.Adj e.1 e.2} = D.arcCount
  rw [Fintype.card_subtype, D.arcCount_eq_card_filter]

/-- The ordered list of directed links traversed by a walk `p : TauCeti.ArrowWalk D.AdjHom o d`
from origin `o` to destination `d`. -/
def walkLinks {V : Type*} (D : Digraph V) {o : V} :
    ∀ {d : V}, TauCeti.ArrowWalk D.AdjHom o d → List (LinkArc D)
  | _, @Quiver.Path.nil _ .(_) _ => []
  | _, @Quiver.Path.cons _ .(_) _ u v q e => walkLinks D q ++ [⟨(u, v), e.down⟩]
/-- The trivial zero-step walk traverses no links. -/
@[simp, grind =] theorem walkLinks_nil {V : Type*} (D : Digraph V) (o : V) :
    walkLinks D (.nil o) = [] := rfl
/-- Appending a directed step `e` to a walk appends the corresponding `LinkArc` to `walkLinks`. -/
@[simp, grind =] theorem walkLinks_cons {V : Type*} (D : Digraph V) {o u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom o u) (e : D.AdjHom u v) :
    walkLinks D (q.cons e) = walkLinks D q ++ [⟨(u, v), e.down⟩] := rfl
/-- Concatenating two directed walks concatenates their traversed link lists. -/
@[simp, grind =] theorem walkLinks_comp {V : Type*} (D : Digraph V) {o u d : V}
    (p : TauCeti.ArrowWalk D.AdjHom o u) (q : TauCeti.ArrowWalk D.AdjHom u d) :
    walkLinks D (p.comp q) = walkLinks D p ++ walkLinks D q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | cons q e ih =>
    change walkLinks D (TauCeti.ArrowWalk.cons (p.comp q) e) =
      walkLinks D p ++ walkLinks D (TauCeti.ArrowWalk.cons q e)
    rw [walkLinks_cons, walkLinks_cons, ih, List.append_assoc]
/-- `walkLinks D p` agrees with mapping `TauCeti.ArrowWalk.arrows` by `Digraph.sigmaAdjHomEquiv`. -/
theorem walkLinks_eq_map_arrows {V : Type*} (D : Digraph V) {o d : V}
    (p : TauCeti.ArrowWalk D.AdjHom o d) :
    walkLinks D p = p.arrows.map (Digraph.sigmaAdjHomEquiv D) := by
  induction p with
  | nil =>
    change walkLinks D (.nil o) = (TauCeti.ArrowWalk.nil o).arrows.map (Digraph.sigmaAdjHomEquiv D)
    rw [walkLinks_nil, TauCeti.ArrowWalk.arrows_nil, List.map_nil]; rfl
  | cons q e ih =>
    change walkLinks D (TauCeti.ArrowWalk.cons q e) =
      (TauCeti.ArrowWalk.cons q e).arrows.map (Digraph.sigmaAdjHomEquiv D)
    rw [walkLinks_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append, ih, List.map_singleton]
    congr 2; apply Subtype.ext; simp
/-- The number of links in `walkLinks D p` equals the walk length `p.length`. -/
@[simp] theorem length_walkLinks {V : Type*} (D : Digraph V) {o d : V}
    (p : TauCeti.ArrowWalk D.AdjHom o d) : (walkLinks D p).length = p.length := by
  induction p with
  | nil => rfl
  | cons q e ih =>
    change (walkLinks D (TauCeti.ArrowWalk.cons q e)).length = (TauCeti.ArrowWalk.cons q e).length
    rw [walkLinks_cons, List.length_append, ih]; rfl
/-- The link list `walkLinks D p` is empty if and only if `p` has length zero. -/
@[simp] theorem walkLinks_eq_nil_iff {V : Type*} (D : Digraph V) {o d : V}
    (p : TauCeti.ArrowWalk D.AdjHom o d) : walkLinks D p = [] ↔ p.length = 0 := by
  rw [← List.length_eq_zero_iff, length_walkLinks]

/-- Total travel time along a directed walk `p` under link travel times `τ : LinkArc D → ℝ`. -/
def routeTravelTime {V : Type*} (D : Digraph V) (τ : LinkArc D → ℝ) {o : V} :
    ∀ {d : V}, TauCeti.ArrowWalk D.AdjHom o d → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ u v q e => routeTravelTime D τ q + τ ⟨(u, v), e.down⟩
/-- The travel time of the trivial zero-step walk is `0`. -/
@[simp, grind =] theorem routeTravelTime_nil {V : Type*} (D : Digraph V) (τ : LinkArc D → ℝ)
    (o : V) : routeTravelTime D τ (.nil o) = 0 := rfl
/-- Extending a walk by a directed arc adds that arc's travel time. -/
@[simp, grind =] theorem routeTravelTime_cons {V : Type*} (D : Digraph V) (τ : LinkArc D → ℝ)
    {o u v : V} (q : TauCeti.ArrowWalk D.AdjHom o u) (e : D.AdjHom u v) :
    routeTravelTime D τ (q.cons e) = routeTravelTime D τ q + τ ⟨(u, v), e.down⟩ := rfl
/-- Route travel time is additive under walk concatenation. -/
@[simp, grind =] theorem routeTravelTime_comp {V : Type*} (D : Digraph V) (τ : LinkArc D → ℝ)
    {o u d : V} (p : TauCeti.ArrowWalk D.AdjHom o u) (q : TauCeti.ArrowWalk D.AdjHom u d) :
    routeTravelTime D τ (p.comp q) = routeTravelTime D τ p + routeTravelTime D τ q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | cons q e ih =>
    change routeTravelTime D τ (TauCeti.ArrowWalk.cons (p.comp q) e) =
      routeTravelTime D τ p + routeTravelTime D τ (TauCeti.ArrowWalk.cons q e)
    rw [routeTravelTime_cons, routeTravelTime_cons, ih, add_assoc]
/-- `routeTravelTime D τ p` equals the sum of `τ` over the traversed link list `walkLinks D p`. -/
theorem routeTravelTime_eq_sum_walkLinks {V : Type*} (D : Digraph V) (τ : LinkArc D → ℝ)
    {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) :
    routeTravelTime D τ p = ((walkLinks D p).map τ).sum := by
  induction p with
  | nil => rfl
  | cons q e ih =>
    change routeTravelTime D τ (TauCeti.ArrowWalk.cons q e) =
      ((walkLinks D (TauCeti.ArrowWalk.cons q e)).map τ).sum
    rw [routeTravelTime_cons, walkLinks_cons, List.map_append, List.sum_append, ih]
    change _ = _ + (τ ⟨(_, _), e.down⟩ + 0); ring
/-- `routeTravelTime D τ p` coincides with `Quiver.Path.addWeight` on the adjacency quiver of
`D`. -/
theorem routeTravelTime_eq_addWeight {V : Type*} (D : Digraph V) (τ : LinkArc D → ℝ)
    {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) :
    routeTravelTime D τ p =
      @Quiver.Path.addWeight V ⟨D.AdjHom⟩ ℝ _ (fun {u v} e ↦ τ ⟨(u, v), e.down⟩) o d p := by
  induction p with
  | nil => simp [routeTravelTime, @Quiver.Path.addWeight_nil V ⟨D.AdjHom⟩]
  | cons q e ih =>
    change routeTravelTime D τ (TauCeti.ArrowWalk.cons q e) =
      @Quiver.Path.addWeight V ⟨D.AdjHom⟩ ℝ _ (fun {u v} e ↦ τ ⟨(u, v), e.down⟩) o _
        (@Quiver.Path.cons V ⟨D.AdjHom⟩ _ _ _ q e)
    rw [routeTravelTime_cons, @Quiver.Path.addWeight_cons V ⟨D.AdjHom⟩, ih]
/-- Route travel times are non-negative whenever all link travel times are non-negative. -/
theorem routeTravelTime_nonneg {V : Type*} {D : Digraph V} {τ : LinkArc D → ℝ}
    (hτ : ∀ e, 0 ≤ τ e) {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) :
    0 ≤ routeTravelTime D τ p := by
  induction p with
  | nil => exact le_rfl
  | cons q e ih => exact add_nonneg ih (hτ _)
/-- Any positive-length walk has strictly positive travel time when all link travel times are
strictly positive. -/
theorem routeTravelTime_pos {V : Type*} {D : Digraph V} {τ : LinkArc D → ℝ}
    (hτ : ∀ e, 0 < τ e) {o d : V} {p : TauCeti.ArrowWalk D.AdjHom o d} (hp : 0 < p.length) :
    0 < routeTravelTime D τ p := by
  induction p with
  | nil => cases hp
  | cons q e _ =>
    exact add_pos_of_nonneg_of_pos (routeTravelTime_nonneg (fun a ↦ (hτ a).le) q) (hτ _)
/-- Any walk between distinct vertices has strictly positive travel time when all link travel
times are strictly positive. -/
theorem routeTravelTime_pos_of_ne {V : Type*} {D : Digraph V} {τ : LinkArc D → ℝ}
    (hτ : ∀ e, 0 < τ e) {o d : V} (hod : o ≠ d) (p : TauCeti.ArrowWalk D.AdjHom o d) :
    0 < routeTravelTime D τ p :=
  routeTravelTime_pos hτ (Nat.pos_of_ne_zero fun hlen ↦
    hod (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ o d p hlen))
/-- Route travel time is monotone with respect to pointwise link travel times. -/
theorem routeTravelTime_mono {V : Type*} (D : Digraph V) {τ₁ τ₂ : LinkArc D → ℝ}
    (hτ : ∀ e, τ₁ e ≤ τ₂ e) {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) :
    routeTravelTime D τ₁ p ≤ routeTravelTime D τ₂ p := by
  induction p with
  | nil => exact le_rfl
  | cons q e ih => exact add_le_add ih (hτ _)
/-- Route travel time along any fixed walk `p` depends continuously on the link travel-time
vector `τ : LinkArc D → ℝ`. -/
theorem continuous_routeTravelTime {V : Type*} (D : Digraph V) {o d : V}
    (p : TauCeti.ArrowWalk D.AdjHom o d) :
    Continuous (fun τ : LinkArc D → ℝ ↦ routeTravelTime D τ p) := by
  induction p with
  | nil => exact continuous_const
  | cons q e ih => exact ih.add (continuous_apply _)

/-- Prefix of a list `l` up to and including the first occurrence of `k`, or `[]` when `k ∉ l`. -/
def takeThroughFirst {α : Type*} [DecidableEq α] (k : α) : List α → List α
  | [] => []
  | e :: es => if e = k then [e] else if k ∈ es then e :: takeThroughFirst k es else []
/-- `takeThroughFirst` on the empty list is empty. -/
@[simp, grind =] theorem takeThroughFirst_nil {α : Type*} [DecidableEq α] (k : α) :
    takeThroughFirst k ([] : List α) = [] := rfl
/-- `takeThroughFirst` step rule on a non-empty list `e :: es`. -/
@[simp] theorem takeThroughFirst_cons {α : Type*} [DecidableEq α] (k e : α) (es : List α) :
    takeThroughFirst k (e :: es) =
      if e = k then [e] else if k ∈ es then e :: takeThroughFirst k es else [] := rfl
/-- When `k ∉ l`, `takeThroughFirst k l` is empty. -/
theorem takeThroughFirst_of_notMem {α : Type*} [DecidableEq α] {k : α} {l : List α} (hk : k ∉ l) :
    takeThroughFirst k l = [] := by
  induction l with
  | nil => rfl
  | cons e es _ =>
    rw [List.mem_cons, not_or] at hk
    have hne : e ≠ k := Ne.symm hk.1
    simp [hne, hk.2]
/-- When `k ∈ l`, `k` belongs to `takeThroughFirst k l`. -/
theorem mem_takeThroughFirst_of_mem {α : Type*} [DecidableEq α] {k : α} {l : List α} (hk : k ∈ l) :
    k ∈ takeThroughFirst k l := by
  induction l with
  | nil => cases hk
  | cons e es ih =>
    rw [takeThroughFirst_cons]
    by_cases hek : e = k
    · simp [hek]
    · have hkes : k ∈ es := (List.mem_cons.mp hk).resolve_left (Ne.symm hek)
      simp [hek, hkes, ih hkes]
/-- `takeThroughFirst k l` is always a prefix of `l`. -/
theorem takeThroughFirst_isPrefix {α : Type*} [DecidableEq α] (k : α) (l : List α) :
    takeThroughFirst k l <+: l := by
  induction l with
  | nil => exact List.nil_prefix
  | cons e es ih =>
    rw [takeThroughFirst_cons]
    split_ifs with hek hkes
    · exact ⟨es, rfl⟩
    · obtain ⟨rest, hrest⟩ := ih; exact ⟨rest, by simp [hrest]⟩
    · exact List.nil_prefix

/-- Travel time along walk `p` from origin `o` up to exiting the first occurrence of link `k` in
`walkLinks D p`, or `0` if `k` does not lie on `p`. -/
def prefixExitTime {V : Type*} [DecidableEq V] (D : Digraph V) (τ : LinkArc D → ℝ)
    {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) : ℝ :=
  ((takeThroughFirst k (walkLinks D p)).map τ).sum
/-- Definitional unfolding of `prefixExitTime`. -/
lemma prefixExitTime_def {V : Type*} [DecidableEq V] (D : Digraph V) (τ : LinkArc D → ℝ)
    {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) :
    prefixExitTime D τ p k = ((takeThroughFirst k (walkLinks D p)).map τ).sum := rfl
/-- On a trivial walk, `prefixExitTime` is `0` at every link. -/
@[simp, grind =] theorem prefixExitTime_nil {V : Type*} [DecidableEq V] (D : Digraph V)
    (τ : LinkArc D → ℝ) (o : V) (k : LinkArc D) : prefixExitTime D τ (.nil o) k = 0 := rfl
/-- If link `k` is not traversed by `p`, then `prefixExitTime D τ p k = 0`. -/
theorem prefixExitTime_of_notMem {V : Type*} [DecidableEq V] (D : Digraph V) (τ : LinkArc D → ℝ)
    {o d : V} {p : TauCeti.ArrowWalk D.AdjHom o d} {k : LinkArc D} (hk : k ∉ walkLinks D p) :
    prefixExitTime D τ p k = 0 := by
  rw [prefixExitTime_def, takeThroughFirst_of_notMem hk, List.map_nil, List.sum_nil]

private lemma sum_map_nonneg {α : Type*} {τ : α → ℝ} (hτ : ∀ e, 0 ≤ τ e) (l : List α) :
    0 ≤ (l.map τ).sum :=
  List.sum_nonneg fun _ hx ↦ by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; exact hτ e

private lemma continuous_list_sum_map {α : Type*} (l : List α) :
    Continuous (fun τ : α → ℝ ↦ (l.map τ).sum) := by
  induction l with
  | nil => exact continuous_const
  | cons e es ih => simp only [List.map_cons, List.sum_cons]; exact (continuous_apply e).add ih

/-- Under non-negative link travel times, `prefixExitTime D τ p k` is non-negative. -/
theorem prefixExitTime_nonneg {V : Type*} [DecidableEq V] {D : Digraph V} {τ : LinkArc D → ℝ}
    (hτ : ∀ e, 0 ≤ τ e) {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) :
    0 ≤ prefixExitTime D τ p k := sum_map_nonneg hτ _
/-- Under non-negative link travel times, `prefixExitTime D τ p k` never exceeds the full route
travel time `routeTravelTime D τ p`. -/
theorem prefixExitTime_le_routeTravelTime {V : Type*} [DecidableEq V] {D : Digraph V}
    {τ : LinkArc D → ℝ} (hτ : ∀ e, 0 ≤ τ e) {o d : V}
    (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) :
    prefixExitTime D τ p k ≤ routeTravelTime D τ p := by
  obtain ⟨rest, hrest⟩ := takeThroughFirst_isPrefix k (walkLinks D p)
  rw [routeTravelTime_eq_sum_walkLinks, ← hrest, List.map_append, List.sum_append,
    ← prefixExitTime_def]
  exact le_add_of_nonneg_right (sum_map_nonneg hτ rest)
/-- Under strictly positive link travel times, `prefixExitTime D τ p k` is strictly positive
whenever link `k` lies on walk `p`. -/
theorem prefixExitTime_pos {V : Type*} [DecidableEq V] {D : Digraph V} {τ : LinkArc D → ℝ}
    (hτ : ∀ e, 0 < τ e) {o d : V} {p : TauCeti.ArrowWalk D.AdjHom o d} {k : LinkArc D}
    (hk : k ∈ walkLinks D p) : 0 < prefixExitTime D τ p k := by
  have hk_pref : k ∈ takeThroughFirst k (walkLinks D p) := mem_takeThroughFirst_of_mem hk
  have hle : ∀ l : List (LinkArc D), k ∈ l → τ k ≤ (l.map τ).sum := fun l hl ↦ by
    induction l with
    | nil => cases hl
    | cons e es ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hl with rfl | hes
      · exact le_add_of_nonneg_right (sum_map_nonneg (fun a ↦ (hτ a).le) es)
      · exact (ih hes).trans (le_add_of_nonneg_left (hτ e).le)
  exact (hτ k).trans_le (hle _ hk_pref)
/-- `prefixExitTime D τ p k` depends continuously on the link travel-time vector `τ`. -/
theorem continuous_prefixExitTime {V : Type*} [DecidableEq V] (D : Digraph V) {o d : V}
    (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) :
    Continuous (fun τ : LinkArc D → ℝ ↦ prefixExitTime D τ p k) :=
  continuous_list_sum_map (takeThroughFirst k (walkLinks D p))

/-- Extended travel time `θ_{ik} ∈ ℝ≥0∞` from origin `o` to sensor link `k` along walk `p`, equal
to `ENNReal.ofReal (prefixExitTime D τ p k)` when `k` lies on `p` and `⊤` (`∞`) otherwise. -/
noncomputable def sensorArrivalTime {V : Type*} [DecidableEq V] (D : Digraph V)
    (τ : LinkArc D → ℝ) {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) : ℝ≥0∞ :=
  if k ∈ walkLinks D p then ENNReal.ofReal (prefixExitTime D τ p k) else ⊤
/-- Definitional unfolding of `sensorArrivalTime`. -/
lemma sensorArrivalTime_def {V : Type*} [DecidableEq V] (D : Digraph V) (τ : LinkArc D → ℝ)
    {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) :
    sensorArrivalTime D τ p k =
      if k ∈ walkLinks D p then ENNReal.ofReal (prefixExitTime D τ p k) else ⊤ := rfl
/-- Evaluation of `sensorArrivalTime` when link `k` lies on walk `p`. -/
theorem sensorArrivalTime_of_mem {V : Type*} [DecidableEq V] (D : Digraph V) (τ : LinkArc D → ℝ)
    {o d : V} {p : TauCeti.ArrowWalk D.AdjHom o d} {k : LinkArc D} (hk : k ∈ walkLinks D p) :
    sensorArrivalTime D τ p k = ENNReal.ofReal (prefixExitTime D τ p k) := by
  simp [sensorArrivalTime_def, hk]
/-- Evaluation of `sensorArrivalTime` when link `k` does not lie on walk `p`. -/
theorem sensorArrivalTime_of_notMem {V : Type*} [DecidableEq V] (D : Digraph V)
    (τ : LinkArc D → ℝ) {o d : V} {p : TauCeti.ArrowWalk D.AdjHom o d} {k : LinkArc D}
    (hk : k ∉ walkLinks D p) : sensorArrivalTime D τ p k = ⊤ := by simp [sensorArrivalTime_def, hk]
/-- `sensorArrivalTime D τ p k` equals `⊤` if and only if link `k` is not traversed by `p`. -/
@[simp, grind =] theorem sensorArrivalTime_eq_top_iff {V : Type*} [DecidableEq V] (D : Digraph V)
    (τ : LinkArc D → ℝ) {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) :
    sensorArrivalTime D τ p k = ⊤ ↔ k ∉ walkLinks D p := by
  rw [sensorArrivalTime_def]; split_ifs with hk
  · exact iff_of_false ENNReal.ofReal_ne_top (fun hnot ↦ hnot hk)
  · exact iff_of_true rfl hk
/-- `sensorArrivalTime D τ p k` is finite (`< ⊤`) if and only if link `k` lies on `p`. -/
theorem sensorArrivalTime_lt_top_iff {V : Type*} [DecidableEq V] (D : Digraph V)
    (τ : LinkArc D → ℝ) {o d : V} (p : TauCeti.ArrowWalk D.AdjHom o d) (k : LinkArc D) :
    sensorArrivalTime D τ p k < ⊤ ↔ k ∈ walkLinks D p := by
  rw [lt_top_iff_ne_top, ne_eq, sensorArrivalTime_eq_top_iff, not_not]
/-- Under non-negative link travel times, `toReal` of `sensorArrivalTime D τ p k` recovers
`prefixExitTime D τ p k` whenever `k ∈ walkLinks D p`. -/
theorem toReal_sensorArrivalTime_of_mem {V : Type*} [DecidableEq V] {D : Digraph V}
    {τ : LinkArc D → ℝ} (hτ : ∀ e, 0 ≤ τ e) {o d : V}
    {p : TauCeti.ArrowWalk D.AdjHom o d} {k : LinkArc D} (hk : k ∈ walkLinks D p) :
    (sensorArrivalTime D τ p k).toReal = prefixExitTime D τ p k := by
  rw [sensorArrivalTime_of_mem D τ hk, ENNReal.toReal_ofReal (prefixExitTime_nonneg hτ p k)]
/-- Under non-negative link travel times, when link `k` lies on `p`, `sensorArrivalTime D τ p k`
is bounded above by `ENNReal.ofReal (routeTravelTime D τ p)`. -/
theorem sensorArrivalTime_le_ofReal_routeTravelTime {V : Type*} [DecidableEq V] {D : Digraph V}
    {τ : LinkArc D → ℝ} (hτ : ∀ e, 0 ≤ τ e) {o d : V}
    {p : TauCeti.ArrowWalk D.AdjHom o d} {k : LinkArc D} (hk : k ∈ walkLinks D p) :
    sensorArrivalTime D τ p k ≤ ENNReal.ofReal (routeTravelTime D τ p) := by
  rw [sensorArrivalTime_of_mem D τ hk]
  exact ENNReal.ofReal_le_ofReal (prefixExitTime_le_routeTravelTime hτ p k)

/-- Dynamic route-database update with capacity bound `ρ`: inserts route `r` into `R` when `r ∉ R`
and `R.card < ρ`, and leaves `R` unchanged otherwise. -/
def insertRouteBounded {α : Type*} [DecidableEq α] (ρ : ℕ) (R : Finset α) (r : α) : Finset α :=
  if r ∈ R then R else if R.card < ρ then insert r R else R
/-- Definitional unfolding of `insertRouteBounded`. -/
lemma insertRouteBounded_def {α : Type*} [DecidableEq α] (ρ : ℕ) (R : Finset α) (r : α) :
    insertRouteBounded ρ R r = if r ∈ R then R else if R.card < ρ then insert r R else R := rfl
/-- `insertRouteBounded` preserves the cardinality cap `R.card ≤ ρ`. -/
theorem card_insertRouteBounded_le {α : Type*} [DecidableEq α] {ρ : ℕ} {R : Finset α}
    (hR : R.card ≤ ρ) (r : α) : (insertRouteBounded ρ R r).card ≤ ρ := by
  rw [insertRouteBounded_def]; split_ifs with hr hlt
  · exact hR
  · rw [Finset.card_insert_of_notMem hr]; exact Nat.succ_le_of_lt hlt
  · exact hR
/-- `insertRouteBounded` is inflationary (`R ⊆ insertRouteBounded ρ R r`). -/
theorem subset_insertRouteBounded {α : Type*} [DecidableEq α] (ρ : ℕ) (R : Finset α) (r : α) :
    R ⊆ insertRouteBounded ρ R r := by
  rw [insertRouteBounded_def]; split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert r R
  · exact Finset.Subset.rfl
/-- Every existing member of `R` remains in `insertRouteBounded ρ R r`. -/
theorem mem_insertRouteBounded_of_mem {α : Type*} [DecidableEq α] (ρ : ℕ) {R : Finset α}
    {x : α} (hx : x ∈ R) (r : α) : x ∈ insertRouteBounded ρ R r :=
  subset_insertRouteBounded ρ R r hx
/-- `insertRouteBounded` preserves nonemptiness of the route database. -/
theorem insertRouteBounded_nonempty {α : Type*} [DecidableEq α] (ρ : ℕ) {R : Finset α}
    (hR : R.Nonempty) (r : α) : (insertRouteBounded ρ R r).Nonempty :=
  hR.mono (subset_insertRouteBounded ρ R r)
/-- Whenever `R.card < ρ`, the candidate route `r` belongs to `insertRouteBounded ρ R r`. -/
theorem mem_insertRouteBounded_of_card_lt {α : Type*} [DecidableEq α] {ρ : ℕ} {R : Finset α}
    (hR : R.card < ρ) (r : α) : r ∈ insertRouteBounded ρ R r := by
  rw [insertRouteBounded_def]; split_ifs with hr
  · exact hr
  · exact Finset.mem_insert_self r R

end NetworkAndRoutes

/-! ### 2. Simultaneous and Sequential Bi-Level DODE Objectives -/

section BiLevelObjectives

/-- Upper-level objective of the simultaneous bi-level DODE problem across `T` time frames:
$\beta_1 \|\mathbf{c} - \tilde{\mathbf{c}}\|_2 + \beta_2 \|\mathbf{X} - \tilde{\mathbf{X}}\|_2$. -/
noncomputable def simultaneousDodeObjective {Q W : Type*} [Fintype Q] [Fintype W] {T : ℕ}
    (β₁ β₂ : ℝ) (c cObs : Q × Fin T → ℝ) (X XPrior : W × Fin T → ℝ) : ℝ :=
  β₁ * ‖WithLp.toLp 2 (c - cObs)‖ + β₂ * ‖WithLp.toLp 2 (X - XPrior)‖
/-- Definitional unfolding of `simultaneousDodeObjective`. -/
lemma simultaneousDodeObjective_def {Q W : Type*} [Fintype Q] [Fintype W] {T : ℕ}
    (β₁ β₂ : ℝ) (c cObs : Q × Fin T → ℝ) (X XPrior : W × Fin T → ℝ) :
    simultaneousDodeObjective β₁ β₂ c cObs X XPrior =
      β₁ * ‖WithLp.toLp 2 (c - cObs)‖ + β₂ * ‖WithLp.toLp 2 (X - XPrior)‖ := rfl

/-- Upper-level objective of the sequential single-frame DODE problem:
$\beta_1 \|\mathbf{c} - \tilde{\mathbf{c}}_t\|_2 +
\beta_2 \|\mathbf{X}_t - \tilde{\mathbf{X}}_t\|_2$. -/
noncomputable def sequentialDodeObjective {Q W : Type*} [Fintype Q] [Fintype W]
    (β₁ β₂ : ℝ) (c cObs : Q → ℝ) (X XPrior : W → ℝ) : ℝ :=
  β₁ * ‖WithLp.toLp 2 (c - cObs)‖ + β₂ * ‖WithLp.toLp 2 (X - XPrior)‖
/-- Definitional unfolding of `sequentialDodeObjective`. -/
lemma sequentialDodeObjective_def {Q W : Type*} [Fintype Q] [Fintype W]
    (β₁ β₂ : ℝ) (c cObs : Q → ℝ) (X XPrior : W → ℝ) :
    sequentialDodeObjective β₁ β₂ c cObs X XPrior =
      β₁ * ‖WithLp.toLp 2 (c - cObs)‖ + β₂ * ‖WithLp.toLp 2 (X - XPrior)‖ := rfl

/-- Non-negativity of `simultaneousDodeObjective` for non-negative weights `β₁, β₂`. -/
theorem simultaneousDodeObjective_nonneg {Q W : Type*} [Fintype Q] [Fintype W] {T : ℕ}
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (c cObs : Q × Fin T → ℝ) (X XPrior : W × Fin T → ℝ) :
    0 ≤ simultaneousDodeObjective β₁ β₂ c cObs X XPrior :=
  add_nonneg (mul_nonneg hβ₁ (norm_nonneg _)) (mul_nonneg hβ₂ (norm_nonneg _))
/-- Non-negativity of `sequentialDodeObjective` for non-negative weights `β₁, β₂`. -/
theorem sequentialDodeObjective_nonneg {Q W : Type*} [Fintype Q] [Fintype W]
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (c cObs : Q → ℝ) (X XPrior : W → ℝ) :
    0 ≤ sequentialDodeObjective β₁ β₂ c cObs X XPrior :=
  add_nonneg (mul_nonneg hβ₁ (norm_nonneg _)) (mul_nonneg hβ₂ (norm_nonneg _))
/-- For strictly positive weights `β₁, β₂ > 0`, `simultaneousDodeObjective` vanishes if and only
if the simulated counts match observations and the OD matrix matches the prior across all frames. -/
theorem simultaneousDodeObjective_eq_zero_iff {Q W : Type*} [Fintype Q] [Fintype W] {T : ℕ}
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (c cObs : Q × Fin T → ℝ) (X XPrior : W × Fin T → ℝ) :
    simultaneousDodeObjective β₁ β₂ c cObs X XPrior = 0 ↔ c = cObs ∧ X = XPrior := by
  rw [simultaneousDodeObjective_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hβ₁.le (norm_nonneg _))
      (mul_nonneg hβ₂.le (norm_nonneg _)),
    mul_eq_zero, mul_eq_zero, or_iff_right hβ₁.ne', or_iff_right hβ₂.ne',
    norm_eq_zero, norm_eq_zero, WithLp.toLp_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero, sub_eq_zero]
/-- For strictly positive weights `β₁, β₂ > 0`, `sequentialDodeObjective` vanishes if and only if
`c = cObs` and `X = XPrior`. -/
theorem sequentialDodeObjective_eq_zero_iff {Q W : Type*} [Fintype Q] [Fintype W]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (c cObs : Q → ℝ) (X XPrior : W → ℝ) :
    sequentialDodeObjective β₁ β₂ c cObs X XPrior = 0 ↔ c = cObs ∧ X = XPrior := by
  rw [sequentialDodeObjective_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hβ₁.le (norm_nonneg _))
      (mul_nonneg hβ₂.le (norm_nonneg _)),
    mul_eq_zero, mul_eq_zero, or_iff_right hβ₁.ne', or_iff_right hβ₂.ne',
    norm_eq_zero, norm_eq_zero, WithLp.toLp_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma norm_toLp_prod_fin_one {α : Type*} [Fintype α] (v : α × Fin 1 → ℝ) :
    ‖WithLp.toLp 2 v‖ = ‖WithLp.toLp 2 (fun a ↦ v (a, 0))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_one fun t ↦ ‖(WithLp.toLp 2 v) (a, t)‖ ^ 2

/-- On a single time horizon `T = 1` (`Fin 1`), the simultaneous DODE objective coincides with the
sequential single-frame DODE objective at `t = 0`. -/
theorem simultaneousDodeObjective_fin_one {Q W : Type*} [Fintype Q] [Fintype W]
    (β₁ β₂ : ℝ) (c cObs : Q × Fin 1 → ℝ) (X XPrior : W × Fin 1 → ℝ) :
    simultaneousDodeObjective β₁ β₂ c cObs X XPrior =
      sequentialDodeObjective β₁ β₂ (fun q ↦ c (q, 0)) (fun q ↦ cObs (q, 0))
        (fun w ↦ X (w, 0)) (fun w ↦ XPrior (w, 0)) := by
  rw [simultaneousDodeObjective_def, sequentialDodeObjective_def,
    norm_toLp_prod_fin_one (c - cObs), norm_toLp_prod_fin_one (X - XPrior)]; rfl

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a u)
    have hu0 : 0 ≤ ∑ i ∈ u, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_toLp_prod_le_sum_slice {α : Type*} [Fintype α] {T : ℕ} (v : α × Fin T → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ t : Fin T, ‖WithLp.toLp 2 (fun a ↦ v (a, t))‖ := by
  have hlhs : 0 ≤ ‖WithLp.toLp 2 v‖ := norm_nonneg _
  have hrhs : 0 ≤ ∑ t : Fin T, ‖WithLp.toLp 2 (fun a ↦ v (a, t))‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [← sq_le_sq₀ hlhs hrhs, EuclideanSpace.real_norm_sq_eq]
  have hslice : ∑ p : α × Fin T, ((WithLp.toLp 2 v) p) ^ 2 =
      ∑ t : Fin T, ‖WithLp.toLp 2 (fun a ↦ v (a, t))‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hslice]
  exact sum_sq_le_sq_sum_nonneg Finset.univ fun _ _ ↦ norm_nonneg _

/-- Temporal subadditivity: for non-negative weights `β₁, β₂ ≥ 0`, the simultaneous DODE objective
is bounded above by the sum of the sequential single-frame objectives over `t : Fin T`. -/
theorem simultaneousDodeObjective_le_sum_sequential {Q W : Type*} [Fintype Q] [Fintype W] {T : ℕ}
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (c cObs : Q × Fin T → ℝ) (X XPrior : W × Fin T → ℝ) :
    simultaneousDodeObjective β₁ β₂ c cObs X XPrior ≤
      ∑ t : Fin T,
        sequentialDodeObjective β₁ β₂ (fun q ↦ c (q, t)) (fun q ↦ cObs (q, t))
          (fun w ↦ X (w, t)) (fun w ↦ XPrior (w, t)) := by
  have hc := mul_le_mul_of_nonneg_left (norm_toLp_prod_le_sum_slice (c - cObs)) hβ₁
  have hX := mul_le_mul_of_nonneg_left (norm_toLp_prod_le_sum_slice (X - XPrior)) hβ₂
  rw [Finset.mul_sum] at hc hX
  calc
    simultaneousDodeObjective β₁ β₂ c cObs X XPrior
      ≤ (∑ t : Fin T, β₁ * ‖WithLp.toLp 2 (fun q ↦ (c - cObs) (q, t))‖) +
          ∑ t : Fin T, β₂ * ‖WithLp.toLp 2 (fun w ↦ (X - XPrior) (w, t))‖ := add_le_add hc hX
    _ = ∑ t : Fin T,
          sequentialDodeObjective β₁ β₂ (fun q ↦ c (q, t)) (fun q ↦ cObs (q, t))
            (fun w ↦ X (w, t)) (fun w ↦ XPrior (w, t)) := by
        rw [← Finset.sum_add_distrib]; rfl

end BiLevelObjectives

/-! ### 3. Logit Route Choice, Uniform-Departure Sensor Crossing Law, and Assignment Matrix -/

section LogitAndAssignment

/-- Multinomial logit route-choice probability $P_i = \exp(\gamma \theta_i) /
\sum_{s \in R} \exp(\gamma \theta_s)$ for route `i` in finite route set `R` with sensitivity
parameter `γ` and route costs `θ`. -/
noncomputable def logitRouteProb {ι : Type*} (R : Finset ι) (γ : ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  R.softmax (fun s ↦ γ * θ s) i
/-- Definitional unfolding of `logitRouteProb` in terms of `Finset.softmax`. -/
lemma logitRouteProb_def {ι : Type*} (R : Finset ι) (γ : ℝ) (θ : ι → ℝ) (i : ι) :
    logitRouteProb R γ θ i = R.softmax (fun s ↦ γ * θ s) i := rfl
/-- Explicit exponential ratio formula for `logitRouteProb`. -/
theorem logitRouteProb_eq_div {ι : Type*} (R : Finset ι) (γ : ℝ) (θ : ι → ℝ) (i : ι) :
    logitRouteProb R γ θ i = Real.exp (γ * θ i) / ∑ s ∈ R, Real.exp (γ * θ s) := rfl
/-- `logitRouteProb` is non-negative for all route sets and parameters. -/
theorem logitRouteProb_nonneg {ι : Type*} (R : Finset ι) (γ : ℝ) (θ : ι → ℝ) (i : ι) :
    0 ≤ logitRouteProb R γ θ i := R.softmax_nonneg _ i
/-- Every route `i ∈ R` receives strictly positive logit selection probability. -/
theorem logitRouteProb_pos {ι : Type*} {R : Finset ι} (γ : ℝ) (θ : ι → ℝ) {i : ι} (hi : i ∈ R) :
    0 < logitRouteProb R γ θ i := R.softmax_pos ⟨i, hi⟩ _ i
/-- Every route `i ∈ R` receives logit selection probability at most `1`. -/
theorem logitRouteProb_le_one {ι : Type*} {R : Finset ι} (γ : ℝ) (θ : ι → ℝ) {i : ι}
    (hi : i ∈ R) : logitRouteProb R γ θ i ≤ 1 := R.softmax_le_one _ hi
/-- Logit route-choice probabilities sum to `1` over any nonempty route set `R`. -/
@[simp, grind =] theorem sum_logitRouteProb_eq_one {ι : Type*} {R : Finset ι} (hR : R.Nonempty)
    (γ : ℝ) (θ : ι → ℝ) : ∑ i ∈ R, logitRouteProb R γ θ i = 1 := R.sum_softmax hR _
/-- On any nonempty route set `R`, `logitRouteProb R γ θ` defines a probability simplex weight
(`Finset.IsSimplexWeightOn`). -/
theorem isSimplexWeightOn_logitRouteProb {ι : Type*} {R : Finset ι} (hR : R.Nonempty) (γ : ℝ)
    (θ : ι → ℝ) : R.IsSimplexWeightOn (logitRouteProb R γ θ) := R.isSimplexWeightOn_softmax hR _
/-- At zero cost sensitivity (`γ = 0`), `logitRouteProb` assigns uniform weight `1 / R.card` on
any nonempty route set `R`. -/
theorem logitRouteProb_zero {ι : Type*} {R : Finset ι} (hR : R.Nonempty) (θ : ι → ℝ) (i : ι) :
    logitRouteProb R 0 θ i = 1 / (R.card : ℝ) := by
  have h0 : (fun s : ι ↦ (0 : ℝ) * θ s) = fun _ ↦ (0 : ℝ) := by ext; ring
  rw [logitRouteProb_def, h0, R.softmax_const hR 0 i, one_div]
/-- On any nonempty route set `R`, logit route-choice probabilities are invariant under adding a
uniform constant `c` to all route travel times. -/
@[simp] theorem logitRouteProb_add_const {ι : Type*} {R : Finset ι} (hR : R.Nonempty) (γ : ℝ)
    (θ : ι → ℝ) (c : ℝ) (i : ι) :
    logitRouteProb R γ (fun s ↦ θ s + c) i = logitRouteProb R γ θ i := by
  rw [logitRouteProb_eq_div, logitRouteProb_eq_div,
    div_eq_div_iff (R.sum_exp_pos hR _).ne' (R.sum_exp_pos hR _).ne']
  have hexp : ∀ s, Real.exp (γ * (θ s + c)) = Real.exp (γ * θ s) * Real.exp (γ * c) := fun s ↦ by
    rw [← Real.exp_add]; ring_nf
  simp_rw [hexp, ← Finset.sum_mul]; ring

/-- For non-positive sensitivity `γ ≤ 0`, increasing route `i`'s cost while non-increasing the
costs of other routes in `R` does not increase `logitRouteProb` at `i`. -/
theorem logitRouteProb_anti_of_nonpos {ι : Type*} {R : Finset ι} {γ : ℝ} (hγ : γ ≤ 0)
    {θ₁ θ₂ : ι → ℝ} {i : ι} (hi : i ∈ R) (hθi : θ₁ i ≤ θ₂ i)
    (hother : ∀ s ∈ R, s ≠ i → θ₂ s ≤ θ₁ s) :
    logitRouteProb R γ θ₂ i ≤ logitRouteProb R γ θ₁ i := by
  classical
  set a₁ := Real.exp (γ * θ₁ i); set a₂ := Real.exp (γ * θ₂ i)
  set B₁ := ∑ s ∈ R.erase i, Real.exp (γ * θ₁ s); set B₂ := ∑ s ∈ R.erase i, Real.exp (γ * θ₂ s)
  have ha₂_le_a₁ : a₂ ≤ a₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hθi hγ)
  have hB₁_le_B₂ : B₁ ≤ B₂ := Finset.sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left
      (hother s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs)) hγ)
  have hB₁_nonneg : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hB₂_nonneg : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  have ha₁_pos : 0 < a₁ := Real.exp_pos _; have ha₂_pos : 0 < a₂ := Real.exp_pos _
  rw [logitRouteProb_eq_div, logitRouteProb_eq_div, ← Finset.add_sum_erase R _ hi,
    ← Finset.add_sum_erase R _ hi]
  change a₂ / (a₂ + B₂) ≤ a₁ / (a₁ + B₁)
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg ha₂_pos hB₂_nonneg)
    (add_pos_of_pos_of_nonneg ha₁_pos hB₁_nonneg)]
  nlinarith

/-- For strictly negative sensitivity `γ < 0` on a route set containing at least one alternative
route `j ∈ R` with `j ≠ i`, strictly increasing route `i`'s cost while keeping other routes' costs
no larger strictly decreases `logitRouteProb` at `i`. -/
theorem logitRouteProb_strictAnti_of_neg {ι : Type*} {R : Finset ι} {γ : ℝ} (hγ : γ < 0)
    {θ₁ θ₂ : ι → ℝ} {i : ι} (hi : i ∈ R) (halt : ∃ j ∈ R, j ≠ i) (hθi : θ₁ i < θ₂ i)
    (hother : ∀ s ∈ R, s ≠ i → θ₂ s ≤ θ₁ s) :
    logitRouteProb R γ θ₂ i < logitRouteProb R γ θ₁ i := by
  classical
  obtain ⟨j, hjR, hji⟩ := halt
  set a₁ := Real.exp (γ * θ₁ i); set a₂ := Real.exp (γ * θ₂ i)
  set B₁ := ∑ s ∈ R.erase i, Real.exp (γ * θ₁ s); set B₂ := ∑ s ∈ R.erase i, Real.exp (γ * θ₂ s)
  have ha₂_lt_a₁ : a₂ < a₁ := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hθi hγ)
  have hB₁_le_B₂ : B₁ ≤ B₂ := Finset.sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left
      (hother s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs)) hγ.le)
  have hB₁_pos : 0 < B₁ :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_erase.mpr ⟨hji, hjR⟩⟩
  have hB₂_pos : 0 < B₂ := hB₁_pos.trans_le hB₁_le_B₂
  have ha₁_pos : 0 < a₁ := Real.exp_pos _; have ha₂_pos : 0 < a₂ := Real.exp_pos _
  rw [logitRouteProb_eq_div, logitRouteProb_eq_div, ← Finset.add_sum_erase R _ hi,
    ← Finset.add_sum_erase R _ hi]
  change a₂ / (a₂ + B₂) < a₁ / (a₁ + B₁)
  rw [div_lt_div_iff₀ (add_pos ha₂_pos hB₂_pos) (add_pos ha₁_pos hB₁_pos)]
  nlinarith

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] {t : Set X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `logitRouteProb R γ θ i` is continuous in the route cost vector `θ : ι → ℝ`. -/
theorem continuous_logitRouteProb {ι : Type*} (R : Finset ι) (γ : ℝ) (i : ι) :
    Continuous (fun θ : ι → ℝ ↦ logitRouteProb R γ θ i) := by
  by_cases hR : R.Nonempty
  · refine Continuous.div
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply i)))
      (continuous_sum_finset R fun s _ ↦
        Real.continuous_exp.comp (continuous_const.mul (continuous_apply s)))
      fun θ ↦ (R.sum_exp_pos hR (fun s ↦ γ * θ s)).ne'
  · rw [Finset.not_nonempty_iff_eq_empty] at hR; subst hR
    simpa [logitRouteProb_def] using (continuous_const : Continuous fun _ : ι → ℝ ↦ (0 : ℝ))

/-- Probability $P_{ik}$ that a trip departing uniformly at random in a time frame of length `Δ`
reaches a sensor at travel-time offset `θ : ℝ≥0∞` before the end of the time frame:
$(\Delta - \theta) / \Delta$ when $\theta < \Delta$ and $0$ otherwise. -/
noncomputable def sensorCrossingProb (Δ : ℝ) (θ : ℝ≥0∞) : ℝ :=
  if θ < ENNReal.ofReal Δ then (Δ - θ.toReal) / Δ else 0
/-- Definitional unfolding of `sensorCrossingProb`. -/
lemma sensorCrossingProb_def (Δ : ℝ) (θ : ℝ≥0∞) :
    sensorCrossingProb Δ θ = if θ < ENNReal.ofReal Δ then (Δ - θ.toReal) / Δ else 0 := rfl
/-- A sensor not lying on the route (`θ = ⊤`) has crossing probability `0`. -/
@[simp, grind =] theorem sensorCrossingProb_top (Δ : ℝ) : sensorCrossingProb Δ ⊤ = 0 := by
  simp [sensorCrossingProb_def]
/-- Whenever `ENNReal.ofReal Δ ≤ θ`, the sensor crossing probability vanishes. -/
theorem sensorCrossingProb_of_ge {Δ : ℝ} {θ : ℝ≥0∞} (hθ : ENNReal.ofReal Δ ≤ θ) :
    sensorCrossingProb Δ θ = 0 := by simp [sensorCrossingProb_def, not_lt_of_ge hθ]
/-- At zero arrival time (`θ = 0`) on a positive time frame `0 < Δ`, the crossing probability is
`1`. -/
@[simp] theorem sensorCrossingProb_zero {Δ : ℝ} (hΔ : 0 < Δ) : sensorCrossingProb Δ 0 = 1 := by
  have hlt : (0 : ℝ≥0∞) < ENNReal.ofReal Δ := ENNReal.ofReal_pos.mpr hΔ
  simp [sensorCrossingProb_def, hlt, div_self hΔ.ne']
/-- For a finite non-negative travel time `0 ≤ t < Δ`, `sensorCrossingProb Δ (ENNReal.ofReal t)`
evaluates to `(Δ - t) / Δ`. -/
theorem sensorCrossingProb_ofReal_of_lt {Δ t : ℝ} (ht₀ : 0 ≤ t) (htΔ : t < Δ) :
    sensorCrossingProb Δ (ENNReal.ofReal t) = (Δ - t) / Δ := by
  have hlt : ENNReal.ofReal t < ENNReal.ofReal Δ :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht₀ htΔ)).mpr htΔ
  simp [sensorCrossingProb_def, hlt, ENNReal.toReal_ofReal ht₀]
/-- Clamped piecewise-linear form of `sensorCrossingProb`: for `0 < Δ` and `0 ≤ t`,
`sensorCrossingProb Δ (ENNReal.ofReal t) = max 0 ((Δ - t) / Δ)`. -/
theorem sensorCrossingProb_ofReal_eq_max {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    sensorCrossingProb Δ (ENNReal.ofReal t) = max 0 ((Δ - t) / Δ) := by
  by_cases htΔ : t < Δ
  · rw [sensorCrossingProb_ofReal_of_lt ht htΔ,
      max_eq_right (div_nonneg (sub_nonneg.mpr htΔ.le) hΔ.le)]
  · have hge : Δ ≤ t := not_lt.mp htΔ
    rw [sensorCrossingProb_of_ge (ENNReal.ofReal_le_ofReal hge),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hΔ.le)]
/-- `sensorCrossingProb Δ θ` is always non-negative. -/
theorem sensorCrossingProb_nonneg (Δ : ℝ) (θ : ℝ≥0∞) : 0 ≤ sensorCrossingProb Δ θ := by
  rw [sensorCrossingProb_def]; split_ifs with hlt
  · have hΔ_pos : 0 < Δ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt)
    have htoReal : θ.toReal < Δ := by
      have h1 := (ENNReal.toReal_lt_toReal hlt.ne_top ENNReal.ofReal_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal hΔ_pos.le] at h1
    exact div_nonneg (sub_nonneg.mpr htoReal.le) hΔ_pos.le
  · exact le_rfl
/-- `sensorCrossingProb Δ θ` never exceeds `1`. -/
theorem sensorCrossingProb_le_one (Δ : ℝ) (θ : ℝ≥0∞) : sensorCrossingProb Δ θ ≤ 1 := by
  rw [sensorCrossingProb_def]; split_ifs with hlt
  · have hΔ_pos : 0 < Δ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt)
    exact (div_le_one hΔ_pos).mpr (sub_le_self Δ ENNReal.toReal_nonneg)
  · exact zero_le_one
/-- `sensorCrossingProb Δ θ` is strictly positive if and only if `θ < ENNReal.ofReal Δ`. -/
theorem sensorCrossingProb_pos_iff {Δ : ℝ} {θ : ℝ≥0∞} :
    0 < sensorCrossingProb Δ θ ↔ θ < ENNReal.ofReal Δ := by
  rw [sensorCrossingProb_def]; split_ifs with hlt
  · refine iff_of_true ?_ hlt
    have hΔ_pos : 0 < Δ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt)
    have htoReal : θ.toReal < Δ := by
      have h1 := (ENNReal.toReal_lt_toReal hlt.ne_top ENNReal.ofReal_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal hΔ_pos.le] at h1
    exact div_pos (sub_pos.mpr htoReal) hΔ_pos
  · exact iff_of_false (lt_irrefl 0) hlt
/-- `sensorCrossingProb Δ` is antitone in the sensor arrival time `θ`. -/
theorem sensorCrossingProb_anti (Δ : ℝ) : Antitone (sensorCrossingProb Δ) := by
  intro θ₁ θ₂ hθ
  by_cases h₂ : θ₂ < ENNReal.ofReal Δ
  · have h₁ : θ₁ < ENNReal.ofReal Δ := lt_of_le_of_lt hθ h₂
    have hΔ_pos : 0 < Δ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le h₁)
    have hle : θ₁.toReal ≤ θ₂.toReal := ENNReal.toReal_mono h₂.ne_top hθ
    simp only [sensorCrossingProb_def, h₁, h₂, ↓reduceIte]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hle Δ) hΔ_pos.le
  · rw [sensorCrossingProb_of_ge (not_lt.mp h₂)]; exact sensorCrossingProb_nonneg Δ θ₁
/-- For a positive time-frame length `0 < Δ`, `t ↦ sensorCrossingProb Δ (ENNReal.ofReal t)` is
continuous on `[0, ∞)` (`Set.Ici 0`). -/
theorem continuousOn_sensorCrossingProb_ofReal {Δ : ℝ} (hΔ : 0 < Δ) :
    ContinuousOn (fun t : ℝ ↦ sensorCrossingProb Δ (ENNReal.ofReal t)) (Set.Ici 0) := by
  have hcont : Continuous (fun t : ℝ ↦ max (0 : ℝ) ((Δ - t) / Δ)) :=
    continuous_const.max ((continuous_const.sub continuous_id).div_const Δ)
  exact hcont.continuousOn.congr fun t ht ↦ sensorCrossingProb_ofReal_eq_max hΔ ht

/-- Measure-theoretic derivation of the sensor crossing formula (weak inequality): when the random
departure time `δ : Ω → ℝ` is uniformly distributed on `Set.Icc 0 Δ` (`0 < Δ`), the probability
that `0 ≤ δ ω` and `ENNReal.ofReal (δ ω) + θ ≤ ENNReal.ofReal Δ` equals
`sensorCrossingProb Δ θ`. -/
theorem measure_uniform_departure_crossing_le_toReal {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {δ : Ω → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hδ : MeasureTheory.pdf.IsUniform δ (Set.Icc 0 Δ) P MeasureTheory.volume) (θ : ℝ≥0∞) :
    (P {ω | 0 ≤ δ ω ∧ ENNReal.ofReal (δ ω) + θ ≤ ENNReal.ofReal Δ}).toReal =
      sensorCrossingProb Δ θ := by
  by_cases hθ : θ < ENNReal.ofReal Δ
  · have hθ_ne : θ ≠ ⊤ := hθ.ne_top
    have hθ_lt : θ.toReal < Δ := by
      have h1 := (ENNReal.toReal_lt_toReal hθ_ne ENNReal.ofReal_ne_top).mpr hθ
      rwa [ENNReal.toReal_ofReal hΔ.le] at h1
    have hset : {ω | 0 ≤ δ ω ∧ ENNReal.ofReal (δ ω) + θ ≤ ENNReal.ofReal Δ} =
        δ ⁻¹' Set.Icc 0 (Δ - θ.toReal) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
      refine and_congr_right fun hδω ↦ ?_
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal hθ_ne, ← ENNReal.ofReal_add hδω ENNReal.toReal_nonneg,
          ENNReal.ofReal_le_ofReal_iff hΔ.le]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hsub : Set.Icc 0 Δ ∩ Set.Icc 0 (Δ - θ.toReal) = Set.Icc 0 (Δ - θ.toReal) :=
      Set.inter_eq_self_of_subset_right
        (Set.Icc_subset_Icc_right (sub_le_self Δ ENNReal.toReal_nonneg))
    rw [hset, hδ.measure_preimage measurableSet_Icc, hsub, Real.volume_Icc, Real.volume_Icc,
      sub_zero, sub_zero, ENNReal.toReal_div, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_lt.le),
      ENNReal.toReal_ofReal hΔ.le]
    simp [sensorCrossingProb_def, hθ]
  · have hge : ENNReal.ofReal Δ ≤ θ := not_lt.mp hθ
    rw [sensorCrossingProb_of_ge hge]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have hset :
          {ω | 0 ≤ δ ω ∧ ENNReal.ofReal (δ ω) + ENNReal.ofReal Δ ≤ ENNReal.ofReal Δ} =
            δ ⁻¹' ({0} : Set ℝ) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun ⟨hδω, hsum⟩ ↦ ?_, fun hδω0 ↦ by simp [hδω0]⟩
        have hsum' : ENNReal.ofReal (δ ω) + ENNReal.ofReal Δ ≤ 0 + ENNReal.ofReal Δ := by
          simpa only [zero_add] using hsum
        have hle0 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum'
        have hδω_le : δ ω ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hle0 zero_le)
        linarith
      have hnull : MeasureTheory.volume (Set.Icc 0 Δ ∩ ({0} : Set ℝ)) = 0 :=
        MeasureTheory.measure_mono_null Set.inter_subset_right Real.volume_singleton
      rw [hset, hδ.measure_preimage (measurableSet_singleton 0), hnull, ENNReal.zero_div,
        ENNReal.toReal_zero]
    · have hempty : {ω | 0 ≤ δ ω ∧ ENNReal.ofReal (δ ω) + θ ≤ ENNReal.ofReal Δ} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ hle ↦ not_lt_of_ge (le_add_self.trans hle) hgt
      simp [hempty]

/-- Measure-theoretic derivation of the sensor crossing formula (strict inequality): when `δ` is
uniformly distributed on `Set.Icc 0 Δ` (`0 < Δ`), the probability that `0 ≤ δ ω` and
`ENNReal.ofReal (δ ω) + θ < ENNReal.ofReal Δ` equals `sensorCrossingProb Δ θ`. -/
theorem measure_uniform_departure_crossing_lt_toReal {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {δ : Ω → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hδ : MeasureTheory.pdf.IsUniform δ (Set.Icc 0 Δ) P MeasureTheory.volume) (θ : ℝ≥0∞) :
    (P {ω | 0 ≤ δ ω ∧ ENNReal.ofReal (δ ω) + θ < ENNReal.ofReal Δ}).toReal =
      sensorCrossingProb Δ θ := by
  by_cases hθ : θ < ENNReal.ofReal Δ
  · have hθ_ne : θ ≠ ⊤ := hθ.ne_top
    have hθ_lt : θ.toReal < Δ := by
      have h1 := (ENNReal.toReal_lt_toReal hθ_ne ENNReal.ofReal_ne_top).mpr hθ
      rwa [ENNReal.toReal_ofReal hΔ.le] at h1
    have hset : {ω | 0 ≤ δ ω ∧ ENNReal.ofReal (δ ω) + θ < ENNReal.ofReal Δ} =
        δ ⁻¹' Set.Ico 0 (Δ - θ.toReal) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
      refine and_congr_right fun hδω ↦ ?_
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal hθ_ne, ← ENNReal.ofReal_add hδω ENNReal.toReal_nonneg,
          ENNReal.ofReal_lt_ofReal_iff hΔ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hsub : Set.Icc 0 Δ ∩ Set.Ico 0 (Δ - θ.toReal) = Set.Ico 0 (Δ - θ.toReal) :=
      Set.inter_eq_self_of_subset_right
        (Set.Ico_subset_Icc_self.trans
          (Set.Icc_subset_Icc_right (sub_le_self Δ ENNReal.toReal_nonneg)))
    rw [hset, hδ.measure_preimage measurableSet_Ico, hsub, Real.volume_Ico, Real.volume_Icc,
      sub_zero, sub_zero, ENNReal.toReal_div, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_lt.le),
      ENNReal.toReal_ofReal hΔ.le]
    simp [sensorCrossingProb_def, hθ]
  · have hge : ENNReal.ofReal Δ ≤ θ := not_lt.mp hθ
    have hempty : {ω | 0 ≤ δ ω ∧ ENNReal.ofReal (δ ω) + θ < ENNReal.ofReal Δ} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ hlt ↦ not_le_of_gt hlt (hge.trans le_add_self)
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero, sensorCrossingProb_of_ge hge]

/-- OD-to-sensor assignment probability $\alpha_{mk} = \sum_{i \in R} P_{ik} P_i$ that a random
trip choosing a route from `R` under logit parameter `γ` and route costs `θ` crosses sensor `k`
within time frame `Δ`. -/
noncomputable def assignmentEntry {ι Q : Type*} (R : Finset ι) (γ Δ : ℝ) (θ : ι → ℝ)
    (θSensor : ι → Q → ℝ≥0∞) (k : Q) : ℝ :=
  ∑ i ∈ R, sensorCrossingProb Δ (θSensor i k) * logitRouteProb R γ θ i
/-- Definitional unfolding of `assignmentEntry`. -/
lemma assignmentEntry_def {ι Q : Type*} (R : Finset ι) (γ Δ : ℝ) (θ : ι → ℝ)
    (θSensor : ι → Q → ℝ≥0∞) (k : Q) :
    assignmentEntry R γ Δ θ θSensor k =
      ∑ i ∈ R, sensorCrossingProb Δ (θSensor i k) * logitRouteProb R γ θ i := rfl
/-- `assignmentEntry` is always non-negative. -/
theorem assignmentEntry_nonneg {ι Q : Type*} (R : Finset ι) (γ Δ : ℝ) (θ : ι → ℝ)
    (θSensor : ι → Q → ℝ≥0∞) (k : Q) : 0 ≤ assignmentEntry R γ Δ θ θSensor k :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sensorCrossingProb_nonneg Δ (θSensor i k)) (logitRouteProb_nonneg R γ θ i)
/-- `assignmentEntry` is bounded above by `1`. -/
theorem assignmentEntry_le_one {ι Q : Type*} (R : Finset ι) (γ Δ : ℝ) (θ : ι → ℝ)
    (θSensor : ι → Q → ℝ≥0∞) (k : Q) : assignmentEntry R γ Δ θ θSensor k ≤ 1 := by
  by_cases hR : R.Nonempty
  · calc
      assignmentEntry R γ Δ θ θSensor k ≤ ∑ i ∈ R, 1 * logitRouteProb R γ θ i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (sensorCrossingProb_le_one Δ (θSensor i k))
            (logitRouteProb_nonneg R γ θ i)
      _ = 1 := by simp [sum_logitRouteProb_eq_one hR γ θ]
  · rw [Finset.not_nonempty_iff_eq_empty] at hR; subst hR; simp [assignmentEntry_def]
/-- `assignmentEntry` is strictly positive if and only if some route `i ∈ R` reaches sensor `k`
strictly before `Δ` (`θSensor i k < ENNReal.ofReal Δ`). -/
theorem assignmentEntry_pos_iff {ι Q : Type*} {R : Finset ι} {γ Δ : ℝ} {θ : ι → ℝ}
    {θSensor : ι → Q → ℝ≥0∞} {k : Q} :
    0 < assignmentEntry R γ Δ θ θSensor k ↔ ∃ i ∈ R, θSensor i k < ENNReal.ofReal Δ := by
  rw [assignmentEntry_def, Finset.sum_pos_iff_of_nonneg fun i _ ↦
    mul_nonneg (sensorCrossingProb_nonneg Δ (θSensor i k)) (logitRouteProb_nonneg R γ θ i)]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  rw [mul_pos_iff_of_pos_right (logitRouteProb_pos γ θ hi), sensorCrossingProb_pos_iff]

/-- Concrete network-induced assignment matrix `A : Matrix Q W ℝ` whose `(k, m)`-entry is the
probability that a trip on OD pair `m` crosses stationary sensor `k` (located on `sensorLink k`)
within time frame `Δ` under link travel times `τ`. -/
noncomputable def networkAssignmentMatrix {V W Q : Type*} [DecidableEq V] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ : ℝ) (τ : LinkArc D → ℝ) : Matrix Q W ℝ :=
  fun k m ↦ assignmentEntry (routes m) γ Δ (routeTravelTime D τ)
    (fun p q ↦ sensorArrivalTime D τ p (sensorLink q)) k
/-- Definitional unfolding of `networkAssignmentMatrix`. -/
lemma networkAssignmentMatrix_def {V W Q : Type*} [DecidableEq V] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ : ℝ) (τ : LinkArc D → ℝ) :
    networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ =
      fun k m ↦ assignmentEntry (routes m) γ Δ (routeTravelTime D τ)
        (fun p q ↦ sensorArrivalTime D τ p (sensorLink q)) k := rfl
/-- Pointwise evaluation of `networkAssignmentMatrix`. -/
@[simp, grind =] theorem networkAssignmentMatrix_apply {V W Q : Type*} [DecidableEq V]
    (D : Digraph V) (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ : ℝ) (τ : LinkArc D → ℝ) (k : Q) (m : W) :
    networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ k m =
      assignmentEntry (routes m) γ Δ (routeTravelTime D τ)
        (fun p q ↦ sensorArrivalTime D τ p (sensorLink q)) k := rfl
/-- Every entry of `networkAssignmentMatrix` is non-negative. -/
theorem networkAssignmentMatrix_nonneg {V W Q : Type*} [DecidableEq V] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ : ℝ) (τ : LinkArc D → ℝ) (k : Q) (m : W) :
    0 ≤ networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ k m :=
  assignmentEntry_nonneg _ _ _ _ _ _
/-- Every entry of `networkAssignmentMatrix` is at most `1`. -/
theorem networkAssignmentMatrix_le_one {V W Q : Type*} [DecidableEq V] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ : ℝ) (τ : LinkArc D → ℝ) (k : Q) (m : W) :
    networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ k m ≤ 1 :=
  assignmentEntry_le_one _ _ _ _ _ _
/-- Every entry of `networkAssignmentMatrix` lies in the unit interval `Set.Icc 0 1`. -/
theorem networkAssignmentMatrix_mem_Icc {V W Q : Type*} [DecidableEq V] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ Δ : ℝ) (τ : LinkArc D → ℝ) (k : Q) (m : W) :
    networkAssignmentMatrix D endpoints sensorLink routes γ Δ τ k m ∈ Set.Icc 0 1 :=
  ⟨networkAssignmentMatrix_nonneg D endpoints sensorLink routes γ Δ τ k m,
    networkAssignmentMatrix_le_one D endpoints sensorLink routes γ Δ τ k m⟩
/-- For any positive time-frame length `0 < Δ`, `networkAssignmentMatrix` depends continuously on
link travel times `τ` over the non-negative orthant `{τ : LinkArc D → ℝ | ∀ e, 0 ≤ τ e}`. -/
theorem continuousOn_networkAssignmentMatrix {V W Q : Type*} [DecidableEq V] (D : Digraph V)
    (endpoints : W → V × V) (sensorLink : Q → LinkArc D)
    (routes : ∀ m : W, Finset (TauCeti.ArrowWalk D.AdjHom (endpoints m).1 (endpoints m).2))
    (γ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ContinuousOn (networkAssignmentMatrix D endpoints sensorLink routes γ Δ)
      {τ : LinkArc D → ℝ | ∀ e, 0 ≤ τ e} := by
  refine continuousOn_pi.mpr fun k ↦ continuousOn_pi.mpr fun m ↦ ?_
  simp only [networkAssignmentMatrix_apply, assignmentEntry_def]
  refine continuousOn_sum_finset (routes m) fun p _ ↦ ContinuousOn.mul ?_ ?_
  · by_cases hk : sensorLink k ∈ walkLinks D p
    · have hcongr : ∀ τ : LinkArc D → ℝ,
          sensorCrossingProb Δ (sensorArrivalTime D τ p (sensorLink k)) =
            sensorCrossingProb Δ (ENNReal.ofReal (prefixExitTime D τ p (sensorLink k))) :=
        fun τ ↦ by rw [sensorArrivalTime_of_mem D τ hk]
      simp_rw [hcongr]
      exact (continuousOn_sensorCrossingProb_ofReal hΔ).comp
        (continuous_prefixExitTime D p (sensorLink k)).continuousOn
        fun τ hτ ↦ prefixExitTime_nonneg hτ p (sensorLink k)
    · have hzero : (fun τ : LinkArc D → ℝ ↦
          sensorCrossingProb Δ (sensorArrivalTime D τ p (sensorLink k))) = fun _ ↦ 0 := by
        ext τ; rw [sensorArrivalTime_of_notMem D τ hk, sensorCrossingProb_top]
      rw [hzero]; exact continuousOn_const
  · exact ((continuous_logitRouteProb (routes m) γ p).comp
      (continuous_pi fun q ↦ continuous_routeTravelTime D q)).continuousOn

end LogitAndAssignment

/-! ### 4. Expected Sensor Hits and Initial (Seed) OD Demand Scaling -/

section SeedOdScaling

/-- Expected number of sensor hits $s = \sum_m \eta_m \sum_k A_{km}$ generated by a random trip
drawn from prior OD distribution `η : W → ℝ` under assignment matrix `A : Matrix Q W ℝ`. -/
def expectedSensorHits {W Q : Type*} [Fintype W] [Fintype Q] (η : W → ℝ) (A : Matrix Q W ℝ) : ℝ :=
  ∑ m : W, η m * ∑ k : Q, A k m
/-- Definitional unfolding of `expectedSensorHits`. -/
lemma expectedSensorHits_def {W Q : Type*} [Fintype W] [Fintype Q] (η : W → ℝ)
    (A : Matrix Q W ℝ) : expectedSensorHits η A = ∑ m : W, η m * ∑ k : Q, A k m := rfl
/-- `expectedSensorHits η A` equals the sum over sensors of `(A *ᵥ η) k`. -/
theorem expectedSensorHits_eq_sum_mulVec {W Q : Type*} [Fintype W] [Fintype Q] (η : W → ℝ)
    (A : Matrix Q W ℝ) : expectedSensorHits η A = ∑ k : Q, (A *ᵥ η) k := by
  simp only [expectedSensorHits_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm (η m) (A k m)

/-- Scaling factor $\sigma = (\sum_k \tilde{c}_k) / s$ matching expected sensor hits to total
observed traffic counts `cObs`. -/
noncomputable def seedScaleFactor {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    (η : W → ℝ) (A : Matrix Q W ℝ) : ℝ := (∑ k : Q, cObs k) / expectedSensorHits η A
/-- Definitional unfolding of `seedScaleFactor`. -/
lemma seedScaleFactor_def {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    (η : W → ℝ) (A : Matrix Q W ℝ) :
    seedScaleFactor cObs η A = (∑ k : Q, cObs k) / expectedSensorHits η A := rfl

/-- Initial (seed) OD demand vector $\tilde{\mathbf{X}} = \sigma \cdot \mathbf{N}$ obtained by
rescaling the normalized OD distribution `η` by `seedScaleFactor cObs η A`. -/
noncomputable def initialOdDemand {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    (η : W → ℝ) (A : Matrix Q W ℝ) : W → ℝ := seedScaleFactor cObs η A • η
/-- Definitional unfolding of `initialOdDemand`. -/
lemma initialOdDemand_def {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    (η : W → ℝ) (A : Matrix Q W ℝ) :
    initialOdDemand cObs η A = seedScaleFactor cObs η A • η := rfl
/-- Pointwise evaluation of `initialOdDemand`. -/
@[simp, grind =] theorem initialOdDemand_apply {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    (η : W → ℝ) (A : Matrix Q W ℝ) (m : W) :
    initialOdDemand cObs η A m = seedScaleFactor cObs η A * η m := rfl

/-- `expectedSensorHits η A` is non-negative when `η` and `A` have non-negative entries. -/
theorem expectedSensorHits_nonneg {W Q : Type*} [Fintype W] [Fintype Q] {η : W → ℝ}
    {A : Matrix Q W ℝ} (hη : ∀ m, 0 ≤ η m) (hA : ∀ k m, 0 ≤ A k m) :
    0 ≤ expectedSensorHits η A :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hη m) (Finset.sum_nonneg fun k _ ↦ hA k m)
/-- Under non-negative `η` and `A`, `expectedSensorHits η A` is strictly positive if and only if
some OD pair `m` and sensor `k` satisfy `0 < η m` and `0 < A k m`. -/
theorem expectedSensorHits_pos_iff {W Q : Type*} [Fintype W] [Fintype Q] {η : W → ℝ}
    {A : Matrix Q W ℝ} (hη : ∀ m, 0 ≤ η m) (hA : ∀ k m, 0 ≤ A k m) :
    0 < expectedSensorHits η A ↔ ∃ m k, 0 < η m ∧ 0 < A k m := by
  rw [expectedSensorHits_def, Finset.sum_pos_iff_of_nonneg fun m _ ↦
    mul_nonneg (hη m) (Finset.sum_nonneg fun k _ ↦ hA k m)]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun m ↦ ⟨fun hm ↦ ?_, fun ⟨k, hηm, hAkm⟩ ↦
    mul_pos hηm ((Finset.sum_pos_iff_of_nonneg fun q _ ↦ hA q m).mpr ⟨k, Finset.mem_univ k, hAkm⟩)⟩
  have hηm : 0 < η m := pos_of_mul_pos_left hm (Finset.sum_nonneg fun k _ ↦ hA k m)
  have hsum : 0 < ∑ k : Q, A k m := pos_of_mul_pos_right hm (hη m)
  obtain ⟨k, _, hAkm⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦ hA k m).mp hsum
  exact ⟨k, hηm, hAkm⟩
/-- Sufficient condition for strict positivity of `expectedSensorHits η A`. -/
theorem expectedSensorHits_pos {W Q : Type*} [Fintype W] [Fintype Q] {η : W → ℝ}
    {A : Matrix Q W ℝ} (hη : ∀ m, 0 ≤ η m) (hA : ∀ k m, 0 ≤ A k m)
    (hex : ∃ m k, 0 < η m ∧ 0 < A k m) : 0 < expectedSensorHits η A :=
  (expectedSensorHits_pos_iff hη hA).mpr hex
/-- Non-negativity of `initialOdDemand` for non-negative `cObs`, `η`, and `A`. -/
theorem initialOdDemand_nonneg {W Q : Type*} [Fintype W] [Fintype Q] {cObs : Q → ℝ}
    {η : W → ℝ} {A : Matrix Q W ℝ} (hc : ∀ k, 0 ≤ cObs k) (hη : ∀ m, 0 ≤ η m)
    (hA : ∀ k m, 0 ≤ A k m) (m : W) : 0 ≤ initialOdDemand cObs η A m :=
  mul_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ hc k) (expectedSensorHits_nonneg hη hA))
    (hη m)
/-- Summing `(A *ᵥ (c • η)) k` over all sensors yields `c * expectedSensorHits η A`. -/
theorem sum_mulVec_smul_eq_mul_expectedSensorHits {W Q : Type*} [Fintype W] [Fintype Q]
    (c : ℝ) (η : W → ℝ) (A : Matrix Q W ℝ) :
    ∑ k : Q, (A *ᵥ (c • η)) k = c * expectedSensorHits η A := by
  rw [Matrix.mulVec_smul]; simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, expectedSensorHits_eq_sum_mulVec]
/-- Total sensor count conservation: whenever `expectedSensorHits η A ≠ 0`, applying `A` to
`initialOdDemand cObs η A` reproduces the exact total observed count `∑ k, cObs k`. -/
theorem sum_mulVec_initialOdDemand_eq {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    {η : W → ℝ} {A : Matrix Q W ℝ} (hs : expectedSensorHits η A ≠ 0) :
    ∑ k : Q, (A *ᵥ initialOdDemand cObs η A) k = ∑ k : Q, cObs k := by
  rw [initialOdDemand_def, sum_mulVec_smul_eq_mul_expectedSensorHits, seedScaleFactor_def,
    div_mul_cancel₀ _ hs]
/-- Exact characterization of count-conserving scale factors when `expectedSensorHits η A ≠ 0`. -/
theorem sum_mulVec_smul_eq_sum_iff {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    {η : W → ℝ} {A : Matrix Q W ℝ} (hs : expectedSensorHits η A ≠ 0) (c : ℝ) :
    ∑ k : Q, (A *ᵥ (c • η)) k = ∑ k : Q, cObs k ↔ c = seedScaleFactor cObs η A := by
  rw [sum_mulVec_smul_eq_mul_expectedSensorHits, seedScaleFactor_def, eq_div_iff hs]
/-- Uniqueness of the seed scale factor: whenever `0 < expectedSensorHits η A`,
`seedScaleFactor cObs η A` is the unique scalar `c : ℝ` such that
`∑ k : Q, (A *ᵥ (c • η)) k = ∑ k : Q, cObs k`. -/
theorem existsUnique_smul_sum_mulVec_eq {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    {η : W → ℝ} {A : Matrix Q W ℝ} (hs : 0 < expectedSensorHits η A) :
    ∃! c : ℝ, ∑ k : Q, (A *ᵥ (c • η)) k = ∑ k : Q, cObs k :=
  ⟨seedScaleFactor cObs η A, sum_mulVec_initialOdDemand_eq cObs hs.ne',
    fun _ hc ↦ (sum_mulVec_smul_eq_sum_iff cObs hs.ne' _).mp hc⟩
/-- Total initial OD demand identity: when `η` is a normalized OD distribution (`∑ m, η m = 1`)
and `expectedSensorHits η A ≠ 0`, the total demand `∑ m, initialOdDemand cObs η A m` equals
`seedScaleFactor cObs η A`. -/
theorem sum_initialOdDemand {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    {η : W → ℝ} {A : Matrix Q W ℝ} (hη : ∑ m : W, η m = 1) (hs : expectedSensorHits η A ≠ 0) :
    ∑ m : W, initialOdDemand cObs η A m = seedScaleFactor cObs η A := by
  refine (sum_mulVec_smul_eq_sum_iff cObs hs _).mp ?_
  have hsmul : (∑ m : W, initialOdDemand cObs η A m) • η = initialOdDemand cObs η A := by
    ext w
    simp_rw [Pi.smul_apply, smul_eq_mul, initialOdDemand_apply, ← Finset.mul_sum, hη, mul_one]
  rw [hsmul, sum_mulVec_initialOdDemand_eq cObs hs]

/-- `expectedSensorHits η` is globally continuous on `Matrix Q W ℝ`. -/
theorem continuous_expectedSensorHits {W Q : Type*} [Fintype W] [Fintype Q] (η : W → ℝ) :
    Continuous (fun A : Matrix Q W ℝ ↦ expectedSensorHits η A) :=
  continuous_sum_finset Finset.univ fun m _ ↦
    continuous_const.mul <|
      continuous_sum_finset Finset.univ fun k _ ↦ (continuous_apply m).comp (continuous_apply k)
/-- `seedScaleFactor cObs η` is continuous at every matrix `A₀` with
`expectedSensorHits η A₀ ≠ 0`. -/
theorem continuousAt_seedScaleFactor {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    {η : W → ℝ} {A₀ : Matrix Q W ℝ} (hs : expectedSensorHits η A₀ ≠ 0) :
    ContinuousAt (fun A : Matrix Q W ℝ ↦ seedScaleFactor cObs η A) A₀ :=
  continuousAt_const.div (continuous_expectedSensorHits η).continuousAt hs
/-- `A ↦ initialOdDemand cObs η A` is continuous at every assignment matrix `A₀` with
`expectedSensorHits η A₀ ≠ 0`. -/
theorem continuousAt_initialOdDemand {W Q : Type*} [Fintype W] [Fintype Q] (cObs : Q → ℝ)
    {η : W → ℝ} {A₀ : Matrix Q W ℝ} (hs : expectedSensorHits η A₀ ≠ 0) :
    ContinuousAt (fun A : Matrix Q W ℝ ↦ initialOdDemand cObs η A) A₀ :=
  (continuousAt_seedScaleFactor cObs hs).smul continuousAt_const

end SeedOdScaling

/-! ### 5. Concrete Multi-Route Network Benchmark on `Fin 3` -/

section Benchmark

private def corridorDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

private instance : DecidableRel corridorDigraph.Adj := fun u v ↦ by
  unfold corridorDigraph; infer_instance

/-- Jointly inhabited multi-route benchmark on `Fin 3` witnessing strict logit preference under
negative cost sensitivity `γ < 0`, finite vs infinite sensor arrival times across routes, strictly
positive expected sensor hits, and exact total sensor count conservation for `initialOdDemand`. -/
theorem exists_corridor_network_assignment_benchmark :
    ∃ (D : Digraph (Fin 3)) (eDirect eArt₁ eArt₂ : LinkArc D)
      (pDirect pArterial : TauCeti.ArrowWalk D.AdjHom 0 2)
      (R : Finset (TauCeti.ArrowWalk D.AdjHom 0 2)) (τ : LinkArc D → ℝ),
      (∀ e, 0 < τ e) ∧ pDirect ≠ pArterial ∧
      walkLinks D pDirect = [eDirect] ∧ walkLinks D pArterial = [eArt₁, eArt₂] ∧
      pDirect ∈ R ∧ pArterial ∈ R ∧
      sensorArrivalTime D τ pDirect eArt₁ = ⊤ ∧ sensorArrivalTime D τ pArterial eArt₁ < ⊤ ∧
      logitRouteProb R (-1) (routeTravelTime D τ) pArterial <
        logitRouteProb R (-1) (routeTravelTime D τ) pDirect ∧
      0 < expectedSensorHits (fun _ : Unit ↦ 1)
        (networkAssignmentMatrix D (fun _ ↦ (0, 2)) ![eDirect, eArt₁] (fun _ ↦ R) (-1) 10 τ) ∧
      ∑ k : Fin 2,
        (networkAssignmentMatrix D (fun _ ↦ (0, 2)) ![eDirect, eArt₁] (fun _ ↦ R) (-1) 10 τ *ᵥ
          initialOdDemand ![30, 15] (fun _ : Unit ↦ 1)
            (networkAssignmentMatrix D (fun _ ↦ (0, 2)) ![eDirect, eArt₁]
              (fun _ ↦ R) (-1) 10 τ)) k = 45 := by
  let eD : LinkArc corridorDigraph := ⟨(0, 2), .inl ⟨rfl, rfl⟩⟩
  let eA₁ : LinkArc corridorDigraph := ⟨(0, 1), .inr (.inl ⟨rfl, rfl⟩)⟩
  let eA₂ : LinkArc corridorDigraph := ⟨(1, 2), .inr (.inr ⟨rfl, rfl⟩)⟩
  let pD : TauCeti.ArrowWalk corridorDigraph.AdjHom 0 2 :=
    (TauCeti.ArrowWalk.nil 0).cons ⟨(show corridorDigraph.Adj 0 2 from .inl ⟨rfl, rfl⟩)⟩
  let pA : TauCeti.ArrowWalk corridorDigraph.AdjHom 0 2 :=
    ((TauCeti.ArrowWalk.nil 0).cons
      ⟨(show corridorDigraph.Adj 0 1 from .inr (.inl ⟨rfl, rfl⟩))⟩).cons
      ⟨(show corridorDigraph.Adj 1 2 from .inr (.inr ⟨rfl, rfl⟩))⟩
  have hne : pD ≠ pA := fun heq ↦ by
    have hlen := congrArg TauCeti.ArrowWalk.length heq
    simp [pD, pA, TauCeti.ArrowWalk.length] at hlen
  let R : Finset (TauCeti.ArrowWalk corridorDigraph.AdjHom 0 2) :=
    Finset.cons pD {pA} (by simp [hne])
  let τ : LinkArc corridorDigraph → ℝ := fun e ↦ if e.1 = (0, 2) then 2 else 3
  have hpD_links : walkLinks corridorDigraph pD = [eD] := by
    simp only [pD, walkLinks_cons, walkLinks_nil, List.nil_append]; rfl
  have hpA_links : walkLinks corridorDigraph pA = [eA₁, eA₂] := by
    simp only [pA, walkLinks_cons, walkLinks_nil, List.nil_append]; rfl
  refine ⟨corridorDigraph, eD, eA₁, eA₂, pD, pA, R, τ, ?_, hne, hpD_links, hpA_links,
    by simp [R], by simp [R], ?_, ?_, ?_, ?_⟩
  · intro e; dsimp only [τ]; split_ifs <;> norm_num
  · rw [sensorArrivalTime_eq_top_iff, hpD_links, List.mem_singleton]
    intro heq; have hval := congrArg Subtype.val heq; simp [eA₁, eD] at hval
  · rw [sensorArrivalTime_lt_top_iff, hpA_links]; simp
  · have hpD_time : routeTravelTime corridorDigraph τ pD = 2 := by simp [pD, τ]
    have hpA_time : routeTravelTime corridorDigraph τ pA = 6 := by simp [pA, τ]; norm_num
    rw [logitRouteProb_eq_div, logitRouteProb_eq_div]
    have hpos : 0 < ∑ s ∈ R, Real.exp (-1 * routeTravelTime corridorDigraph τ s) :=
      R.sum_exp_pos ⟨pD, by simp [R]⟩ _
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hpos; linarith
  · have hs_pos : 0 < expectedSensorHits (fun _ : Unit ↦ 1)
        (networkAssignmentMatrix corridorDigraph (fun _ ↦ (0, 2)) ![eD, eA₁]
          (fun _ ↦ R) (-1) 10 τ) := by
      refine expectedSensorHits_pos (fun _ ↦ by norm_num)
        (fun k m ↦ networkAssignmentMatrix_nonneg _ _ _ _ _ _ _ k m) ⟨(), 0, by norm_num, ?_⟩
      rw [networkAssignmentMatrix_apply, assignmentEntry_pos_iff]
      refine ⟨pD, by simp [R], ?_⟩
      have hmem : (![eD, eA₁] : Fin 2 → LinkArc corridorDigraph) 0 ∈
          walkLinks corridorDigraph pD := by rw [hpD_links]; simp
      have hpref : prefixExitTime corridorDigraph τ pD ((![eD, eA₁] : Fin 2 → _) 0) = 2 := by
        rw [prefixExitTime_def, hpD_links]
        simp only [Matrix.cons_val_zero, takeThroughFirst_cons, ↓reduceIte, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        simp [τ, eD]
      rw [sensorArrivalTime_of_mem corridorDigraph τ hmem, hpref]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    refine ⟨hs_pos, ?_⟩
    rw [sum_mulVec_initialOdDemand_eq ![30, 15] hs_pos.ne', Fin.sum_univ_two]; norm_num

end Benchmark

end Papers.arxiv_2210_17315

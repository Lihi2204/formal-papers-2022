module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2203_17150.Equilibrium

/-!
# Privacy-Preserving Online Tolling Policies and Performance Measures

This module formalizes the multi-period online traffic routing model, privacy-preserving dynamic
tolling policies depending solely on past observed aggregate edge flows, the projected dual
gradient-descent tolling rule, canonical measurable equilibrium selection, closed-loop trajectory
generation, and sample-path and expected cumulative regret and `L²` capacity constraint violation
measures from Sections 3.3 and 4.2 of Jalota, Gopalakrishnan, Azizan, Johari, and Pavone, *Online
Learning for Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`). Following the
displayed regret and constraint-violation formulas and the pseudocode of the gradient-descent
algorithm, period-`t` equilibrium flows are evaluated under period-`t` tolls initialized at `0`
(indexed here from `t = 0`).

## Main declarations

* `Papers.arxiv_2203_17150.maxNonnegVal`, `Papers.arxiv_2203_17150.edgeCard`,
  `Papers.arxiv_2203_17150.maxEdgeCapacity`, `Papers.arxiv_2203_17150.maxPathLatency`:
  junk-value-free nonnegative supremum and network cardinality helpers.
* `Papers.arxiv_2203_17150.TollingPolicy`, `Papers.arxiv_2203_17150.IsNonnegTollPolicy`,
  `Papers.arxiv_2203_17150.algGradientDescent`,
  `Papers.arxiv_2203_17150.isNonnegTollPolicy_algGradientDescent`: privacy-preserving tolling
  policies and the projected dual gradient-descent tolling algorithm.
* `Papers.arxiv_2203_17150.canonicalEqChoice`, `Papers.arxiv_2203_17150.policyToll`,
  `Papers.arxiv_2203_17150.policyPathFlow`, `Papers.arxiv_2203_17150.policyOutsideFlow`,
  `Papers.arxiv_2203_17150.policyEdgeFlow`, `Papers.arxiv_2203_17150.offlineOptCost`:
  measurable canonical equilibrium selection, closed-loop trajectory generation, and offline
  integer-program optimal system cost.
* `Papers.arxiv_2203_17150.pathwiseRegret`, `Papers.arxiv_2203_17150.cumViolationVec`,
  `Papers.arxiv_2203_17150.assignmentL2Norm`, `Papers.arxiv_2203_17150.pathwiseViolation`,
  `Papers.arxiv_2203_17150.expectedRegret`, `Papers.arxiv_2203_17150.expectedViolation`:
  sample-path and expected cumulative regret and `L²` capacity constraint violation.

## Source correspondence

Formalizes Sections 3.3 and 4.2 of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`):

* Section 3.3: `TollingPolicy`, `IsNonnegTollPolicy`,
  `offlineOptCost`, `pathwiseRegret`, `cumViolationVec`, `assignmentL2Norm`, `pathwiseViolation`,
  `expectedRegret`, `expectedViolation`.
* Section 4.2 (, Algorithm 1 ):
  `algGradientDescent`, `isNonnegTollPolicy_algGradientDescent`, `policyToll`, `policyPathFlow`,
  `policyOutsideFlow`, `policyEdgeFlow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

private lemma walkCost_nonneg_of_nonneg {V : Type*} {Q : V → V → Type*}
    {c : TauCeti.Assignment Q ℝ} (hc : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ c e)
    {s t : V} (p : TauCeti.ArrowWalk Q s t) : 0 ≤ TauCeti.walkCost c p := by
  rw [TauCeti.walkCost_def]
  exact List.sum_nonneg fun x hx ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact hc a.2.2

/-! ### Junk-value-free maximum and network cardinality helpers -/

section MaxHelpers

/-- Junk-value-free maximum of `max (g i) 0` over `ι`, returning `0` when `ι` is empty. -/
@[expose] noncomputable def maxNonnegVal {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  ((Finset.univ.sup (fun i ↦ Real.toNNReal (g i)) : NNReal) : ℝ)

/-- Definitional unfolding of `maxNonnegVal`. -/
theorem maxNonnegVal_def {ι : Type*} [Fintype ι] (g : ι → ℝ) : maxNonnegVal g =
    ((Finset.univ.sup (fun i ↦ Real.toNNReal (g i)) : NNReal) : ℝ) := rfl

/-- `maxNonnegVal` is always nonnegative. -/
theorem maxNonnegVal_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ) : 0 ≤ maxNonnegVal g :=
  NNReal.coe_nonneg _

/-- Any nonnegative entry `g i ≥ 0` is bounded above by `maxNonnegVal g`. -/
theorem le_maxNonnegVal_of_nonneg {ι : Type*} [Fintype ι] {g : ι → ℝ} {i : ι} (hi : 0 ≤ g i) :
    g i ≤ maxNonnegVal g := by
  rw [maxNonnegVal_def, ← Real.coe_toNNReal (g i) hi]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j ↦ Real.toNNReal (g j)) (Finset.mem_univ i))

/-- On an empty index type `ι`, `maxNonnegVal g` equals `0`. -/
@[simp] theorem maxNonnegVal_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (g : ι → ℝ) :
    maxNonnegVal g = 0 := by simp [maxNonnegVal_def]

variable (V : Type*) (Q : V → V → Type*) [Fintype V] [∀ a b, Fintype (Q a b)]

/-- Total number of directed edges `|E|` in the arrow family `Q`. -/
@[expose] def edgeCard : ℕ := Fintype.card (Σ a b : V, Q a b)

/-- Definitional unfolding of `edgeCard`. -/
theorem edgeCard_def : edgeCard V Q = Fintype.card (Σ a b : V, Q a b) := rfl

/-- Double-sum expansion of `(edgeCard V Q : ℝ)` over all ordered vertex pairs and edges. -/
theorem edgeCard_eq_sum : (edgeCard V Q : ℝ) = ∑ a : V, ∑ b : V, ∑ _e : Q a b, (1 : ℝ) := by
  rw [edgeCard_def, Fintype.card_sigma]
  simp only [Fintype.card_sigma, Nat.cast_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

variable {V Q}

/-- Maximum edge capacity `max_{e ∈ E} c_e` in a road network `N` (defaulting to `0`). -/
@[expose] noncomputable def maxEdgeCapacity (N : RoadNetwork V Q) : ℝ :=
  maxNonnegVal (fun e : Σ a b : V, Q a b ↦ N.capacity e.2.2)

/-- Definitional unfolding of `maxEdgeCapacity`. -/
theorem maxEdgeCapacity_def (N : RoadNetwork V Q) : maxEdgeCapacity N =
    maxNonnegVal (fun e : Σ a b : V, Q a b ↦ N.capacity e.2.2) := rfl

/-- `maxEdgeCapacity N` is always nonnegative. -/
theorem maxEdgeCapacity_nonneg (N : RoadNetwork V Q) : 0 ≤ maxEdgeCapacity N :=
  maxNonnegVal_nonneg (fun e : Σ a b : V, Q a b ↦ N.capacity e.2.2)

/-- Every edge capacity `N.capacity e` is bounded above by `maxEdgeCapacity N`. -/
theorem capacity_le_maxEdgeCapacity (N : RoadNetwork V Q) {a b : V} (e : Q a b) :
    N.capacity e ≤ maxEdgeCapacity N :=
  le_maxNonnegVal_of_nonneg (g := fun x : Σ a b : V, Q a b ↦ N.capacity x.2.2)
    (i := ⟨a, b, e⟩) (N.capacity_nonneg e)

/-- Maximum simple-path travel latency across all O-D pairs and simple directed paths in `N`. -/
@[expose] noncomputable def maxPathLatency (N : RoadNetwork V Q) : ℝ :=
  (((Finset.univ : Finset (V × V)).sup fun st ↦
    (TauCeti.simplePathFinset Q st.1 st.2).sup fun P ↦
      Real.toNNReal (TauCeti.walkCost N.latency P.1) : NNReal) : ℝ)

/-- Definitional unfolding of `maxPathLatency`. -/
theorem maxPathLatency_def (N : RoadNetwork V Q) : maxPathLatency N =
    (((Finset.univ : Finset (V × V)).sup fun st ↦
      (TauCeti.simplePathFinset Q st.1 st.2).sup fun P ↦
        Real.toNNReal (TauCeti.walkCost N.latency P.1) : NNReal) : ℝ) := rfl

/-- `maxPathLatency N` is always nonnegative. -/
theorem maxPathLatency_nonneg (N : RoadNetwork V Q) : 0 ≤ maxPathLatency N := by
  have _ := N.latency; exact NNReal.coe_nonneg _

/-- Every simple directed path `P` has latency at most `maxPathLatency N`. -/
theorem walkCost_latency_le_maxPathLatency (N : RoadNetwork V Q) {s t : V}
    (P : TauCeti.SimplePath Q s t) : TauCeti.walkCost N.latency P.1 ≤ maxPathLatency N := by
  have hnonneg := walkCost_nonneg_of_nonneg N.latency_nonneg P.1
  rw [maxPathLatency_def, ← Real.coe_toNNReal _ hnonneg]
  refine NNReal.coe_le_coe.mpr (le_trans ?_ (Finset.le_sup (Finset.mem_univ (s, t))))
  exact Finset.le_sup (f := fun Q' : TauCeti.SimplePath Q s t ↦
    Real.toNNReal (TauCeti.walkCost N.latency Q'.1)) (TauCeti.mem_simplePathFinset P)

end MaxHelpers

/-! ### Privacy-preserving tolling policies, gradient descent, and trajectory generation -/

section PoliciesAndTrajectories

/-- A privacy-preserving dynamic tolling policy on arrow family `Q`: at each period `t`, the toll
assignment `nextToll t hist` depends solely on past aggregate edge flows `hist`. -/
@[ext] structure TollingPolicy (V : Type*) (Q : V → V → Type*) where
  /-- Toll vector `τ^(t)` chosen before period `t` from past aggregate edge flows. -/
  nextToll : ∀ t : ℕ, (Fin t → TauCeti.Assignment Q ℝ) → TauCeti.Assignment Q ℝ

/-- Projection of `nextToll` from `TollingPolicy.mk`. -/
@[simp] theorem TollingPolicy.nextToll_mk {V : Type*} {Q : V → V → Type*}
    (f : ∀ t : ℕ, (Fin t → TauCeti.Assignment Q ℝ) → TauCeti.Assignment Q ℝ) :
    (TollingPolicy.mk f).nextToll = f := rfl

/-- Predicate that a tolling policy produces nonnegative edge tolls for every history. -/
@[expose] def IsNonnegTollPolicy {V : Type*} {Q : V → V → Type*} (π : TollingPolicy V Q) : Prop :=
  ∀ t hist ⦃a b : V⦄ (e : Q a b), 0 ≤ π.nextToll t hist e

/-- Definitional unfolding of `IsNonnegTollPolicy`. -/
theorem isNonnegTollPolicy_def {V : Type*} {Q : V → V → Type*} (π : TollingPolicy V Q) :
    IsNonnegTollPolicy π = (∀ t hist ⦃a b : V⦄ (e : Q a b), 0 ≤ π.nextToll t hist e) := rfl

/-- Characterization of `IsNonnegTollPolicy`. -/
@[simp, grind =] theorem isNonnegTollPolicy_iff {V : Type*} {Q : V → V → Type*}
    {π : TollingPolicy V Q} :
    IsNonnegTollPolicy π ↔ ∀ t hist ⦃a b : V⦄ (e : Q a b), 0 ≤ π.nextToll t hist e := Iff.rfl

/-- Recursive projected dual gradient-descent toll update rule for capacities `c` and step `γ`. -/
@[expose] def gradientDescentToll {V : Type*} {Q : V → V → Type*}
    (c : TauCeti.Assignment Q ℝ) (γ : ℝ) :
    ∀ t : ℕ, (Fin t → TauCeti.Assignment Q ℝ) → TauCeti.Assignment Q ℝ
  | 0, _ => 0
  | t + 1, hist =>
    let prevToll := gradientDescentToll c γ t (fun i ↦ hist i.castSucc)
    let prevFlow := hist ⟨t, Nat.lt_succ_self t⟩
    fun _ _ e ↦ max (prevToll e - γ * (c e - prevFlow e)) 0

/-- Privacy-preserving projected dual gradient-descent tolling policy with target edge capacities
`c` and step size `γ`. -/
@[expose] def algGradientDescent {V : Type*} {Q : V → V → Type*}
    (c : TauCeti.Assignment Q ℝ) (γ : ℝ) : TollingPolicy V Q where
  nextToll := gradientDescentToll c γ

/-- At `t = 0`, `algGradientDescent c γ` sets zero tolls on every edge. -/
@[simp] theorem algGradientDescent_nextToll_zero {V : Type*} {Q : V → V → Type*}
    (c : TauCeti.Assignment Q ℝ) (γ : ℝ) (hist : Fin 0 → TauCeti.Assignment Q ℝ) :
    (algGradientDescent c γ).nextToll 0 hist = 0 := rfl

/-- At `t + 1`, `algGradientDescent c γ` updates each edge toll by
`max (prevToll e - γ * (c e - prevFlow e)) 0`. -/
@[simp] theorem algGradientDescent_nextToll_succ {V : Type*} {Q : V → V → Type*}
    (c : TauCeti.Assignment Q ℝ) (γ : ℝ) (t : ℕ)
    (hist : Fin (t + 1) → TauCeti.Assignment Q ℝ) {a b : V} (e : Q a b) :
    (algGradientDescent c γ).nextToll (t + 1) hist e =
      max ((algGradientDescent c γ).nextToll t (fun i ↦ hist i.castSucc) e -
        γ * (c e - hist ⟨t, Nat.lt_succ_self t⟩ e)) 0 := rfl

/-- For every `c` and `γ`, `algGradientDescent c γ` produces nonnegative edge tolls. -/
theorem isNonnegTollPolicy_algGradientDescent {V : Type*} {Q : V → V → Type*}
    (c : TauCeti.Assignment Q ℝ) (γ : ℝ) : IsNonnegTollPolicy (algGradientDescent c γ) := by
  intro t hist a b e; cases t <;> simp

/-- Boolean encoding of a binary path and outside-option allocation for O-D pair vector `od`. -/
abbrev BinaryAlloc (V : Type*) (Q : V → V → Type*) (U : Type*) (od : U → V × V) : Type _ :=
  (∀ u : U, TauCeti.SimplePath Q (od u).1 (od u).2 → Bool) × (U → Bool)

/-- Decoding of a boolean allocation into a `{0, 1}`-valued `(PathFlow, U → ℝ)` pair. -/
@[expose] def decodeBinaryAlloc {V : Type*} {Q : V → V → Type*} {U : Type*} {od : U → V × V}
    (b : BinaryAlloc V Q U od) : PathFlow V Q U od × (U → ℝ) :=
  (fun u P ↦ if b.1 u P then 1 else 0, fun u ↦ if b.2 u then 1 else 0)

/-- Definitional unfolding of `decodeBinaryAlloc`. -/
theorem decodeBinaryAlloc_def {V : Type*} {Q : V → V → Type*} {U : Type*} {od : U → V × V}
    (b : BinaryAlloc V Q U od) :
    decodeBinaryAlloc b =
      (fun u P ↦ if b.1 u P then 1 else 0, fun u ↦ if b.2 u then 1 else 0) := rfl

/-- Every binary path and outside-option flow pair arises from `decodeBinaryAlloc`. -/
theorem exists_binaryAlloc_eq {V : Type*} {Q : V → V → Type*} {U : Type*}
    {od : U → V × V} {f : PathFlow V Q U od} {f₀ : U → ℝ} (hbin : IsBinaryFlow od f f₀) :
    ∃ b : BinaryAlloc V Q U od, decodeBinaryAlloc b = (f, f₀) := by
  classical
  refine ⟨(fun u P ↦ decide (f u P = 1), fun u ↦ decide (f₀ u = 1)), ?_⟩
  ext u P
  · rcases hbin.1 u P with h | h <;> simp [decodeBinaryAlloc_def, h]
  · rcases hbin.2 u with h | h <;> simp [decodeBinaryAlloc_def, h]

/-- Canonical finite list enumerating all boolean binary allocations for `od`. -/
@[expose] noncomputable def binaryAllocList (V : Type*) (Q : V → V → Type*)
    [Finite V] [∀ a b, Finite (Q a b)] (U : Type*) [Finite U] (od : U → V × V) :
    List (BinaryAlloc V Q U od) :=
  (@Finset.univ (BinaryAlloc V Q U od) (Fintype.ofFinite _)).toList

private lemma mem_binaryAllocList {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Finite U] {od : U → V × V}
    (b : BinaryAlloc V Q U od) : b ∈ binaryAllocList V Q U od :=
  Finset.mem_toList.mpr (@Finset.mem_univ (BinaryAlloc V Q U od) (Fintype.ofFinite _) b)

section TrajectoryDefs

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} [Finite U] (lam : U → ℝ)

private noncomputable def pickBinaryAlloc
    (od_t : U → V × V) (v_t : U → ℝ) (τ_t : TauCeti.Assignment Q ℝ) :
    BinaryAlloc V Q U od_t := by
  classical
  exact ((binaryAllocList V Q U od_t).find? (fun b ↦
    decide (IsEquilibrium N.latency od_t v_t lam τ_t
      (decodeBinaryAlloc b).1 (decodeBinaryAlloc b).2))).getD
    (fun _ _ ↦ false, fun _ ↦ false)

private lemma pickBinaryAlloc_isEquilibrium
    (od_t : U → V × V) (v_t : U → ℝ) (τ_t : TauCeti.Assignment Q ℝ) :
    IsEquilibrium N.latency od_t v_t lam τ_t
      (decodeBinaryAlloc (pickBinaryAlloc N lam od_t v_t τ_t)).1
      (decodeBinaryAlloc (pickBinaryAlloc N lam od_t v_t τ_t)).2 := by
  classical
  let pred : BinaryAlloc V Q U od_t → Bool := fun b ↦
    decide (IsEquilibrium N.latency od_t v_t lam τ_t
      (decodeBinaryAlloc b).1 (decodeBinaryAlloc b).2)
  have hne : (binaryAllocList V Q U od_t).find? pred ≠ none := by
    intro hnone
    obtain ⟨f, f₀, heq⟩ := exists_isEquilibrium N.latency od_t v_t lam τ_t
    obtain ⟨b, hb⟩ := exists_binaryAlloc_eq heq.to_isBinaryFlow
    have hpred : pred b = true := decide_eq_true (by simpa [hb] using heq)
    exact absurd (List.find?_eq_none.mp hnone b (mem_binaryAllocList b)) (by simp [hpred])
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hsome : pred b = true := List.find?_some hb
  have hpick : pickBinaryAlloc N lam od_t v_t τ_t = b := by
    dsimp only [pickBinaryAlloc]; rw [hb]; rfl
  rw [hpick]; exact of_decide_eq_true hsome

/-- Canonical measurable equilibrium selector: enumerates all binary path/outside-option
allocations for `od_t` and selects the first one satisfying `IsEquilibrium`. -/
noncomputable def canonicalEqChoice
    (od_t : U → V × V) (v_t : U → ℝ) (τ_t : TauCeti.Assignment Q ℝ) :
    {p : PathFlow V Q U od_t × (U → ℝ) // IsEquilibrium N.latency od_t v_t lam τ_t p.1 p.2} :=
  ⟨decodeBinaryAlloc (pickBinaryAlloc N lam od_t v_t τ_t),
    pickBinaryAlloc_isEquilibrium N lam od_t v_t τ_t⟩

/-- Explicit find-and-decode characterization of `(canonicalEqChoice N lam od_t v_t τ_t).1`. -/
theorem canonicalEqChoice_val_eq
    (od_t : U → V × V) (v_t : U → ℝ) (τ_t : TauCeti.Assignment Q ℝ) :
    (canonicalEqChoice N lam od_t v_t τ_t).1 =
      (by classical
        exact decodeBinaryAlloc (((binaryAllocList V Q U od_t).find? (fun b ↦
          decide (IsEquilibrium N.latency od_t v_t lam τ_t
            (decodeBinaryAlloc b).1 (decodeBinaryAlloc b).2))).getD
          (fun _ _ ↦ false, fun _ ↦ false))) := by
  classical
  simp only [canonicalEqChoice, pickBinaryAlloc]

section ClosedLoop

variable (π : TollingPolicy V Q) (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
  (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
    IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2})

/-- Prefix history of aggregate edge flows up to period `t` along a closed-loop trajectory. -/
@[expose] noncomputable def policyFlowHist : ∀ t : ℕ, Fin t → TauCeti.Assignment Q ℝ
  | 0 => Fin.elim0
  | t + 1 =>
    let _ : Fintype U := Fintype.ofFinite U
    let hist := policyFlowHist t
    Fin.snoc hist (edgeFlow (eqChoice t (π.nextToll t hist)).1.1)

/-- Toll vector `τ^(t)` generated at period `t` by running policy `π` in closed loop. -/
@[expose] noncomputable def policyToll (t : ℕ) : TauCeti.Assignment Q ℝ :=
  π.nextToll t (policyFlowHist N lam π od v eqChoice t)

/-- Equilibrium path flow `f^t` generated at period `t` by running policy `π` in closed loop. -/
@[expose] noncomputable def policyPathFlow (t : ℕ) : PathFlow V Q U (od t) :=
  (eqChoice t (policyToll N lam π od v eqChoice t)).1.1

/-- Equilibrium outside-option flow `f_o^t` generated at period `t` by running policy `π`. -/
@[expose] noncomputable def policyOutsideFlow (t : ℕ) : U → ℝ :=
  (eqChoice t (policyToll N lam π od v eqChoice t)).1.2

/-- Aggregate edge flow `x^t` induced at period `t` by running policy `π` in closed loop. -/
@[expose] noncomputable def policyEdgeFlow (t : ℕ) : TauCeti.Assignment Q ℝ :=
  let _ : Fintype U := Fintype.ofFinite U
  edgeFlow (policyPathFlow N lam π od v eqChoice t)

private lemma policyFlowHist_apply : ∀ (t : ℕ) (i : Fin t),
    policyFlowHist N lam π od v eqChoice t i = policyEdgeFlow N lam π od v eqChoice i
  | 0, i => Fin.elim0 i
  | t + 1, i => by
    dsimp only [policyFlowHist]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; rfl
    · rw [Fin.snoc_castSucc, policyFlowHist_apply t j]; rfl

/-- Closed-loop toll identity: `policyToll ... t` equals `π.nextToll t` applied to past flows. -/
theorem policyToll_eq (t : ℕ) :
    policyToll N lam π od v eqChoice t =
      π.nextToll t (fun i ↦ policyEdgeFlow N lam π od v eqChoice i) := by
  rw [policyToll]; congr 1; funext i; exact policyFlowHist_apply N lam π od v eqChoice t i

/-- At every period `t`, the closed-loop flows form an atomic equilibrium under `policyToll`. -/
theorem policy_isEquilibrium (t : ℕ) :
    IsEquilibrium N.latency (od t) (v t) lam (policyToll N lam π od v eqChoice t)
      (policyPathFlow N lam π od v eqChoice t) (policyOutsideFlow N lam π od v eqChoice t) :=
  (eqChoice t (policyToll N lam π od v eqChoice t)).2

end ClosedLoop

/-- At `t = 0`, `algGradientDescent N.capacity γ` produces zero closed-loop tolls. -/
@[simp] theorem algGradientDescent_policyToll_zero (γ : ℝ)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) :
    policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice 0 = 0 := by
  simp [policyToll]

/-- Closed-loop toll update equation for `algGradientDescent N.capacity γ`. -/
theorem algGradientDescent_policyToll_succ (γ : ℝ)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (t : ℕ) {a b : V} (e : Q a b) :
    policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice (t + 1) e =
      max (policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice t e -
        γ * (N.capacity e -
          policyEdgeFlow N lam (algGradientDescent N.capacity γ) od v eqChoice t e)) 0 := by
  rw [policyToll, algGradientDescent_nextToll_succ]
  have h1 :
      (fun i : Fin t ↦
        policyFlowHist N lam (algGradientDescent N.capacity γ) od v eqChoice (t + 1) i.castSucc) =
      policyFlowHist N lam (algGradientDescent N.capacity γ) od v eqChoice t :=
    funext fun i ↦ by rw [policyFlowHist_apply, policyFlowHist_apply]; rfl
  rw [h1, policyFlowHist_apply]; rfl

/-- Under any nonnegative tolling policy `π`, all closed-loop edge tolls are nonnegative. -/
theorem policyToll_nonneg {π : TollingPolicy V Q} (hπ : IsNonnegTollPolicy π)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (t : ℕ) {a b : V} (e : Q a b) :
    0 ≤ policyToll N lam π od v eqChoice t e := hπ t _ e

end TrajectoryDefs

section TrajectoryFintype

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ)

/-- Definitional unfolding of `policyEdgeFlow` using a `Fintype U` instance. -/
theorem policyEdgeFlow_def (π : TollingPolicy V Q)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (t : ℕ) :
    policyEdgeFlow N lam π od v eqChoice t =
      edgeFlow (policyPathFlow N lam π od v eqChoice t) := by
  rw [policyEdgeFlow]; congr 1; exact Subsingleton.elim _ _

omit [Fintype U] in
/-- Closed-loop aggregate edge flows are nonnegative at every period `t`. -/
theorem policyEdgeFlow_nonneg [Finite U] (π : TollingPolicy V Q)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (t : ℕ) {a b : V} (e : Q a b) :
    0 ≤ policyEdgeFlow N lam π od v eqChoice t e := by
  let _ : Fintype U := Fintype.ofFinite U
  rw [policyEdgeFlow_def]
  exact edgeFlow_nonneg (policy_isEquilibrium N lam π od v eqChoice t).to_isBinaryFlow.nonneg e

/-- Closed-loop aggregate edge flows are bounded above by `Fintype.card U` at every period `t`. -/
theorem policyEdgeFlow_le_card (π : TollingPolicy V Q)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (t : ℕ) {a b : V} (e : Q a b) :
    policyEdgeFlow N lam π od v eqChoice t e ≤ Fintype.card U := by
  have heq := policy_isEquilibrium N lam π od v eqChoice t
  have hsum1 : ∀ u, ∑ P ∈ TauCeti.simplePathFinset Q (od t u).1 (od t u).2,
      policyPathFlow N lam π od v eqChoice t u P ≤ 1 :=
    fun u ↦ by linarith [heq.to_isUnitSumFlow u, heq.to_isBinaryFlow.outside_nonneg u]
  rw [policyEdgeFlow_def]; exact edgeFlow_le_card heq.to_isBinaryFlow.nonneg hsum1 e

end TrajectoryFintype

section OfflineOpt

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ)

/-- Optimal objective value `U_t^*` of the offline system-optimum integer program. -/
@[expose] noncomputable def offlineOptCost (od_t : U → V × V) (v_t : U → ℝ) : ℝ :=
  let opt := Classical.choose (exists_isIPOptimal N od_t v_t lam)
  let opt₀ := Classical.choose (Classical.choose_spec (exists_isIPOptimal N od_t v_t lam))
  systemCost N.latency v_t lam opt opt₀

/-- Definitional unfolding of `offlineOptCost`. -/
theorem offlineOptCost_def (od_t : U → V × V) (v_t : U → ℝ) : offlineOptCost N lam od_t v_t =
    let opt := Classical.choose (exists_isIPOptimal N od_t v_t lam)
    let opt₀ := Classical.choose (Classical.choose_spec (exists_isIPOptimal N od_t v_t lam))
    systemCost N.latency v_t lam opt opt₀ := rfl

/-- The witness pair underlying `offlineOptCost` is IP-optimal. -/
theorem offlineOptCost_spec (od_t : U → V × V) (v_t : U → ℝ) : IsIPOptimal N od_t v_t lam
    (Classical.choose (exists_isIPOptimal N od_t v_t lam))
    (Classical.choose (Classical.choose_spec (exists_isIPOptimal N od_t v_t lam))) :=
  Classical.choose_spec (Classical.choose_spec (exists_isIPOptimal N od_t v_t lam))

omit lam in
private lemma systemCost_nonneg_of_nonneg {od_t : U → V × V} {v_t lam' : U → ℝ}
    {f : PathFlow V Q U od_t} {f₀ : U → ℝ} (hf : ∀ u P, 0 ≤ f u P) (hf₀ : ∀ u, 0 ≤ f₀ u)
    (hv : ∀ u, 0 ≤ v_t u) (hlam : ∀ u, 0 ≤ lam' u) :
    0 ≤ systemCost N.latency v_t lam' f f₀ := by
  rw [systemCost_def]
  refine Finset.sum_nonneg fun u _ ↦ add_nonneg ?_ (mul_nonneg (hlam u) (hf₀ u))
  exact mul_nonneg (hv u) (Finset.sum_nonneg fun P _ ↦
    mul_nonneg (walkCost_nonneg_of_nonneg N.latency_nonneg P.1) (hf u P))

omit lam in
private lemma isIPFeasible_outside (od_t : U → V × V) :
    IsIPFeasible N od_t (fun _ _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨⟨fun u ↦ ?_, fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one, fun a b e ↦ ?_⟩,
    ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ Or.inr rfl⟩⟩
  · simp
  · simpa [edgeFlow_apply] using N.capacity_nonneg e

end OfflineOpt

/-- Every IP-feasible flow `(f, f₀)` has system cost at least `offlineOptCost`. -/
theorem offlineOptCost_le {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
    {N : RoadNetwork V Q} {U : Type*} [Fintype U] {lam : U → ℝ} {od_t : U → V × V}
    {v_t : U → ℝ} {f : PathFlow V Q U od_t} {f₀ : U → ℝ} (hfeas : IsIPFeasible N od_t f f₀) :
    offlineOptCost N lam od_t v_t ≤ systemCost N.latency v_t lam f f₀ :=
  (offlineOptCost_spec N lam od_t v_t).systemCost_le hfeas

/-- If `(f, f₀)` is IP-optimal, its system cost equals `offlineOptCost`. -/
theorem IsIPOptimal.systemCost_eq_offlineOptCost {V : Type*} {Q : V → V → Type*}
    [Finite V] [∀ a b, Finite (Q a b)] {N : RoadNetwork V Q} {U : Type*} [Fintype U]
    {lam : U → ℝ} {od_t : U → V × V} {v_t : U → ℝ}
    {f : PathFlow V Q U od_t} {f₀ : U → ℝ} (hopt : IsIPOptimal N od_t v_t lam f f₀) :
    systemCost N.latency v_t lam f f₀ = offlineOptCost N lam od_t v_t :=
  le_antisymm (hopt.systemCost_le (offlineOptCost_spec N lam od_t v_t).to_isIPFeasible)
    (offlineOptCost_le hopt.to_isIPFeasible)

/-- Under nonnegative values of time and outside-option costs, `offlineOptCost` is nonnegative. -/
theorem offlineOptCost_nonneg {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
    (N : RoadNetwork V Q) {U : Type*} [Fintype U] {lam : U → ℝ} (od_t : U → V × V)
    {v_t : U → ℝ} (hv : ∀ u, 0 ≤ v_t u) (hlam : ∀ u, 0 ≤ lam u) :
    0 ≤ offlineOptCost N lam od_t v_t := by
  rw [offlineOptCost_def]
  have hfeas := (offlineOptCost_spec N lam od_t v_t).to_isIPFeasible
  exact systemCost_nonneg_of_nonneg N hfeas.to_isLPFeasible.nonneg
    hfeas.to_isLPFeasible.outside_nonneg hv hlam

/-- Upper bound on `|systemCost|` for any nonnegative unit-sum flow `(f, f₀)` under nonnegative
values of time and outside-option costs. -/
theorem abs_systemCost_le {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
    (N : RoadNetwork V Q) {U : Type*} [Fintype U] {od_t : U → V × V} {v_t lam : U → ℝ}
    {f : PathFlow V Q U od_t} {f₀ : U → ℝ} (hunit : IsUnitSumFlow od_t f f₀)
    (hf : ∀ u P, 0 ≤ f u P) (hf₀ : ∀ u, 0 ≤ f₀ u) (hv : ∀ u, 0 ≤ v_t u) (hlam : ∀ u, 0 ≤ lam u) :
    |systemCost N.latency v_t lam f f₀| ≤ ∑ u : U, (v_t u * maxPathLatency N + lam u) := by
  rw [abs_of_nonneg (systemCost_nonneg_of_nonneg N hf hf₀ hv hlam), systemCost_def]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hsum_le : ∑ P ∈ TauCeti.simplePathFinset Q (od_t u).1 (od_t u).2, f u P ≤ 1 := by
    linarith [hunit u, hf₀ u]
  have hf0_le : f₀ u ≤ 1 := by
    have hnonneg := Finset.sum_nonneg fun P (_ : P ∈ TauCeti.simplePathFinset Q (od_t u).1
      (od_t u).2) ↦ hf u P
    linarith [hunit u]
  have hpath_le : ∑ P ∈ TauCeti.simplePathFinset Q (od_t u).1 (od_t u).2,
      TauCeti.walkCost N.latency P.1 * f u P ≤ maxPathLatency N :=
    (Finset.sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_right
      (walkCost_latency_le_maxPathLatency N P) (hf u P)).trans
      ((Finset.mul_sum _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hsum_le (maxPathLatency_nonneg N)).trans_eq (mul_one _)))
  exact add_le_add (mul_le_mul_of_nonneg_left hpath_le (hv u))
    (by simpa using mul_le_mul_of_nonneg_left hf0_le (hlam u))

/-- Upper bound `|offlineOptCost N lam od_t v_t| ≤ ∑ u, lam u` via the all-outside-option
IP-feasible allocation. -/
theorem abs_offlineOptCost_le {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
    (N : RoadNetwork V Q) {U : Type*} [Fintype U] {lam : U → ℝ} (od_t : U → V × V)
    {v_t : U → ℝ} (hv : ∀ u, 0 ≤ v_t u) (hlam : ∀ u, 0 ≤ lam u) :
    |offlineOptCost N lam od_t v_t| ≤ ∑ u : U, lam u := by
  rw [abs_of_nonneg (offlineOptCost_nonneg N od_t hv hlam)]
  exact (offlineOptCost_le (isIPFeasible_outside N od_t)).trans_eq (by simp [systemCost_def])

end PoliciesAndTrajectories

/-! ### Performance measures: regret and cumulative constraint violation -/

section PerformanceMeasures

section RegretMeasure

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ a b, Finite (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ)
  (od : ℕ → U → V × V) (v : ℕ → U → ℝ) (f : ∀ t, PathFlow V Q U (od t)) (f₀ : ℕ → U → ℝ)

/-- Sample-path cumulative regret over `T` periods relative to `offlineOptCost`. -/
@[expose] noncomputable def pathwiseRegret (T : ℕ) : ℝ := ∑ t ∈ Finset.range T,
  (systemCost N.latency (v t) lam (f t) (f₀ t) - offlineOptCost N lam (od t) (v t))

/-- Definitional unfolding of `pathwiseRegret`. -/
theorem pathwiseRegret_def (T : ℕ) : pathwiseRegret N lam od v f f₀ T = ∑ t ∈ Finset.range T,
    (systemCost N.latency (v t) lam (f t) (f₀ t) - offlineOptCost N lam (od t) (v t)) := rfl

/-- Sample-path cumulative regret vanishes at horizon `T = 0`. -/
@[simp] theorem pathwiseRegret_zero : pathwiseRegret N lam od v f f₀ 0 = 0 := by
  simp [pathwiseRegret_def]

end RegretMeasure

section ViolationMeasure

variable {V : Type*} {Q : V → V → Type*}

/-- Cumulative edgewise capacity violation vector `(∑_{t < T} (x^t - c))_+` over `T` periods. -/
@[expose] noncomputable def cumViolationVec (N : RoadNetwork V Q)
    (x : ℕ → TauCeti.Assignment Q ℝ) (T : ℕ) : TauCeti.Assignment Q ℝ :=
  fun _ _ e ↦ max (∑ t ∈ Finset.range T, (x t e - N.capacity e)) 0

/-- Definitional unfolding of `cumViolationVec`. -/
theorem cumViolationVec_def (N : RoadNetwork V Q) (x : ℕ → TauCeti.Assignment Q ℝ) (T : ℕ) :
    cumViolationVec N x T = fun _ _ e ↦ max (∑ t ∈ Finset.range T, (x t e - N.capacity e)) 0 := rfl

/-- Pointwise evaluation of `cumViolationVec`. -/
@[simp, grind =] theorem cumViolationVec_apply (N : RoadNetwork V Q)
    (x : ℕ → TauCeti.Assignment Q ℝ) (T : ℕ) {a b : V} (e : Q a b) :
    cumViolationVec N x T e = max (∑ t ∈ Finset.range T, (x t e - N.capacity e)) 0 := rfl

/-- Cumulative violation vector vanishes at horizon `T = 0`. -/
@[simp] theorem cumViolationVec_zero (N : RoadNetwork V Q) (x : ℕ → TauCeti.Assignment Q ℝ) :
    cumViolationVec N x 0 = 0 := by funext a b e; rw [cumViolationVec_apply N]; simp

/-- Every entry of `cumViolationVec` is nonnegative. -/
theorem cumViolationVec_nonneg (N : RoadNetwork V Q) (x : ℕ → TauCeti.Assignment Q ℝ) (T : ℕ)
    {a b : V} (e : Q a b) : 0 ≤ cumViolationVec N x T e := by
  rw [cumViolationVec_apply N]; exact le_max_right _ _

variable [Fintype V] [∀ a b, Fintype (Q a b)]

/-- Euclidean `L²` norm `‖z‖₂ = √(∑_{e ∈ E} z_e²)` of a real-valued arrow assignment `z`. -/
@[expose] noncomputable def assignmentL2Norm (z : TauCeti.Assignment Q ℝ) : ℝ :=
  √(∑ a : V, ∑ b : V, ∑ e : Q a b, (z e) ^ 2)

/-- Definitional unfolding of `assignmentL2Norm`. -/
theorem assignmentL2Norm_def (z : TauCeti.Assignment Q ℝ) :
    assignmentL2Norm z = √(∑ a : V, ∑ b : V, ∑ e : Q a b, (z e) ^ 2) := rfl

/-- `assignmentL2Norm` is always nonnegative. -/
theorem assignmentL2Norm_nonneg (z : TauCeti.Assignment Q ℝ) : 0 ≤ assignmentL2Norm z :=
  Real.sqrt_nonneg _

/-- The `L²` norm of the zero assignment is `0`. -/
@[simp] theorem assignmentL2Norm_zero : assignmentL2Norm (0 : TauCeti.Assignment Q ℝ) = 0 := by
  simp [assignmentL2Norm_def]

/-- Squared `L²` norm identity `(assignmentL2Norm z)² = ∑ a, ∑ b, ∑ e, (z e)²`. -/
theorem assignmentL2Norm_sq (z : TauCeti.Assignment Q ℝ) :
    (assignmentL2Norm z) ^ 2 = ∑ a : V, ∑ b : V, ∑ e : Q a b, (z e) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun e _ ↦ sq_nonneg (z e))

private lemma sqrt_natCast_le (n : ℕ) : √(n : ℝ) ≤ (n : ℝ) := by
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self n
  simpa [Real.sqrt_sq (Nat.cast_nonneg n)] using Real.sqrt_le_sqrt hn

/-- For any nonnegative assignment `z` bounded entrywise by `M ≥ 0`, `assignmentL2Norm z` is at
most `(edgeCard V Q : ℝ) * M`. -/
theorem assignmentL2Norm_le_card_mul (z : TauCeti.Assignment Q ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hz0 : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ z e) (hzM : ∀ ⦃a b : V⦄ (e : Q a b), z e ≤ M) :
    assignmentL2Norm z ≤ (edgeCard V Q : ℝ) * M := by
  rw [assignmentL2Norm_def]
  have hsq : ∑ a : V, ∑ b : V, ∑ e : Q a b, (z e) ^ 2 ≤ (edgeCard V Q : ℝ) * M ^ 2 := by
    calc ∑ a : V, ∑ b : V, ∑ e : Q a b, (z e) ^ 2
        ≤ ∑ a : V, ∑ b : V, ∑ _e : Q a b, M ^ 2 := Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun e _ ↦
            pow_le_pow_left₀ (hz0 e) (hzM e) 2
      _ = (edgeCard V Q : ℝ) * M ^ 2 := by
        rw [edgeCard_eq_sum]; simp only [Finset.sum_mul, one_mul]
  calc √(∑ a : V, ∑ b : V, ∑ e : Q a b, (z e) ^ 2)
      ≤ √((edgeCard V Q : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(edgeCard V Q : ℝ) * M := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM0]
    _ ≤ (edgeCard V Q : ℝ) * M := mul_le_mul_of_nonneg_right (sqrt_natCast_le (edgeCard V Q)) hM0

/-- Sample-path `L²` cumulative capacity constraint violation `‖(∑_{t < T} (x^t - c))_+‖₂`. -/
@[expose] noncomputable def pathwiseViolation (N : RoadNetwork V Q)
    (x : ℕ → TauCeti.Assignment Q ℝ) (T : ℕ) : ℝ :=
  assignmentL2Norm (cumViolationVec N x T)

/-- Definitional unfolding of `pathwiseViolation`. -/
theorem pathwiseViolation_def (N : RoadNetwork V Q) (x : ℕ → TauCeti.Assignment Q ℝ) (T : ℕ) :
    pathwiseViolation N x T = assignmentL2Norm (cumViolationVec N x T) := rfl

/-- Sample-path cumulative constraint violation is always nonnegative. -/
theorem pathwiseViolation_nonneg (N : RoadNetwork V Q) (x : ℕ → TauCeti.Assignment Q ℝ) (T : ℕ) :
    0 ≤ pathwiseViolation N x T := assignmentL2Norm_nonneg (cumViolationVec N x T)

/-- Sample-path cumulative constraint violation vanishes at horizon `T = 0`. -/
@[simp] theorem pathwiseViolation_zero (N : RoadNetwork V Q) (x : ℕ → TauCeti.Assignment Q ℝ) :
    pathwiseViolation N x 0 = 0 := by simp [pathwiseViolation_def, cumViolationVec_zero N]

end ViolationMeasure

section ExpectedMeasures

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} [Fintype U] (lam : U → ℝ)
  {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)

/-- Expected cumulative regret `R_T` over horizon `T` under measure `P`. -/
@[expose] noncomputable def expectedRegret (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (f : ∀ t ω, PathFlow V Q U (od t ω)) (f₀ : ℕ → Ω → U → ℝ) (T : ℕ) : ℝ :=
  ∫ ω, pathwiseRegret N lam (fun t ↦ od t ω) (fun t ↦ v t ω)
    (fun t ↦ f t ω) (fun t ↦ f₀ t ω) T ∂P

/-- Definitional unfolding of `expectedRegret`. -/
theorem expectedRegret_def (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (f : ∀ t ω, PathFlow V Q U (od t ω)) (f₀ : ℕ → Ω → U → ℝ) (T : ℕ) :
    expectedRegret N lam P od v f f₀ T = ∫ ω, pathwiseRegret N lam (fun t ↦ od t ω)
      (fun t ↦ v t ω) (fun t ↦ f t ω) (fun t ↦ f₀ t ω) T ∂P := rfl

/-- Expected cumulative regret vanishes at horizon `T = 0`. -/
@[simp] theorem expectedRegret_zero (od : ℕ → Ω → U → V × V) (v : ℕ → Ω → U → ℝ)
    (f : ∀ t ω, PathFlow V Q U (od t ω)) (f₀ : ℕ → Ω → U → ℝ) :
    expectedRegret N lam P od v f f₀ 0 = 0 := by simp [expectedRegret_def]

end ExpectedMeasures

section ExpectedViolationMeasure

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  (N : RoadNetwork V Q) {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)

/-- Expected cumulative constraint violation `V_T = E[‖(∑_{t < T} (x^t - c))_+‖₂]` over `T`. -/
@[expose] noncomputable def expectedViolation (x : ℕ → Ω → TauCeti.Assignment Q ℝ) (T : ℕ) : ℝ :=
  ∫ ω, pathwiseViolation N (fun t ↦ x t ω) T ∂P

/-- Definitional unfolding of `expectedViolation`. -/
theorem expectedViolation_def (x : ℕ → Ω → TauCeti.Assignment Q ℝ) (T : ℕ) :
    expectedViolation N P x T = ∫ ω, pathwiseViolation N (fun t ↦ x t ω) T ∂P := rfl

/-- Expected cumulative constraint violation vanishes at horizon `T = 0`. -/
@[simp] theorem expectedViolation_zero (x : ℕ → Ω → TauCeti.Assignment Q ℝ) :
    expectedViolation N P x 0 = 0 := by simp [expectedViolation_def]

end ExpectedViolationMeasure

end PerformanceMeasures

end Papers.arxiv_2203_17150

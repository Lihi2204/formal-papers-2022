module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaskaran Grover, Changliu Liu, Katia
   Sycara, "The Before, During, and After of Multi-Robot Deadlock", arXiv:2206.01781 (v1),
   https://arxiv.org/abs/2206.01781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2206_01781.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Module

/-!
# Active-Constraint Deadlock Graphs and Enumeration Complexity Bounds

This module formalizes Section 5.2 (`\label{complexity}`) from Jaskaran Grover, Changliu Liu, and
Katia Sycara, *"The Before, During and After of Multi-Robot Deadlock"* (`arXiv:2206.01781v1`), under
standard Lean axioms, extracted from `Papers.«arxiv-2206.01781».DuringDeadlock` to keep file
lengths modular.

## Main declarations

- `deadlockActiveGraph`, `admissibleDeadlockGraphs`, `card_admissibleDeadlockGraphs_lt`,
  `realizableDeadlockGraphs`, `exists_pd_mem_systemDeadlockSet_of_embedding`,
  `mem_realizableDeadlockGraphs_of_embedding`,
  `pathGraph_comap_mem_realizableDeadlockGraphs`,
  `cycleGraph_comap_mem_realizableDeadlockGraphs`, `card_realizableDeadlockGraphs_ge`,
  `card_admissibleDeadlockGraphs_ge`: active-constraint graphs (Lemma 10, `\label{symm}`), strict
  upper bound $< 2^{\binom{N}{2}}$ via Lemma 9, general planar embedding realizability, planar path
  ($N!/2$) and regular-polygon cycle ($(N-1)!/2$) realizations, and lower bound
  $\frac{1}{2}(N+1)(N-1)!$ for $N \ge 3$ (Section 5.2).
- `norm_unitDir_sub`, `regularPolygon_sin_cmp`: trigonometric chord-length and minimum-chord
  characterizations for regular $N$-gons shared with three-robot deadlock geometry.

## Source correspondence

- `\label{complexity}`: Section 5.2 graph enumeration complexity upper and lower bounds.
-/

public section

open Finset Real Set SimpleGraph
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_01781

/-! ## 1. Section 5.2: Graph Enumeration Complexity Analysis (`\label{complexity}`) -/

section ComplexityAnalysis

variable {N : ℕ}

/-- The active-constraint graph of an $N$-robot configuration `p` at zero control: vertices
$i, j \in \mathrm{Fin}\,N$ are adjacent if and only if $j \in \mathcal{A}_i(\boldsymbol{0})$. -/
noncomputable def deadlockActiveGraph (γ Ds : ℝ) (p : Fin N → Vec2) : SimpleGraph (Fin N) where
  Adj i j := j ∈ activeConstraintSet γ Ds p i 0
  symm := ⟨fun _ _ h ↦ (mem_activeConstraintSet_zero_comm γ Ds p _ _).mp h⟩
  loopless := ⟨fun _ h ↦ (mem_activeConstraintSet_iff.mp h).1 rfl⟩

noncomputable instance instDecidableRelDeadlockActiveGraphAdj (γ Ds : ℝ) (p : Fin N → Vec2) :
    DecidableRel (deadlockActiveGraph γ Ds p).Adj :=
  fun _ _ ↦ Classical.propDecidable _

theorem deadlockActiveGraph_def (γ Ds : ℝ) (p : Fin N → Vec2) :
    deadlockActiveGraph γ Ds p =
      ⟨fun i j ↦ j ∈ activeConstraintSet γ Ds p i 0,
        ⟨fun _ _ h ↦ (mem_activeConstraintSet_zero_comm γ Ds p _ _).mp h⟩,
        ⟨fun _ h ↦ (mem_activeConstraintSet_iff.mp h).1 rfl⟩⟩ := by rfl

@[simp, grind =]
theorem deadlockActiveGraph_adj {γ Ds : ℝ} {p : Fin N → Vec2} {i j : Fin N} :
    (deadlockActiveGraph γ Ds p).Adj i j ↔ j ∈ activeConstraintSet γ Ds p i 0 := by rfl

theorem deadlockActiveGraph_adj_iff_norm_relPos_eq {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    {p : Fin N → Vec2} {i j : Fin N} :
    (deadlockActiveGraph γ Ds p).Adj i j ↔ i ≠ j ∧ ‖relPos (p i) (p j)‖ = Ds := by
  rw [deadlockActiveGraph_adj, mem_activeConstraintSet_zero_iff hγ hDs, ne_comm]

/-! ### 1.1 Upper Bound $2^{\binom{N}{2}}$ (Section 5.2.1) -/

private noncomputable def simpleGraphEquivEdgePowerset (N : ℕ) :
    SimpleGraph (Fin N) ≃
      {s : Finset (Sym2 (Fin N)) // s ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset.powerset} where
  toFun G := by
    classical exact ⟨G.edgeFinset, Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)⟩
  invFun s := SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 (Fin N)))
  left_inv G := by classical simp only [coe_edgeFinset, fromEdgeSet_edgeSet]
  right_inv := by
    classical
    rintro ⟨s, hs⟩; ext e
    simp only [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    rw [Finset.mem_powerset] at hs
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, not_isDiag_of_mem_edgeSet _ (mem_edgeFinset.mp (hs he))⟩⟩

/-- The total number of labeled simple graphs on $N$ vertices is $2^{\binom{N}{2}}$. -/
theorem card_simpleGraph_fin (N : ℕ) :
    Fintype.card (SimpleGraph (Fin N)) = 2 ^ (N.choose 2) := by
  rw [Fintype.card_congr (simpleGraphEquivEdgePowerset N), Fintype.card_coe,
    Finset.card_powerset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Simple graphs on `Fin N` with no isolated vertices (`∀ i, ∃ j, G.Adj i j`), corresponding to
nonemptiness of $\mathcal{A}_i(\boldsymbol{0})$ in system deadlock. -/
def admissibleDeadlockGraphs (N : ℕ) : Set (SimpleGraph (Fin N)) :=
  {G : SimpleGraph (Fin N) | ∀ i : Fin N, ∃ j : Fin N, G.Adj i j}

theorem admissibleDeadlockGraphs_def (N : ℕ) :
    admissibleDeadlockGraphs N = {G | ∀ i : Fin N, ∃ j : Fin N, G.Adj i j} := by rfl

@[simp, grind =] theorem mem_admissibleDeadlockGraphs_iff {G : SimpleGraph (Fin N)} :
    G ∈ admissibleDeadlockGraphs N ↔ ∀ i : Fin N, ∃ j : Fin N, G.Adj i j := by rfl

/-- For every configuration `p` in `systemDeadlockSet` with nonzero proportional gains, the
active-constraint graph `deadlockActiveGraph γ Ds p` has no isolated vertices. -/
theorem deadlockActiveGraph_mem_admissibleDeadlockGraphs {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 ≤ Ds)
    {kp : Fin N → ℝ} {pd p : Fin N → Vec2} (hkp : ∀ i : Fin N, kp i ≠ 0)
    (hp : p ∈ systemDeadlockSet γ Ds kp pd) :
    deadlockActiveGraph γ Ds p ∈ admissibleDeadlockGraphs N := by
  rw [mem_admissibleDeadlockGraphs_iff]; intro i
  obtain ⟨⟨_, hkkt⟩, hne⟩ := (isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs).mp
    ((mem_systemDeadlockSet_iff γ Ds kp pd p).mp hp i)
  exact activeConstraintSet_zero_nonempty (hkp i) hne hkkt

/-- The empty graph $\bot$ on $N \ge 1$ vertices is excluded from `admissibleDeadlockGraphs N`. -/
theorem bot_notMem_admissibleDeadlockGraphs {N : ℕ} (hN : 1 ≤ N) :
    (⊥ : SimpleGraph (Fin N)) ∉ admissibleDeadlockGraphs N := by
  rw [mem_admissibleDeadlockGraphs_iff]; intro h; obtain ⟨_, hj⟩ := h ⟨0, hN⟩; exact hj

/-- Upper bound $2^{\binom{N}{2}}$ on the number of admissible active-constraint graphs. -/
theorem card_admissibleDeadlockGraphs_le (N : ℕ) :
    Nat.card (admissibleDeadlockGraphs N) ≤ 2 ^ (N.choose 2) := by
  rw [← card_simpleGraph_fin N, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Strict upper bound $< 2^{\binom{N}{2}}$ for $N \ge 1$ because graphs with isolated vertices
cannot occur in system deadlock. -/
theorem card_admissibleDeadlockGraphs_lt {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (admissibleDeadlockGraphs N) < 2 ^ (N.choose 2) := by
  classical
  let s := (Finset.univ : Finset (SimpleGraph (Fin N))).filter (· ∈ admissibleDeadlockGraphs N)
  rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset s (fun _ ↦ by simp [s]),
    ← card_simpleGraph_fin N, ← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq; exact bot_notMem_admissibleDeadlockGraphs hN
    (Finset.mem_filter.mp (heq ▸ Finset.mem_univ (⊥ : SimpleGraph (Fin N)))).2

/-! ### 1.2 Lower Bound $\frac{1}{2}(N + 1)(N - 1)!$ via Path and Cycle Realizations -/

/-- Connected simple graphs on `Fin N` geometrically realizable as the active-constraint graph of
an $N$-robot planar configuration `p ∈ systemDeadlockSet γ Ds kp pd` with positive gains, exact
distance $D_s$ on edges, and strict distance $> D_s$ on non-edges. -/
def realizableDeadlockGraphs (γ Ds : ℝ) (N : ℕ) : Set (SimpleGraph (Fin N)) :=
  {G : SimpleGraph (Fin N) | G.Connected ∧ ∃ (kp : Fin N → ℝ) (pd p : Fin N → Vec2),
    (∀ i : Fin N, 0 < kp i) ∧ p ∈ systemDeadlockSet γ Ds kp pd ∧ deadlockActiveGraph γ Ds p = G ∧
      (∀ i j : Fin N, i ≠ j → ¬G.Adj i j → Ds < ‖relPos (p i) (p j)‖)}

theorem realizableDeadlockGraphs_def (γ Ds : ℝ) (N : ℕ) :
    realizableDeadlockGraphs γ Ds N =
      {G : SimpleGraph (Fin N) | G.Connected ∧ ∃ (kp : Fin N → ℝ) (pd p : Fin N → Vec2),
        (∀ i : Fin N, 0 < kp i) ∧ p ∈ systemDeadlockSet γ Ds kp pd ∧
          deadlockActiveGraph γ Ds p = G ∧
          (∀ i j : Fin N, i ≠ j → ¬G.Adj i j → Ds < ‖relPos (p i) (p j)‖)} := by rfl

@[simp, grind =] theorem mem_realizableDeadlockGraphs_iff {γ Ds : ℝ} {G : SimpleGraph (Fin N)} :
    G ∈ realizableDeadlockGraphs γ Ds N ↔
      G.Connected ∧ ∃ (kp : Fin N → ℝ) (pd p : Fin N → Vec2),
        (∀ i : Fin N, 0 < kp i) ∧ p ∈ systemDeadlockSet γ Ds kp pd ∧
          deadlockActiveGraph γ Ds p = G ∧
          (∀ i j : Fin N, i ≠ j → ¬G.Adj i j → Ds < ‖relPos (p i) (p j)‖) := by rfl

/-- Every geometrically realizable deadlock graph belongs to `admissibleDeadlockGraphs N`. -/
theorem realizableDeadlockGraphs_subset_admissibleDeadlockGraphs {γ Ds : ℝ} (hγ : 0 < γ)
    (hDs : 0 ≤ Ds) :
    realizableDeadlockGraphs γ Ds N ⊆ admissibleDeadlockGraphs N := by
  rintro G ⟨_, kp, pd, p, hkp, hp, rfl, _⟩
  exact deadlockActiveGraph_mem_admissibleDeadlockGraphs hγ hDs (fun i ↦ (hkp i).ne') hp

private theorem connected_comap_perm {V : Type*} {H : SimpleGraph V} (hH : H.Connected)
    (σ : Equiv.Perm V) : (H.comap σ).Connected :=
  (SimpleGraph.Iso.connected_iff ({ σ with map_rel_iff' := Iff.rfl } : H.comap σ ≃g H)).mpr hH

private theorem exists_pd_mem_systemDeadlockSet_of_multipliers {γ Ds : ℝ} (hγ : 0 < γ)
    (hDs : 0 ≤ Ds) {p : Fin N → Vec2}
    (hdist : ∀ i j : Fin N, i ≠ j → Ds ≤ ‖relPos (p i) (p j)‖)
    (μ : Fin N → Fin N → ℝ) (hμ_nn : ∀ i j : Fin N, 0 ≤ μ i j)
    (hμ_supp : ∀ i j : Fin N, j ≠ i → μ i j ≠ 0 → ‖relPos (p i) (p j)‖ = Ds)
    (hforce : ∀ i : Fin N, ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j) ≠ 0) :
    ∃ pd : Fin N → Vec2, p ∈ systemDeadlockSet γ Ds (fun _ ↦ 1) pd := by
  let F : Fin N → Vec2 := fun i ↦
    (1 / 2 : ℝ) • ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j)
  refine ⟨fun i ↦ p i + F i, (mem_systemDeadlockSet_iff _ _ _ _ _).mpr fun i ↦ ?_⟩
  rw [isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs]
  have hnom : nominalControl 1 (p i + F i) (p i) = F i := by rw [nominalControl_def]; module
  refine ⟨⟨μ i, by rw [hnom, sub_self],
    (isCBFQPFeasible_zero_iff hγ hDs).mpr fun j hj ↦ hdist i j hj.symm,
    fun j _ ↦ hμ_nn i j, fun j hj ↦ ?_⟩, fun heq ↦ ?_⟩
  · by_cases h0 : μ i j = 0
    · rw [h0, zero_mul]
    · rw [feasibilityFlag_zero_control,
        (cbfConstraintBound_eq_zero_iff hγ hDs).mpr (hμ_supp i j hj h0), neg_zero, mul_zero]
  · have hF : F i = 0 := by simpa using sub_eq_zero.mpr heq.symm
    exact hforce i ((smul_eq_zero.mp hF).resolve_left (by norm_num))

/-- Any connected simple graph $G$ on $N \ge 2$ vertices equipped with a planar configuration
`p : Fin N → Vec2` satisfying edge distance $D_s$ and non-edge distance $> D_s$ admits goal
positions `pd` placing `p` in `systemDeadlockSet γ Ds kp pd` with active-constraint graph `G`. -/
theorem exists_pd_mem_systemDeadlockSet_of_embedding {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hN : 2 ≤ N) {G : SimpleGraph (Fin N)} (hconn : G.Connected) {kp : Fin N → ℝ}
    (hkp : ∀ i : Fin N, 0 < kp i) {p : Fin N → Vec2}
    (hadj : ∀ i j : Fin N, G.Adj i j → ‖relPos (p i) (p j)‖ = Ds)
    (hnadj : ∀ i j : Fin N, i ≠ j → ¬G.Adj i j → Ds < ‖relPos (p i) (p j)‖) :
    ∃ pd : Fin N → Vec2,
      p ∈ systemDeadlockSet γ Ds kp pd ∧ deadlockActiveGraph γ Ds p = G := by
  classical
  have hnbr : ∀ i : Fin N, ∃ j : Fin N, G.Adj i j := fun i ↦ by
    let k : Fin N := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hik : i ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [k] at hv; split_ifs at hv <;> omega
    obtain ⟨w⟩ := hconn i k
    have hex : ∀ {u v : Fin N}, G.Walk u v → u ≠ v → ∃ j : Fin N, G.Adj u j := by
      rintro u v (_ | ⟨hadj_step, _⟩) hne
      · exact False.elim (hne rfl)
      · exact ⟨_, hadj_step⟩
    exact hex w hik
  let j₀ : Fin N → Fin N := fun i ↦ Classical.choose (hnbr i)
  have hj₀ : ∀ i : Fin N, G.Adj i (j₀ i) := fun i ↦ Classical.choose_spec (hnbr i)
  let μ₀ : Fin N → Fin N → ℝ := fun i j ↦ if G.Adj i j then 1 else 0
  let S : Fin N → Vec2 := fun i ↦
    ∑ j ∈ univ.erase i, μ₀ i j • cbfConstraintVec (p i) (p j)
  let μ : Fin N → Fin N → ℝ := fun i j ↦
    μ₀ i j + if S i = 0 ∧ j = j₀ i then 1 else 0
  have hμ_nn : ∀ i j : Fin N, 0 ≤ μ i j := fun i j ↦ by
    dsimp [μ, μ₀]; split_ifs <;> norm_num
  have hμ_supp : ∀ i j : Fin N, j ≠ i → μ i j ≠ 0 → ‖relPos (p i) (p j)‖ = Ds := by
    intro i j _ hne
    dsimp [μ, μ₀] at hne
    by_cases hadj_ij : G.Adj i j
    · exact hadj i j hadj_ij
    · by_cases hbump : S i = 0 ∧ j = j₀ i
      · exact hadj i j (hbump.2 ▸ hj₀ i)
      · exfalso; simp [hadj_ij, hbump] at hne
  have hforce : ∀ i : Fin N,
      ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j) ≠ 0 := by
    intro i
    have hsplit : ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j) =
        S i + ∑ j ∈ univ.erase i,
          (if S i = 0 ∧ j = j₀ i then (1 : ℝ) else 0) • cbfConstraintVec (p i) (p j) := by
      dsimp [S, μ]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [add_smul]
    rw [hsplit]
    by_cases hS : S i = 0
    · have hj₀_mem : j₀ i ∈ univ.erase i :=
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (hj₀ i)).symm, Finset.mem_univ _⟩
      have hterm : (∑ j ∈ univ.erase i,
          (if S i = 0 ∧ j = j₀ i then (1 : ℝ) else 0) • cbfConstraintVec (p i) (p j)) =
          cbfConstraintVec (p i) (p (j₀ i)) := by
        refine (Finset.sum_eq_single (j₀ i) (fun j _ hjne ↦ ?_) (fun hnot ↦
          False.elim (hnot hj₀_mem))).trans (by simp [hS])
        simp [hjne]
      rw [hterm, hS, zero_add]
      intro hzero
      have hnorm := congrArg norm hzero
      rw [norm_cbfConstraintVec, hadj i (j₀ i) (hj₀ i), norm_zero] at hnorm
      linarith
    · have hterm : (∑ j ∈ univ.erase i,
          (if S i = 0 ∧ j = j₀ i then (1 : ℝ) else 0) • cbfConstraintVec (p i) (p j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hS]
      rw [hterm, add_zero]; exact hS
  have hdist : ∀ i j : Fin N, i ≠ j → Ds ≤ ‖relPos (p i) (p j)‖ := fun i j hij ↦ by
    by_cases hadj_ij : G.Adj i j
    · exact (hadj i j hadj_ij).ge
    · exact (hnadj i j hij hadj_ij).le
  let F : Fin N → Vec2 := fun i ↦
    (1 / 2 : ℝ) • ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j)
  refine ⟨fun i ↦ p i + (kp i)⁻¹ • F i,
    (mem_systemDeadlockSet_iff _ _ _ _ _).mpr fun i ↦ ?_, ?_⟩
  · rw [isRobotInDeadlockKKT_iff_exists_isCBFKKT hγ hDs.le]
    have hnom : nominalControl (kp i) (p i + (kp i)⁻¹ • F i) (p i) = F i := by
      rw [nominalControl_def, sub_add_cancel_left, neg_smul, smul_neg, neg_neg, smul_smul,
        mul_inv_cancel₀ (hkp i).ne', one_smul]
    refine ⟨⟨μ i, by rw [hnom, sub_self],
      (isCBFQPFeasible_zero_iff hγ hDs.le).mpr fun j hj ↦ hdist i j hj.symm,
      fun j _ ↦ hμ_nn i j, fun j hj ↦ ?_⟩, fun heq ↦ ?_⟩
    · by_cases h0 : μ i j = 0
      · rw [h0, zero_mul]
      · rw [feasibilityFlag_zero_control,
          (cbfConstraintBound_eq_zero_iff hγ hDs.le).mpr (hμ_supp i j hj h0), neg_zero, mul_zero]
    · have hinvF : (kp i)⁻¹ • F i = 0 := by simpa using sub_eq_zero.mpr heq.symm
      have hF : F i = 0 := (smul_eq_zero.mp hinvF).resolve_left (inv_ne_zero (hkp i).ne')
      exact hforce i ((smul_eq_zero.mp hF).resolve_left (by norm_num))
  · ext i j; rw [deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le]
    refine ⟨fun ⟨hij, hnorm⟩ ↦ ?_, fun h ↦ ⟨G.ne_of_adj h, hadj i j h⟩⟩
    by_contra hnadj_ij
    linarith [hnadj i j hij hnadj_ij]

/-- Any connected simple graph $G$ on $N \ge 2$ vertices admitting a planar realization
`p : Fin N → Vec2` with edge distance $D_s$ and non-edge distance $> D_s$ belongs to
`realizableDeadlockGraphs γ Ds N`. -/
theorem mem_realizableDeadlockGraphs_of_embedding {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hN : 2 ≤ N) {G : SimpleGraph (Fin N)} (hconn : G.Connected) {p : Fin N → Vec2}
    (hadj : ∀ i j : Fin N, G.Adj i j → ‖relPos (p i) (p j)‖ = Ds)
    (hnadj : ∀ i j : Fin N, i ≠ j → ¬G.Adj i j → Ds < ‖relPos (p i) (p j)‖) :
    G ∈ realizableDeadlockGraphs γ Ds N := by
  obtain ⟨pd, hdead, hgraph⟩ := exists_pd_mem_systemDeadlockSet_of_embedding hγ hDs hN hconn
    (kp := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hadj hnadj
  exact (mem_realizableDeadlockGraphs_iff).mpr
    ⟨hconn, fun _ ↦ 1, pd, p, fun _ ↦ zero_lt_one, hdead, hgraph, hnadj⟩

private theorem abs_natCast_sub_eq_one_iff (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = 1 ↔ a + 1 = b ∨ b + 1 = a := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]
    refine ⟨fun h ↦ Or.inl (Nat.cast_inj.mp (by push_cast; linarith : ((a + 1 : ℕ) : ℝ) = b)), ?_⟩
    rintro (rfl | rfl) <;> [ (push_cast; ring); omega ]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]
    refine ⟨fun h ↦ Or.inr (Nat.cast_inj.mp (by push_cast; linarith : ((b + 1 : ℕ) : ℝ) = a)), ?_⟩
    rintro (rfl | rfl) <;> [ omega; (push_cast; ring) ]

/-- Every relabeled path graph `(SimpleGraph.pathGraph N).comap σ` on $N \ge 2$ vertices is
geometrically realized in `realizableDeadlockGraphs γ Ds N` by spacing the robots at intervals of
$D_s$ along the horizontal axis. -/
theorem pathGraph_comap_mem_realizableDeadlockGraphs {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hN : 2 ≤ N) (σ : Equiv.Perm (Fin N)) :
    (SimpleGraph.pathGraph N).comap σ ∈ realizableDeadlockGraphs γ Ds N := by
  rw [mem_realizableDeadlockGraphs_iff]
  have hconn := connected_comap_perm (SimpleGraph.connected_pathGraph.mpr (by omega)) σ
  let p : Fin N → Vec2 := fun i ↦ (((σ i : ℕ) : ℝ) * Ds) • unitDir 0
  have hnorm_rel : ∀ i j : Fin N,
      ‖relPos (p i) (p j)‖ = |((σ i : ℕ) : ℝ) - ((σ j : ℕ) : ℝ)| * Ds := fun i j ↦ by
    rw [show relPos (p i) (p j) = ((((σ i : ℕ) : ℝ) - ((σ j : ℕ) : ℝ)) * Ds) • unitDir 0 by
      rw [relPos_def, sub_mul, sub_smul], norm_smul_unitDir, abs_mul, abs_of_pos hDs]
  have hdist : ∀ i j : Fin N, i ≠ j → Ds ≤ ‖relPos (p i) (p j)‖ := fun i j hij ↦ by
    have h1 : (1 : ℝ) ≤ |((σ i : ℕ) : ℝ) - ((σ j : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (σ.injective.ne hij)) with hlt | hgt
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
        linarith [(by exact_mod_cast hlt : ((σ i : ℕ) : ℝ) + 1 ≤ (σ j : ℕ))]
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
        linarith [(by exact_mod_cast hgt : ((σ j : ℕ) : ℝ) + 1 ≤ (σ i : ℕ))]
    rw [hnorm_rel]; nlinarith
  have hadj_iff : ∀ i j : Fin N,
      ‖relPos (p i) (p j)‖ = Ds ↔ ((SimpleGraph.pathGraph N).comap σ).Adj i j := fun i j ↦ by
    rw [hnorm_rel, SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj, ← abs_natCast_sub_eq_one_iff]
    exact ⟨fun h ↦ mul_right_cancel₀ hDs.ne' (by linarith), fun h ↦ by rw [h, one_mul]⟩
  let μ : Fin N → Fin N → ℝ := fun i j ↦
    if (σ i : ℕ) + 1 = (σ j : ℕ) then 4 else if (σ j : ℕ) + 1 = (σ i : ℕ) then 2 else 0
  have hμ_nn : ∀ i j : Fin N, 0 ≤ μ i j := fun i j ↦ by dsimp [μ]; split_ifs <;> norm_num
  have hμ_supp : ∀ i j : Fin N, j ≠ i → μ i j ≠ 0 → ‖relPos (p i) (p j)‖ = Ds := by
    intro i j _ hne; rw [hadj_iff, SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj]
    dsimp [μ] at hne
    split_ifs at hne with h1 h2 <;> [exact Or.inl h1; exact Or.inr h2; exact False.elim (hne rfl)]
  have hforce : ∀ i : Fin N, ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j) ≠ 0 := by
    intro i hsum
    have hcoord0 : ∑ j : Fin N, μ i j * ((((σ j : ℕ) : ℝ) - ((σ i : ℕ) : ℝ)) * Ds) = 0 := by
      have h0 : (∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j)) 0 = 0 := by
        rw [hsum]; simp
      have happly : ∀ s : Finset (Fin N), (∑ j ∈ s, μ i j • cbfConstraintVec (p i) (p j)) 0 =
          ∑ j ∈ s, μ i j * ((((σ j : ℕ) : ℝ) - ((σ i : ℕ) : ℝ)) * Ds) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            cbfConstraintVec_eq_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
            smul_eq_mul, unitDir_apply_zero, Real.cos_zero, Finset.sum_insert ha, ih]; ring
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i), sub_self, zero_mul, mul_zero,
        zero_add, ← happly, h0]
    let k : Fin N := σ i; have hk_lt := k.isLt
    have hreindex : ∑ j : Fin N, μ i j * ((((σ j : ℕ) : ℝ) - (k.val : ℝ)) * Ds) =
        (∑ u : Fin N, if k.val + 1 = u.val then 4 * Ds else 0) +
          (∑ u : Fin N, if u.val + 1 = k.val then -2 * Ds else 0) := by
      rw [← Finset.sum_add_distrib]
      refine (Equiv.sum_comp σ (fun u : Fin N ↦ (if k.val + 1 = u.val then 4 else
        if u.val + 1 = k.val then 2 else (0 : ℝ)) * (((u.val : ℝ) - (k.val : ℝ)) * Ds))).trans
        (Finset.sum_congr rfl fun u _ ↦ ?_)
      by_cases h1 : k.val + 1 = u.val <;> by_cases h2 : u.val + 1 = k.val <;> simp only [h1, h2]
      · omega
      · simp only [↓reduceIte]; rw [← h1, Nat.cast_add, Nat.cast_one]; ring
      · simp only [↓reduceIte]; have : (u.val : ℝ) + 1 = (k.val : ℝ) := by exact_mod_cast h2
        rw [show (u.val : ℝ) - (k.val : ℝ) = -1 by linarith]; ring
      · simp
    have hs1 : (∑ u : Fin N, if k.val + 1 = u.val then 4 * Ds else 0) =
        if k.val + 1 < N then 4 * Ds else 0 := by
      split_ifs with hlt
      · exact (Finset.sum_eq_single (⟨k.val + 1, hlt⟩ : Fin N) (fun u _ hu ↦ by
          split_ifs with h <;> [exact False.elim (hu (Fin.ext h.symm)); rfl]) (by simp)).trans
          (by simp)
      · exact Finset.sum_eq_zero fun u _ ↦ by
          split_ifs with h <;> [(have := u.isLt; omega); rfl]
    have hs2 : (∑ u : Fin N, if u.val + 1 = k.val then -2 * Ds else 0) =
        if 0 < k.val then -2 * Ds else 0 := by
      split_ifs with hpos
      · refine (Finset.sum_eq_single (⟨k.val - 1, by omega⟩ : Fin N) (fun u _ hu ↦ by
          split_ifs with h <;> [exact False.elim (hu (Fin.ext (by dsimp; omega))); rfl])
          (by simp)).trans (by split_ifs with h <;> [rfl; (dsimp at h; omega)])
      · exact Finset.sum_eq_zero fun u _ ↦ by split_ifs with h <;> [omega; rfl]
    rw [hreindex, hs1, hs2] at hcoord0
    split_ifs at hcoord0 <;> [linarith; linarith; linarith; omega]
  obtain ⟨pd, hpd⟩ :=
    exists_pd_mem_systemDeadlockSet_of_multipliers hγ hDs.le hdist μ hμ_nn hμ_supp hforce
  refine ⟨hconn, fun _ ↦ 1, pd, p, fun _ ↦ zero_lt_one, hpd, ?_, fun i j hij hnotadj ↦
    lt_of_le_of_ne (hdist i j hij) fun heq ↦ hnotadj ((hadj_iff i j).mp heq.symm)⟩
  ext i j; rw [deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le, hadj_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- Euclidean distance between two unit direction vectors `unitDir α` and `unitDir β`. -/
theorem norm_unitDir_sub (α β : ℝ) :
    ‖unitDir α - unitDir β‖ = 2 * |Real.sin ((α - β) / 2)| := by
  have hcos : 1 - Real.cos (α - β) = 2 * Real.sin ((α - β) / 2) ^ 2 := by
    conv_lhs => rw [show α - β = 2 * ((α - β) / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  have hsq : ‖unitDir α - unitDir β‖ ^ 2 = (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [norm_sub_sq_real, norm_unitDir, norm_unitDir, inner_unitDir, mul_pow, sq_abs]; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem unitDir_add_two_pi (α : ℝ) : unitDir (α + 2 * π) = unitDir α := by
  apply Vec2.ext <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem unitDir_sub_two_pi (α : ℝ) : unitDir (α - 2 * π) = unitDir α := by
  simpa using (unitDir_add_two_pi (α - 2 * π)).symm

/-- For $N \ge 3$ and distinct vertices $u \ne v$ of a regular $N$-gon, the normalized chord
factor $|\sin(\pi(u - v)/N)|$ is bounded below by $\sin(\pi/N)$, with equality if and only if
$u$ and $v$ are adjacent in `SimpleGraph.cycleGraph N`. -/
theorem regularPolygon_sin_cmp {N : ℕ} (hN : 3 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    Real.sin (π / N) ≤ |Real.sin (π * ((u : ℝ) - (v : ℝ)) / N)| ∧
      (|Real.sin (π * ((u : ℝ) - (v : ℝ)) / N)| = Real.sin (π / N) ↔
        (SimpleGraph.cycleGraph N).Adj u v) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  let d : ℕ := if v.val ≤ u.val then u.val - v.val else v.val - u.val
  have hd_pos : 1 ≤ d := by
    dsimp [d]; split_ifs <;> [ (have := Fin.val_ne_of_ne huv; omega); omega ]
  have hd_lt : d ≤ N - 1 := by dsimp [d]; split_ifs <;> omega
  have habs_sin : |Real.sin (π * ((u : ℝ) - (v : ℝ)) / N)| = Real.sin (π * (d : ℝ) / N) := by
    have harg : |Real.sin (π * ((u : ℝ) - (v : ℝ)) / N)| = |Real.sin (π * (d : ℝ) / N)| := by
      dsimp [d]; split_ifs with hle
      · rw [Nat.cast_sub hle]
      · rw [show π * ((u : ℝ) - (v : ℝ)) / N = -(π * (((v.val - u.val : ℕ) : ℝ)) / N) by
          rw [Nat.cast_sub (by omega : u.val ≤ v.val)]; ring, Real.sin_neg, abs_neg]
    rw [harg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hN_pos).mpr
      (by nlinarith [(by exact_mod_cast (by omega : d < N) : (d : ℝ) < N), Real.pi_pos])))]
  let d' : ℕ := min d (N - d)
  have hd'_pos : 1 ≤ d' := le_min hd_pos (by omega)
  have hd'_two : 2 * d' ≤ N := by
    dsimp [d']; rcases le_total d (N - d) with h | h <;>
      [rw [min_eq_left h]; rw [min_eq_right h]] <;> omega
  have hsin_d' : Real.sin (π * (d : ℝ) / N) = Real.sin (π * (d' : ℝ) / N) := by
    dsimp [d']; rcases le_total d (N - d) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.cast_sub (by omega : d ≤ N),
        show π * ((N : ℝ) - (d : ℝ)) / N = π - π * (d : ℝ) / N by field_simp [hN_pos.ne'],
        Real.sin_pi_sub]
  have hx_mem : π / N ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ π / N by positivity],
     div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast (by omega : 2 ≤ N))⟩
  have hy_mem : π * (d' : ℝ) / N ∈ Icc (-(π / 2)) (π / 2) := by
    refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ π * (d' : ℝ) / N by positivity], ?_⟩
    have hdiv : (d' : ℝ) / (N : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hN_pos two_pos).mpr (by
      have h2d : (2 : ℝ) * d' ≤ N := by exact_mod_cast hd'_two
      linarith)
    rw [mul_div_assoc]; nlinarith [Real.pi_pos]
  have hx_le_y : π / N ≤ π * (d' : ℝ) / N := div_le_div_of_nonneg_right
    (by nlinarith [(by exact_mod_cast hd'_pos : (1 : ℝ) ≤ d'), Real.pi_pos]) hN_pos.le
  rw [habs_sin, hsin_d']; refine ⟨Real.strictMonoOn_sin.monotoneOn hx_mem hy_mem hx_le_y, ?_⟩
  rw [Real.strictMonoOn_sin.injOn.eq_iff hy_mem hx_mem]
  have hd'_eq_one : (π * (d' : ℝ) / N = π / N) ↔ d' = 1 := ⟨fun h ↦ by
    have h1 := congrArg (· * (N : ℝ)) h
    rw [div_mul_cancel₀ _ hN_pos.ne', div_mul_cancel₀ _ hN_pos.ne'] at h1
    exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero (by linarith : π * (d' : ℝ) = π * 1),
    fun h ↦ by rw [h]; simp⟩
  rw [hd'_eq_one, SimpleGraph.cycleGraph_adj',
    show (d' = 1 ↔ d = 1 ∨ N - d = 1) by dsimp [d']; omega]
  dsimp [d]; split_ifs with hle
  · rw [Fin.sub_val_of_le hle, show (v - u).val = N - (u.val - v.val) by
      rw [Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne hle huv.symm)]; omega]
  · have hlt : u < v := not_le.mp hle
    rw [Fin.sub_val_of_le hlt.le,
      show (u - v).val = N - (v.val - u.val) by rw [Fin.coe_sub_iff_lt.mpr hlt]; omega, or_comm]

private theorem cycle_sub_one_ne_add_one {m : ℕ} (u : Fin (m + 3)) : u - 1 ≠ u + 1 := fun h ↦ by
  have h20 : (2 : Fin (m + 3)) = 0 :=
    (by abel : (u + 1) - (u - 1) = 2).symm.trans (sub_eq_zero.mpr h.symm)
  simpa [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] using congrArg Fin.val h20

/-- Every relabeled cycle graph `(SimpleGraph.cycleGraph N).comap σ` on $N \ge 3$ vertices is
geometrically realized in `realizableDeadlockGraphs γ Ds N` by placing the robots at the vertices
of a regular $N$-gon of side length $D_s$. -/
theorem cycleGraph_comap_mem_realizableDeadlockGraphs {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds)
    (hN : 3 ≤ N) (σ : Equiv.Perm (Fin N)) :
    (SimpleGraph.cycleGraph N).comap σ ∈ realizableDeadlockGraphs γ Ds N := by
  rw [mem_realizableDeadlockGraphs_iff]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 3 := ⟨N - 3, by omega⟩
  have hconn := connected_comap_perm SimpleGraph.connected_cycleGraph_add_one σ
  have hN_pos : (0 : ℝ) < (m + 3 : ℕ) := by positivity
  have hsin_pos : 0 < Real.sin (π / (m + 3 : ℕ)) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hN_pos).mpr (by
      nlinarith [(by exact_mod_cast (by omega : 1 < m + 3) : (1 : ℝ) < (m + 3 : ℕ)), Real.pi_pos]))
  let RN : ℝ := Ds / (2 * Real.sin (π / (m + 3 : ℕ)))
  have hRN_pos : 0 < RN := by positivity
  let θ : Fin (m + 3) → ℝ := fun u ↦ 2 * π * (u.val : ℝ) / (m + 3 : ℕ)
  let p : Fin (m + 3) → Vec2 := fun i ↦ RN • unitDir (θ (σ i))
  have hnorm_rel : ∀ i j : Fin (m + 3), ‖relPos (p i) (p j)‖ =
      Ds * (|Real.sin (π * (((σ i : ℕ) : ℝ) - ((σ j : ℕ) : ℝ)) / (m + 3 : ℕ))| /
        Real.sin (π / (m + 3 : ℕ))) := fun i j ↦ by
    rw [relPos_def, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRN_pos, norm_unitDir_sub,
      show (θ (σ i) - θ (σ j)) / 2 =
        π * (((σ i : ℕ) : ℝ) - ((σ j : ℕ) : ℝ)) / (m + 3 : ℕ) by dsimp [θ]; ring]
    dsimp [RN]; field_simp [hsin_pos.ne']
  have hdist : ∀ i j : Fin (m + 3), i ≠ j → Ds ≤ ‖relPos (p i) (p j)‖ := fun i j hij ↦ by
    have hdiv := (one_le_div hsin_pos).mpr (regularPolygon_sin_cmp hN (σ.injective.ne hij)).1
    rw [hnorm_rel]; nlinarith
  have hadj_iff : ∀ i j : Fin (m + 3), i ≠ j →
      (‖relPos (p i) (p j)‖ = Ds ↔ ((SimpleGraph.cycleGraph (m + 3)).comap σ).Adj i j) := by
    intro i j hij
    rw [hnorm_rel, SimpleGraph.comap_adj, ← (regularPolygon_sin_cmp hN (σ.injective.ne hij)).2]
    exact ⟨fun h ↦ (div_eq_one_iff_eq hsin_pos.ne').mp (mul_left_cancel₀ hDs.ne' (by linarith)),
      fun h ↦ by rw [h, div_self hsin_pos.ne', mul_one]⟩
  let μ : Fin (m + 3) → Fin (m + 3) → ℝ := fun i j ↦
    if ((SimpleGraph.cycleGraph (m + 3)).comap σ).Adj i j then 2 else 0
  have hμ_nn : ∀ i j : Fin (m + 3), 0 ≤ μ i j := fun i j ↦ by dsimp [μ]; split_ifs <;> norm_num
  have hμ_supp : ∀ i j : Fin (m + 3), j ≠ i → μ i j ≠ 0 → ‖relPos (p i) (p j)‖ = Ds := by
    intro i j hji hne; dsimp [μ] at hne
    split_ifs at hne with hadj
    · exact (hadj_iff i j hji.symm).mpr hadj
    · exact False.elim (hne rfl)
  have hone_ne_zero : (1 : Fin (m + 3)) ≠ 0 := fun h ↦ by simpa using congrArg Fin.val h
  have hforce : ∀ i : Fin (m + 3),
      ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j) ≠ 0 := by
    intro i; let u : Fin (m + 3) := σ i
    let jMinus : Fin (m + 3) := σ.symm (u - 1); let jPlus : Fin (m + 3) := σ.symm (u + 1)
    have hsum_eq : ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j) =
        (2 : ℝ) • (cbfConstraintVec (p i) (p jMinus) + cbfConstraintVec (p i) (p jPlus)) := by
      have hsub : ∑ j ∈ univ.erase i, μ i j • cbfConstraintVec (p i) (p j) =
          ∑ j ∈ ({jMinus, jPlus} : Finset (Fin (m + 3))), μ i j • cbfConstraintVec (p i) (p j) := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_erase.mpr ⟨fun h ↦ hone_ne_zero ((by abel : u - (u - 1) = 1).symm.trans
              (sub_eq_zero.mpr (show u - 1 = u by simpa [jMinus, u] using congrArg σ h).symm)),
              Finset.mem_univ _⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_erase.mpr ⟨fun h ↦ hone_ne_zero ((by abel : (u + 1) - u = 1).symm.trans
              (sub_eq_zero.mpr (show u + 1 = u by simpa [jPlus, u] using congrArg σ h))),
              Finset.mem_univ _⟩
        · intro x _ hxnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
          have hnotadj : ¬((SimpleGraph.cycleGraph (m + 3)).comap σ).Adj i x := by
            rw [SimpleGraph.comap_adj, ← SimpleGraph.mem_neighborSet,
              SimpleGraph.cycleGraph_neighborSet]
            rintro (h1 | h2)
            · exact hxnot.1 (σ.injective (by simpa [jMinus, u] using h1))
            · exact hxnot.2 (σ.injective (by simpa [jPlus, u] using h2))
          dsimp only [μ]; simp only [hnotadj, ↓reduceIte, zero_smul]
      rw [hsub, Finset.sum_pair fun h ↦
        cycle_sub_one_ne_add_one u (by simpa [jMinus, jPlus] using congrArg σ h)]
      have hadjM : ((SimpleGraph.cycleGraph (m + 3)).comap σ).Adj i jMinus := by
        rw [SimpleGraph.comap_adj, ← SimpleGraph.mem_neighborSet,
          SimpleGraph.cycleGraph_neighborSet]; simp [jMinus, u]
      have hadjP : ((SimpleGraph.cycleGraph (m + 3)).comap σ).Adj i jPlus := by
        rw [SimpleGraph.comap_adj, ← SimpleGraph.mem_neighborSet,
          SimpleGraph.cycleGraph_neighborSet]; simp [jPlus, u]
      dsimp only [μ]; simp only [hadjM, hadjP, ↓reduceIte, smul_add]
    have hu_plus : unitDir (θ (u + 1)) = unitDir (θ u + 2 * π / (m + 3 : ℕ)) := by
      by_cases hlast : u.val + 1 < m + 3
      · congr 1; dsimp [θ]
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hlast, Nat.cast_add, Nat.cast_one]; ring
      · have hu_eq : u.val + 1 = m + 3 := by have := u.isLt; omega
        rw [← unitDir_sub_two_pi (θ u + 2 * π / (m + 3 : ℕ))]; congr 1; dsimp [θ]
        rw [Fin.val_add, Fin.val_one, hu_eq, Nat.mod_self, Nat.cast_zero]
        have : (u.val : ℝ) + 1 = (m + 3 : ℕ) := by exact_mod_cast hu_eq
        field_simp [hN_pos.ne']; linarith
    have hu_minus : unitDir (θ (u - 1)) = unitDir (θ u - 2 * π / (m + 3 : ℕ)) := by
      by_cases hzero : u.val = 0
      · have hu0 : u = 0 := Fin.ext hzero
        have hval : (u - 1).val = m + 2 := by
          rw [hu0, Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simp)),
            Fin.val_zero, Fin.val_one]; omega
        rw [← unitDir_add_two_pi (θ u - 2 * π / (m + 3 : ℕ))]; congr 1; dsimp [θ]
        rw [hval, hzero, Nat.cast_zero]
        have : ((m + 2 : ℕ) : ℝ) + 1 = (m + 3 : ℕ) := by push_cast; ring
        field_simp [hN_pos.ne']; linarith
      · have hpos : 1 ≤ u.val := by omega
        have hval : (u - 1).val = u.val - 1 := by
          simpa [Fin.val_one] using
            Fin.sub_val_of_le (by simpa [Fin.val_one] using hpos : (1 : Fin (m + 3)).val ≤ u.val)
        congr 1; dsimp [θ]; rw [hval, Nat.cast_sub hpos, Nat.cast_one]; ring
    have hsum_dir : (unitDir (θ (u - 1)) - unitDir (θ u)) + (unitDir (θ (u + 1)) - unitDir (θ u)) =
        (-4 * Real.sin (π / (m + 3 : ℕ)) ^ 2) • unitDir (θ u) := by
      rw [hu_minus, hu_plus]
      have hcos_id : Real.cos (2 * π / (m + 3 : ℕ)) - 1 = -2 * Real.sin (π / (m + 3 : ℕ)) ^ 2 := by
        rw [show 2 * π / (m + 3 : ℕ) = 2 * (π / (m + 3 : ℕ)) by ring, Real.cos_two_mul,
          Real.cos_sq']; ring
      apply Vec2.ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        unitDir_apply_zero, unitDir_apply_one, Real.cos_sub, Real.cos_add, Real.sin_sub,
        Real.sin_add]
      · linear_combination 2 * Real.cos (θ u) * hcos_id
      · linear_combination 2 * Real.sin (θ u) * hcos_id
    have hvec : cbfConstraintVec (p i) (p jMinus) + cbfConstraintVec (p i) (p jPlus) =
        (-4 * RN * Real.sin (π / (m + 3 : ℕ)) ^ 2) • unitDir (θ u) := by
      simp only [cbfConstraintVec_eq_sub, p, jMinus, jPlus, u, Equiv.apply_symm_apply]
      rw [← smul_sub, ← smul_sub, ← smul_add, hsum_dir, smul_smul]; congr 1; ring
    rw [hsum_eq, hvec, smul_smul]; intro hzero; have hnorm := congrArg norm hzero
    rw [norm_smul_unitDir, norm_zero, abs_eq_zero] at hnorm
    have : 0 < 8 * RN * Real.sin (π / (m + 3 : ℕ)) ^ 2 := by positivity
    linarith
  obtain ⟨pd, hpd⟩ :=
    exists_pd_mem_systemDeadlockSet_of_multipliers hγ hDs.le hdist μ hμ_nn hμ_supp hforce
  refine ⟨hconn, fun _ ↦ 1, pd, p, fun _ ↦ zero_lt_one, hpd, ?_, fun i j hij hnotadj ↦
    lt_of_le_of_ne (hdist i j hij) fun heq ↦ hnotadj ((hadj_iff i j hij).mp heq.symm)⟩
  ext i j; rw [deadlockActiveGraph_adj_iff_norm_relPos_eq hγ hDs.le]
  exact ⟨fun ⟨hij, h⟩ ↦ (hadj_iff i j hij).mp h, fun h ↦ ⟨h.ne, (hadj_iff i j h.ne).mpr h⟩⟩

/-! #### Counting Distinct Labeled Path and Cycle Graphs -/

private theorem comap_eq_comap_iff {V : Type*} (G : SimpleGraph V) (σ τ : Equiv.Perm V) :
    G.comap τ = G.comap σ ↔ G.comap (σ.symm.trans τ) = G := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (SimpleGraph.comap σ.symm) h
    rwa [SimpleGraph.comap_comap, SimpleGraph.comap_comap,
      show (⇑σ ∘ ⇑σ.symm) = id from funext σ.apply_symm_apply, SimpleGraph.comap_id] at h1
  · have h1 := congrArg (SimpleGraph.comap σ) h; rw [SimpleGraph.comap_comap] at h1
    rwa [show (⇑(σ.symm.trans τ) ∘ ⇑σ) = ⇑τ from funext fun x ↦ by simp] at h1

private theorem pathGraph_comap_revPerm (N : ℕ) :
    (SimpleGraph.pathGraph N).comap (Fin.revPerm : Equiv.Perm (Fin N)) =
      SimpleGraph.pathGraph N := by
  ext u v; simp only [SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj, Fin.revPerm_apply,
    Fin.val_rev]; have := u.isLt; have := v.isLt; omega

private theorem pathGraph_aut_eq_refl_of_fix_zero {N : ℕ} (hN : 2 ≤ N) (ρ : Equiv.Perm (Fin N))
    (hadj : ∀ u v : Fin N,
      (SimpleGraph.pathGraph N).Adj (ρ u) (ρ v) ↔ (SimpleGraph.pathGraph N).Adj u v)
    (h0 : (ρ ⟨0, by omega⟩).val = 0) : ρ = Equiv.refl (Fin N) := by
  have hind : ∀ k : ℕ, ∀ hk : k < N, (ρ ⟨k, hk⟩).val = k := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; rcases k with _ | _ | m
      · exact h0
      · have hρ01 := (hadj ⟨0, by omega⟩ ⟨1, hk⟩).mpr (by rw [SimpleGraph.pathGraph_adj]; left; rfl)
        rw [SimpleGraph.pathGraph_adj, h0] at hρ01; rcases hρ01 with h | h <;> [exact h.symm; omega]
      · have := ih m (by omega) (by omega); have hm1 := ih (m + 1) (by omega) (by omega)
        have hρ_step := (hadj ⟨m + 1, by omega⟩ ⟨m + 2, hk⟩).mpr
          (by rw [SimpleGraph.pathGraph_adj]; left; rfl)
        rw [SimpleGraph.pathGraph_adj, hm1] at hρ_step; rcases hρ_step with hsucc | hpred
        · exact hsucc.symm
        · have hidx := congrArg Fin.val (ρ.injective (Fin.ext (by omega) :
            ρ ⟨m + 2, hk⟩ = ρ ⟨m, by omega⟩)); dsimp at hidx; omega
  exact Equiv.ext fun ⟨k, hk⟩ ↦ Fin.ext (hind k hk)

private theorem pathGraph_comap_eq_self_iff {N : ℕ} (hN : 2 ≤ N) (ρ : Equiv.Perm (Fin N)) :
    (SimpleGraph.pathGraph N).comap ρ = SimpleGraph.pathGraph N ↔
      ρ = Equiv.refl (Fin N) ∨ ρ = Fin.revPerm := by
  refine ⟨fun hρ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ SimpleGraph.comap_id)
    (fun h ↦ h ▸ pathGraph_comap_revPerm N)⟩
  have hadj : ∀ u v : Fin N,
      (SimpleGraph.pathGraph N).Adj (ρ u) (ρ v) ↔ (SimpleGraph.pathGraph N).Adj u v :=
    fun u v ↦ by rw [← SimpleGraph.comap_adj, hρ]
  have h0_end : (ρ ⟨0, by omega⟩).val = 0 ∨ (ρ ⟨0, by omega⟩).val = N - 1 := by
    by_contra hmid; push Not at hmid
    have ha_lt : (ρ ⟨0, by omega⟩).val + 1 < N := by have := (ρ ⟨0, by omega⟩).isLt; omega
    let u₁ := ρ.symm ⟨(ρ ⟨0, by omega⟩).val - 1, by omega⟩
    let u₂ := ρ.symm ⟨(ρ ⟨0, by omega⟩).val + 1, ha_lt⟩
    have hu₁ : (SimpleGraph.pathGraph N).Adj ⟨0, by omega⟩ u₁ := by
      rw [← hadj, SimpleGraph.pathGraph_adj]; simp only [u₁, Equiv.apply_symm_apply]; right; omega
    have hu₂ : (SimpleGraph.pathGraph N).Adj ⟨0, by omega⟩ u₂ := by
      rw [← hadj, SimpleGraph.pathGraph_adj]; simp [u₂]
    rw [SimpleGraph.pathGraph_adj] at hu₁ hu₂
    have hρ_eq := congrArg (fun x ↦ (ρ x).val) (Fin.ext (by dsimp at hu₁ hu₂; omega) : u₁ = u₂)
    simp only [u₁, u₂, Equiv.apply_symm_apply] at hρ_eq; omega
  rcases h0_end with h0 | hlast
  · exact Or.inl (pathGraph_aut_eq_refl_of_fix_zero hN ρ hadj h0)
  · right
    have hcomp : (SimpleGraph.pathGraph N).comap (ρ.trans Fin.revPerm) =
        SimpleGraph.pathGraph N := by
      change ((SimpleGraph.pathGraph N).comap Fin.revPerm).comap ρ = _
      rw [pathGraph_comap_revPerm, hρ]
    have hrefl := pathGraph_aut_eq_refl_of_fix_zero hN (ρ.trans Fin.revPerm)
      (fun u v ↦ by rw [← SimpleGraph.comap_adj, hcomp])
      (by simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, hlast]; omega)
    exact Equiv.ext fun x ↦ Fin.rev_eq_iff.mp (by simpa using Equiv.congr_fun hrefl x)

private theorem card_labeledPathGraphs {N : ℕ} [DecidableEq (SimpleGraph (Fin N))] (hN : 2 ≤ N) :
    (Finset.univ.image
      (fun σ : Equiv.Perm (Fin N) ↦ (SimpleGraph.pathGraph N).comap σ)).card = N.factorial / 2 := by
  let f : Equiv.Perm (Fin N) → SimpleGraph (Fin N) := fun σ ↦ (SimpleGraph.pathGraph N).comap σ
  have hfiber : ∀ σ : Equiv.Perm (Fin N), (Finset.univ.filter (fun τ ↦ f τ = f σ)).card = 2 := by
    intro σ
    have hset : Finset.univ.filter (fun τ ↦ f τ = f σ) = {σ, σ.trans Fin.revPerm} := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, comap_eq_comap_iff, pathGraph_comap_eq_self_iff hN]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Equiv.ext fun x ↦ by
        simpa using Equiv.congr_fun h1 (σ x))) (fun h2 ↦ Or.inr (Equiv.ext fun x ↦ by
        simpa using Equiv.congr_fun h2 (σ x))), fun h ↦ h.elim
        (fun h ↦ Or.inl (by subst h; ext; simp)) (fun h ↦ Or.inr (by subst h; ext; simp))⟩
    have hne : σ ≠ σ.trans Fin.revPerm := fun h ↦ by
      have hx := Equiv.congr_fun h (σ.symm ⟨0, by omega⟩)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply,
        Fin.ext_iff, Fin.val_rev] at hx; omega
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_image f Finset.univ
  have hconst : ∑ G ∈ Finset.univ.image f, (Finset.univ.filter (fun τ ↦ f τ = G)).card =
      (Finset.univ.image f).card * 2 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun G hG ↦ by
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hG; exact hfiber σ, Finset.sum_const, smul_eq_mul]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hconst] at hsum
  exact (Nat.mul_div_left _ two_pos).symm.trans (congrArg (· / 2) hsum.symm)

private theorem card_cycleGraph_aut_le (m : ℕ) [DecidableEq (SimpleGraph (Fin (m + 3)))] :
    (Finset.univ.filter (fun ρ : Equiv.Perm (Fin (m + 3)) ↦
      (SimpleGraph.cycleGraph (m + 3)).comap ρ = SimpleGraph.cycleGraph (m + 3))).card ≤
        2 * (m + 3) := by
  classical
  let φ : Equiv.Perm (Fin (m + 3)) → Fin (m + 3) × Bool := fun ρ ↦ (ρ 0, decide (ρ 1 = ρ 0 + 1))
  refine (Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) fun ρ₁ hρ₁ ρ₂ hρ₂ hφ ↦
    ?_).trans_eq (by simp [Fintype.card_prod]; ring)
  rw [Finset.mem_coe, Finset.mem_filter] at hρ₁ hρ₂
  have hadj₁ : ∀ u v, (SimpleGraph.cycleGraph (m + 3)).Adj (ρ₁ u) (ρ₁ v) ↔
      (SimpleGraph.cycleGraph (m + 3)).Adj u v := fun u v ↦ by rw [← SimpleGraph.comap_adj, hρ₁.2]
  have hadj₂ : ∀ u v, (SimpleGraph.cycleGraph (m + 3)).Adj (ρ₂ u) (ρ₂ v) ↔
      (SimpleGraph.cycleGraph (m + 3)).Adj u v := fun u v ↦ by rw [← SimpleGraph.comap_adj, hρ₂.2]
  have h0 : ρ₁ 0 = ρ₂ 0 := congrArg Prod.fst hφ
  have h1 : ρ₁ 1 = ρ₂ 1 := by
    have h01 : (SimpleGraph.cycleGraph (m + 3)).Adj 0 1 := by
      rw [SimpleGraph.cycleGraph_adj]; right; simp
    have hn₁ : ρ₁ 1 ∈ ({ρ₁ 0 - 1, ρ₁ 0 + 1} : Set (Fin (m + 3))) := by
      rwa [← SimpleGraph.cycleGraph_neighborSet, SimpleGraph.mem_neighborSet, hadj₁]
    have hn₂ : ρ₂ 1 ∈ ({ρ₁ 0 - 1, ρ₁ 0 + 1} : Set (Fin (m + 3))) := by
      rwa [h0, ← SimpleGraph.cycleGraph_neighborSet, SimpleGraph.mem_neighborSet, hadj₂]
    have hdec : decide (ρ₁ 1 = ρ₁ 0 + 1) = decide (ρ₂ 1 = ρ₁ 0 + 1) := by
      simpa [φ, h0] using congrArg Prod.snd hφ
    have hiff : (ρ₁ 1 = ρ₁ 0 + 1) ↔ (ρ₂ 1 = ρ₁ 0 + 1) :=
      ⟨fun hb ↦ of_decide_eq_true (by rw [← hdec, decide_eq_true hb]),
       fun hb ↦ of_decide_eq_true (by rw [hdec, decide_eq_true hb])⟩
    by_cases hb : ρ₁ 1 = ρ₁ 0 + 1
    · exact hb.trans (hiff.mp hb).symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn₁ hn₂
      exact (hn₁.resolve_right hb).trans (hn₂.resolve_right (hb ∘ hiff.mpr)).symm
  have hind : ∀ k : ℕ, ∀ hk : k < m + 3, ρ₁ ⟨k, hk⟩ = ρ₂ ⟨k, hk⟩ := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; rcases k with _ | _ | j
      · exact h0
      · rw [show (⟨1, hk⟩ : Fin (m + 3)) = 1 from Fin.ext (by simp)]; exact h1
      · have hj0 := ih j (by omega) (by omega); have hj1 := ih (j + 1) (by omega) (by omega)
        let a := ρ₁ ⟨j, by omega⟩; let b := ρ₁ ⟨j + 1, by omega⟩
        have hadj_prev : (SimpleGraph.cycleGraph (m + 3)).Adj ⟨j + 1, by omega⟩ ⟨j, by omega⟩ :=
          SimpleGraph.cycleGraph_adj.mpr (Or.inl (Fin.ext (by
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]; simp)))
        have hadj_next : (SimpleGraph.cycleGraph (m + 3)).Adj ⟨j + 1, by omega⟩ ⟨j + 2, hk⟩ :=
          SimpleGraph.cycleGraph_adj.mpr (Or.inr (Fin.ext (by
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]; simp)))
        have ha_mem : a ∈ ({b - 1, b + 1} : Set (Fin (m + 3))) := by
          rwa [← SimpleGraph.cycleGraph_neighborSet, SimpleGraph.mem_neighborSet, hadj₁]
        have hc₁_mem : ρ₁ ⟨j + 2, hk⟩ ∈ ({b - 1, b + 1} : Set (Fin (m + 3))) := by
          rwa [← SimpleGraph.cycleGraph_neighborSet, SimpleGraph.mem_neighborSet, hadj₁]
        have hc₂_mem : ρ₂ ⟨j + 2, hk⟩ ∈ ({b - 1, b + 1} : Set (Fin (m + 3))) := by
          rwa [show b = ρ₂ ⟨j + 1, by omega⟩ from hj1, ← SimpleGraph.cycleGraph_neighborSet,
            SimpleGraph.mem_neighborSet, hadj₂]
        have hc₁_ne : ρ₁ ⟨j + 2, hk⟩ ≠ a :=
          ρ₁.injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hc₂_ne : ρ₂ ⟨j + 2, hk⟩ ≠ a := by
          rw [show a = ρ₂ ⟨j, by omega⟩ from hj0]
          exact ρ₂.injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hc₁_mem hc₂_mem
        rcases ha_mem with ham | hap
        · exact (hc₁_mem.resolve_left fun h ↦ hc₁_ne (h.trans ham.symm)).trans
            (hc₂_mem.resolve_left fun h ↦ hc₂_ne (h.trans ham.symm)).symm
        · exact (hc₁_mem.resolve_right fun h ↦ hc₁_ne (h.trans hap.symm)).trans
            (hc₂_mem.resolve_right fun h ↦ hc₂_ne (h.trans hap.symm)).symm
  exact Equiv.ext fun ⟨k, hk⟩ ↦ hind k hk

private theorem card_labeledCycleGraphs_ge (m : ℕ) [DecidableEq (SimpleGraph (Fin (m + 3)))] :
    (m + 2).factorial / 2 ≤ (Finset.univ.image
      (fun σ : Equiv.Perm (Fin (m + 3)) ↦ (SimpleGraph.cycleGraph (m + 3)).comap σ)).card := by
  let f : Equiv.Perm (Fin (m + 3)) → SimpleGraph (Fin (m + 3)) :=
    fun σ ↦ (SimpleGraph.cycleGraph (m + 3)).comap σ
  have hfiber_le : ∀ σ : Equiv.Perm (Fin (m + 3)),
      (Finset.univ.filter (fun τ ↦ f τ = f σ)).card ≤ 2 * (m + 3) := fun σ ↦
    (Finset.card_le_card_of_injOn (fun τ ↦ σ.symm.trans τ) (fun τ hτ ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hτ
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (comap_eq_comap_iff _ σ τ).mp hτ.2⟩)) fun τ₁ _ τ₂ _ heq ↦
      Equiv.ext fun x ↦ by simpa using Equiv.congr_fun heq (σ x)).trans (card_cycleGraph_aut_le m)
  have hsum := Finset.card_eq_sum_card_image f Finset.univ
  have hle : (m + 3).factorial ≤ (Finset.univ.image f).card * (2 * (m + 3)) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum; rw [hsum]
    refine (Finset.sum_le_sum fun G hG ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hG; exact hfiber_le σ
  exact Nat.div_le_of_le_mul (Nat.le_of_mul_le_mul_left (by
    rw [show (m + 3) * (m + 2).factorial = (m + 3).factorial from (Nat.factorial_succ _).symm]
    exact hle.trans (le_of_eq (by dsimp [f]; ring))) (by omega))

private theorem disjoint_labeledPathGraphs_labeledCycleGraphs (m : ℕ)
    [DecidableEq (SimpleGraph (Fin (m + 3)))] :
    Disjoint (Finset.univ.image fun σ : Equiv.Perm (Fin (m + 3)) ↦
        (SimpleGraph.pathGraph (m + 3)).comap σ)
      (Finset.univ.image fun σ : Equiv.Perm (Fin (m + 3)) ↦
        (SimpleGraph.cycleGraph (m + 3)).comap σ) := by
  rw [Finset.disjoint_left]; intro G hpath hcycle
  obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hpath
  obtain ⟨σ₂, _, heq⟩ := Finset.mem_image.mp hcycle
  let v₀ : Fin (m + 3) := σ₁.symm 0; let u : Fin (m + 3) := σ₂ v₀
  let w₁ : Fin (m + 3) := σ₂.symm (u - 1); let w₂ : Fin (m + 3) := σ₂.symm (u + 1)
  have hadj₁ : ((SimpleGraph.pathGraph (m + 3)).comap σ₁).Adj v₀ w₁ := by
    rw [← heq, SimpleGraph.comap_adj, ← SimpleGraph.mem_neighborSet,
      SimpleGraph.cycleGraph_neighborSet]; simp [w₁, u]
  have hadj₂ : ((SimpleGraph.pathGraph (m + 3)).comap σ₁).Adj v₀ w₂ := by
    rw [← heq, SimpleGraph.comap_adj, ← SimpleGraph.mem_neighborSet,
      SimpleGraph.cycleGraph_neighborSet]; simp [w₂, u]
  rw [SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj] at hadj₁ hadj₂
  simp only [v₀, Equiv.apply_symm_apply, Fin.val_zero] at hadj₁ hadj₂
  have hweq : w₁ = w₂ := σ₁.injective (Fin.ext (by omega))
  exact cycle_sub_one_ne_add_one u (by simpa [w₁, w₂] using congrArg σ₂ hweq)

/-- Complexity lower bound $\frac{1}{2}(N + 1)(N - 1)!$ on the number of connected simple graphs on
$N \ge 3$ labeled robots geometrically realizable in `systemDeadlockSet γ Ds kp pd`. -/
theorem card_realizableDeadlockGraphs_ge {γ Ds : ℝ} (hγ : 0 < γ) (hDs : 0 < Ds) (hN : 3 ≤ N) :
    (N + 1) * (N - 1).factorial / 2 ≤ Nat.card (realizableDeadlockGraphs γ Ds N) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 3 := ⟨N - 3, by omega⟩
  let pathFinset := Finset.univ.image fun σ : Equiv.Perm (Fin (m + 3)) ↦
    (SimpleGraph.pathGraph (m + 3)).comap σ
  let cycleFinset := Finset.univ.image fun σ : Equiv.Perm (Fin (m + 3)) ↦
    (SimpleGraph.cycleGraph (m + 3)).comap σ
  let realFinset := (Finset.univ : Finset (SimpleGraph (Fin (m + 3)))).filter
    (· ∈ realizableDeadlockGraphs γ Ds (m + 3))
  have hsub : pathFinset ∪ cycleFinset ⊆ realFinset := fun G hG ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hG with hp | hc
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
      exact pathGraph_comap_mem_realizableDeadlockGraphs hγ hDs (by omega) σ
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hc
      exact cycleGraph_comap_mem_realizableDeadlockGraphs hγ hDs (by omega) σ
  obtain ⟨q, hq⟩ : 2 ∣ (m + 2).factorial := Nat.dvd_factorial (by positivity) (by omega)
  have harith : (m + 3 + 1) * (m + 3 - 1).factorial / 2 =
      (m + 3).factorial / 2 + (m + 2).factorial / 2 := by
    rw [show m + 3 - 1 = m + 2 by omega, Nat.factorial_succ (m + 2), hq,
      show (m + 3 + 1) * (2 * q) = 2 * ((m + 4) * q) by ring,
      show (m + 3) * (2 * q) = 2 * ((m + 3) * q) by ring,
      Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]; ring
  rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset realFinset (fun _ ↦ by simp [realFinset]),
    harith]
  exact (Nat.add_le_add_left (card_labeledCycleGraphs_ge m) _).trans
    ((card_labeledPathGraphs (by omega : 2 ≤ m + 3)) ▸
      (Finset.card_union_of_disjoint (disjoint_labeledPathGraphs_labeledCycleGraphs m)) ▸
      Finset.card_le_card hsub)

/-- Lower bound $\frac{1}{2}(N + 1)(N - 1)!$ on `Nat.card (admissibleDeadlockGraphs N)` for
$N \ge 3$. -/
theorem card_admissibleDeadlockGraphs_ge (hN : 3 ≤ N) :
    (N + 1) * (N - 1).factorial / 2 ≤ Nat.card (admissibleDeadlockGraphs N) :=
  have hsub := realizableDeadlockGraphs_subset_admissibleDeadlockGraphs (N := N) zero_lt_one
    zero_le_one
  (card_realizableDeadlockGraphs_ge zero_lt_one zero_lt_one hN).trans
    (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub))

end ComplexityAnalysis

end Papers.arxiv_2206_01781

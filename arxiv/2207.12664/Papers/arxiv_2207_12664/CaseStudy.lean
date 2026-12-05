module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhardwaj, Wilhiam de Carvalho,
   Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin, "Communication-Censored-ADMM for Electric
   Vehicle Charging in Unbalanced Distribution Grids", arXiv:2207.12664,
   https://arxiv.org/abs/2207.12664v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12664.CensoredAdmm

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 Case Study: Unbalanced Two-Node Three-Phase Feeder and Communication Topologies

Formalization of the representative unbalanced three-phase two-node distribution circuit,
150-EV parameter setup, Example 1 (complete graph `K_{150}`), Example 2 (70-regular connected
peer-to-peer graph on 150 EVs), Remark `comms-robust` (fault-tolerance inherited from
peer-to-peer graph connectivity), and joint non-vacuous end-to-end convergence instantiations
of Algorithm 1 from `arXiv:2207.12664v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Feeder & customer setup: `caseStudyHorizon`, `caseStudyStep`, `caseStudyStepSize`,
  `caseStudyIterLimit`, `caseStudySelfImpedance`, `caseStudyFeeder`, `caseStudySupplyPoint`,
  `caseStudySupplyOf`, `caseStudyCharger`.
- Feeder imbalance and cardinality: `caseStudyFeeder_supplyPoint_card`,
  `caseStudyFeeder_resistanceMat_self`, `caseStudyFeeder_reactanceMat_self`,
  `caseStudyFeeder_unbalanced_resistance`, `caseStudySupplyOf_card_eq_fifty`.
- Communication topologies and fault tolerance (Examples 1 & 2, Remark `comms-robust`):
  `example1Graph`, `example1Graph_connected`, `example1Graph_degree`,
  `example1Graph_deleteVert_connected`, `example2Graph`, `example2Graph_connected`,
  `example2Graph_degree`, `example2Graph_deleteVert_connected`.
- Joint non-vacuity and convergence instantiations: `const_mem_evFeasibleSet_caseStudyCharger`,
  `example1_ccAdmm_converges`, `example2_ccAdmm_converges`,
  `example1_concrete_convergence`, `example2_concrete_convergence`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2207_12664

section FeederAndChargers

/-- Simulation horizon $T = 48$ half-hour intervals over one day. -/
def caseStudyHorizon : ℕ := 48

/-- Time-step duration $\Delta = 0.5$ hours. -/
def caseStudyStep : ℝ := 1 / 2

/-- ADMM penalty step size $c = 100$ used in Section 5. -/
def caseStudyStepSize : ℝ := 100

/-- Simulation iteration budget $S = 30$ reported in Section 5. -/
def caseStudyIterLimit : ℕ := 30

/-- Exact diagonal line impedances on edge $(0, 1)$ from Section 5 (`main.tex`:1664):
$Z^{01,\mathfrak{a}\mathfrak{a}} = 0.1313 + 0.3856 i$,
$Z^{01,\mathfrak{b}\mathfrak{b}} = 0.1278 + 0.3969 i$,
$Z^{01,\mathfrak{c}\mathfrak{c}} = 0.1293 + 0.3920 i$. -/
def caseStudySelfImpedance : Phase → ℂ
  | .a => ⟨0.1313, 0.3856⟩
  | .b => ⟨0.1278, 0.3969⟩
  | .c => ⟨0.1293, 0.3920⟩

@[simp]
theorem caseStudySelfImpedance_a : caseStudySelfImpedance .a = ⟨0.1313, 0.3856⟩ := by rfl

@[simp]
theorem caseStudySelfImpedance_b : caseStudySelfImpedance .b = ⟨0.1278, 0.3969⟩ := by rfl

@[simp]
theorem caseStudySelfImpedance_c : caseStudySelfImpedance .c = ⟨0.1293, 0.3920⟩ := by rfl

/-- Representative unbalanced two-node three-phase distribution feeder (Fig. 3, `main.tex`:1664)
with exact Section 5 self-impedances and parameterized mutual impedances `zMut`. -/
def caseStudyFeeder (zMut : Phase → Phase → ℂ) : RadialFeeder (Fin 2) where
  graph := ⊤
  isTree := ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  root := 0
  nodePhases _ := Finset.univ
  edgePhases _ := Finset.univ
  impedance _ φ ψ := if φ = ψ then caseStudySelfImpedance φ else zMut φ ψ
  root_threePhase := rfl
  edgePhases_subset _ := by simp

private lemma caseStudyFeeder_root (zMut : Phase → Phase → ℂ) :
    (caseStudyFeeder zMut).root = 0 := by rfl

private lemma caseStudyFeeder_graph (zMut : Phase → Phase → ℂ) :
    (caseStudyFeeder zMut).graph = ⊤ := by rfl

private lemma caseStudyFeeder_edgePhases (zMut : Phase → Phase → ℂ) (e : Sym2 (Fin 2)) :
    (caseStudyFeeder zMut).edgePhases e = Finset.univ := by rfl

private lemma caseStudyFeeder_impedance (zMut : Phase → Phase → ℂ) (e : Sym2 (Fin 2))
    (φ ψ : Phase) :
    (caseStudyFeeder zMut).impedance e φ ψ =
      if φ = ψ then caseStudySelfImpedance φ else zMut φ ψ := by rfl

private lemma caseStudyFeeder_supplyPoint_fst (zMut : Phase → Phase → ℂ)
    (k : (caseStudyFeeder zMut).SupplyPoint) : k.1.1 = 1 :=
  (show k.1.1 = 0 ∨ k.1.1 = 1 by omega).elim (fun h ↦ absurd h k.2.1) id

/-- The three supply points `(1, a)`, `(1, b)`, `(1, c)` at load bus 1 of `caseStudyFeeder`. -/
def caseStudySupplyPoint (zMut : Phase → Phase → ℂ) (φ : Phase) :
    (caseStudyFeeder zMut).SupplyPoint :=
  ⟨(1, φ), by rw [caseStudyFeeder_root]; exact one_ne_zero, by simp [caseStudyFeeder]⟩

@[simp]
theorem caseStudySupplyPoint_val (zMut : Phase → Phase → ℂ) (φ : Phase) :
    (caseStudySupplyPoint zMut φ).1 = (1, φ) := by rfl

theorem caseStudySupplyPoint_injective (zMut : Phase → Phase → ℂ) :
    Function.Injective (caseStudySupplyPoint zMut) := by
  intro φ ψ h
  have hval := congrArg (fun k : (caseStudyFeeder zMut).SupplyPoint ↦ k.1.2) h
  simpa using hval

theorem caseStudySupplyPoint_surjective (zMut : Phase → Phase → ℂ) :
    Function.Surjective (caseStudySupplyPoint zMut) := by
  intro k
  refine ⟨k.1.2, Subtype.ext ?_⟩
  exact Prod.ext (caseStudyFeeder_supplyPoint_fst zMut k).symm rfl

theorem caseStudyFeeder_supplyPoint_card (zMut : Phase → Phase → ℂ) :
    Fintype.card (caseStudyFeeder zMut).SupplyPoint = 3 := by
  have heq : Fintype.card (caseStudyFeeder zMut).SupplyPoint = Fintype.card Phase :=
    Fintype.card_of_bijective
      ⟨caseStudySupplyPoint_injective zMut, caseStudySupplyPoint_surjective zMut⟩ |>.symm
  rw [heq]
  decide

theorem caseStudyFeeder_pathEdges_one (zMut : Phase → Phase → ℂ) :
    pathEdges (caseStudyFeeder zMut) 1 = {s((0 : Fin 2), 1)} := by
  have hadj : (caseStudyFeeder zMut).graph.Adj (caseStudyFeeder zMut).root 1 := by
    rw [caseStudyFeeder_graph, caseStudyFeeder_root, SimpleGraph.top_adj]; decide
  have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [caseStudyFeeder_root])
  rw [pathEdges_eq_of_isPath (caseStudyFeeder zMut) hp]
  simp [caseStudyFeeder_root]

theorem caseStudyFeeder_resistanceMat_self (zMut : Phase → Phase → ℂ) (φ : Phase) :
    resistanceMat (caseStudyFeeder zMut)
      (caseStudySupplyPoint zMut φ) (caseStudySupplyPoint zMut φ) =
      2 * (caseStudySelfImpedance φ).re := by
  rw [resistanceMat_self_phase (caseStudyFeeder zMut) rfl, commonPathImpedance_def]
  simp [caseStudyFeeder_pathEdges_one, caseStudyFeeder_edgePhases, caseStudyFeeder_impedance]

theorem caseStudyFeeder_reactanceMat_self (zMut : Phase → Phase → ℂ) (φ : Phase) :
    reactanceMat (caseStudyFeeder zMut)
      (caseStudySupplyPoint zMut φ) (caseStudySupplyPoint zMut φ) =
      2 * (caseStudySelfImpedance φ).im := by
  rw [reactanceMat_self_phase (caseStudyFeeder zMut) rfl, commonPathImpedance_def]
  simp [caseStudyFeeder_pathEdges_one, caseStudyFeeder_edgePhases, caseStudyFeeder_impedance]

/-- The Section 5 feeder is genuinely three-phase unbalanced: phase `a` and phase `b` have
distinct self-resistance sensitivities. -/
theorem caseStudyFeeder_unbalanced_resistance (zMut : Phase → Phase → ℂ) :
    resistanceMat (caseStudyFeeder zMut)
        (caseStudySupplyPoint zMut .a) (caseStudySupplyPoint zMut .a) ≠
      resistanceMat (caseStudyFeeder zMut)
        (caseStudySupplyPoint zMut .b) (caseStudySupplyPoint zMut .b) := by
  rw [caseStudyFeeder_resistanceMat_self, caseStudyFeeder_resistanceMat_self]
  norm_num [caseStudySelfImpedance]

/-- Assignment of $N = 150$ EV customers to the three single-phase supply points (50 customers
on phase `a`, 50 on phase `b`, and 50 on phase `c`, as in Fig. 3). -/
def caseStudySupplyOf (zMut : Phase → Phase → ℂ) (n : Fin 150) :
    (caseStudyFeeder zMut).SupplyPoint :=
  if n.val < 50 then caseStudySupplyPoint zMut .a
  else if n.val < 100 then caseStudySupplyPoint zMut .b
  else caseStudySupplyPoint zMut .c

private lemma phaseOfCustomer_card (φ : Phase) :
    (Finset.univ.filter fun n : Fin 150 ↦
      (if n.val < 50 then Phase.a else if n.val < 100 then Phase.b else Phase.c) = φ).card =
      50 := by
  cases φ <;> decide

/-- Each of the three single-phase supply points serves exactly 50 EV customers. -/
theorem caseStudySupplyOf_card_eq_fifty (zMut : Phase → Phase → ℂ) (φ : Phase) :
    (Finset.univ.filter fun n : Fin 150 ↦
      caseStudySupplyOf zMut n = caseStudySupplyPoint zMut φ).card = 50 := by
  have hfilt :
      (Finset.univ.filter fun n : Fin 150 ↦
        caseStudySupplyOf zMut n = caseStudySupplyPoint zMut φ) =
      (Finset.univ.filter fun n : Fin 150 ↦
        (if n.val < 50 then Phase.a else if n.val < 100 then Phase.b else Phase.c) = φ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [caseStudySupplyOf]
    split_ifs <;> exact (caseStudySupplyPoint_injective zMut).eq_iff
  rw [hfilt, phaseOfCustomer_card]

/-- Section 5 EV charger specification (`main.tex`:1676): $a_n = 0$, $d_n = 48$,
$\overline{s}_n = 12$, $\underline{p}_n = -7$, $\overline{p}_n = 7$, $\kappa_n = 10^{-4}$,
with customer-specific battery parameters $(b_n, \hat{\sigma}_n, \sigma_n^*, \underline{\sigma}_n,
\overline{\sigma}_n)$. -/
def caseStudyCharger (batteryCap socInit socTarget socMin socMax : ℝ) : EVCharger where
  arrivalIdx := 0
  departureIdx := caseStudyHorizon
  batteryCap := batteryCap
  inverterCap := 12
  socInit := socInit
  socTarget := socTarget
  socMin := socMin
  socMax := socMax
  rateMin := -7
  rateMax := 7
  regCoeff := 1 / 10000

theorem caseStudyCharger_regCoeff_pos (batteryCap socInit socTarget socMin socMax : ℝ) :
    0 < (caseStudyCharger batteryCap socInit socTarget socMin socMax).regCoeff := by
  change (0 : ℝ) < 1 / 10000
  norm_num

/-- A constant non-negative active charging rate `r ∈ [0, 7]` with zero reactive power lies in
`evFeasibleSet 48 (caseStudyCharger ...) (1 / 2)` whenever `socInit + 24 * r` meets the target
and stays within `[socMin, socMax]`. -/
theorem const_mem_evFeasibleSet_caseStudyCharger {b s0 sT sMin sMax r : ℝ}
    (hr0 : 0 ≤ r) (hr7 : r ≤ 7) (hlo : sMin ≤ s0) (hhi : s0 + 24 * r ≤ sMax)
    (hdem : sT ≤ s0 + 24 * r) :
    (fun _ : Fin caseStudyHorizon ↦ r, fun _ : Fin caseStudyHorizon ↦ (0 : ℝ)) ∈
      evFeasibleSet caseStudyHorizon (caseStudyCharger b s0 sT sMin sMax) caseStudyStep := by
  have hΔ : (0 : ℝ) < caseStudyStep := by change (0 : ℝ) < 1 / 2; norm_num
  rw [mem_evFeasibleSet_iff_constraints hΔ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isPowerBounded_iff]
    intro t
    change -7 ≤ r ∧ r ≤ 7
    exact ⟨by linarith, hr7⟩
  · rw [isSocBounded_iff]
    intro t
    rw [socAt_apply]
    have hcard :
        ((Finset.univ.filter fun j : Fin caseStudyHorizon ↦ j ≤ t).card : ℝ) ≤ 48 := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin caseStudyHorizon)
    have hcard0 :
        (0 : ℝ) ≤ ((Finset.univ.filter fun j : Fin caseStudyHorizon ↦ j ≤ t).card : ℝ) :=
      Nat.cast_nonneg _
    have hsum : ∑ _ ∈ Finset.univ.filter (fun j : Fin caseStudyHorizon ↦ j ≤ t), r =
        ((Finset.univ.filter fun j : Fin caseStudyHorizon ↦ j ≤ t).card : ℝ) * r := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    change sMin ≤ s0 + (1 / 2) * _ ∧ s0 + (1 / 2) * _ ≤ sMax
    constructor <;> nlinarith
  · rw [isDemandSatisfied_iff]
    change (sT - s0) / (1 / 2) ≤ ∑ _ : Fin 48, r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · have ha : (caseStudyCharger b s0 sT sMin sMax).arrivalIdx = 0 := rfl
    have hd : (caseStudyCharger b s0 sT sMin sMax).departureIdx = caseStudyHorizon := rfl
    rw [isAvailableAligned_def, availabilityMatrix_eq_one_of_zero_horizon ha hd]
    simp
  · rw [isInverterCapBounded_iff]
    intro t
    change r ^ 2 + 0 ^ 2 ≤ 12 ^ 2
    nlinarith

end FeederAndChargers

section CommunicationTopologies

/-- Example 1 (`main.tex`:1680): complete communication graph $K_{150}$ on 150 EV customers. -/
def example1Graph : SimpleGraph (Fin 150) := ⊤

theorem example1Graph_adj_iff (u v : Fin 150) : example1Graph.Adj u v ↔ u ≠ v :=
  Iff.rfl

instance instDecidableRelExample1GraphAdj : DecidableRel example1Graph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) (example1Graph_adj_iff u v).symm

theorem example1Graph_connected : example1Graph.Connected :=
  SimpleGraph.connected_top

theorem example1Graph_neighborFinset (n : Fin 150) :
    example1Graph.neighborFinset n = Finset.univ.erase n := by
  ext m
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  change n ≠ m ↔ m ≠ n
  exact ne_comm

theorem example1Graph_degree (n : Fin 150) :
    example1Graph.degree n = 149 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, example1Graph_neighborFinset,
    Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin]

/-- Remark `comms-robust` (`main.tex`:1655) on Example 1: removing any individual agent `u`
leaves a connected communication network on the remaining 149 EVs. -/
theorem example1Graph_deleteVert_connected (u : Fin 150) :
    (example1Graph.induce {v : Fin 150 | v ≠ u}).Connected := by
  have hne : Nonempty {v : Fin 150 // v ≠ u} := by
    by_cases hu : u = 0
    · exact ⟨⟨1, by rw [hu]; decide⟩⟩
    · exact ⟨⟨0, Ne.symm hu⟩⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl a
  · exact SimpleGraph.Adj.reachable (show a.1 ≠ b.1 from fun h ↦ hab (Subtype.ext h))

/-- Example 2 (`main.tex`:1707): connected 70-regular peer-to-peer communication graph on
150 EV customers (circulant graph with shifts `±1, …, ±35` mod 150). -/
def example2Graph : SimpleGraph (Fin 150) where
  Adj u v :=
    (1 ≤ (u.val + 150 - v.val) % 150 ∧ (u.val + 150 - v.val) % 150 ≤ 35) ∨
      (115 ≤ (u.val + 150 - v.val) % 150 ∧ (u.val + 150 - v.val) % 150 ≤ 149)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem example2Graph_adj_iff (u v : Fin 150) :
    example2Graph.Adj u v ↔
      (1 ≤ (u.val + 150 - v.val) % 150 ∧ (u.val + 150 - v.val) % 150 ≤ 35) ∨
        (115 ≤ (u.val + 150 - v.val) % 150 ∧ (u.val + 150 - v.val) % 150 ≤ 149) :=
  Iff.rfl

instance instDecidableRelExample2GraphAdj : DecidableRel example2Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (example2Graph_adj_iff u v).symm

private lemma example2Graph_adj_next (u : Fin 150) :
    example2Graph.Adj u ⟨(u.val + 1) % 150, Nat.mod_lt _ (by decide)⟩ := by
  change (1 ≤ (u.val + 150 - (u.val + 1) % 150) % 150 ∧
      (u.val + 150 - (u.val + 1) % 150) % 150 ≤ 35) ∨
    (115 ≤ (u.val + 150 - (u.val + 1) % 150) % 150 ∧
      (u.val + 150 - (u.val + 1) % 150) % 150 ≤ 149)
  omega

private lemma example2Graph_reachable_zero (u : Fin 150) :
    example2Graph.Reachable 0 u := by
  obtain ⟨k, hk⟩ := u
  induction k with
  | zero => exact SimpleGraph.Reachable.refl 0
  | succ k ih =>
    have hk' : k < 150 := by omega
    have hstep : example2Graph.Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
      have heq : (⟨(k + 1) % 150, Nat.mod_lt _ (by decide)⟩ : Fin 150) = ⟨k + 1, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [← heq]
      exact example2Graph_adj_next ⟨k, hk'⟩
    exact (ih hk').trans hstep.reachable

theorem example2Graph_connected : example2Graph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  exact (example2Graph_reachable_zero u).symm.trans (example2Graph_reachable_zero v)

/-- Every customer in Example 2 communicates with exactly 70 peers. -/
theorem example2Graph_degree (n : Fin 150) :
    example2Graph.degree n = 70 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset (Fin 150) :=
    Finset.univ.filter fun d : Fin 150 ↦ (1 ≤ d.val ∧ d.val ≤ 35) ∨ (115 ≤ d.val ∧ d.val ≤ 149)
  have hS : S.card = 70 := by decide
  rw [← hS]
  refine Finset.card_bij
    (fun (m : Fin 150) _ ↦ ⟨(n.val + 150 - m.val) % 150, Nat.mod_lt _ (by decide)⟩)
    (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun d hd ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hm
    change (1 ≤ (n.val + 150 - m.val) % 150 ∧ (n.val + 150 - m.val) % 150 ≤ 35) ∨
      (115 ≤ (n.val + 150 - m.val) % 150 ∧ (n.val + 150 - m.val) % 150 ≤ 149) at hm
    simpa [S] using hm
  · have hval : (n.val + 150 - m₁.val) % 150 = (n.val + 150 - m₂.val) % 150 :=
      congrArg Fin.val h
    ext
    omega
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    let m : Fin 150 := ⟨(n.val + 150 - d.val) % 150, Nat.mod_lt _ (by decide)⟩
    have hm_diff : (n.val + 150 - m.val) % 150 = d.val := by
      dsimp only [m]; omega
    refine ⟨m, ?_, ?_⟩
    · rw [SimpleGraph.mem_neighborFinset]
      change (1 ≤ (n.val + 150 - m.val) % 150 ∧ (n.val + 150 - m.val) % 150 ≤ 35) ∨
        (115 ≤ (n.val + 150 - m.val) % 150 ∧ (n.val + 150 - m.val) % 150 ≤ 149)
      rw [hm_diff]
      exact hd
    · ext
      exact hm_diff

private lemma shift_mod_ne (u : Fin 150) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 149) :
    (⟨(u.val + k) % 150, Nat.mod_lt _ (by decide)⟩ : Fin 150) ≠ u := by
  intro h
  have hval : (u.val + k) % 150 = u.val := congrArg Fin.val h
  omega

/-- Remark `comms-robust` (`main.tex`:1655) on Example 2: removing any single agent `u` leaves
a connected peer-to-peer network on the remaining 149 EVs (routing around `u` via the remaining
cyclic path). -/
theorem example2Graph_deleteVert_connected (u : Fin 150) :
    (example2Graph.induce {v : Fin 150 | v ≠ u}).Connected := by
  let H := example2Graph.induce {v : Fin 150 | v ≠ u}
  let base : {v : Fin 150 // v ≠ u} :=
    ⟨⟨(u.val + 1) % 150, Nat.mod_lt _ (by decide)⟩, shift_mod_ne u (by omega) (by omega)⟩
  have hne : Nonempty {v : Fin 150 // v ≠ u} := ⟨base⟩
  have hreach : ∀ k : ℕ, (hk : 1 ≤ k ∧ k ≤ 149) →
      H.Reachable base ⟨⟨(u.val + k) % 150, Nat.mod_lt _ (by decide)⟩,
        shift_mod_ne u hk.1 hk.2⟩ := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      by_cases hk1 : k = 0
      · subst hk1
        exact SimpleGraph.Reachable.refl base
      · have hk_prev : 1 ≤ k ∧ k ≤ 149 := by omega
        let cur : {v : Fin 150 // v ≠ u} :=
          ⟨⟨(u.val + k) % 150, Nat.mod_lt _ (by decide)⟩,
            shift_mod_ne u hk_prev.1 hk_prev.2⟩
        let nxt : {v : Fin 150 // v ≠ u} :=
          ⟨⟨(u.val + (k + 1)) % 150, Nat.mod_lt _ (by decide)⟩,
            shift_mod_ne u hk.1 hk.2⟩
        have hadj : H.Adj cur nxt := by
          have heq : (⟨(cur.1.val + 1) % 150, Nat.mod_lt _ (by decide)⟩ : Fin 150) = nxt.1 := by
            ext; dsimp only [cur, nxt]; omega
          change example2Graph.Adj cur.1 nxt.1
          rw [← heq]
          exact example2Graph_adj_next cur.1
        exact (ih hk_prev).trans hadj.reachable
  have hreach_all : ∀ a : {v : Fin 150 // v ≠ u}, H.Reachable base a := by
    intro a
    let k := (a.1.val + 150 - u.val) % 150
    have hk : 1 ≤ k ∧ k ≤ 149 := by
      have hne_val : a.1.val ≠ u.val := fun h ↦ a.2 (Fin.ext h)
      dsimp only [k]; omega
    have ha : (⟨⟨(u.val + k) % 150, Nat.mod_lt _ (by decide)⟩,
        shift_mod_ne u hk.1 hk.2⟩ : {v : Fin 150 // v ≠ u}) = a := by
      apply Subtype.ext; ext; dsimp only [k]; omega
    rw [← ha]
    exact hreach k hk
  exact SimpleGraph.Connected.mk fun a b ↦ (hreach_all a).symm.trans (hreach_all b)

end CommunicationTopologies

section EndToEndConvergence

/-- End-to-end Algorithm 1 convergence for Example 1 ($K_{150}$, $T = 48$, $\Delta = 0.5$,
$c = 100$) under Slater's condition. -/
theorem example1_ccAdmm_converges (zMut : Phase → Phase → ℂ) (ev : Fin 150 → EVCharger)
    (v0 : ℝ) (pBase qBase : Fin caseStudyHorizon → (caseStudyFeeder zMut).SupplyPoint → ℝ)
    (vMin vMax : (caseStudyFeeder zMut).SupplyPoint → ℝ) (price : Fin caseStudyHorizon → ℝ)
    (hreg : ∀ n : Fin 150, 0 ≤ (ev n).regCoeff)
    (hsl : HasP1Slater (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
      caseStudyStep v0 pBase qBase vMin vMax)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ (pStar qStar : Fin 150 → Fin caseStudyHorizon → ℝ)
      (uStar : Fin 150 → EVAdmmVar (caseStudyFeeder zMut) caseStudyHorizon)
      (lamLim : DualVec (caseStudyFeeder zMut) caseStudyHorizon)
      (nuLim : Fin 150 → DualVec (caseStudyFeeder zMut) caseStudyHorizon),
      IsP1Optimal (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
        caseStudyStep v0 pBase qBase vMin vMax price pStar qStar ∧
      IsP2Optimal (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
        caseStudyStep v0 pBase qBase vMin vMax price uStar ∧
      Optimization.IsConsensusKKT
        (dualNodeObj (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price) lamLim nuLim ∧
      IsP3Optimal (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
        caseStudyStep v0 pBase qBase vMin vMax price example1Graph
        (fun _ ↦ lamLim) (fun _ _ ↦ lamLim) ∧
      (∑ n : Fin 150,
        dualNodeObj (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price n lamLim =
        ((-p1Objective caseStudyHorizon ev caseStudyStep price pStar : ℝ) : EReal)) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price example1Graph
          caseStudyStepSize γ ε k).x n) atTop (𝓝 lamLim)) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price example1Graph
          caseStudyStepSize γ ε k).xHat n) atTop (𝓝 lamLim)) ∧
      Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price example1Graph
          caseStudyStepSize γ ε k).nu) atTop (𝓝 nuLim) :=
  tendsto_evCcAdmmIter_of_hasP1Slater (caseStudyFeeder zMut) (caseStudySupplyOf zMut)
    caseStudyHorizon ev caseStudyStep v0 pBase qBase vMin vMax price example1Graph
    example1Graph_connected (by decide) hreg hsl (by change (0 : ℝ) < 100; norm_num)
    hγ hε0 hε1

/-- End-to-end Algorithm 1 convergence for Example 2 (70-regular connected graph on 150 EVs,
$T = 48$, $\Delta = 0.5$, $c = 100$) under Slater's condition. -/
theorem example2_ccAdmm_converges (zMut : Phase → Phase → ℂ) (ev : Fin 150 → EVCharger)
    (v0 : ℝ) (pBase qBase : Fin caseStudyHorizon → (caseStudyFeeder zMut).SupplyPoint → ℝ)
    (vMin vMax : (caseStudyFeeder zMut).SupplyPoint → ℝ) (price : Fin caseStudyHorizon → ℝ)
    (hreg : ∀ n : Fin 150, 0 ≤ (ev n).regCoeff)
    (hsl : HasP1Slater (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
      caseStudyStep v0 pBase qBase vMin vMax)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ (pStar qStar : Fin 150 → Fin caseStudyHorizon → ℝ)
      (uStar : Fin 150 → EVAdmmVar (caseStudyFeeder zMut) caseStudyHorizon)
      (lamLim : DualVec (caseStudyFeeder zMut) caseStudyHorizon)
      (nuLim : Fin 150 → DualVec (caseStudyFeeder zMut) caseStudyHorizon),
      IsP1Optimal (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
        caseStudyStep v0 pBase qBase vMin vMax price pStar qStar ∧
      IsP2Optimal (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
        caseStudyStep v0 pBase qBase vMin vMax price uStar ∧
      Optimization.IsConsensusKKT
        (dualNodeObj (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price) lamLim nuLim ∧
      IsP3Optimal (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
        caseStudyStep v0 pBase qBase vMin vMax price example2Graph
        (fun _ ↦ lamLim) (fun _ _ ↦ lamLim) ∧
      (∑ n : Fin 150,
        dualNodeObj (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price n lamLim =
        ((-p1Objective caseStudyHorizon ev caseStudyStep price pStar : ℝ) : EReal)) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price example2Graph
          caseStudyStepSize γ ε k).x n) atTop (𝓝 lamLim)) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price example2Graph
          caseStudyStepSize γ ε k).xHat n) atTop (𝓝 lamLim)) ∧
      Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder zMut) (caseStudySupplyOf zMut) caseStudyHorizon ev
          caseStudyStep v0 pBase qBase vMin vMax price example2Graph
          caseStudyStepSize γ ε k).nu) atTop (𝓝 nuLim) :=
  tendsto_evCcAdmmIter_of_hasP1Slater (caseStudyFeeder zMut) (caseStudySupplyOf zMut)
    caseStudyHorizon ev caseStudyStep v0 pBase qBase vMin vMax price example2Graph
    example2Graph_connected (by decide) hreg hsl (by change (0 : ℝ) < 100; norm_num)
    hγ hε0 hε1

/-- Concrete positive-demand EV charger for joint non-vacuity of the Section 5 model:
$a_n = 0$, $d_n = 48$, $\overline{s}_n = 12$, $\underline{p}_n = -7$, $\overline{p}_n = 7$,
$\kappa_n = 10^{-4}$, initial SoC $0.5$, target SoC $0.512$ (requiring positive charging),
within $[0.2, 1.0]$. -/
def caseStudySampleCharger : EVCharger :=
  caseStudyCharger 1 0.5 0.512 0.2 1.0

private lemma caseStudySampleFeeder_resistance_le (k l : (caseStudyFeeder 0).SupplyPoint) :
    0 ≤ resistanceMat (caseStudyFeeder 0) k l ∧ resistanceMat (caseStudyFeeder 0) k l ≤ 0.3 := by
  by_cases hφ : k.1.2 = l.1.2
  · rw [resistanceMat_self_phase (caseStudyFeeder 0) hφ,
      caseStudyFeeder_supplyPoint_fst 0 k, caseStudyFeeder_supplyPoint_fst 0 l,
      commonPathImpedance_def, caseStudyFeeder_pathEdges_one]
    simp only [caseStudyFeeder_edgePhases, Finset.mem_univ, and_self, caseStudyFeeder_impedance,
      ← hφ, ↓reduceIte]
    cases k.1.2 <;> norm_num [caseStudySelfImpedance]
  · rw [resistanceMat_apply, commonPathImpedance_def, caseStudyFeeder_supplyPoint_fst 0 k,
      caseStudyFeeder_supplyPoint_fst 0 l, caseStudyFeeder_pathEdges_one]
    simp only [caseStudyFeeder_edgePhases, Finset.mem_univ, and_self, caseStudyFeeder_impedance,
      hφ, ↓reduceIte, Pi.zero_apply]
    norm_num

private lemma caseStudySample_hasP1Slater :
    HasP1Slater (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
      (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) := by
  rw [hasP1Slater_iff]
  refine ⟨fun _ _ ↦ 0.0005, fun _ _ ↦ 0, ?_, ?_⟩
  · intro _
    exact const_mem_evFeasibleSet_caseStudyCharger (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · intro ⟨b, t, k⟩
    have hbase : concatBaseline (caseStudyFeeder 0) caseStudyHorizon 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (t, k) = 1 := by
      simp [concatBaseline_apply, baselineVoltage_apply, Matrix.mulVec, dotProduct]
    have hsum_bd :
        0 ≤ ∑ n : Fin 150,
            resistanceMat (caseStudyFeeder 0) k (caseStudySupplyOf 0 n) * (0.0005 : ℝ) ∧
        ∑ n : Fin 150,
            resistanceMat (caseStudyFeeder 0) k (caseStudySupplyOf 0 n) * (0.0005 : ℝ) ≤
            150 * (0.3 * 0.0005) := by
      constructor
      · refine Finset.sum_nonneg fun n _ ↦ ?_
        exact mul_nonneg (caseStudySampleFeeder_resistance_le k (caseStudySupplyOf 0 n)).1
          (by norm_num)
      · calc ∑ n : Fin 150,
              resistanceMat (caseStudyFeeder 0) k (caseStudySupplyOf 0 n) * (0.0005 : ℝ)
            ≤ ∑ _ : Fin 150, (0.3 * (0.0005 : ℝ)) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              exact mul_le_mul_of_nonneg_right
                (caseStudySampleFeeder_resistance_le k (caseStudySupplyOf 0 n)).2 (by norm_num)
          _ = 150 * (0.3 * 0.0005) := by simp
    cases b
    · simp only [Finset.sum_apply, Pi.add_apply, gammaMat_mulVec_false, xiMat_mulVec_false,
        blockDiagD_mulVec_apply, blockDiagE_mulVec_apply, sensitivityD_apply,
        voltSlackRhs_apply, Bool.false_eq_true, ↓reduceIte, hbase, mul_zero, add_zero,
        neg_mul, Finset.sum_neg_distrib]
      linarith
    · simp only [Finset.sum_apply, Pi.add_apply, gammaMat_mulVec_true, xiMat_mulVec_true,
        blockDiagD_mulVec_apply, blockDiagE_mulVec_apply, sensitivityD_apply,
        voltSlackRhs_apply, ↓reduceIte, hbase, mul_zero, neg_zero, add_zero,
        neg_mul, Finset.sum_neg_distrib]
      linarith

/-- Joint non-vacuity and convergence witness for Example 1 (`K_{150}`, unbalanced 3-phase
2-node feeder, 150 EVs with positive charging demand, `±5%` voltage limits, `c = 100`,
censoring parameters `γ = 1, ε = 1 / 2`). -/
theorem example1_concrete_convergence :
    ∃ (pStar qStar : Fin 150 → Fin caseStudyHorizon → ℝ)
      (uStar : Fin 150 → EVAdmmVar (caseStudyFeeder 0) caseStudyHorizon)
      (lamLim : DualVec (caseStudyFeeder 0) caseStudyHorizon)
      (nuLim : Fin 150 → DualVec (caseStudyFeeder 0) caseStudyHorizon),
      IsP1Optimal (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
        (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) pStar qStar ∧
      IsP2Optimal (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
        (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) uStar ∧
      IsP3Optimal (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
        (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example1Graph
        (fun _ ↦ lamLim) (fun _ _ ↦ lamLim) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
          (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example1Graph
          caseStudyStepSize 1 (1 / 2) k).x n) atTop (𝓝 lamLim)) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
          (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example1Graph
          caseStudyStepSize 1 (1 / 2) k).xHat n) atTop (𝓝 lamLim)) ∧
      Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
          (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example1Graph
          caseStudyStepSize 1 (1 / 2) k).nu) atTop (𝓝 nuLim) := by
  obtain ⟨pStar, qStar, uStar, lamLim, nuLim, hp1, hp2, _, hp3, _, hx, hxHat, hnu⟩ :=
    example1_ccAdmm_converges 0 (fun _ ↦ caseStudySampleCharger) 1
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1)
      (fun _ ↦ (caseStudyCharger_regCoeff_pos _ _ _ _ _).le) caseStudySample_hasP1Slater
      (γ := 1) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨pStar, qStar, uStar, lamLim, nuLim, hp1, hp2, hp3, hx, hxHat, hnu⟩

/-- Joint non-vacuity and convergence witness for Example 2 (70-regular connected graph on 150
EVs, unbalanced 3-phase 2-node feeder, positive charging demand, `±5%` voltage limits, `c = 100`,
censoring parameters `γ = 1, ε = 1 / 2`). -/
theorem example2_concrete_convergence :
    ∃ (pStar qStar : Fin 150 → Fin caseStudyHorizon → ℝ)
      (uStar : Fin 150 → EVAdmmVar (caseStudyFeeder 0) caseStudyHorizon)
      (lamLim : DualVec (caseStudyFeeder 0) caseStudyHorizon)
      (nuLim : Fin 150 → DualVec (caseStudyFeeder 0) caseStudyHorizon),
      IsP1Optimal (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
        (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) pStar qStar ∧
      IsP2Optimal (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
        (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) uStar ∧
      IsP3Optimal (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
        (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example2Graph
        (fun _ ↦ lamLim) (fun _ _ ↦ lamLim) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
          (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example2Graph
          caseStudyStepSize 1 (1 / 2) k).x n) atTop (𝓝 lamLim)) ∧
      (∀ n : Fin 150, Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
          (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example2Graph
          caseStudyStepSize 1 (1 / 2) k).xHat n) atTop (𝓝 lamLim)) ∧
      Tendsto (fun k ↦
        (evCcAdmmIter (caseStudyFeeder 0) (caseStudySupplyOf 0) caseStudyHorizon
          (fun _ ↦ caseStudySampleCharger) caseStudyStep 1
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1) example2Graph
          caseStudyStepSize 1 (1 / 2) k).nu) atTop (𝓝 nuLim) := by
  obtain ⟨pStar, qStar, uStar, lamLim, nuLim, hp1, hp2, _, hp3, _, hx, hxHat, hnu⟩ :=
    example2_ccAdmm_converges 0 (fun _ ↦ caseStudySampleCharger) 1
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0.95) (fun _ ↦ 1.05) (fun _ ↦ 1)
      (fun _ ↦ (caseStudyCharger_regCoeff_pos _ _ _ _ _).le) caseStudySample_hasP1Slater
      (γ := 1) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨pStar, qStar, uStar, lamLim, nuLim, hp1, hp2, hp3, hx, hxHat, hnu⟩

end EndToEndConvergence

end Papers.arxiv_2207_12664

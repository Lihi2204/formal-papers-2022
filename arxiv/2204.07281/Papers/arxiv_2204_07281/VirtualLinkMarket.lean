module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Philip A. Tominac, Victor M.
   Zavala, "Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links",
   arXiv:2204.07281 (v3), https://arxiv.org/abs/2204.07281. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2204_07281.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Virtual Link Electricity Market Formulation and Equivalence

Formalization of Section 3.5 and Appendix Proof of Theorem 3 of
Weiqi Zhang, Philip A. Tominac, and Victor M. Zavala, *Pricing and Remunerating Electricity
Storage Flexibility Using Virtual Links* (`arXiv:2204.07281v3`).

## Main declarations

- `VirtualLink`, `vlNode`, `vlInNode`, `vlOutNode`, `vlInESR`, `vlOutESR`, `vlOfESR`,
  `IsCompleteVirtualLinks`: virtual link network and partition sum identities (`main_v4.tex:341`).
- `inducedCharge`, `inducedDischarge`, `sum_esrsAt_inducedCharge_eq`,
  `sum_esrsAt_inducedDischarge_eq`: operations mapping `(3.17)` and nodal aggregation `(3.18)`.
- `VLAllocation`, `vlMarketObj`, `vlMarketObjFull`, `IsFeasibleVLMarket`,
  `IsFeasibleVLMarketRobust`, `IsOptimalVLMarketRobust`: virtual link market `(3.19)`.
- `inducedAlphaDelta`, `toESRAllocation`, `esrMarketObj_induced_eq_vlMarketObjFull`,
  `IsFeasibleVLMarketRobust.to_isFeasibleRobustESR`,
  `exists_isFeasibleVLMarket_of_isFeasibleRobustESR`, `vl_market_equivalence`: Theorem 3, plus
  counterexamples `counterexample_vl_noncompl_one_step` and
  `counterexample_vl_soc_ub_coeff`.
- `vlESRRemuneration`, `vlESRRemuneration_eq`, `vlESRProfitObj`, `IsFeasibleVLESRProfitMax`,
  `IsOptimalVLESRProfitMax`, `minProfitablePriceDiff`, `vl_marginal_profit_nonneg_iff`,
  `hasDerivAt_minProfitablePriceDiff`: remuneration `(3.20)`, profit maximization `(3.21)`,
  activation threshold `(3.22)`, and sensitivity `(3.23)`.

## Formalization Notes

- `(3.19a)` (`main_v4.tex:363`) omits $\sum_{t} (\alpha^{sc}_{b,t} p^{nc}_{b,t} +
  \alpha^{sd}_{b,t} p^{nd}_{b,t})$, which the Appendix proof of Theorem 3 (`main_v4.tex:649-653`)
  includes.
- `(3.19e)` (`main_v4.tex:368`) and `(3.21c)` (`main_v4.tex:409`) write
  $\Delta\bar{s}_b - \eta^c_b \sum_{t'=1}^t p^{nc}_{b,t'}$ instead of
  $\Delta\bar{s}_b - \frac{\eta^c_b}{\eta^d_b} \sum_{t'=1}^t p^{nc}_{b,t'}$ from `(3.15e)`
  (`counterexample_vl_soc_ub_coeff`).
- `(3.19g)` (`main_v4.tex:370`) writes only $\delta \ge 0$, omitting $p^{nc}, p^{nd} \ge 0$
  stated in `main_v4.tex:338` (with typo $p^{nc}_{b,t}, p^{nc}_{b,t}$) and `(3.21e)`.
- Theorem 3 requires complete virtual links ($t_c \ne t_d$),
  positive efficiencies, and complementarity $p^c_{b,t} p^d_{b,t} = 0$ (guaranteed at optimality
  of `(3.15)` by Theorem 2 when $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$; see
  `counterexample_vl_noncompl_one_step`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_07281

/-! ### Virtual Link Network and Space-Time / ESR Partitions -/

/-- A virtual link $v = (b(v), t_c(v), t_d(v))$ representing temporal energy transfer in an ESR
$b(v)$ from charging time $t_c(v)$ to a distinct discharging time $t_d(v)$ (`main_v4.tex:341`). -/
@[ext]
structure VirtualLink (B : Type*) (T : ℕ) where
  /-- Associated electricity storage resource $b(v) \in \mathcal{B}$. -/
  esr : B
  /-- Charging time period $t_c(v) \in \mathcal{T}$. -/
  tCharge : Fin T
  /-- Discharging time period $t_d(v) \in \mathcal{T}$. -/
  tDischarge : Fin T
  /-- Distinctness condition $t_c(v) \ne t_d(v)$ (`main_v4.tex:341`). -/
  distinct_times : tCharge ≠ tDischarge

/-- Implicit spatial node $n(v) := n(b(v))$ of virtual link $v$ (`main_v4.tex:341`). -/
@[expose] def vlNode {N L S D B V : Type*} {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (v : V) : N :=
  M.esrNode (linkOf v).esr

@[simp]
theorem vlNode_apply {N L S D B V : Type*} {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (v : V) :
    vlNode M linkOf v = M.esrNode (linkOf v).esr := rfl

/-- Discharging virtual links $\mathcal{V}^{\mathrm{in}}_{n,t}$ at $(n, t)$ (`main_v4.tex:341`). -/
@[expose] def vlInNode {N L S D B V : Type*} [Fintype V] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T) (n : N) (t : Fin T) : Finset V :=
  Finset.univ.filter fun v ↦ (linkOf v).tDischarge = t ∧ M.esrNode (linkOf v).esr = n

/-- Charging virtual links $\mathcal{V}^{\mathrm{out}}_{n,t}$ at $(n, t)$ (`main_v4.tex:341`). -/
@[expose] def vlOutNode {N L S D B V : Type*} [Fintype V] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T) (n : N) (t : Fin T) : Finset V :=
  Finset.univ.filter fun v ↦ (linkOf v).tCharge = t ∧ M.esrNode (linkOf v).esr = n

/-- Discharging virtual links $\mathcal{V}^{\mathrm{in}}_{b,t}$ of ESR $b$ at $t$
(`main_v4.tex:341`). -/
@[expose] def vlInESR {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) (t : Fin T) : Finset V :=
  Finset.univ.filter fun v ↦ (linkOf v).tDischarge = t ∧ (linkOf v).esr = b

/-- Charging virtual links $\mathcal{V}^{\mathrm{out}}_{b,t}$ of ESR $b$ at $t$
(`main_v4.tex:341`). -/
@[expose] def vlOutESR {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) (t : Fin T) : Finset V :=
  Finset.univ.filter fun v ↦ (linkOf v).tCharge = t ∧ (linkOf v).esr = b

/-- Set $\mathcal{V}_b := \{v \in \mathcal{V} \mid b(v) = b\}$ of virtual links of ESR $b$
(`main_v4.tex:398`). -/
@[expose] def vlOfESR {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) : Finset V :=
  Finset.univ.filter fun v ↦ (linkOf v).esr = b

@[simp] theorem mem_vlInNode_iff {N L S D B V : Type*} [Fintype V] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T) (n : N) (t : Fin T) (v : V) :
    v ∈ vlInNode M linkOf n t ↔ (linkOf v).tDischarge = t ∧ M.esrNode (linkOf v).esr = n := by
  change v ∈ Finset.univ.filter
    (fun v ↦ (linkOf v).tDischarge = t ∧ M.esrNode (linkOf v).esr = n) ↔ _; simp

@[simp] theorem mem_vlOutNode_iff {N L S D B V : Type*} [Fintype V] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T) (n : N) (t : Fin T) (v : V) :
    v ∈ vlOutNode M linkOf n t ↔ (linkOf v).tCharge = t ∧ M.esrNode (linkOf v).esr = n := by
  change v ∈ Finset.univ.filter
    (fun v ↦ (linkOf v).tCharge = t ∧ M.esrNode (linkOf v).esr = n) ↔ _; simp

@[simp] theorem mem_vlInESR_iff {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) (t : Fin T) (v : V) :
    v ∈ vlInESR linkOf b t ↔ (linkOf v).tDischarge = t ∧ (linkOf v).esr = b := by simp [vlInESR]

@[simp] theorem mem_vlOutESR_iff {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) (t : Fin T) (v : V) :
    v ∈ vlOutESR linkOf b t ↔ (linkOf v).tCharge = t ∧ (linkOf v).esr = b := by simp [vlOutESR]

@[simp] theorem mem_vlOfESR_iff {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) (v : V) :
    v ∈ vlOfESR linkOf b ↔ (linkOf v).esr = b := by simp [vlOfESR]

private lemma esrsAt_eq {N L S D B : Type*} [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (n : N) :
    M.esrsAt n = Finset.univ.filter (fun b ↦ M.esrNode b = n) := rfl

private lemma sum_node_time_eq_sum_esrsAt {N L S D B V : Type*} [Fintype B] [Fintype V]
    [DecidableEq N] [DecidableEq B] {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (timeOf : VirtualLink B T → Fin T)
    (n : N) (t : Fin T) (g : V → ℝ) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ timeOf (linkOf v) = t ∧ M.esrNode (linkOf v).esr = n),
      g v) =
      ∑ b ∈ M.esrsAt n,
        ∑ v ∈ Finset.univ.filter (fun v ↦ timeOf (linkOf v) = t ∧ (linkOf v).esr = b), g v := by
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v ↦ timeOf (linkOf v) = t ∧
      M.esrNode (linkOf v).esr = n), (linkOf v).esr ∈ M.esrsAt n := fun v hv ↦ by
    rw [esrsAt_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [esrsAt_eq] at hb
  have hbn : M.esrNode b = n := by simpa using hb
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by rw [h.2, hbn]⟩, h.2⟩⟩

/-- Partition identity $\mathcal{V}^{\mathrm{in}}_{n,t} = \bigsqcup_{b \in \mathcal{B}_n}
\mathcal{V}^{\mathrm{in}}_{b,t}$ summed over virtual links (`main_v4.tex:341`). -/
theorem sum_vlInNode_eq_sum_esrsAt {N L S D B V : Type*} [Fintype B] [Fintype V]
    [DecidableEq N] [DecidableEq B] {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (n : N) (t : Fin T) (g : V → ℝ) :
    (∑ v ∈ vlInNode M linkOf n t, g v) = ∑ b ∈ M.esrsAt n, ∑ v ∈ vlInESR linkOf b t, g v :=
  sum_node_time_eq_sum_esrsAt M linkOf VirtualLink.tDischarge n t g

/-- Partition identity $\mathcal{V}^{\mathrm{out}}_{n,t} = \bigsqcup_{b \in \mathcal{B}_n}
\mathcal{V}^{\mathrm{out}}_{b,t}$ summed over virtual links (`main_v4.tex:341`). -/
theorem sum_vlOutNode_eq_sum_esrsAt {N L S D B V : Type*} [Fintype B] [Fintype V]
    [DecidableEq N] [DecidableEq B] {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (n : N) (t : Fin T) (g : V → ℝ) :
    (∑ v ∈ vlOutNode M linkOf n t, g v) = ∑ b ∈ M.esrsAt n, ∑ v ∈ vlOutESR linkOf b t, g v :=
  sum_node_time_eq_sum_esrsAt M linkOf VirtualLink.tCharge n t g

private lemma sum_univ_eq_sum_key_time {α V : Type*} [Fintype α] [Fintype V] [DecidableEq α]
    {T : ℕ} (keyOf : V → α) (timeOf : V → Fin T) (g : V → ℝ) :
    (∑ v : V, g v) = ∑ a : α, ∑ t : Fin T,
      ∑ v ∈ Finset.univ.filter (fun v ↦ timeOf v = t ∧ keyOf v = a), g v := by
  rw [← sum_fiber_eq (fun v : V ↦ (keyOf v, timeOf v)) (fun (_ : α × Fin T) v ↦ g v),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1; ext v; simp [Prod.ext_iff, and_comm]

/-- Partition identity $\mathcal{V} = \bigsqcup_{(b, t) \in \mathcal{B} \times \mathcal{T}}
\mathcal{V}^{\mathrm{in}}_{b,t}$ (`main_v4.tex:341`). -/
theorem sum_univ_vl_eq_sum_vlInESR {B V : Type*} [Fintype B] [Fintype V] [DecidableEq B]
    {T : ℕ} (linkOf : V → VirtualLink B T) (g : V → ℝ) :
    (∑ v : V, g v) = ∑ b : B, ∑ t : Fin T, ∑ v ∈ vlInESR linkOf b t, g v :=
  sum_univ_eq_sum_key_time (fun v ↦ (linkOf v).esr) (fun v ↦ (linkOf v).tDischarge) g

/-- Partition identity $\mathcal{V} = \bigsqcup_{(b, t) \in \mathcal{B} \times \mathcal{T}}
\mathcal{V}^{\mathrm{out}}_{b,t}$ (`main_v4.tex:341`). -/
theorem sum_univ_vl_eq_sum_vlOutESR {B V : Type*} [Fintype B] [Fintype V] [DecidableEq B]
    {T : ℕ} (linkOf : V → VirtualLink B T) (g : V → ℝ) :
    (∑ v : V, g v) = ∑ b : B, ∑ t : Fin T, ∑ v ∈ vlOutESR linkOf b t, g v :=
  sum_univ_eq_sum_key_time (fun v ↦ (linkOf v).esr) (fun v ↦ (linkOf v).tCharge) g

/-- Partition identity $\mathcal{V} = \bigsqcup_{(n, t) \in \mathcal{N} \times \mathcal{T}}
\mathcal{V}^{\mathrm{in}}_{n,t}$ (`main_v4.tex:341`). -/
theorem sum_univ_vl_eq_sum_vlInNode {N L S D B V : Type*} [Fintype N] [Fintype V]
    [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (g : V → ℝ) :
    (∑ v : V, g v) = ∑ n : N, ∑ t : Fin T, ∑ v ∈ vlInNode M linkOf n t, g v :=
  sum_univ_eq_sum_key_time (fun v ↦ M.esrNode (linkOf v).esr) (fun v ↦ (linkOf v).tDischarge) g

/-- Partition identity $\mathcal{V} = \bigsqcup_{(n, t) \in \mathcal{N} \times \mathcal{T}}
\mathcal{V}^{\mathrm{out}}_{n,t}$ (`main_v4.tex:341`). -/
theorem sum_univ_vl_eq_sum_vlOutNode {N L S D B V : Type*} [Fintype N] [Fintype V]
    [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (g : V → ℝ) :
    (∑ v : V, g v) = ∑ n : N, ∑ t : Fin T, ∑ v ∈ vlOutNode M linkOf n t, g v :=
  sum_univ_eq_sum_key_time (fun v ↦ M.esrNode (linkOf v).esr) (fun v ↦ (linkOf v).tCharge) g

/-- Partition of $\mathcal{V}_b$ into charging time slices $\bigsqcup_{t \in \mathcal{T}}
\mathcal{V}^{\mathrm{out}}_{b,t}$. -/
theorem sum_vlOfESR_eq_sum_vlOutESR {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) (g : V → ℝ) :
    (∑ v ∈ vlOfESR linkOf b, g v) = ∑ t : Fin T, ∑ v ∈ vlOutESR linkOf b t, g v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ (linkOf v).tCharge)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 1; ext v; simp [and_comm]

/-- Partition of $\mathcal{V}_b$ into discharging time slices $\bigsqcup_{t \in \mathcal{T}}
\mathcal{V}^{\mathrm{in}}_{b,t}$. -/
theorem sum_vlOfESR_eq_sum_vlInESR {B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (linkOf : V → VirtualLink B T) (b : B) (g : V → ℝ) :
    (∑ v ∈ vlOfESR linkOf b, g v) = ∑ t : Fin T, ∑ v ∈ vlInESR linkOf b t, g v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ (linkOf v).tDischarge)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 1; ext v; simp [and_comm]

/-- Completeness of a virtual link family: every ESR $b \in \mathcal{B}$ and every ordered pair of
distinct times $t_c \ne t_d$ is realized by at least one virtual link $v \in \mathcal{V}$. -/
@[expose] def IsCompleteVirtualLinks {B V : Type*} {T : ℕ} (linkOf : V → VirtualLink B T) :
    Prop :=
  ∀ (b : B) (tc td : Fin T) (hne : tc ≠ td), ∃ v : V, linkOf v = ⟨b, tc, td, hne⟩

/-! ### Operations Mapping `(3.17)` and Nodal Aggregation `(3.18)` -/

/-- Charging power $p^c_{b,t} := \sum_{v \in \mathcal{V}^{\mathrm{out}}_{b,t}} \delta_v +
p^{nc}_{b,t}$ induced by virtual-link flows and net charging (`(3.17a)`, `main_v4.tex:348`). -/
@[expose] def inducedCharge {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (_M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (delta : V → ℝ) (pNC : B → Fin T → ℝ) (b : B) (t : Fin T) : ℝ :=
  (∑ v ∈ vlOutESR linkOf b t, delta v) + pNC b t

theorem inducedCharge_def {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (delta : V → ℝ) (pNC : B → Fin T → ℝ) (b : B) (t : Fin T) :
    inducedCharge M linkOf delta pNC b t = (∑ v ∈ vlOutESR linkOf b t, delta v) + pNC b t := rfl

/-- Discharging power $p^d_{b,t} := \sum_{v \in \mathcal{V}^{\mathrm{in}}_{b,t}} \eta_{b(v)}
\delta_v + p^{nd}_{b,t}$ induced by virtual-link flows and net discharging
(`(3.17b)`, `main_v4.tex:349`). -/
@[expose] def inducedDischarge {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (delta : V → ℝ) (pND : B → Fin T → ℝ) (b : B) (t : Fin T) : ℝ :=
  (∑ v ∈ vlInESR linkOf b t, (M.esrParams (linkOf v).esr).roundTripEff * delta v) + pND b t

theorem inducedDischarge_def {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (delta : V → ℝ) (pND : B → Fin T → ℝ) (b : B) (t : Fin T) :
    inducedDischarge M linkOf delta pND b t =
      (∑ v ∈ vlInESR linkOf b t, (M.esrParams (linkOf v).esr).roundTripEff * delta v) + pND b t :=
  rfl

/-- Simplification of `inducedDischarge` factoring out the constant efficiency $\eta_b$ over
$\mathcal{V}^{\mathrm{in}}_{b,t}$. -/
theorem inducedDischarge_eq_roundTripEff_mul {N L S D B V : Type*} [Fintype V] [DecidableEq B]
    {T : ℕ} (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (delta : V → ℝ) (pND : B → Fin T → ℝ) (b : B) (t : Fin T) :
    inducedDischarge M linkOf delta pND b t =
      (M.esrParams b).roundTripEff * (∑ v ∈ vlInESR linkOf b t, delta v) + pND b t := by
  rw [inducedDischarge_def M linkOf delta pND b t, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [(mem_vlInESR_iff linkOf b t v).mp hv |>.2]

/-- Nodal charging aggregation identity `(3.18a)` (`main_v4.tex:355`). -/
theorem sum_esrsAt_inducedCharge_eq {N L S D B V : Type*} [Fintype B] [Fintype V]
    [DecidableEq N] [DecidableEq B] {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (delta : V → ℝ) (pNC : B → Fin T → ℝ)
    (n : N) (t : Fin T) :
    (∑ b ∈ M.esrsAt n, inducedCharge M linkOf delta pNC b t) =
      (∑ v ∈ vlOutNode M linkOf n t, delta v) + ∑ b ∈ M.esrsAt n, pNC b t := by
  simp only [inducedCharge_def, Finset.sum_add_distrib]
  rw [sum_vlOutNode_eq_sum_esrsAt M]

/-- Nodal discharging aggregation identity `(3.18b)` (`main_v4.tex:356`). -/
theorem sum_esrsAt_inducedDischarge_eq {N L S D B V : Type*} [Fintype B] [Fintype V]
    [DecidableEq N] [DecidableEq B] {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (delta : V → ℝ) (pND : B → Fin T → ℝ)
    (n : N) (t : Fin T) :
    (∑ b ∈ M.esrsAt n, inducedDischarge M linkOf delta pND b t) =
      (∑ v ∈ vlInNode M linkOf n t, (M.esrParams (linkOf v).esr).roundTripEff * delta v) +
        ∑ b ∈ M.esrsAt n, pND b t := by
  simp only [inducedDischarge_def, Finset.sum_add_distrib]
  rw [sum_vlInNode_eq_sum_esrsAt M]

/-! ### Virtual Link Market Formulation `(3.19)` -/

/-- Primal allocation $(d, p, f, \theta, \delta, p^{nc}, p^{nd})$ of the virtual link electricity
market `(3.19)` (`main_v4.tex:363`). -/
@[ext]
structure VLAllocation (N L S D B V : Type*) (T : ℕ) extends BaseAllocation N L S D T where
  /-- Cleared virtual-link power shifts $\delta_v$. -/
  delta : V → ℝ
  /-- Cleared net-charging powers $p^{nc}_{b,t}$. -/
  pNC : B → Fin T → ℝ
  /-- Cleared net-discharging powers $p^{nd}_{b,t}$. -/
  pND : B → Fin T → ℝ

/-- Printed objective function `(3.19a)` (`main_v4.tex:363`) of the virtual link market. -/
@[expose] def vlMarketObj {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype V]
    {T : ℕ} (M : ESRMarket N L S D B T) (alphaDelta : V → ℝ)
    (x : VLAllocation N L S D B V T) : ℝ :=
  baseMarketObj M.toSpaceTimeMarket x.toBaseAllocation + ∑ v : V, alphaDelta v * x.delta v

theorem vlMarketObj_def {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype V]
    {T : ℕ} (M : ESRMarket N L S D B T) (alphaDelta : V → ℝ)
    (x : VLAllocation N L S D B V T) :
    vlMarketObj M alphaDelta x =
      baseMarketObj M.toSpaceTimeMarket x.toBaseAllocation + ∑ v : V, alphaDelta v * x.delta v :=
  rfl

/-- Full objective function from the Appendix proof of Theorem 3 (`main_v4.tex:649-653`)
including net-charging and net-discharging bid costs
$\sum_{t \in \mathcal{T}} (\alpha^{sc}_{b,t} p^{nc}_{b,t} + \alpha^{sd}_{b,t} p^{nd}_{b,t})$. -/
@[expose] def vlMarketObjFull {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [Fintype V] {T : ℕ} (M : ESRMarket N L S D B T) (alphaDelta : V → ℝ)
    (x : VLAllocation N L S D B V T) : ℝ :=
  vlMarketObj M alphaDelta x +
    ∑ t : Fin T, ((∑ b : B, M.alphaSC b t * x.pNC b t) + (∑ b : B, M.alphaSD b t * x.pND b t))

theorem vlMarketObjFull_def {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [Fintype V] {T : ℕ} (M : ESRMarket N L S D B T) (alphaDelta : V → ℝ)
    (x : VLAllocation N L S D B V T) :
    vlMarketObjFull M alphaDelta x =
      vlMarketObj M alphaDelta x +
        ∑ t : Fin T,
          ((∑ b : B, M.alphaSC b t * x.pNC b t) + (∑ b : B, M.alphaSD b t * x.pND b t)) := rfl

/-- `vlMarketObjFull` agrees with the printed `(3.19a)` objective `vlMarketObj` when net-charging
and net-discharging bid prices vanish. -/
theorem vlMarketObjFull_eq_vlMarketObj_of_alpha_zero {N L S D B V : Type*} [Fintype L]
    [Fintype S] [Fintype D] [Fintype B] [Fintype V] {T : ℕ} (M : ESRMarket N L S D B T)
    (alphaDelta : V → ℝ) (x : VLAllocation N L S D B V T)
    (hSC : ∀ b t, M.alphaSC b t = 0) (hSD : ∀ b t, M.alphaSD b t = 0) :
    vlMarketObjFull M alphaDelta x = vlMarketObj M alphaDelta x := by
  rw [vlMarketObjFull_def M alphaDelta x]; simp [hSC, hSD]

/-- `vlMarketObjFull` agrees with the printed `(3.19a)` objective `vlMarketObj` when net-charging
and net-discharging variables vanish. -/
theorem vlMarketObjFull_eq_vlMarketObj_of_net_zero {N L S D B V : Type*} [Fintype L]
    [Fintype S] [Fintype D] [Fintype B] [Fintype V] {T : ℕ} (M : ESRMarket N L S D B T)
    (alphaDelta : V → ℝ) (x : VLAllocation N L S D B V T)
    (hpNC : ∀ b t, x.pNC b t = 0) (hpND : ∀ b t, x.pND b t = 0) :
    vlMarketObjFull M alphaDelta x = vlMarketObj M alphaDelta x := by
  rw [vlMarketObjFull_def M alphaDelta x]; simp [hpNC, hpND]

/-- Feasibility of a primal allocation in the virtual link market `(3.19b)`--`(3.19h)`
(`main_v4.tex:364-372`), with explicit non-negativity of $p^{nc}, p^{nd}$ (`main_v4.tex:338`,
`(3.19g)`). -/
structure IsFeasibleVLMarket {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (x : VLAllocation N L S D B V T) : Prop where
  nodal_balance : ∀ n t,
    (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
        (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
        (∑ v ∈ vlInNode M linkOf n t, (M.esrParams (linkOf v).esr).roundTripEff * x.delta v) +
        (∑ b ∈ M.esrsAt n, x.pND b t) =
      (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
        (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
        (∑ v ∈ vlOutNode M linkOf n t, x.delta v) +
        (∑ b ∈ M.esrsAt n, x.pNC b t)
  dc_flow : M.toSpaceTimeMarket.SatisfiesDCFlow x.f x.theta
  vl_soc_lb : ∀ b t,
    (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t,
        ((∑ v ∈ vlOutESR linkOf b t', x.delta v) - (∑ v ∈ vlInESR linkOf b t', x.delta v))) ≥
      (M.esrParams b).deltaSLb t + (1 / (M.esrParams b).etaD) * (∑ t' ∈ prefixTimes t, x.pND b t')
  vl_soc_ub : ∀ b t,
    (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t,
        ((∑ v ∈ vlOutESR linkOf b t', x.delta v) -
          (∑ v ∈ vlInESR linkOf b t', (M.esrParams b).roundTripEff * x.delta v))) ≤
      (M.esrParams b).deltaSUb - (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, x.pNC b t')
  vl_power_cap : ∀ b t,
    x.pNC b t + x.pND b t + (∑ v ∈ vlOutESR linkOf b t, x.delta v) +
        (∑ v ∈ vlInESR linkOf b t, (M.esrParams b).roundTripEff * x.delta v) ≤
      (M.esrParams b).pMax
  delta_nonneg : ∀ v, 0 ≤ x.delta v
  pNC_nonneg : ∀ b t, 0 ≤ x.pNC b t
  pND_nonneg : ∀ b t, 0 ≤ x.pND b t
  grid_cap : M.toSpaceTimeMarket.InGridCap x.d x.p x.theta

/-- Refined feasibility of a virtual link market allocation where `(3.19e)` carries the exact
robust net-charge coefficient $\frac{\eta^c_b}{\eta^d_b}$ on $\sum_{t'=1}^t p^{nc}_{b,t'}$
matching `(3.15e)` under `(3.17)`. -/
structure IsFeasibleVLMarketRobust {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (x : VLAllocation N L S D B V T) : Prop where
  nodal_balance : ∀ n t,
    (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
        (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
        (∑ v ∈ vlInNode M linkOf n t, (M.esrParams (linkOf v).esr).roundTripEff * x.delta v) +
        (∑ b ∈ M.esrsAt n, x.pND b t) =
      (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
        (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
        (∑ v ∈ vlOutNode M linkOf n t, x.delta v) +
        (∑ b ∈ M.esrsAt n, x.pNC b t)
  dc_flow : M.toSpaceTimeMarket.SatisfiesDCFlow x.f x.theta
  vl_soc_lb : ∀ b t,
    (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t,
        ((∑ v ∈ vlOutESR linkOf b t', x.delta v) - (∑ v ∈ vlInESR linkOf b t', x.delta v))) ≥
      (M.esrParams b).deltaSLb t + (1 / (M.esrParams b).etaD) * (∑ t' ∈ prefixTimes t, x.pND b t')
  vl_soc_ub_robust : ∀ b t,
    (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t,
        ((∑ v ∈ vlOutESR linkOf b t', x.delta v) -
          (∑ v ∈ vlInESR linkOf b t', (M.esrParams b).roundTripEff * x.delta v))) ≤
      (M.esrParams b).deltaSUb -
        (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t, x.pNC b t')
  vl_power_cap : ∀ b t,
    x.pNC b t + x.pND b t + (∑ v ∈ vlOutESR linkOf b t, x.delta v) +
        (∑ v ∈ vlInESR linkOf b t, (M.esrParams b).roundTripEff * x.delta v) ≤
      (M.esrParams b).pMax
  delta_nonneg : ∀ v, 0 ≤ x.delta v
  pNC_nonneg : ∀ b t, 0 ≤ x.pNC b t
  pND_nonneg : ∀ b t, 0 ≤ x.pND b t
  grid_cap : M.toSpaceTimeMarket.InGridCap x.d x.p x.theta

/-- Every `IsFeasibleVLMarketRobust` allocation satisfies the printed `IsFeasibleVLMarket`
constraints whenever ESR parameters are well-posed (since $\eta^c_b \le \eta^c_b / \eta^d_b$). -/
theorem IsFeasibleVLMarketRobust.to_isFeasibleVLMarket {N L S D B V : Type*} [Fintype L]
    [Fintype S] [Fintype D] [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    {M : ESRMarket N L S D B T} {linkOf : V → VirtualLink B T}
    {x : VLAllocation N L S D B V T} (hP : ∀ b, (M.esrParams b).WellPosed)
    (hx : IsFeasibleVLMarketRobust M linkOf x) :
    IsFeasibleVLMarket M linkOf x where
  nodal_balance := hx.nodal_balance
  dc_flow := hx.dc_flow
  vl_soc_lb := hx.vl_soc_lb
  vl_soc_ub b t := by
    have hub := hx.vl_soc_ub_robust b t
    have hsum : 0 ≤ ∑ t' ∈ prefixTimes t, x.pNC b t' :=
      Finset.sum_nonneg fun t' _ ↦ hx.pNC_nonneg b t'
    have heta : (M.esrParams b).etaC ≤ (M.esrParams b).netChargeEff := by
      rw [ESRParams.netChargeEff_def, div_eq_mul_inv]
      have h1 : 1 ≤ ((M.esrParams b).etaD)⁻¹ :=
        one_le_inv₀ (hP b).etaD_pos |>.mpr (hP b).etaD_le_one
      nlinarith [(hP b).etaC_nonneg]
    have hmul : (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, x.pNC b t') ≤
        (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t, x.pNC b t') :=
      mul_le_mul_of_nonneg_right heta hsum
    linarith
  vl_power_cap := hx.vl_power_cap
  delta_nonneg := hx.delta_nonneg
  pNC_nonneg := hx.pNC_nonneg
  pND_nonneg := hx.pND_nonneg
  grid_cap := hx.grid_cap

/-- Primal optimality for the virtual link market `(3.19)` with objective `vlMarketObjFull`. -/
@[expose] def IsOptimalVLMarketRobust {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (alphaDelta : V → ℝ) (x : VLAllocation N L S D B V T) : Prop :=
  IsFeasibleVLMarketRobust M linkOf x ∧
    ∀ x', IsFeasibleVLMarketRobust M linkOf x' →
      vlMarketObjFull M alphaDelta x ≤ vlMarketObjFull M alphaDelta x'

/-! ### Theorem 3: Equivalence Between `(3.19)` and `(3.15)` -/

/-- Equivalent virtual-link bid price
$\alpha^\delta_v := \alpha^{sc}_{b(v), t_c(v)} + \eta_{b(v)} \alpha^{sd}_{b(v), t_d(v)}$
from Theorem 3 (`main_v4.tex:377`). -/
@[expose] def inducedAlphaDelta {N L S D B V : Type*} {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (v : V) : ℝ :=
  M.alphaSC (linkOf v).esr (linkOf v).tCharge +
    (M.esrParams (linkOf v).esr).roundTripEff * M.alphaSD (linkOf v).esr (linkOf v).tDischarge

theorem inducedAlphaDelta_def {N L S D B V : Type*} {T : ℕ} (M : ESRMarket N L S D B T)
    (linkOf : V → VirtualLink B T) (v : V) :
    inducedAlphaDelta M linkOf v =
      M.alphaSC (linkOf v).esr (linkOf v).tCharge +
        (M.esrParams (linkOf v).esr).roundTripEff *
          M.alphaSD (linkOf v).esr (linkOf v).tDischarge := rfl

/-- ESR allocation induced from a virtual link allocation via `(3.17)`. -/
@[expose] def toESRAllocation {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (x : VLAllocation N L S D B V T) : ESRAllocation N L S D B T where
  toBaseAllocation := x.toBaseAllocation
  pC := inducedCharge M linkOf x.delta x.pNC
  pD := inducedDischarge M linkOf x.delta x.pND

/-- Objective correspondence from the Appendix proof of Theorem 3 (`main_v4.tex:649-653`):
under `inducedAlphaDelta`, `esrMarketObj` of the induced ESR allocation equals `vlMarketObjFull`. -/
theorem esrMarketObj_induced_eq_vlMarketObjFull {N L S D B V : Type*} [Fintype L]
    [Fintype S] [Fintype D] [Fintype B] [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (x : VLAllocation N L S D B V T) :
    esrMarketObj M (toESRAllocation M linkOf x) =
      vlMarketObjFull M (inducedAlphaDelta M linkOf) x := by
  have hSC :
      (∑ t : Fin T, ∑ b : B, M.alphaSC b t * inducedCharge M linkOf x.delta x.pNC b t) =
        (∑ v : V, M.alphaSC (linkOf v).esr (linkOf v).tCharge * x.delta v) +
          ∑ t : Fin T, ∑ b : B, M.alphaSC b t * x.pNC b t := by
    simp only [inducedCharge_def, mul_add, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_comm, sum_univ_vl_eq_sum_vlOutESR linkOf
      (fun v ↦ M.alphaSC (linkOf v).esr (linkOf v).tCharge * x.delta v)]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases (mem_vlOutESR_iff linkOf b t v).mp hv with ⟨htc, hesr⟩; rw [htc, hesr]
  have hSD :
      (∑ t : Fin T, ∑ b : B, M.alphaSD b t * inducedDischarge M linkOf x.delta x.pND b t) =
        (∑ v : V,
          (M.esrParams (linkOf v).esr).roundTripEff *
            M.alphaSD (linkOf v).esr (linkOf v).tDischarge * x.delta v) +
          ∑ t : Fin T, ∑ b : B, M.alphaSD b t * x.pND b t := by
    simp only [inducedDischarge_def, mul_add, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_comm, sum_univ_vl_eq_sum_vlInESR linkOf
      (fun v ↦ (M.esrParams (linkOf v).esr).roundTripEff *
        M.alphaSD (linkOf v).esr (linkOf v).tDischarge * x.delta v)]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases (mem_vlInESR_iff linkOf b t v).mp hv with ⟨htd, hesr⟩; rw [htd, hesr]; ring
  rw [esrMarketObj_def, vlMarketObjFull_def, vlMarketObj_def, toESRAllocation]
  simp only [Finset.sum_add_distrib, inducedAlphaDelta_def, add_mul]; rw [hSC, hSD]; ring

/-- Forward direction of Theorem 3 (`VL → Robust`): every feasible allocation of the robust
virtual link market induces a feasible allocation of `(3.15)` via `(3.17)`. -/
theorem IsFeasibleVLMarketRobust.to_isFeasibleRobustESR {N L S D B V : Type*} [Fintype L]
    [Fintype S] [Fintype D] [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    {M : ESRMarket N L S D B T} {linkOf : V → VirtualLink B T}
    {x : VLAllocation N L S D B V T} (hP : ∀ b, (M.esrParams b).WellPosed)
    (hx : IsFeasibleVLMarketRobust M linkOf x) :
    IsFeasibleRobustESR M (toESRAllocation M linkOf x) where
  nodal_balance n t := by
    dsimp only [toESRAllocation]
    rw [sum_esrsAt_inducedDischarge_eq, sum_esrsAt_inducedCharge_eq]
    have hbal := hx.nodal_balance n t; linarith
  dc_flow := hx.dc_flow
  energy_lower b t := by
    dsimp only [toESRAllocation]; rw [netSOCChange_def]
    simp only [inducedCharge_def, inducedDischarge_eq_roundTripEff_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlb := hx.vl_soc_lb b t
    have hEtaD : (M.esrParams b).etaD ≠ 0 := (hP b).etaD_ne_zero
    have hmulNC : 0 ≤ (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, x.pNC b t') :=
      mul_nonneg (hP b).etaC_nonneg (Finset.sum_nonneg fun t' _ ↦ hx.pNC_nonneg b t')
    have hcoeff : (1 / (M.esrParams b).etaD) * (M.esrParams b).roundTripEff =
        (M.esrParams b).etaC := by rw [ESRParams.roundTripEff_def]; field_simp [hEtaD]
    have hlin : (M.esrParams b).etaC *
        (∑ t' ∈ prefixTimes t,
          ((∑ v ∈ vlOutESR linkOf b t', x.delta v) - (∑ v ∈ vlInESR linkOf b t', x.delta v))) =
        (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, ∑ v ∈ vlOutESR linkOf b t', x.delta v) -
          (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, ∑ v ∈ vlInESR linkOf b t', x.delta v) := by
      rw [Finset.sum_sub_distrib, mul_sub]
    have h1 : (1 / (M.esrParams b).etaD) *
        ((M.esrParams b).roundTripEff *
          (∑ t' ∈ prefixTimes t, ∑ v ∈ vlInESR linkOf b t', x.delta v) +
          ∑ t' ∈ prefixTimes t, x.pND b t') =
        (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, ∑ v ∈ vlInESR linkOf b t', x.delta v) +
          (1 / (M.esrParams b).etaD) * (∑ t' ∈ prefixTimes t, x.pND b t') := by
      rw [mul_add, ← mul_assoc, hcoeff]
    linarith
  energy_upper_robust b t := by
    dsimp only [toESRAllocation]; have hub := hx.vl_soc_ub_robust b t
    have hnet : 0 ≤ (M.esrParams b).netChargeEff :=
      div_nonneg (hP b).etaC_nonneg (hP b).etaD_nonneg
    have hmulND : 0 ≤ (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t, x.pND b t') :=
      mul_nonneg hnet (Finset.sum_nonneg fun t' _ ↦ hx.pND_nonneg b t')
    have hsum :
        (∑ t' ∈ prefixTimes t, (inducedCharge M linkOf x.delta x.pNC b t' -
          inducedDischarge M linkOf x.delta x.pND b t')) =
        (∑ t' ∈ prefixTimes t,
          ((∑ v ∈ vlOutESR linkOf b t', x.delta v) -
            (∑ v ∈ vlInESR linkOf b t', (M.esrParams b).roundTripEff * x.delta v))) +
          (∑ t' ∈ prefixTimes t, x.pNC b t') - (∑ t' ∈ prefixTimes t, x.pND b t') := by
      simp only [inducedCharge_def, inducedDischarge_eq_roundTripEff_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hsum]; nlinarith
  power_cap b t := by
    dsimp only [toESRAllocation]; rw [inducedCharge_def, inducedDischarge_eq_roundTripEff_mul,
      Finset.mul_sum]; have hcap := hx.vl_power_cap b t; linarith
  pC_nonneg b t := by
    dsimp only [toESRAllocation]; rw [inducedCharge_def]
    exact add_nonneg (Finset.sum_nonneg fun v _ ↦ hx.delta_nonneg v) (hx.pNC_nonneg b t)
  pD_nonneg b t := by
    dsimp only [toESRAllocation]; rw [inducedDischarge_def]
    exact add_nonneg
      (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hP _).roundTripEff_nonneg (hx.delta_nonneg v))
      (hx.pND_nonneg b t)
  grid_cap := hx.grid_cap

/-- Forward direction for the printed `IsFeasibleVLMarket` when either $\eta^d_b = 1$ or
$p^{nc}_{b,t} = 0$. -/
theorem IsFeasibleVLMarket.to_isFeasibleRobustESR {N L S D B V : Type*} [Fintype L]
    [Fintype S] [Fintype D] [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    {M : ESRMarket N L S D B T} {linkOf : V → VirtualLink B T}
    {x : VLAllocation N L S D B V T} (hP : ∀ b, (M.esrParams b).WellPosed)
    (hx : IsFeasibleVLMarket M linkOf x)
    (hD1 : ∀ b t, (M.esrParams b).etaD = 1 ∨ x.pNC b t = 0) :
    IsFeasibleRobustESR M (toESRAllocation M linkOf x) := by
  refine IsFeasibleVLMarketRobust.to_isFeasibleRobustESR hP ?_
  refine ⟨hx.nodal_balance, hx.dc_flow, hx.vl_soc_lb, fun b t ↦ ?_, hx.vl_power_cap,
    hx.delta_nonneg, hx.pNC_nonneg, hx.pND_nonneg, hx.grid_cap⟩
  have hub := hx.vl_soc_ub b t
  have heq : (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t, x.pNC b t') =
      (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, x.pNC b t') := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rcases hD1 b t' with h1 | h0
    · simp [ESRParams.netChargeEff_def, h1]
    · simp [h0]
  linarith

/-! ### Backward Construction Helpers (`Robust → VL`) -/

private def suffixSum {T : ℕ} (p : Fin T → ℝ) (t : Fin T) : ℝ :=
  ∑ t' ∈ Finset.univ.filter (fun s : Fin T ↦ t < s), p t'

private lemma suffixSum_zero {m : ℕ} (p : Fin (m + 1) → ℝ) :
    suffixSum p 0 = ∑ k : Fin m, p k.succ := by
  unfold suffixSum
  refine (Finset.sum_bij (fun (k : Fin m) _ ↦ k.succ) (fun _ _ ↦ by simp)
    (fun _ _ _ _ (h : Fin.succ _ = Fin.succ _) ↦ Fin.succ_inj.mp h) ?_ (fun _ _ ↦ rfl)).symm
  intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rcases s with ⟨_ | k, hk⟩
  · exact False.elim (Nat.lt_irrefl 0 hs)
  · exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, Finset.mem_univ _, rfl⟩

private lemma suffixSum_succ {m : ℕ} (p : Fin (m + 1) → ℝ) (k : Fin m) :
    suffixSum p k.succ = suffixSum (fun j : Fin m ↦ p j.succ) k := by
  unfold suffixSum
  refine (Finset.sum_bij (fun (j : Fin m) _ ↦ j.succ)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Fin.succ_lt_succ_iff.mpr hj)
    (fun _ _ _ _ (h : Fin.succ _ = Fin.succ _) ↦ Fin.succ_inj.mp h) ?_ (fun _ _ ↦ rfl)).symm
  intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rcases s with ⟨_ | r, hr⟩
  · exact False.elim (Nat.not_lt_zero _ hs)
  · refine ⟨⟨r, Nat.lt_of_succ_lt_succ hr⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_of_succ_lt_succ hs

private lemma sum_prefixTimes_succ_fin {m : ℕ} (p : Fin (m + 1) → ℝ) (k : Fin m) :
    (∑ t' ∈ prefixTimes k.succ, p t') = p 0 + ∑ j ∈ prefixTimes k, p j.succ := by
  have hsub : prefixTimes k.succ =
      insert 0 ((prefixTimes k).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
    ext t'
    simp only [mem_prefixTimes_iff, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rcases t' with ⟨_ | r, hr⟩
    · simp
    · refine ⟨fun h ↦ Or.inr ⟨⟨r, Nat.lt_of_succ_lt_succ hr⟩, Fin.succ_le_succ_iff.mp h, rfl⟩, ?_⟩
      rintro (h0 | ⟨a, ha, hEq⟩)
      · exact False.elim (Nat.succ_ne_zero r (congrArg Fin.val h0))
      · have ha' : a = ⟨r, Nat.lt_of_succ_lt_succ hr⟩ :=
          Fin.ext (Nat.succ.inj (congrArg Fin.val hEq))
        subst ha'; exact Fin.succ_le_succ_iff.mpr ha
  have h0 : (0 : Fin (m + 1)) ∉ (prefixTimes k).map ⟨Fin.succ, Fin.succ_injective m⟩ := by simp
  rw [hsub, Finset.sum_insert h0, Finset.sum_map]; rfl

private lemma sum_prefixTimes_add_suffixSum {T : ℕ} (p : Fin T → ℝ) (t : Fin T) :
    (∑ t' ∈ prefixTimes t, p t') + suffixSum p t = ∑ s : Fin T, p s := by
  unfold suffixSum
  have hunion : prefixTimes t ∪ Finset.univ.filter (fun s : Fin T ↦ t < s) = Finset.univ := by
    ext s; simp only [Finset.mem_union, mem_prefixTimes_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; exact le_or_gt s t
  have hdisj : Disjoint (prefixTimes t) (Finset.univ.filter (fun s : Fin T ↦ t < s)) :=
    Finset.disjoint_left.mpr fun _ hs h2 ↦
      not_lt_of_ge (mem_prefixTimes_iff.mp hs) (Finset.mem_filter.mp h2).2
  rw [← Finset.sum_union hdisj, hunion]

private noncomputable def tailSplit {T : ℕ} (p : Fin T → ℝ) (R : ℝ) (t : Fin T) : ℝ :=
  min (p t) (max 0 (R - suffixSum p t))

private lemma tailSplit_bounds {T : ℕ} (p : Fin T → ℝ) (hp : ∀ t, 0 ≤ p t) (R : ℝ) (t : Fin T) :
    0 ≤ tailSplit p R t ∧ tailSplit p R t ≤ p t :=
  ⟨le_min (hp t) (le_max_left 0 _), min_le_left _ _⟩

private lemma tailSplit_sum_and_prefix :
    ∀ {T : ℕ} (p : Fin T → ℝ), (∀ t, 0 ≤ p t) → ∀ (R : ℝ),
      0 ≤ R → R ≤ (∑ t : Fin T, p t) →
      (∑ t : Fin T, tailSplit p R t) = R ∧
        ∀ t : Fin T, (∑ t' ∈ prefixTimes t, tailSplit p R t') = max 0 (R - suffixSum p t)
  | 0, _, _, R, hR0, hRSum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hRSum ⊢
    exact ⟨by linarith, fun t ↦ Fin.elim0 t⟩
  | m + 1, p, hp, R, hR0, hRSum => by
    have hsum_split : (∑ t : Fin (m + 1), p t) = p 0 + ∑ j : Fin m, p j.succ :=
      Fin.sum_univ_succ p
    set STail : ℝ := ∑ j : Fin m, p j.succ
    have h0_eq : tailSplit p R 0 = min (p 0) (max 0 (R - STail)) := by
      simp [tailSplit, suffixSum_zero, STail]
    have hsucc_eq : ∀ j : Fin m, tailSplit p R j.succ = tailSplit (fun k ↦ p k.succ) R j :=
      fun j ↦ by simp [tailSplit, suffixSum_succ]
    have hp0_eq : prefixTimes (0 : Fin (m + 1)) = {0} := by
      ext s; simp only [mem_prefixTimes_iff, Finset.mem_singleton]; exact Fin.le_zero_iff
    by_cases hR_le : R ≤ STail
    · obtain ⟨ihSum, ihPref⟩ := tailSplit_sum_and_prefix (fun j : Fin m ↦ p j.succ)
        (fun j ↦ hp j.succ) R hR0 hR_le
      have h0_zero : tailSplit p R 0 = 0 := by
        rw [h0_eq, max_eq_left (sub_nonpos.mpr hR_le)]; exact min_eq_right (hp 0)
      refine ⟨by rw [Fin.sum_univ_succ, h0_zero, zero_add]; simp only [hsucc_eq]; exact ihSum,
        fun t ↦ ?_⟩
      rcases t with ⟨_ | k, hk⟩
      · have h0_is : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0_is, hp0_eq, Finset.sum_singleton, h0_zero, suffixSum_zero]
        exact (max_eq_left (sub_nonpos.mpr hR_le)).symm
      · have hk' : k < m := Nat.lt_of_succ_lt_succ hk
        have hsucc_is : (⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, hk'⟩ : Fin m).succ := rfl
        rw [hsucc_is, sum_prefixTimes_succ_fin, h0_zero, zero_add]
        simp only [hsucc_eq, suffixSum_succ]; exact ihPref ⟨k, hk'⟩
    · push Not at hR_le
      have h0_val : tailSplit p R 0 = R - STail := by
        rw [h0_eq, max_eq_right (by linarith)]; exact min_eq_right (by linarith)
      have hsucc_val : ∀ j : Fin m, tailSplit p R j.succ = p j.succ := by
        intro j; rw [hsucc_eq]; unfold tailSplit
        have hpart := sum_prefixTimes_add_suffixSum (fun k : Fin m ↦ p k.succ) j
        have hle_sum : p j.succ ≤ ∑ k ∈ prefixTimes j, p k.succ :=
          Finset.single_le_sum (fun k _ ↦ hp k.succ) (mem_prefixTimes_iff.mpr le_rfl)
        have hST : ∑ k : Fin m, p k.succ = STail := rfl
        have hge : p j.succ ≤ R - suffixSum (fun k : Fin m ↦ p k.succ) j := by linarith
        rw [max_eq_right ((hp j.succ).trans hge)]; exact min_eq_left hge
      refine ⟨by rw [Fin.sum_univ_succ, h0_val]; simp only [hsucc_val]; ring, fun t ↦ ?_⟩
      rcases t with ⟨_ | k, hk⟩
      · have h0_is : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0_is, hp0_eq, Finset.sum_singleton, h0_val, suffixSum_zero]
        exact (max_eq_right (by linarith)).symm
      · have hk' : k < m := Nat.lt_of_succ_lt_succ hk
        have hsucc_is : (⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, hk'⟩ : Fin m).succ := rfl
        rw [hsucc_is, sum_prefixTimes_succ_fin, h0_val]
        simp only [hsucc_val, suffixSum_succ]
        have hpart := sum_prefixTimes_add_suffixSum (fun r : Fin m ↦ p r.succ) ⟨k, hk'⟩
        have hST : ∑ r : Fin m, p r.succ = STail := rfl
        have hnn : 0 ≤ ∑ r ∈ prefixTimes ⟨k, hk'⟩, p r.succ :=
          Finset.sum_nonneg fun r _ ↦ hp r.succ
        rw [max_eq_right (by linarith)]; linarith

private noncomputable def bipartiteCoupling {T : ℕ} (u w : Fin T → ℝ) (tc td : Fin T) : ℝ :=
  let S := ∑ t : Fin T, w t; if 0 < S then (u tc * w td) / S else 0

private lemma bipartiteCoupling_nonneg {T : ℕ} {u w : Fin T → ℝ}
    (hu : ∀ t, 0 ≤ u t) (hw : ∀ t, 0 ≤ w t) (tc td : Fin T) :
    0 ≤ bipartiteCoupling u w tc td := by
  unfold bipartiteCoupling; dsimp only
  split_ifs with hS
  · exact div_nonneg (mul_nonneg (hu tc) (hw td)) hS.le
  · exact le_rfl

private lemma bipartiteCoupling_diag {T : ℕ} {u w : Fin T → ℝ}
    (hcompl : ∀ t, u t * w t = 0) (t : Fin T) : bipartiteCoupling u w t t = 0 := by
  unfold bipartiteCoupling; dsimp only; split_ifs <;> simp [hcompl t]

private lemma sum_bipartiteCoupling_right {T : ℕ} {u w : Fin T → ℝ}
    (hu : ∀ t, 0 ≤ u t) (hw : ∀ t, 0 ≤ w t)
    (hbal : (∑ t : Fin T, u t) = ∑ t : Fin T, w t) (tc : Fin T) :
    (∑ td : Fin T, bipartiteCoupling u w tc td) = u tc := by
  unfold bipartiteCoupling; dsimp only; set S : ℝ := ∑ t : Fin T, w t
  split_ifs with hS
  · simp only [← Finset.sum_div, ← Finset.mul_sum]
    have hST : ∑ td : Fin T, w td = S := rfl
    rw [hST]; field_simp [hS.ne']
  · push Not at hS
    have hS0 : S = 0 := le_antisymm hS (Finset.sum_nonneg fun t _ ↦ hw t)
    have hutc : u tc = 0 := Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hu t) |>.mp
      (hbal.trans hS0) tc (Finset.mem_univ tc)
    simp [hutc]

private lemma sum_bipartiteCoupling_left {T : ℕ} {u w : Fin T → ℝ} (td : Fin T) :
    (∑ tc : Fin T, bipartiteCoupling u w tc td) =
      if 0 < ∑ t : Fin T, w t then ((∑ tc : Fin T, u tc) * w td) / (∑ t : Fin T, w t) else 0 := by
  unfold bipartiteCoupling; dsimp only
  split_ifs <;> simp [← Finset.sum_div, ← Finset.sum_mul]

private noncomputable def liftFlowToVL {B V : Type*} [DecidableEq V] {T : ℕ}
    {linkOf : V → VirtualLink B T} (hComp : IsCompleteVirtualLinks linkOf)
    (f : B → Fin T → Fin T → ℝ) (v : V) : ℝ :=
  let l := linkOf v
  if v = Classical.choose (hComp l.esr l.tCharge l.tDischarge l.distinct_times) then
    f l.esr l.tCharge l.tDischarge
  else 0

private lemma liftFlowToVL_nonneg {B V : Type*} [DecidableEq V] {T : ℕ}
    {linkOf : V → VirtualLink B T} (hComp : IsCompleteVirtualLinks linkOf)
    {f : B → Fin T → Fin T → ℝ} (hf : ∀ b tc td, 0 ≤ f b tc td) (v : V) :
    0 ≤ liftFlowToVL hComp f v := by
  unfold liftFlowToVL; dsimp only; split_ifs <;> [exact hf _ _ _; exact le_rfl]

private lemma sum_filter_liftFlowToVL {B V : Type*} [Fintype V] [DecidableEq V] [DecidableEq B]
    {T : ℕ} {linkOf : V → VirtualLink B T} (hComp : IsCompleteVirtualLinks linkOf)
    (f : B → Fin T → Fin T → ℝ) (b : B) (tc td : Fin T) (hne : tc ≠ td) :
    (∑ v ∈ Finset.univ.filter (fun v : V ↦
        (linkOf v).esr = b ∧ (linkOf v).tCharge = tc ∧ (linkOf v).tDischarge = td),
      liftFlowToVL hComp f v) = f b tc td := by
  set v₀ : V := Classical.choose (hComp b tc td hne)
  have hv₀_spec : linkOf v₀ = ⟨b, tc, td, hne⟩ := Classical.choose_spec (hComp b tc td hne)
  rw [Finset.sum_eq_single v₀]
  · unfold liftFlowToVL; dsimp only
    have hl_esr : (linkOf v₀).esr = b := by rw [hv₀_spec]
    have hl_tc : (linkOf v₀).tCharge = tc := by rw [hv₀_spec]
    have hl_td : (linkOf v₀).tDischarge = td := by rw [hv₀_spec]
    have hchoose : Classical.choose (hComp (linkOf v₀).esr (linkOf v₀).tCharge
        (linkOf v₀).tDischarge (linkOf v₀).distinct_times) = v₀ := by
      simp only [hl_esr, hl_tc, hl_td]; rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hchoose.symm)), hl_esr, hl_tc, hl_td]
  · intro v hv hvne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    unfold liftFlowToVL; dsimp only; split_ifs with hch
    · exfalso; apply hvne; rcases hv with ⟨h1, h2, h3⟩; rw [hch]; simp only [h1, h2, h3]; rfl
    · rfl
  · intro hnot; exact False.elim (hnot (by simp [hv₀_spec]))

private lemma sum_vlOutESR_liftFlowToVL {B V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq B] {T : ℕ} {linkOf : V → VirtualLink B T}
    (hComp : IsCompleteVirtualLinks linkOf) {f : B → Fin T → Fin T → ℝ}
    (hdiag : ∀ b t, f b t t = 0) (b : B) (tc : Fin T) :
    (∑ v ∈ vlOutESR linkOf b tc, liftFlowToVL hComp f v) = ∑ td : Fin T, f b tc td := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ (linkOf v).tDischarge)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun td _ ↦ ?_
  by_cases htc_td : tc = td
  · subst htc_td; rw [hdiag b tc]; refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_filter, mem_vlOutESR_iff] at hv
    exact False.elim ((linkOf v).distinct_times (hv.1.1.trans hv.2.symm))
  · rw [← sum_filter_liftFlowToVL hComp f b tc td htc_td]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vlOutESR_iff]; tauto

private lemma sum_vlInESR_liftFlowToVL {B V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq B] {T : ℕ} {linkOf : V → VirtualLink B T}
    (hComp : IsCompleteVirtualLinks linkOf) {f : B → Fin T → Fin T → ℝ}
    (hdiag : ∀ b t, f b t t = 0) (b : B) (td : Fin T) :
    (∑ v ∈ vlInESR linkOf b td, liftFlowToVL hComp f v) = ∑ tc : Fin T, f b tc td := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ (linkOf v).tCharge)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun tc _ ↦ ?_
  by_cases htc_td : tc = td
  · subst htc_td; rw [hdiag b tc]; refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_filter, mem_vlInESR_iff] at hv
    exact False.elim ((linkOf v).distinct_times (hv.2.trans hv.1.1.symm))
  · rw [← sum_filter_liftFlowToVL hComp f b tc td htc_td]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vlInESR_iff]; tauto

/-! ### Backward Map (`Robust → VL`) and Full Theorem 3 -/

/-- Backward direction of Theorem 3 (`Robust → VL`, `main_v4.tex:633-655`): given a complete
virtual link family and positive ESR efficiencies, any feasible allocation `y` of `(3.15)`
satisfying charge/discharge complementarity $p^c_{b,t} p^d_{b,t} = 0$ lifts to a feasible
allocation `x` of `(3.19)` (`IsFeasibleVLMarketRobust`, hence also `IsFeasibleVLMarket`) with the
exact same base allocation, induced charging/discharging powers, and objective value. -/
theorem exists_isFeasibleVLMarket_of_isFeasibleRobustESR {N L S D B V : Type*} [Fintype L]
    [Fintype S] [Fintype D] [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    {M : ESRMarket N L S D B T} {linkOf : V → VirtualLink B T}
    (hP : ∀ b, (M.esrParams b).WellPosed) (hEtaC : ∀ b, 0 < (M.esrParams b).etaC)
    (hComp : IsCompleteVirtualLinks linkOf) {y : ESRAllocation N L S D B T}
    (hy : IsFeasibleRobustESR M y) (hcompl : ∀ b t, y.pC b t * y.pD b t = 0) :
    ∃ x : VLAllocation N L S D B V T,
      IsFeasibleVLMarketRobust M linkOf x ∧
      IsFeasibleVLMarket M linkOf x ∧
      x.toBaseAllocation = y.toBaseAllocation ∧
      inducedCharge M linkOf x.delta x.pNC = y.pC ∧
      inducedDischarge M linkOf x.delta x.pND = y.pD ∧
      vlMarketObjFull M (inducedAlphaDelta M linkOf) x = esrMarketObj M y := by
  classical
  let deltaTot : B → ℝ := fun b ↦
    (M.esrParams b).etaC * (∑ t : Fin T, y.pC b t) -
      (1 / (M.esrParams b).etaD) * (∑ t : Fin T, y.pD b t)
  have hdeltaTot_nonneg : ∀ b, 0 ≤ deltaTot b := fun b ↦ by
    cases T with
    | zero => simp [deltaTot]
    | succ m =>
      have hlb := hy.energy_lower b (Fin.last m)
      have hlast : (Fin.last m).1 + 1 = m + 1 := rfl
      rw [ESRParams.deltaSLb_last _ _ hlast, netSOCChange_def, prefixTimes_last _ hlast] at hlb
      exact hlb
  have hR_le_SC : ∀ b, deltaTot b / (M.esrParams b).etaC ≤ ∑ t : Fin T, y.pC b t := fun b ↦ by
    rw [div_le_iff₀ (hEtaC b)]
    have hD_nn : 0 ≤ (1 / (M.esrParams b).etaD) * (∑ t : Fin T, y.pD b t) :=
      mul_nonneg (one_div_nonneg.mpr (hP b).etaD_nonneg)
        (Finset.sum_nonneg fun t _ ↦ hy.pD_nonneg b t)
    dsimp only [deltaTot]; linarith [mul_comm (∑ t : Fin T, y.pC b t) (M.esrParams b).etaC]
  let pNC : B → Fin T → ℝ := fun b t ↦ tailSplit (y.pC b) (deltaTot b / (M.esrParams b).etaC) t
  let pND : B → Fin T → ℝ := fun _ _ ↦ 0
  have hpNC_split : ∀ b,
      (∑ t : Fin T, pNC b t) = deltaTot b / (M.esrParams b).etaC ∧
        ∀ t : Fin T, (∑ t' ∈ prefixTimes t, pNC b t') =
          max 0 (deltaTot b / (M.esrParams b).etaC - suffixSum (y.pC b) t) :=
    fun b ↦ tailSplit_sum_and_prefix (y.pC b) (hy.pC_nonneg b)
      (deltaTot b / (M.esrParams b).etaC)
      (div_nonneg (hdeltaTot_nonneg b) (hEtaC b).le) (hR_le_SC b)
  let a : B → Fin T → ℝ := fun b t ↦ y.pC b t - pNC b t
  let u : B → Fin T → ℝ := fun b t ↦ (M.esrParams b).roundTripEff * a b t
  have ha_nonneg : ∀ b t, 0 ≤ a b t := fun b t ↦
    sub_nonneg.mpr (tailSplit_bounds (y.pC b) (hy.pC_nonneg b) _ t).2
  have hu_nonneg : ∀ b t, 0 ≤ u b t := fun b t ↦
    mul_nonneg (hP b).roundTripEff_nonneg (ha_nonneg b t)
  have hu_compl : ∀ b t, u b t * y.pD b t = 0 := fun b t ↦ by
    have ha_le : a b t ≤ y.pC b t :=
      sub_le_self _ (tailSplit_bounds (y.pC b) (hy.pC_nonneg b) _ t).1
    have hmul_le : a b t * y.pD b t ≤ y.pC b t * y.pD b t :=
      mul_le_mul_of_nonneg_right ha_le (hy.pD_nonneg b t)
    have hmul_nn : 0 ≤ a b t * y.pD b t := mul_nonneg (ha_nonneg b t) (hy.pD_nonneg b t)
    have h0 : a b t * y.pD b t = 0 := by linarith [hcompl b t]
    calc u b t * y.pD b t = (M.esrParams b).roundTripEff * (a b t * y.pD b t) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hu_bal : ∀ b, (∑ t : Fin T, u b t) = ∑ t : Fin T, y.pD b t := fun b ↦ by
    dsimp only [u, a]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, (hpNC_split b).1]
    have hEtaC_ne : (M.esrParams b).etaC ≠ 0 := (hEtaC b).ne'
    have hEtaD_ne : (M.esrParams b).etaD ≠ 0 := (hP b).etaD_ne_zero
    rw [ESRParams.roundTripEff_def]; dsimp only [deltaTot]; field_simp [hEtaC_ne, hEtaD_ne]; ring
  let f : B → Fin T → Fin T → ℝ := fun b tc td ↦
    bipartiteCoupling (u b) (y.pD b) tc td / (M.esrParams b).roundTripEff
  have heta_pos : ∀ b, 0 < (M.esrParams b).roundTripEff := fun b ↦
    mul_pos (hEtaC b) (hP b).etaD_pos
  have hf_nonneg : ∀ b tc td, 0 ≤ f b tc td := fun b tc td ↦
    div_nonneg (bipartiteCoupling_nonneg (hu_nonneg b) (hy.pD_nonneg b) tc td) (heta_pos b).le
  have hf_diag : ∀ b t, f b t t = 0 := fun b t ↦ by
    simp [f, bipartiteCoupling_diag (hu_compl b) t]
  let delta : V → ℝ := liftFlowToVL hComp f
  have hdelta_out : ∀ b tc, (∑ v ∈ vlOutESR linkOf b tc, delta v) = a b tc := fun b tc ↦ by
    rw [sum_vlOutESR_liftFlowToVL hComp hf_diag b tc]; dsimp only [f]
    rw [← Finset.sum_div, sum_bipartiteCoupling_right (hu_nonneg b) (hy.pD_nonneg b) (hu_bal b)]
    dsimp only [u]; exact mul_div_cancel_left₀ (a b tc) (heta_pos b).ne'
  have hdelta_in : ∀ b td,
      (M.esrParams b).roundTripEff * (∑ v ∈ vlInESR linkOf b td, delta v) =
        y.pD b td := fun b td ↦ by
    rw [sum_vlInESR_liftFlowToVL hComp hf_diag b td]; dsimp only [f]
    rw [← Finset.sum_div, sum_bipartiteCoupling_left td, mul_div_cancel₀ _ (heta_pos b).ne']
    split_ifs with hS
    · rw [hu_bal b]; have hST : ∑ t : Fin T, y.pD b t = ∑ tc : Fin T, y.pD b tc := rfl
      rw [hST]; exact mul_div_cancel_left₀ (y.pD b td) hS.ne'
    · push Not at hS
      have hS0 : (∑ t : Fin T, y.pD b t) = 0 :=
        le_antisymm hS (Finset.sum_nonneg fun t _ ↦ hy.pD_nonneg b t)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hy.pD_nonneg b t) |>.mp hS0
        td (Finset.mem_univ td)).symm
  let x : VLAllocation N L S D B V T :=
    { toBaseAllocation := y.toBaseAllocation, delta := delta, pNC := pNC, pND := pND }
  have hCharge : inducedCharge M linkOf x.delta x.pNC = y.pC := by
    ext b t; change (∑ v ∈ vlOutESR linkOf b t, delta v) + pNC b t = y.pC b t
    rw [hdelta_out b t]; dsimp only [a]; ring
  have hDischarge : inducedDischarge M linkOf x.delta x.pND = y.pD := by
    ext b t; rw [inducedDischarge_eq_roundTripEff_mul]
    change (M.esrParams b).roundTripEff * (∑ v ∈ vlInESR linkOf b t, delta v) + pND b t = y.pD b t
    rw [hdelta_in b t]; simp [pND]
  have hxRob : IsFeasibleVLMarketRobust M linkOf x := by
    refine
      { nodal_balance := fun n t ↦ ?_, dc_flow := hy.dc_flow,
        vl_soc_lb := fun b t ↦ ?_, vl_soc_ub_robust := fun b t ↦ ?_,
        vl_power_cap := fun b t ↦ ?_, delta_nonneg := liftFlowToVL_nonneg hComp hf_nonneg,
        pNC_nonneg := fun b t ↦ (tailSplit_bounds (y.pC b) (hy.pC_nonneg b) _ t).1,
        pND_nonneg := fun _ _ ↦ le_rfl, grid_cap := hy.grid_cap }
    · have hbal := hy.nodal_balance n t
      have hc : (∑ b ∈ M.esrsAt n, y.pC b t) =
          (∑ v ∈ vlOutNode M linkOf n t, delta v) + ∑ b ∈ M.esrsAt n, pNC b t := by
        rw [← sum_esrsAt_inducedCharge_eq M linkOf delta pNC n t, hCharge]
      have hd : (∑ b ∈ M.esrsAt n, y.pD b t) =
          (∑ v ∈ vlInNode M linkOf n t, (M.esrParams (linkOf v).esr).roundTripEff * delta v) +
            ∑ b ∈ M.esrsAt n, pND b t := by
        rw [← sum_esrsAt_inducedDischarge_eq M linkOf delta pND n t, hDischarge]
      change (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, y.f k t) +
          (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, y.p i t) +
          (∑ v ∈ vlInNode M linkOf n t, (M.esrParams (linkOf v).esr).roundTripEff * delta v) +
          (∑ b ∈ M.esrsAt n, pND b t) =
        (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, y.f k t) +
          (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, y.d j t) +
          (∑ v ∈ vlOutNode M linkOf n t, delta v) + (∑ b ∈ M.esrsAt n, pNC b t)
      linarith
    · change (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t,
          ((∑ v ∈ vlOutESR linkOf b t', delta v) - (∑ v ∈ vlInESR linkOf b t', delta v))) ≥
        (M.esrParams b).deltaSLb t + (1 / (M.esrParams b).etaD) * (∑ t' ∈ prefixTimes t, pND b t')
      simp only [pND, Finset.sum_const_zero, mul_zero, add_zero, ge_iff_le]
      have hEtaC_ne : (M.esrParams b).etaC ≠ 0 := (hEtaC b).ne'
      have hEtaD_ne : (M.esrParams b).etaD ≠ 0 := (hP b).etaD_ne_zero
      have hsum_in : ∀ t', (∑ v ∈ vlInESR linkOf b t', delta v) =
          y.pD b t' / (M.esrParams b).roundTripEff := fun t' ↦ by
        rw [← hdelta_in b t']; exact (mul_div_cancel_left₀ _ (heta_pos b).ne').symm
      have hlhs :
          (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t,
            ((∑ v ∈ vlOutESR linkOf b t', delta v) - (∑ v ∈ vlInESR linkOf b t', delta v))) =
          (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t, a b t') -
            (1 / (M.esrParams b).etaD) * (∑ t' ∈ prefixTimes t, y.pD b t') := by
        simp only [hdelta_out, hsum_in, Finset.sum_sub_distrib, ← Finset.sum_div]
        rw [ESRParams.roundTripEff_def]; field_simp [hEtaC_ne, hEtaD_ne]
      rw [hlhs]
      have hpref := (hpNC_split b).2 t
      rcases le_total (deltaTot b / (M.esrParams b).etaC - suffixSum (y.pC b) t) 0 with hle | hge
      · rw [max_eq_left hle] at hpref
        have ha_pref : (∑ t' ∈ prefixTimes t, a b t') = ∑ t' ∈ prefixTimes t, y.pC b t' := by
          dsimp only [a]; rw [Finset.sum_sub_distrib, hpref, sub_zero]
        rw [ha_pref]; exact hy.energy_lower b t
      · rw [max_eq_right hge] at hpref
        have hpart := sum_prefixTimes_add_suffixSum (y.pC b) t
        have ha_pref : (∑ t' ∈ prefixTimes t, a b t') =
            (∑ s : Fin T, y.pC b s) - deltaTot b / (M.esrParams b).etaC := by
          dsimp only [a]; rw [Finset.sum_sub_distrib, hpref]; linarith
        have hsub_le : (∑ t' ∈ prefixTimes t, y.pD b t') ≤ ∑ s : Fin T, y.pD b s :=
          Finset.sum_le_univ_sum_of_nonneg (hy.pD_nonneg b)
        have h1D_nn : 0 ≤ 1 / (M.esrParams b).etaD := one_div_nonneg.mpr (hP b).etaD_nonneg
        have hid :
            (M.esrParams b).etaC *
              ((∑ s : Fin T, y.pC b s) - deltaTot b / (M.esrParams b).etaC) =
            (1 / (M.esrParams b).etaD) * (∑ s : Fin T, y.pD b s) := by
          dsimp only [deltaTot]; field_simp [hEtaC_ne, hEtaD_ne]; ring
        rw [ha_pref]
        have hzero_le :
            0 ≤ (M.esrParams b).etaC *
              ((∑ s : Fin T, y.pC b s) - deltaTot b / (M.esrParams b).etaC) -
              (1 / (M.esrParams b).etaD) * (∑ t' ∈ prefixTimes t, y.pD b t') := by
          rw [hid]; nlinarith
        exact ((hP b).deltaSLb_nonpos t).trans hzero_le
    · change (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t,
          ((∑ v ∈ vlOutESR linkOf b t', delta v) -
            (∑ v ∈ vlInESR linkOf b t', (M.esrParams b).roundTripEff * delta v))) ≤
        (M.esrParams b).deltaSUb -
          (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t, pNC b t')
      have hub := hy.energy_upper_robust b t
      have hterm : ∀ t',
          (∑ v ∈ vlOutESR linkOf b t', delta v) -
            (∑ v ∈ vlInESR linkOf b t', (M.esrParams b).roundTripEff * delta v) =
          y.pC b t' - y.pD b t' - pNC b t' := fun t' ↦ by
        rw [← Finset.mul_sum, hdelta_out b t', hdelta_in b t']; dsimp only [a]; ring
      simp only [hterm, Finset.sum_sub_distrib, mul_sub] at hub ⊢; linarith
    · change pNC b t + pND b t + (∑ v ∈ vlOutESR linkOf b t, delta v) +
          (∑ v ∈ vlInESR linkOf b t, (M.esrParams b).roundTripEff * delta v) ≤
        (M.esrParams b).pMax
      rw [← Finset.mul_sum, hdelta_out b t, hdelta_in b t]
      have hcap := hy.power_cap b t; dsimp only [a, pND]; linarith
  have hxPrint : IsFeasibleVLMarket M linkOf x := hxRob.to_isFeasibleVLMarket hP
  have hObj : vlMarketObjFull M (inducedAlphaDelta M linkOf) x = esrMarketObj M y := by
    rw [← esrMarketObj_induced_eq_vlMarketObjFull M linkOf x]
    have hAlloc : toESRAllocation M linkOf x = y := by
      ext <;> simp [toESRAllocation, hCharge, hDischarge, x]
    rw [hAlloc]
  exact ⟨x, hxRob, hxPrint, rfl, hCharge, hDischarge, hObj⟩

/-- Complementarity projection lemma for `(3.15)` (from Theorem 2's proof, `main_v4.tex:614`):
subtracting $\varepsilon_{b,t} := \min\{p^c_{b,t}, p^d_{b,t}\}$ preserves feasibility in `(3.15)`,
enforces $p'^c_{b,t} p'^d_{b,t} = 0$, and decreases the objective by
$\sum_{t, b} (\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t}) \varepsilon_{b,t}$. -/
theorem exists_complementary_robust_of_feasible {N L S D B : Type*} [Fintype L] [Fintype S]
    [Fintype D] [Fintype B] [DecidableEq N] {T : ℕ} {M : ESRMarket N L S D B T}
    (hP : ∀ b, (M.esrParams b).WellPosed) {y : ESRAllocation N L S D B T}
    (hy : IsFeasibleRobustESR M y) :
    ∃ y' : ESRAllocation N L S D B T,
      IsFeasibleRobustESR M y' ∧
      (∀ b t, y'.pC b t * y'.pD b t = 0) ∧
      y'.toBaseAllocation = y.toBaseAllocation ∧
      esrMarketObj M y' =
        esrMarketObj M y -
          ∑ t : Fin T, ∑ b : B, (M.alphaSC b t + M.alphaSD b t) * min (y.pC b t) (y.pD b t) := by
  let eps : B → Fin T → ℝ := fun b t ↦ min (y.pC b t) (y.pD b t)
  let y' : ESRAllocation N L S D B T :=
    { toBaseAllocation := y.toBaseAllocation,
      pC := fun b t ↦ y.pC b t - eps b t, pD := fun b t ↦ y.pD b t - eps b t }
  have heps_nn : ∀ b t, 0 ≤ eps b t := fun b t ↦ le_min (hy.pC_nonneg b t) (hy.pD_nonneg b t)
  have hy'Feas : IsFeasibleRobustESR M y' := by
    refine
      { nodal_balance := fun n t ↦ ?_, dc_flow := hy.dc_flow,
        energy_lower := fun b t ↦ ?_, energy_upper_robust := fun b t ↦ ?_,
        power_cap := fun b t ↦ ?_, pC_nonneg := fun b t ↦ sub_nonneg.mpr (min_le_left _ _),
        pD_nonneg := fun b t ↦ sub_nonneg.mpr (min_le_right _ _), grid_cap := hy.grid_cap }
    · have hbal := hy.nodal_balance n t
      change (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, y.f k t) +
          (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, y.p i t) +
          (∑ b ∈ M.esrsAt n, (y.pD b t - eps b t)) =
        (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, y.f k t) +
          (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, y.d j t) +
          (∑ b ∈ M.esrsAt n, (y.pC b t - eps b t))
      simp only [Finset.sum_sub_distrib]; linarith
    · change (M.esrParams b).deltaSLb t ≤
        netSOCChange (M.esrParams b) (fun t' ↦ y.pC b t' - eps b t')
          (fun t' ↦ y.pD b t' - eps b t') t
      rw [netSOCChange_def]; simp only [Finset.sum_sub_distrib]
      have hlb := hy.energy_lower b t; rw [netSOCChange_def] at hlb
      have hgain : 0 ≤ (1 / (M.esrParams b).etaD - (M.esrParams b).etaC) *
          (∑ t' ∈ prefixTimes t, eps b t') :=
        mul_nonneg (sub_nonneg.mpr (hP b).etaC_le_inv_etaD)
          (Finset.sum_nonneg fun t' _ ↦ heps_nn b t')
      linarith
    · change (M.esrParams b).netChargeEff *
        (∑ t' ∈ prefixTimes t, ((y.pC b t' - eps b t') - (y.pD b t' - eps b t'))) ≤
        (M.esrParams b).deltaSUb
      have hub := hy.energy_upper_robust b t
      have hsub : ∀ t', (y.pC b t' - eps b t') - (y.pD b t' - eps b t') = y.pC b t' - y.pD b t' :=
        fun t' ↦ by ring
      simp only [hsub]; exact hub
    · change (y.pC b t - eps b t) + (y.pD b t - eps b t) ≤ (M.esrParams b).pMax
      have hcap := hy.power_cap b t; have hnn := heps_nn b t; linarith
  have hcompl : ∀ b t, y'.pC b t * y'.pD b t = 0 := fun b t ↦ by
    change (y.pC b t - min (y.pC b t) (y.pD b t)) * (y.pD b t - min (y.pC b t) (y.pD b t)) = 0
    rcases le_total (y.pC b t) (y.pD b t) with h | h
    · rw [min_eq_left h, sub_self, zero_mul]
    · rw [min_eq_right h, sub_self, mul_zero]
  have hObj : esrMarketObj M y' =
      esrMarketObj M y -
        ∑ t : Fin T, ∑ b : B, (M.alphaSC b t + M.alphaSD b t) * eps b t := by
    rw [esrMarketObj_def, esrMarketObj_def]
    change baseMarketObj M.toSpaceTimeMarket y.toBaseAllocation +
        ∑ t : Fin T, ((∑ b : B, M.alphaSC b t * (y.pC b t - eps b t)) +
          (∑ b : B, M.alphaSD b t * (y.pD b t - eps b t))) =
      baseMarketObj M.toSpaceTimeMarket y.toBaseAllocation +
        (∑ t : Fin T, ((∑ b : B, M.alphaSC b t * y.pC b t) +
          (∑ b : B, M.alphaSD b t * y.pD b t))) -
        ∑ t : Fin T, ∑ b : B, (M.alphaSC b t + M.alphaSD b t) * eps b t
    simp only [mul_sub, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  exact ⟨y', hy'Feas, hcompl, rfl, hObj⟩

/-- **Theorem 3** (`main_v4.tex:375-381`): under equivalent
virtual-link bid prices $\alpha^\delta_v = \alpha^{sc}_{b(v), t_c(v)} + \eta_{b(v)}
\alpha^{sd}_{b(v), t_d(v)}$, the virtual link market `(3.19)` (`IsOptimalVLMarketRobust`) and the
robust ESR market `(3.15)` (`IsOptimalRobustESR`) are equivalent:
1. For any feasible virtual-link allocation `x`, `x` is optimal in `(3.19)` if and only if its
   induced allocation `toESRAllocation M linkOf x` is optimal in `(3.15)` (with identical
   objective value).
2. When $\alpha^{sc}_{b,t} + \alpha^{sd}_{b,t} > 0$, every optimal solution `y` of `(3.15)` lifts
   to an optimal solution `x` of `(3.19)` with identical base allocation, induced
   charging/discharging schedules, and objective value. -/
theorem vl_market_equivalence {N L S D B V : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [Fintype V] [DecidableEq N] [DecidableEq B] {T : ℕ}
    {M : ESRMarket N L S D B T} {linkOf : V → VirtualLink B T}
    (hP : ∀ b, (M.esrParams b).WellPosed) (hEtaC : ∀ b, 0 < (M.esrParams b).etaC)
    (hComp : IsCompleteVirtualLinks linkOf)
    (hAlpha : ∀ b t, 0 ≤ M.alphaSC b t + M.alphaSD b t) :
    (∀ x : VLAllocation N L S D B V T, IsFeasibleVLMarketRobust M linkOf x →
        (IsOptimalVLMarketRobust M linkOf (inducedAlphaDelta M linkOf) x ↔
          IsOptimalRobustESR M (toESRAllocation M linkOf x))) ∧
      ((∀ b t, 0 < M.alphaSC b t + M.alphaSD b t) →
        ∀ y : ESRAllocation N L S D B T, IsOptimalRobustESR M y →
          ∃ x : VLAllocation N L S D B V T,
            IsOptimalVLMarketRobust M linkOf (inducedAlphaDelta M linkOf) x ∧
            x.toBaseAllocation = y.toBaseAllocation ∧
            inducedCharge M linkOf x.delta x.pNC = y.pC ∧
            inducedDischarge M linkOf x.delta x.pND = y.pD ∧
            vlMarketObjFull M (inducedAlphaDelta M linkOf) x = esrMarketObj M y) := by
  refine ⟨fun x hxFeas ↦ ?_, fun hAlphaPos y hyOpt ↦ ?_⟩
  · constructor
    · rintro ⟨_, hxOpt⟩
      refine ⟨hxFeas.to_isFeasibleRobustESR hP, fun y' hy'Feas ↦ ?_⟩
      obtain ⟨y'', hy''Feas, hy''Compl, _, hy''Obj⟩ :=
        exists_complementary_robust_of_feasible hP hy'Feas
      obtain ⟨x', hx'Rob, _, _, _, _, hx'Obj⟩ :=
        exists_isFeasibleVLMarket_of_isFeasibleRobustESR hP hEtaC hComp hy''Feas hy''Compl
      have hsum_nn : 0 ≤ ∑ t : Fin T, ∑ b : B,
          (M.alphaSC b t + M.alphaSD b t) * min (y'.pC b t) (y'.pD b t) :=
        Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg (hAlpha b t) (le_min (hy'Feas.pC_nonneg b t) (hy'Feas.pD_nonneg b t))
      rw [esrMarketObj_induced_eq_vlMarketObjFull]; linarith [hxOpt x' hx'Rob]
    · rintro ⟨_, hyOpt⟩
      refine ⟨hxFeas, fun x' hx'Rob ↦ ?_⟩
      rw [← esrMarketObj_induced_eq_vlMarketObjFull, ← esrMarketObj_induced_eq_vlMarketObjFull]
      exact hyOpt (toESRAllocation M linkOf x') (hx'Rob.to_isFeasibleRobustESR hP)
  · obtain ⟨hyFeas, hyOpt⟩ := hyOpt
    obtain ⟨y', hy'Feas, hy'Compl, _, hy'Obj⟩ := exists_complementary_robust_of_feasible hP hyFeas
    have hle := hyOpt y' hy'Feas
    have hzero : ∀ b t, y.pC b t * y.pD b t = 0 := fun b t ↦ by
      have hsum_le : ∑ t' : Fin T, ∑ b' : B,
          (M.alphaSC b' t' + M.alphaSD b' t') * min (y.pC b' t') (y.pD b' t') ≤ 0 := by linarith
      have hterm_nn : ∀ t' ∈ (Finset.univ : Finset (Fin T)),
          0 ≤ ∑ b' : B, (M.alphaSC b' t' + M.alphaSD b' t') * min (y.pC b' t') (y.pD b' t') :=
        fun t' _ ↦ Finset.sum_nonneg fun b' _ ↦
          mul_nonneg (hAlpha b' t') (le_min (hyFeas.pC_nonneg b' t') (hyFeas.pD_nonneg b' t'))
      have ht_zero := Finset.sum_eq_zero_iff_of_nonneg hterm_nn |>.mp
        (le_antisymm hsum_le (Finset.sum_nonneg hterm_nn)) t (Finset.mem_univ t)
      have hb_nn : ∀ b' ∈ (Finset.univ : Finset B),
          0 ≤ (M.alphaSC b' t + M.alphaSD b' t) * min (y.pC b' t) (y.pD b' t) :=
        fun b' _ ↦ mul_nonneg (hAlpha b' t) (le_min (hyFeas.pC_nonneg b' t) (hyFeas.pD_nonneg b' t))
      have hb_zero := Finset.sum_eq_zero_iff_of_nonneg hb_nn |>.mp ht_zero b (Finset.mem_univ b)
      have hmin_zero : min (y.pC b t) (y.pD b t) = 0 :=
        (mul_eq_zero.mp hb_zero).resolve_left (hAlphaPos b t).ne'
      rcases le_total (y.pC b t) (y.pD b t) with h | h
      · rw [min_eq_left h] at hmin_zero; rw [hmin_zero, zero_mul]
      · rw [min_eq_right h] at hmin_zero; rw [hmin_zero, mul_zero]
    obtain ⟨x, hxRob, _, hBase, hC, hD, hObj⟩ :=
      exists_isFeasibleVLMarket_of_isFeasibleRobustESR hP hEtaC hComp hyFeas hzero
    refine ⟨x, ⟨hxRob, fun x' hx'Rob ↦ ?_⟩, hBase, hC, hD, hObj⟩
    rw [hObj, ← esrMarketObj_induced_eq_vlMarketObjFull]
    exact hyOpt (toESRAllocation M linkOf x') (hx'Rob.to_isFeasibleRobustESR hP)

/-! ### Boundary Counterexamples for Complementarity and `(3.19e)` Coefficient -/

private def singleNodeZeroMarket (P : ESRParams) (T : ℕ) :
    ESRMarket Unit Empty Empty Empty Unit T where
  supNode := Empty.elim; conNode := Empty.elim; lineSnd := Empty.elim; lineRec := Empty.elim
  alphaP := Empty.elim; pBar := Empty.elim; alphaD := Empty.elim; dBar := Empty.elim
  alphaF := fun k _ ↦ match k with | .pos l => Empty.elim l | .neg l => Empty.elim l
  susceptance := Empty.elim
  deltaThetaBar := fun k _ ↦ match k with | .pos l => Empty.elim l | .neg l => Empty.elim l
  esrNode := fun _ ↦ (); esrParams := fun _ ↦ P; alphaSC := fun _ _ ↦ 0; alphaSD := fun _ _ ↦ 0

private lemma prefixTimes_zero_fin1 : prefixTimes (0 : Fin 1) = {0} := by
  ext s; simp only [mem_prefixTimes_iff, Finset.mem_singleton]; exact Fin.le_zero_iff

private lemma singleNode_grid_cap (P : ESRParams) (T : ℕ) (theta : Unit → Fin T → ℝ) :
    (singleNodeZeroMarket P T).toSpaceTimeMarket.InGridCap Empty.elim Empty.elim theta :=
  ⟨fun j _ ↦ Empty.elim j, fun i _ ↦ Empty.elim i, fun k _ ↦ by
    cases k with | pos l => exact Empty.elim l | neg l => exact Empty.elim l⟩

private lemma singleNode_wellPosed (P : ESRParams) (h : P.WellPosed) (b : Unit) :
    ((singleNodeZeroMarket P 1).esrParams b).WellPosed := h

private lemma suppliersAt_eq {N L S D : Type*} [Fintype S] [DecidableEq N] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (n : N) :
    M.suppliersAt n = Finset.univ.filter (fun i ↦ M.supNode i = n) := rfl

private lemma consumersAt_eq {N L S D : Type*} [Fintype D] [DecidableEq N] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (n : N) :
    M.consumersAt n = Finset.univ.filter (fun j ↦ M.conNode j = n) := rfl

/-- Counterexample showing that charge/discharge complementarity $p^c_{b,t} p^d_{b,t} = 0$
(guaranteed at optimality by Theorem 2) is essential in Theorem 3: for $T = 1$, where
$\mathcal{V} = \emptyset$, a feasible non-complementary allocation $p^c_{b,0} = p^d_{b,0} = 1$ in
`(3.15)` cannot be represented by any feasible allocation of `(3.19)` because `(3.19d)` enforces
$0 \ge \Delta\underline{s}_{b,0} + \frac{1}{\eta^d_b} p^{nd}_{b,0}$. -/
theorem counterexample_vl_noncompl_one_step :
    ∃ (M : ESRMarket Unit Empty Empty Empty Unit 1)
      (y : ESRAllocation Unit Empty Empty Empty Unit 1),
      (∀ b, (M.esrParams b).WellPosed) ∧ IsFeasibleRobustESR M y ∧
        ¬ ∃ x : VLAllocation Unit Empty Empty Empty Unit Empty 1,
          IsFeasibleVLMarket M Empty.elim x ∧
            inducedCharge M Empty.elim x.delta x.pNC = y.pC ∧
            inducedDischarge M Empty.elim x.delta x.pND = y.pD := by
  let P : ESRParams := { etaC := 1, etaD := 1, sMin := 0, sMax := 2, s0 := 0, pMax := 3 }
  let M := singleNodeZeroMarket P 1
  let y : ESRAllocation Unit Empty Empty Empty Unit 1 :=
    { d := Empty.elim, p := Empty.elim,
      f := fun k _ ↦ match k with | .pos l => Empty.elim l | .neg l => Empty.elim l,
      theta := fun _ _ ↦ 0, pC := fun _ _ ↦ 1, pD := fun _ _ ↦ 1 }
  refine ⟨M, y, singleNode_wellPosed P ⟨by norm_num [P], by norm_num [P], by norm_num [P],
    by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P]⟩, ?_, ?_⟩
  · refine
      { nodal_balance := fun _ _ ↦ by
          have h0 : ∀ s : Finset (DirectedEdge Empty),
              (∑ k ∈ s, (match k with | .pos l => Empty.elim l | .neg l => Empty.elim l : ℝ)) = 0 :=
            fun s ↦ Finset.sum_eq_zero fun k _ ↦ by
              cases k with | pos l => exact Empty.elim l | neg l => exact Empty.elim l
          rw [suppliersAt_eq, consumersAt_eq, esrsAt_eq]
          simp only [M, singleNodeZeroMarket, Finset.univ_eq_empty, Finset.filter_empty,
            Finset.sum_empty, add_zero, y, h0]
        dc_flow := fun l _ ↦ Empty.elim l
        energy_lower := fun _ t ↦ by
          fin_cases t; simp [M, singleNodeZeroMarket, P, netSOCChange_def, y]
        energy_upper_robust := fun _ t ↦ by
          fin_cases t
          simp [M, singleNodeZeroMarket, P, ESRParams.netChargeEff_def, ESRParams.deltaSUb_def, y]
        power_cap := fun _ _ ↦ by norm_num [M, singleNodeZeroMarket, P, y]
        pC_nonneg := fun _ _ ↦ by norm_num [y], pD_nonneg := fun _ _ ↦ by norm_num [y],
        grid_cap := singleNode_grid_cap P 1 _ }
  · rintro ⟨x, hxFeas, _, hD⟩
    have hlb := hxFeas.vl_soc_lb () 0
    have hpND0 : x.pND () 0 = 1 := by
      simpa [inducedDischarge_def, vlInESR, y] using congrFun (congrFun hD ()) 0
    simp [M, singleNodeZeroMarket, P, vlOutESR, vlInESR, hpND0, Finset.univ_eq_empty] at hlb
    norm_num at hlb

/-- Counterexample showing why `(3.19e)` as printed with $-\eta^c_b \sum p^{nc}_{b,t'}$ is
strictly looser than `(3.15e)` when $\eta^d_b < 1$ and $p^{nc}_{b,t'} > 0$: with
$\eta^c = 0.9, \eta^d = 0.8, \Delta\bar{s} = 1$, $p^{nc}_{b,0} = 1$ (balanced by a unit generator)
satisfies `(3.19e)` ($0 \le 1 - 0.9$) while its induced allocation violates `(3.15e)`
($\frac{0.9}{0.8} \cdot 1 = 1.125 > 1$). -/
theorem counterexample_vl_soc_ub_coeff :
    ∃ (M : ESRMarket Unit Empty Unit Empty Unit 1)
      (x : VLAllocation Unit Empty Unit Empty Unit Empty 1),
      (∀ b, (M.esrParams b).WellPosed) ∧ IsFeasibleVLMarket M Empty.elim x ∧
        ¬ IsFeasibleRobustESR M (toESRAllocation M Empty.elim x) := by
  let P : ESRParams := { etaC := 9 / 10, etaD := 4 / 5, sMin := 0, sMax := 1, s0 := 0, pMax := 2 }
  let M : ESRMarket Unit Empty Unit Empty Unit 1 :=
    { supNode := fun _ ↦ (), conNode := Empty.elim, lineSnd := Empty.elim, lineRec := Empty.elim,
      alphaP := fun _ _ ↦ 0, pBar := fun _ _ ↦ 2, alphaD := Empty.elim, dBar := Empty.elim,
      alphaF := fun k _ ↦ match k with | .pos l => Empty.elim l | .neg l => Empty.elim l,
      susceptance := Empty.elim,
      deltaThetaBar := fun k _ ↦ match k with | .pos l => Empty.elim l | .neg l => Empty.elim l,
      esrNode := fun _ ↦ (), esrParams := fun _ ↦ P, alphaSC := fun _ _ ↦ 0,
      alphaSD := fun _ _ ↦ 0 }
  let x : VLAllocation Unit Empty Unit Empty Unit Empty 1 :=
    { d := Empty.elim, p := fun _ _ ↦ 1,
      f := fun k _ ↦ match k with | .pos l => Empty.elim l | .neg l => Empty.elim l,
      theta := fun _ _ ↦ 0, delta := Empty.elim, pNC := fun _ _ ↦ 1, pND := fun _ _ ↦ 0 }
  refine ⟨M, x, fun _ ↦ ⟨by norm_num [M, P], by norm_num [M, P], by norm_num [M, P],
    by norm_num [M, P], by norm_num [M, P], by norm_num [M, P], by norm_num [M, P],
    by norm_num [M, P]⟩, ?_, ?_⟩
  · refine
      { nodal_balance := fun _ _ ↦ by
          have h0 : ∀ s : Finset (DirectedEdge Empty),
              (∑ k ∈ s, (match k with | .pos l => Empty.elim l | .neg l => Empty.elim l : ℝ)) = 0 :=
            fun s ↦ Finset.sum_eq_zero fun k _ ↦ by
              cases k with | pos l => exact Empty.elim l | neg l => exact Empty.elim l
          rw [suppliersAt_eq, consumersAt_eq, esrsAt_eq]
          simp [M, vlInNode, vlOutNode, x, h0]
        dc_flow := fun l _ ↦ Empty.elim l
        vl_soc_lb := fun _ t ↦ by fin_cases t; simp [M, P, vlOutESR, vlInESR, x]
        vl_soc_ub := fun _ t ↦ by
          fin_cases t; simp [M, P, vlOutESR, vlInESR, x, ESRParams.deltaSUb_def]; norm_num
        vl_power_cap := fun _ _ ↦ by norm_num [M, P, vlOutESR, vlInESR, x]
        delta_nonneg := fun v ↦ Empty.elim v, pNC_nonneg := fun _ _ ↦ by norm_num [x],
        pND_nonneg := fun _ _ ↦ by norm_num [x],
        grid_cap := ⟨fun j _ ↦ Empty.elim j, fun _ _ ↦ by norm_num [M, x],
          fun k _ ↦ by cases k with | pos l => exact Empty.elim l | neg l => exact Empty.elim l⟩ }
  · intro hRob
    have hub := hRob.energy_upper_robust () 0
    simp [toESRAllocation, inducedCharge_def, inducedDischarge_def, M, P, vlOutESR, vlInESR,
      x, ESRParams.netChargeEff_def, ESRParams.deltaSUb_def] at hub
    norm_num at hub

/-! ### ESR Remuneration `(3.20)`, Profit Maximization `(3.21)`, and Sensitivity -/

/-- Total remuneration of ESR $b$ under the virtual link framework (left-hand side of `(3.20)`,
`main_v4.tex:398`). -/
@[expose] def vlESRRemuneration {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (pi : N → Fin T → ℝ) (delta : V → ℝ) (pNC pND : B → Fin T → ℝ) (b : B) : ℝ :=
  (∑ v ∈ vlOfESR linkOf b, pi (M.esrNode (linkOf v).esr) (linkOf v).tDischarge *
    ((M.esrParams b).roundTripEff * delta v)) + (∑ t : Fin T, pi (M.esrNode b) t * pND b t) -
    (∑ v ∈ vlOfESR linkOf b, delta v * pi (M.esrNode (linkOf v).esr) (linkOf v).tCharge) -
    (∑ t : Fin T, pi (M.esrNode b) t * pNC b t)

/-- Factored remuneration of ESR $b$ separating virtual-link energy transfer revenue from
net-charging/discharging revenue (right-hand side of `(3.20)`, `main_v4.tex:398`). -/
@[expose] def vlESRRemunerationFactored {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (pi : N → Fin T → ℝ) (delta : V → ℝ) (pNC pND : B → Fin T → ℝ) (b : B) : ℝ :=
  (∑ v ∈ vlOfESR linkOf b, ((M.esrParams b).roundTripEff *
      pi (M.esrNode (linkOf v).esr) (linkOf v).tDischarge -
    pi (M.esrNode (linkOf v).esr) (linkOf v).tCharge) * delta v) +
    ∑ t : Fin T, pi (M.esrNode b) t * (pND b t - pNC b t)

/-- Identity `(3.20)` (`main_v4.tex:398`). -/
theorem vlESRRemuneration_eq {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (pi : N → Fin T → ℝ) (delta : V → ℝ) (pNC pND : B → Fin T → ℝ) (b : B) :
    vlESRRemuneration M linkOf pi delta pNC pND b =
      vlESRRemunerationFactored M linkOf pi delta pNC pND b := by
  unfold vlESRRemuneration vlESRRemunerationFactored
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hv : (∑ v ∈ vlOfESR linkOf b, pi (M.esrNode (linkOf v).esr) (linkOf v).tDischarge *
      ((M.esrParams b).roundTripEff * delta v)) = ∑ v ∈ vlOfESR linkOf b,
      (M.esrParams b).roundTripEff * pi (M.esrNode (linkOf v).esr) (linkOf v).tDischarge *
        delta v := Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : (∑ v ∈ vlOfESR linkOf b, delta v * pi (M.esrNode (linkOf v).esr) (linkOf v).tCharge) =
      ∑ v ∈ vlOfESR linkOf b, pi (M.esrNode (linkOf v).esr) (linkOf v).tCharge * delta v :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hv, hc]; ring

/-- Equivalence between virtual-link remuneration `(3.20)` and physical ESR market remuneration
$\sum_{t \in \mathcal{T}} \pi_{n(b), t} (p^d_{b,t} - p^c_{b,t})$. -/
theorem vlESRRemuneration_eq_physical {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (pi : N → Fin T → ℝ) (delta : V → ℝ) (pNC pND : B → Fin T → ℝ) (b : B) :
    vlESRRemuneration M linkOf pi delta pNC pND b =
      ∑ t : Fin T, pi (M.esrNode b) t *
        (inducedDischarge M linkOf delta pND b t - inducedCharge M linkOf delta pNC b t) := by
  unfold vlESRRemuneration
  simp only [inducedDischarge_eq_roundTripEff_mul, inducedCharge_def, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hd : (∑ v ∈ vlOfESR linkOf b, pi (M.esrNode (linkOf v).esr) (linkOf v).tDischarge *
      ((M.esrParams b).roundTripEff * delta v)) = ∑ t : Fin T, pi (M.esrNode b) t *
      ((M.esrParams b).roundTripEff * ∑ v ∈ vlInESR linkOf b t, delta v) := by
    rw [sum_vlOfESR_eq_sum_vlInESR linkOf b]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases (mem_vlInESR_iff linkOf b t v).mp hv with ⟨htd, hesr⟩; rw [htd, hesr]
  have hc : (∑ v ∈ vlOfESR linkOf b, delta v * pi (M.esrNode (linkOf v).esr) (linkOf v).tCharge) =
      ∑ t : Fin T, pi (M.esrNode b) t * ∑ v ∈ vlOutESR linkOf b t, delta v := by
    rw [sum_vlOfESR_eq_sum_vlOutESR linkOf b]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases (mem_vlOutESR_iff linkOf b t v).mp hv with ⟨htc, hesr⟩; rw [htc, hesr, mul_comm]
  rw [hd, hc]; ring

/-- Profit maximization objective `(3.21a)` (`main_v4.tex:407`) for ESR $b$. -/
@[expose] def vlESRProfitObj {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (alphaDelta : V → ℝ) (pi : N → Fin T → ℝ)
    (delta : V → ℝ) (pNC pND : Fin T → ℝ) (b : B) : ℝ :=
  (∑ v ∈ vlOfESR linkOf b,
      ((M.esrParams b).roundTripEff * pi (M.esrNode (linkOf v).esr) (linkOf v).tDischarge -
        pi (M.esrNode (linkOf v).esr) (linkOf v).tCharge - alphaDelta v) * delta v) +
    ∑ t : Fin T, ((pi (M.esrNode b) t - M.alphaSD b t) * pND t -
      (pi (M.esrNode b) t + M.alphaSC b t) * pNC t)

/-- Feasibility constraints `(3.21b)`--`(3.21e)` (`main_v4.tex:408-411`) of the per-ESR virtual
link profit maximization problem, using the robust net-charge coefficient
$\frac{\eta^c_b}{\eta^d_b}$ on $\sum_{t'=1}^t p^{nc}_{b,t'}$ in `soc_ub` (replacing the printed
$\eta^c_b$ in `(3.21c)` at `main_v4.tex:409`, matching `IsFeasibleVLMarketRobust.vl_soc_ub_robust`
and `(3.15e)`). -/
structure IsFeasibleVLESRProfitMax {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (delta : V → ℝ) (pNC pND : Fin T → ℝ) (b : B) : Prop where
  soc_lb : ∀ t,
    (M.esrParams b).etaC * (∑ t' ∈ prefixTimes t,
        ((∑ v ∈ vlOutESR linkOf b t', delta v) - (∑ v ∈ vlInESR linkOf b t', delta v))) ≥
      (M.esrParams b).deltaSLb t + (1 / (M.esrParams b).etaD) * (∑ t' ∈ prefixTimes t, pND t')
  soc_ub : ∀ t,
    (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t,
        ((∑ v ∈ vlOutESR linkOf b t', delta v) -
          (∑ v ∈ vlInESR linkOf b t', (M.esrParams b).roundTripEff * delta v))) ≤
      (M.esrParams b).deltaSUb - (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t, pNC t')
  power_cap : ∀ t,
    pNC t + pND t + (∑ v ∈ vlOutESR linkOf b t, delta v) +
        (∑ v ∈ vlInESR linkOf b t, (M.esrParams b).roundTripEff * delta v) ≤
      (M.esrParams b).pMax
  delta_nonneg : ∀ v ∈ vlOfESR linkOf b, 0 ≤ delta v
  pNC_nonneg : ∀ t, 0 ≤ pNC t
  pND_nonneg : ∀ t, 0 ≤ pND t

/-- Optimality of $(\delta_b, p^{nc}_b, p^{nd}_b)$ in the per-ESR profit maximization problem
`(3.21)`. -/
@[expose] def IsOptimalVLESRProfitMax {N L S D B V : Type*} [Fintype V] [DecidableEq B] {T : ℕ}
    (M : ESRMarket N L S D B T) (linkOf : V → VirtualLink B T)
    (alphaDelta : V → ℝ) (pi : N → Fin T → ℝ)
    (delta : V → ℝ) (pNC pND : Fin T → ℝ) (b : B) : Prop :=
  IsFeasibleVLESRProfitMax M linkOf delta pNC pND b ∧
    ∀ delta' pNC' pND', IsFeasibleVLESRProfitMax M linkOf delta' pNC' pND' b →
      vlESRProfitObj M linkOf alphaDelta pi delta' pNC' pND' b ≤
        vlESRProfitObj M linkOf alphaDelta pi delta pNC pND b

/-- Minimum profitable price difference
$\hat{\pi}_v := \frac{1 - \eta_b}{\eta_b} \pi^c_v + \frac{1}{\eta_b} \alpha^\delta_v$
required to activate virtual link $v$ (`(3.22)`, `main_v4.tex:421, 426`). -/
@[expose] noncomputable def minProfitablePriceDiff (etaB alphaDeltaV piCV : ℝ) : ℝ :=
  ((1 - etaB) / etaB) * piCV + (1 / etaB) * alphaDeltaV

theorem minProfitablePriceDiff_def (etaB alphaDeltaV piCV : ℝ) :
    minProfitablePriceDiff etaB alphaDeltaV piCV =
      ((1 - etaB) / etaB) * piCV + (1 / etaB) * alphaDeltaV := rfl

private lemma minProfitablePriceDiff_eq_div_sub {eta alphaDeltaV piCV : ℝ} (heta : eta ≠ 0) :
    minProfitablePriceDiff eta alphaDeltaV piCV = (piCV + alphaDeltaV) / eta - piCV := by
  rw [minProfitablePriceDiff_def]; field_simp [heta]; ring

/-- Activation threshold equivalence `(3.22)` (`main_v4.tex:421`): for $\eta_b > 0$, marginal
virtual-link profit $\eta_b \pi^d_v - \pi^c_v - \alpha^\delta_v$ is non-negative if and only if
$\pi^d_v - \pi^c_v \ge \hat{\pi}_v$. -/
theorem vl_marginal_profit_nonneg_iff {etaB alphaDeltaV piCV piDV : ℝ} (hEta : 0 < etaB) :
    0 ≤ etaB * piDV - piCV - alphaDeltaV ↔
      minProfitablePriceDiff etaB alphaDeltaV piCV ≤ piDV - piCV := by
  rw [minProfitablePriceDiff_def, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_iff₀ hEta]; constructor <;> intro h <;> linarith

/-- Efficiency sensitivity derivative `(3.23)` (`main_v4.tex:428`):
$\frac{\partial \hat{\pi}_v}{\partial \eta_b} = -\frac{1}{\eta_b^2} (\pi^c_v + \alpha^\delta_v)$
for $\eta_b \ne 0$. -/
theorem hasDerivAt_minProfitablePriceDiff {etaB alphaDeltaV piCV : ℝ} (hEta : etaB ≠ 0) :
    HasDerivAt (fun eta ↦ minProfitablePriceDiff eta alphaDeltaV piCV)
      (-(1 / etaB ^ 2) * (piCV + alphaDeltaV)) etaB := by
  have hInv : HasDerivAt (fun eta : ℝ ↦ (piCV + alphaDeltaV) * eta⁻¹ - piCV)
      ((piCV + alphaDeltaV) * -(etaB ^ 2)⁻¹) etaB :=
    ((hasDerivAt_inv hEta).const_mul (piCV + alphaDeltaV)).sub_const piCV
  have heq : (fun eta ↦ minProfitablePriceDiff eta alphaDeltaV piCV) =ᶠ[nhds etaB]
      (fun eta : ℝ ↦ (piCV + alphaDeltaV) * eta⁻¹ - piCV) := by
    filter_upwards [eventually_ne_nhds hEta] with eta heta
    rw [minProfitablePriceDiff_eq_div_sub heta, div_eq_mul_inv]
  convert hInv.congr_of_eventuallyEq heq using 1; ring

/-- When $\pi^c_v > -\alpha^\delta_v$, more efficient ESRs strictly reduce $\hat{\pi}_v$
(`main_v4.tex:430`). -/
theorem minProfitablePriceDiff_strictAnti_eta {eta₁ eta₂ alphaDeltaV piCV : ℝ}
    (h1 : 0 < eta₁) (h12 : eta₁ < eta₂) (hpos : 0 < piCV + alphaDeltaV) :
    minProfitablePriceDiff eta₂ alphaDeltaV piCV <
      minProfitablePriceDiff eta₁ alphaDeltaV piCV := by
  rw [minProfitablePriceDiff_eq_div_sub h1.ne',
    minProfitablePriceDiff_eq_div_sub (h1.trans h12).ne']
  linarith [div_lt_div_of_pos_left hpos h1 h12]

/-- When $\pi^c_v < -\alpha^\delta_v$, less efficient ESRs strictly reduce $\hat{\pi}_v$
(`main_v4.tex:430`). -/
theorem minProfitablePriceDiff_strictMono_eta {eta₁ eta₂ alphaDeltaV piCV : ℝ}
    (h1 : 0 < eta₁) (h12 : eta₁ < eta₂) (hneg : piCV + alphaDeltaV < 0) :
    minProfitablePriceDiff eta₁ alphaDeltaV piCV <
      minProfitablePriceDiff eta₂ alphaDeltaV piCV := by
  rw [minProfitablePriceDiff_eq_div_sub h1.ne',
    minProfitablePriceDiff_eq_div_sub (h1.trans h12).ne']
  have hdiv : -(piCV + alphaDeltaV) / eta₂ < -(piCV + alphaDeltaV) / eta₁ :=
    div_lt_div_of_pos_left (neg_pos.mpr hneg) h1 h12
  linarith [neg_div eta₁ (piCV + alphaDeltaV), neg_div eta₂ (piCV + alphaDeltaV)]

/-- For a non-ideal ESR ($0 < \eta_b < 1$), $\hat{\pi}_v$ strictly increases with $\pi^c_v$
(`main_v4.tex:433`). -/
theorem minProfitablePriceDiff_strictMono_piCV {etaB alphaDeltaV piCV₁ piCV₂ : ℝ}
    (h0 : 0 < etaB) (h1 : etaB < 1) (hpi : piCV₁ < piCV₂) :
    minProfitablePriceDiff etaB alphaDeltaV piCV₁ <
      minProfitablePriceDiff etaB alphaDeltaV piCV₂ := by
  rw [minProfitablePriceDiff_def, minProfitablePriceDiff_def]
  have hcoeff : 0 < (1 - etaB) / etaB := div_pos (sub_pos.mpr h1) h0; nlinarith

end Papers.arxiv_2204_07281

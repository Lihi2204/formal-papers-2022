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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Residential EV Battery Model, Feasibility Set, and Operational Cost

Formalization of Sections II-A and II-B (lines 692--985) of `arXiv:2207.12664v1` under standard
Lean axioms: the customer EV charger parameter bundle `EVCharger`, apparent power and inverter
capacity constraint (`eq:q_bound`), departure feasibility, discrete-time SoC evolution
(`eq:SoC_instant`) and SoC box bounds (`eq:SoC_constraint`), prefix-sum matrix `prefixSumMatrix`
($M$), power rate bounds (`eq:p_bound`), charging demand constraint, grid-availability matrix
`availabilityMatrix` ($L_n$), block constraint system `batteryConstraintMatrix` ($F_n$) and
`batteryConstraintRhs` ($f_n$), the feasible set `evFeasibleSet` (`eq:feasible_set`) together with
Proposition `P:compact` (compactness and convexity), and the quadratic operational cost
`evOperationCost` (`eq:cost_func`) with convexity, strict convexity, and continuity.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2207_12664

/-- Design parameters for a residential electric vehicle charger. -/
@[ext]
structure EVCharger where
  /-- Arrival time index $a_n$. -/
  arrivalIdx : ℕ
  /-- Departure time index $d_n$. -/
  departureIdx : ℕ
  /-- Battery capacity $b_n$. -/
  batteryCap : ℝ
  /-- Inverter apparent-power capacity $\overline{s}_n$. -/
  inverterCap : ℝ
  /-- Initial state of charge $\hat{\sigma}_n$. -/
  socInit : ℝ
  /-- Target state of charge $\sigma_n^*$. -/
  socTarget : ℝ
  /-- Minimum state of charge $\underline{\sigma}_n$. -/
  socMin : ℝ
  /-- Maximum state of charge $\overline{\sigma}_n$. -/
  socMax : ℝ
  /-- Minimum charging rate $\underline{p}_n$. -/
  rateMin : ℝ
  /-- Maximum charging rate $\overline{p}_n$. -/
  rateMax : ℝ
  /-- Regularization coefficient $\kappa_n$. -/
  regCoeff : ℝ

section Constraints

/-- Squared apparent power $s_n(t)^2 = p_n(t)^2 + q_n(t)^2$ at time step `t`. -/
def apparentPowerSq {T : ℕ} (p q : Fin T → ℝ) (t : Fin T) : ℝ :=
  p t ^ 2 + q t ^ 2

theorem apparentPowerSq_def {T : ℕ} (p q : Fin T → ℝ) :
    apparentPowerSq p q = fun t ↦ p t ^ 2 + q t ^ 2 := by rfl

@[simp, grind =]
theorem apparentPowerSq_apply {T : ℕ} (p q : Fin T → ℝ) (t : Fin T) :
    apparentPowerSq p q t = p t ^ 2 + q t ^ 2 := by rfl

/-- Inverter apparent-power bound `eq:q_bound`: $p_n(t)^2 + q_n(t)^2 \le \overline{s}_n^2$
for all $t$. -/
def IsInverterCapBounded {T : ℕ} (ev : EVCharger) (p q : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, p t ^ 2 + q t ^ 2 ≤ ev.inverterCap ^ 2

theorem isInverterCapBounded_def {T : ℕ} (ev : EVCharger) (p q : Fin T → ℝ) :
    IsInverterCapBounded ev p q ↔ ∀ t : Fin T, p t ^ 2 + q t ^ 2 ≤ ev.inverterCap ^ 2 :=
  Iff.rfl

@[simp]
theorem isInverterCapBounded_iff {T : ℕ} (ev : EVCharger) (p q : Fin T → ℝ) :
    IsInverterCapBounded ev p q ↔ ∀ t : Fin T, p t ^ 2 + q t ^ 2 ≤ ev.inverterCap ^ 2 :=
  Iff.rfl

/-- Departure feasibility condition $\sigma_n^* \le \hat{\sigma}_n + \Delta (d_n - a_n)
\overline{p}_n$. -/
def IsDepartureFeasible (ev : EVCharger) (Δ : ℝ) : Prop :=
  ev.socTarget ≤ ev.socInit + Δ * ((ev.departureIdx : ℝ) - (ev.arrivalIdx : ℝ)) * ev.rateMax

theorem isDepartureFeasible_def (ev : EVCharger) (Δ : ℝ) :
    IsDepartureFeasible ev Δ ↔
      ev.socTarget ≤
        ev.socInit + Δ * ((ev.departureIdx : ℝ) - (ev.arrivalIdx : ℝ)) * ev.rateMax :=
  Iff.rfl

@[simp]
theorem isDepartureFeasible_iff (ev : EVCharger) (Δ : ℝ) :
    IsDepartureFeasible ev Δ ↔
      ev.socTarget ≤
        ev.socInit + Δ * ((ev.departureIdx : ℝ) - (ev.arrivalIdx : ℝ)) * ev.rateMax :=
  Iff.rfl

/-- Battery state of charge `eq:SoC_instant` at time step `t`:
$\sigma_n(t) = \hat{\sigma}_n + \Delta \sum_{j=0}^t p_n(j)$. -/
def socAt {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) (t : Fin T) : ℝ :=
  ev.socInit + Δ * ∑ j : Fin T with j ≤ t, p j

theorem socAt_def {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) :
    socAt ev Δ p = fun t ↦ ev.socInit + Δ * ∑ j : Fin T with j ≤ t, p j := by rfl

@[simp, grind =]
theorem socAt_apply {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) (t : Fin T) :
    socAt ev Δ p t = ev.socInit + Δ * ∑ j : Fin T with j ≤ t, p j := by rfl

/-- Battery state-of-charge box constraints `eq:SoC_constraint`:
$\underline{\sigma}_n \le \sigma_n(t) \le \overline{\sigma}_n$ for all $t$. -/
def IsSocBounded {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, ev.socMin ≤ socAt ev Δ p t ∧ socAt ev Δ p t ≤ ev.socMax

theorem isSocBounded_def {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) :
    IsSocBounded ev Δ p ↔
      ∀ t : Fin T, ev.socMin ≤ socAt ev Δ p t ∧ socAt ev Δ p t ≤ ev.socMax :=
  Iff.rfl

theorem isSocBounded_iff {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) :
    IsSocBounded ev Δ p ↔
      ∀ t : Fin T, ev.socMin ≤ socAt ev Δ p t ∧ socAt ev Δ p t ≤ ev.socMax :=
  Iff.rfl

/-- Lower-triangular all-ones prefix-sum matrix $M \in \mathbb{R}^{T \times T}$. -/
def prefixSumMatrix (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

theorem prefixSumMatrix_def (T : ℕ) :
    prefixSumMatrix T = Matrix.of fun i j ↦ if j ≤ i then 1 else 0 := by rfl

@[simp, grind =]
theorem prefixSumMatrix_apply (T : ℕ) (i j : Fin T) :
    prefixSumMatrix T i j = if j ≤ i then 1 else 0 := by rfl

/-- Applying `prefixSumMatrix T` to `p` computes cumulative sums up to each index `i`. -/
theorem prefixSumMatrix_mulVec {T : ℕ} (p : Fin T → ℝ) (i : Fin T) :
    (prefixSumMatrix T *ᵥ p) i = ∑ j : Fin T with j ≤ i, p j := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]

/-- Equivalence between `IsSocBounded` and the linear matrix inequalities involving
`prefixSumMatrix T` when `0 < Δ`. -/
theorem isSocBounded_iff_prefixSumMatrix {T : ℕ} {ev : EVCharger} {Δ : ℝ} (hΔ : 0 < Δ)
    {p : Fin T → ℝ} :
    IsSocBounded ev Δ p ↔
      ∀ t : Fin T,
        (ev.socMin - ev.socInit) / Δ ≤ (prefixSumMatrix T *ᵥ p) t ∧
          (prefixSumMatrix T *ᵥ p) t ≤ (ev.socMax - ev.socInit) / Δ := by
  rw [isSocBounded_iff]
  refine forall_congr' fun t ↦ ?_
  rw [socAt_apply, ← prefixSumMatrix_mulVec, div_le_iff₀' hΔ, le_div_iff₀' hΔ]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Charging power rate bounds `eq:p_bound`: $\underline{p}_n \le p_n(t) \le \overline{p}_n$
for all $t$. -/
def IsPowerBounded {T : ℕ} (ev : EVCharger) (p : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, ev.rateMin ≤ p t ∧ p t ≤ ev.rateMax

theorem isPowerBounded_def {T : ℕ} (ev : EVCharger) (p : Fin T → ℝ) :
    IsPowerBounded ev p ↔ ∀ t : Fin T, ev.rateMin ≤ p t ∧ p t ≤ ev.rateMax :=
  Iff.rfl

@[simp]
theorem isPowerBounded_iff {T : ℕ} (ev : EVCharger) (p : Fin T → ℝ) :
    IsPowerBounded ev p ↔ ∀ t : Fin T, ev.rateMin ≤ p t ∧ p t ≤ ev.rateMax :=
  Iff.rfl

/-- Terminal charging demand constraint $(\sigma_n^* - \hat{\sigma}_n) / \Delta \le
\sum_t p_n(t)$. -/
def IsDemandSatisfied {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) : Prop :=
  (ev.socTarget - ev.socInit) / Δ ≤ ∑ t : Fin T, p t

theorem isDemandSatisfied_def {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) :
    IsDemandSatisfied ev Δ p ↔ (ev.socTarget - ev.socInit) / Δ ≤ ∑ t : Fin T, p t :=
  Iff.rfl

@[simp]
theorem isDemandSatisfied_iff {T : ℕ} (ev : EVCharger) (Δ : ℝ) (p : Fin T → ℝ) :
    IsDemandSatisfied ev Δ p ↔ (ev.socTarget - ev.socInit) / Δ ≤ ∑ t : Fin T, p t :=
  Iff.rfl

/-- For `0 < T` and `0 < Δ`, `IsDemandSatisfied` is equivalent to reaching at least
`ev.socTarget` at the final time step `T - 1`. -/
theorem isDemandSatisfied_iff_socAt_last {T : ℕ} {ev : EVCharger} {Δ : ℝ}
    (hT : 0 < T) (hΔ : 0 < Δ) {p : Fin T → ℝ} :
    IsDemandSatisfied ev Δ p ↔
      ev.socTarget ≤ socAt ev Δ p ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := by
  have hfilter :
      (Finset.univ.filter fun j : Fin T ↦ j ≤ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) =
        Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    omega
  rw [isDemandSatisfied_iff, socAt_apply, hfilter, div_le_iff₀' hΔ]
  constructor <;> intro h <;> linarith

/-- Diagonal availability matrix $L_n \in \mathbb{R}^{T \times T}$ with entry `1` on the
diagonal when $a_n < i + 1 \le d_n$ and `0` otherwise. -/
def availabilityMatrix (T : ℕ) (ev : EVCharger) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j ↦
    if i = j ∧ ev.arrivalIdx < i.val + 1 ∧ i.val + 1 ≤ ev.departureIdx then 1 else 0

theorem availabilityMatrix_def (T : ℕ) (ev : EVCharger) :
    availabilityMatrix T ev =
      Matrix.of fun i j ↦
        if i = j ∧ ev.arrivalIdx < i.val + 1 ∧ i.val + 1 ≤ ev.departureIdx then 1 else 0 := by
  rfl

@[simp, grind =]
theorem availabilityMatrix_apply (T : ℕ) (ev : EVCharger) (i j : Fin T) :
    availabilityMatrix T ev i j =
      if i = j ∧ ev.arrivalIdx < i.val + 1 ∧ i.val + 1 ≤ ev.departureIdx then 1 else 0 := by
  rfl

private theorem one_sub_availabilityMatrix_mulVec {T : ℕ} (ev : EVCharger) (p : Fin T → ℝ)
    (i : Fin T) :
    ((1 - availabilityMatrix T ev) *ᵥ p) i =
      if ev.arrivalIdx < i.val + 1 ∧ i.val + 1 ≤ ev.departureIdx then 0 else p i := by
  rw [Matrix.mulVec, dotProduct]
  have hsingle : ∀ j : Fin T, j ≠ i →
      (1 - availabilityMatrix T ev) i j * p j = 0 := by
    intro j hji
    simp [Matrix.sub_apply, availabilityMatrix_apply, hji.symm]
  rw [Fintype.sum_eq_single i hsingle]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, availabilityMatrix_apply, true_and]
  split_ifs <;> ring

/-- Availability alignment constraint $(I - L_n) p_n = 0$ and $(I - L_n) q_n = 0$. -/
def IsAvailableAligned {T : ℕ} (ev : EVCharger) (p q : Fin T → ℝ) : Prop :=
  (1 - availabilityMatrix T ev) *ᵥ p = 0 ∧ (1 - availabilityMatrix T ev) *ᵥ q = 0

theorem isAvailableAligned_def {T : ℕ} (ev : EVCharger) (p q : Fin T → ℝ) :
    IsAvailableAligned ev p q ↔
      (1 - availabilityMatrix T ev) *ᵥ p = 0 ∧ (1 - availabilityMatrix T ev) *ᵥ q = 0 :=
  Iff.rfl

/-- Availability alignment holds iff `p` and `q` vanish outside the grid-connected window
$(a_n, d_n]$. -/
theorem isAvailableAligned_iff {T : ℕ} {ev : EVCharger} {p q : Fin T → ℝ} :
    IsAvailableAligned ev p q ↔
      ∀ t : Fin T, (t.val + 1 ≤ ev.arrivalIdx ∨ ev.departureIdx < t.val + 1) →
        p t = 0 ∧ q t = 0 := by
  rw [isAvailableAligned_def]
  have hvec : ∀ v : Fin T → ℝ,
      (1 - availabilityMatrix T ev) *ᵥ v = 0 ↔
        ∀ t : Fin T, (t.val + 1 ≤ ev.arrivalIdx ∨ ev.departureIdx < t.val + 1) → v t = 0 := by
    intro v
    rw [funext_iff]
    refine forall_congr' fun t ↦ ?_
    rw [Pi.zero_apply, one_sub_availabilityMatrix_mulVec]
    split_ifs with hwin
    · exact ⟨fun _ _ ↦ by omega, fun _ ↦ rfl⟩
    · have hout : t.val + 1 ≤ ev.arrivalIdx ∨ ev.departureIdx < t.val + 1 := by omega
      exact ⟨fun h _ ↦ h, fun h ↦ h hout⟩
  rw [hvec p, hvec q]
  exact ⟨fun ⟨hp, hq⟩ t ht ↦ ⟨hp t ht, hq t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩⟩

/-- When `ev.arrivalIdx = 0` and `ev.departureIdx = T`, the availability matrix is `1`. -/
theorem availabilityMatrix_eq_one_of_zero_horizon {T : ℕ} {ev : EVCharger}
    (ha : ev.arrivalIdx = 0) (hd : ev.departureIdx = T) :
    availabilityMatrix T ev = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hi : ev.arrivalIdx < i.val + 1 ∧ i.val + 1 ≤ ev.departureIdx := by
      have hlt := i.isLt
      omega
    simp [hi]
  · simp [hij]

end Constraints

section BlockSystem

/-- Row index type for the 9-block EV battery linear inequality system $F_n (p, q) \ge f_n$. -/
abbrev EVConstraintRow (T : ℕ) : Type :=
  Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T ⊕ Unit ⊕ Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T

/-- Constraint matrix $F_n \in \mathbb{R}^{\mathrm{EVConstraintRow}\, T \times 2T}$ collecting
power bounds, SoC bounds, demand, and availability constraints. -/
def batteryConstraintMatrix (T : ℕ) (ev : EVCharger) :
    Matrix (EVConstraintRow T) (Fin T ⊕ Fin T) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl i => Sum.elim ((1 : Matrix (Fin T) (Fin T) ℝ) i) 0 c
    | .inr (.inl i) => Sum.elim ((-1 : Matrix (Fin T) (Fin T) ℝ) i) 0 c
    | .inr (.inr (.inl i)) => Sum.elim (prefixSumMatrix T i) 0 c
    | .inr (.inr (.inr (.inl i))) => Sum.elim ((-prefixSumMatrix T) i) 0 c
    | .inr (.inr (.inr (.inr (.inl ())))) => Sum.elim (fun _ ↦ 1) 0 c
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) =>
        Sum.elim ((1 - availabilityMatrix T ev) i) 0 c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) =>
        Sum.elim ((availabilityMatrix T ev - 1) i) 0 c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) =>
        Sum.elim 0 ((1 - availabilityMatrix T ev) i) c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))) =>
        Sum.elim 0 ((availabilityMatrix T ev - 1) i) c

theorem batteryConstraintMatrix_def (T : ℕ) (ev : EVCharger) :
    batteryConstraintMatrix T ev =
      Matrix.of fun r c ↦ match r with
        | .inl i => Sum.elim ((1 : Matrix (Fin T) (Fin T) ℝ) i) 0 c
        | .inr (.inl i) => Sum.elim ((-1 : Matrix (Fin T) (Fin T) ℝ) i) 0 c
        | .inr (.inr (.inl i)) => Sum.elim (prefixSumMatrix T i) 0 c
        | .inr (.inr (.inr (.inl i))) => Sum.elim ((-prefixSumMatrix T) i) 0 c
        | .inr (.inr (.inr (.inr (.inl ())))) => Sum.elim (fun _ ↦ 1) 0 c
        | .inr (.inr (.inr (.inr (.inr (.inl i))))) =>
            Sum.elim ((1 - availabilityMatrix T ev) i) 0 c
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) =>
            Sum.elim ((availabilityMatrix T ev - 1) i) 0 c
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) =>
            Sum.elim 0 ((1 - availabilityMatrix T ev) i) c
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))) =>
            Sum.elim 0 ((availabilityMatrix T ev - 1) i) c := by rfl

theorem batteryConstraintMatrix_apply (T : ℕ) (ev : EVCharger) (r : EVConstraintRow T)
    (c : Fin T ⊕ Fin T) :
    batteryConstraintMatrix T ev r c = match r with
      | .inl i => Sum.elim ((1 : Matrix (Fin T) (Fin T) ℝ) i) 0 c
      | .inr (.inl i) => Sum.elim ((-1 : Matrix (Fin T) (Fin T) ℝ) i) 0 c
      | .inr (.inr (.inl i)) => Sum.elim (prefixSumMatrix T i) 0 c
      | .inr (.inr (.inr (.inl i))) => Sum.elim ((-prefixSumMatrix T) i) 0 c
      | .inr (.inr (.inr (.inr (.inl ())))) => Sum.elim (fun _ ↦ 1) 0 c
      | .inr (.inr (.inr (.inr (.inr (.inl i))))) =>
          Sum.elim ((1 - availabilityMatrix T ev) i) 0 c
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) =>
          Sum.elim ((availabilityMatrix T ev - 1) i) 0 c
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) =>
          Sum.elim 0 ((1 - availabilityMatrix T ev) i) c
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))) =>
          Sum.elim 0 ((availabilityMatrix T ev - 1) i) c := by rfl

/-- Right-hand side vector $f_n$ for the battery linear inequality system
$F_n (p, q) \ge f_n$. -/
def batteryConstraintRhs (T : ℕ) (ev : EVCharger) (Δ : ℝ) : EVConstraintRow T → ℝ
  | .inl _ => ev.rateMin
  | .inr (.inl _) => -ev.rateMax
  | .inr (.inr (.inl _)) => (ev.socMin - ev.socInit) / Δ
  | .inr (.inr (.inr (.inl _))) => -((ev.socMax - ev.socInit) / Δ)
  | .inr (.inr (.inr (.inr (.inl ())))) => (ev.socTarget - ev.socInit) / Δ
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => 0

theorem batteryConstraintRhs_def (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    batteryConstraintRhs T ev Δ = fun r ↦ match r with
      | .inl _ => ev.rateMin
      | .inr (.inl _) => -ev.rateMax
      | .inr (.inr (.inl _)) => (ev.socMin - ev.socInit) / Δ
      | .inr (.inr (.inr (.inl _))) => -((ev.socMax - ev.socInit) / Δ)
      | .inr (.inr (.inr (.inr (.inl ())))) => (ev.socTarget - ev.socInit) / Δ
      | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => 0 := by rfl

theorem batteryConstraintRhs_apply (T : ℕ) (ev : EVCharger) (Δ : ℝ) (r : EVConstraintRow T) :
    batteryConstraintRhs T ev Δ r = match r with
      | .inl _ => ev.rateMin
      | .inr (.inl _) => -ev.rateMax
      | .inr (.inr (.inl _)) => (ev.socMin - ev.socInit) / Δ
      | .inr (.inr (.inr (.inl _))) => -((ev.socMax - ev.socInit) / Δ)
      | .inr (.inr (.inr (.inr (.inl ())))) => (ev.socTarget - ev.socInit) / Δ
      | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => 0 := by rfl

private theorem mulVec_sum_elim_left {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (r : Fin T) (p q : Fin T → ℝ) :
    (∑ c : Fin T ⊕ Fin T, Sum.elim (A r) 0 c * Sum.elim p q c) = (A *ᵥ p) r := by
  rw [Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct]

private theorem mulVec_sum_elim_right {T : ℕ} (B : Matrix (Fin T) (Fin T) ℝ)
    (r : Fin T) (p q : Fin T → ℝ) :
    (∑ c : Fin T ⊕ Fin T, Sum.elim (0 : Fin T → ℝ) (B r) c * Sum.elim p q c) = (B *ᵥ q) r := by
  rw [Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct]

private theorem batteryConstraintMatrix_mulVec {T : ℕ} (ev : EVCharger) (p q : Fin T → ℝ)
    (r : EVConstraintRow T) :
    (batteryConstraintMatrix T ev *ᵥ Sum.elim p q) r = match r with
      | .inl i => p i
      | .inr (.inl i) => -p i
      | .inr (.inr (.inl i)) => (prefixSumMatrix T *ᵥ p) i
      | .inr (.inr (.inr (.inl i))) => -(prefixSumMatrix T *ᵥ p) i
      | .inr (.inr (.inr (.inr (.inl ())))) => ∑ j : Fin T, p j
      | .inr (.inr (.inr (.inr (.inr (.inl i))))) =>
          ((1 - availabilityMatrix T ev) *ᵥ p) i
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) =>
          -((1 - availabilityMatrix T ev) *ᵥ p) i
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) =>
          ((1 - availabilityMatrix T ev) *ᵥ q) i
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))) =>
          -((1 - availabilityMatrix T ev) *ᵥ q) i := by
  rw [Matrix.mulVec, dotProduct]
  rcases r with i | i | i | i | ⟨⟩ | i | i | i | i <;>
    simp only [batteryConstraintMatrix_apply]
  · rw [mulVec_sum_elim_left, Matrix.one_mulVec]
  · rw [mulVec_sum_elim_left, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  · exact mulVec_sum_elim_left (prefixSumMatrix T) i p q
  · rw [mulVec_sum_elim_left, Matrix.neg_mulVec, Pi.neg_apply]
  · rw [Fintype.sum_sum_type]
    simp
  · exact mulVec_sum_elim_left (1 - availabilityMatrix T ev) i p q
  · rw [mulVec_sum_elim_left, ← neg_sub (1 : Matrix (Fin T) (Fin T) ℝ), Matrix.neg_mulVec,
      Pi.neg_apply]
  · exact mulVec_sum_elim_right (1 - availabilityMatrix T ev) i p q
  · rw [mulVec_sum_elim_right, ← neg_sub (1 : Matrix (Fin T) (Fin T) ℝ), Matrix.neg_mulVec,
      Pi.neg_apply]

/-- Equivalence between the stacked linear inequality system $F_n (p, q) \ge f_n$ and the
individual battery constraints (power bounds, SoC bounds, demand, and availability alignment)
when `0 < Δ`. -/
theorem batteryConstraint_iff {T : ℕ} {ev : EVCharger} {Δ : ℝ} (hΔ : 0 < Δ)
    {p q : Fin T → ℝ} :
    (∀ r : EVConstraintRow T,
      batteryConstraintRhs T ev Δ r ≤ (batteryConstraintMatrix T ev *ᵥ Sum.elim p q) r) ↔
      IsPowerBounded ev p ∧ IsSocBounded ev Δ p ∧ IsDemandSatisfied ev Δ p ∧
        IsAvailableAligned ev p q := by
  constructor
  · intro h
    have hp : IsPowerBounded ev p := by
      intro t
      have hmin := h (.inl t)
      have hmax := h (.inr (.inl t))
      rw [batteryConstraintRhs_apply, batteryConstraintMatrix_mulVec] at hmin hmax
      dsimp only at hmin hmax
      exact ⟨hmin, by linarith⟩
    have hsoc : IsSocBounded ev Δ p := by
      rw [isSocBounded_iff_prefixSumMatrix hΔ]
      intro t
      have hmin := h (.inr (.inr (.inl t)))
      have hmax := h (.inr (.inr (.inr (.inl t))))
      rw [batteryConstraintRhs_apply, batteryConstraintMatrix_mulVec] at hmin hmax
      dsimp only at hmin hmax
      exact ⟨hmin, by linarith⟩
    have hdem : IsDemandSatisfied ev Δ p := by
      have hsum := h (.inr (.inr (.inr (.inr (.inl ())))))
      rw [batteryConstraintRhs_apply, batteryConstraintMatrix_mulVec] at hsum
      dsimp only at hsum
      exact hsum
    have hal : IsAvailableAligned ev p q := by
      rw [isAvailableAligned_def]
      constructor
      · ext i
        have h1 := h (.inr (.inr (.inr (.inr (.inr (.inl i))))))
        have h2 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))
        rw [batteryConstraintRhs_apply, batteryConstraintMatrix_mulVec] at h1 h2
        dsimp only at h1 h2
        rw [Pi.zero_apply]
        exact le_antisymm (by linarith) h1
      · ext i
        have h1 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))
        have h2 := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))))
        rw [batteryConstraintRhs_apply, batteryConstraintMatrix_mulVec] at h1 h2
        dsimp only at h1 h2
        rw [Pi.zero_apply]
        exact le_antisymm (by linarith) h1
    exact ⟨hp, hsoc, hdem, hal⟩
  · rintro ⟨hp, hsoc, hdem, hal⟩ r
    rw [isPowerBounded_iff] at hp
    rw [isSocBounded_iff_prefixSumMatrix hΔ] at hsoc
    rw [isDemandSatisfied_iff] at hdem
    rw [isAvailableAligned_def] at hal
    rw [batteryConstraintRhs_apply, batteryConstraintMatrix_mulVec]
    rcases r with i | i | i | i | ⟨⟩ | i | i | i | i
    · exact (hp i).1
    · exact neg_le_neg (hp i).2
    · exact (hsoc i).1
    · exact neg_le_neg (hsoc i).2
    · exact hdem
    · simp [hal.1]
    · simp [hal.1]
    · simp [hal.2]
    · simp [hal.2]

end BlockSystem

section FeasibleSet

/-- Feasible set $\mathcal{F}_n$ (`eq:feasible_set`) of active/reactive power profile pairs
`(p, q)` satisfying $F_n (p, q) \ge f_n$ and the inverter apparent-power bound. -/
def evFeasibleSet (T : ℕ) (ev : EVCharger) (Δ : ℝ) : Set ((Fin T → ℝ) × (Fin T → ℝ)) :=
  { pq |
    (∀ r : EVConstraintRow T,
      batteryConstraintRhs T ev Δ r ≤ (batteryConstraintMatrix T ev *ᵥ Sum.elim pq.1 pq.2) r) ∧
      (∀ t : Fin T, pq.1 t ^ 2 + pq.2 t ^ 2 ≤ ev.inverterCap ^ 2) }

theorem evFeasibleSet_def (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    evFeasibleSet T ev Δ =
      { pq |
        (∀ r : EVConstraintRow T,
          batteryConstraintRhs T ev Δ r ≤
            (batteryConstraintMatrix T ev *ᵥ Sum.elim pq.1 pq.2) r) ∧
          (∀ t : Fin T, pq.1 t ^ 2 + pq.2 t ^ 2 ≤ ev.inverterCap ^ 2) } := by rfl

@[simp]
theorem mem_evFeasibleSet_iff {T : ℕ} {ev : EVCharger} {Δ : ℝ} {p q : Fin T → ℝ} :
    (p, q) ∈ evFeasibleSet T ev Δ ↔
      (∀ r : EVConstraintRow T,
        batteryConstraintRhs T ev Δ r ≤
          (batteryConstraintMatrix T ev *ᵥ Sum.elim p q) r) ∧
        (∀ t : Fin T, p t ^ 2 + q t ^ 2 ≤ ev.inverterCap ^ 2) :=
  Iff.rfl

/-- Characterization of `evFeasibleSet` in terms of the individual physical constraints when
`0 < Δ`. -/
theorem mem_evFeasibleSet_iff_constraints {T : ℕ} {ev : EVCharger} {Δ : ℝ} (hΔ : 0 < Δ)
    {p q : Fin T → ℝ} :
    (p, q) ∈ evFeasibleSet T ev Δ ↔
      IsPowerBounded ev p ∧ IsSocBounded ev Δ p ∧ IsDemandSatisfied ev Δ p ∧
        IsAvailableAligned ev p q ∧ IsInverterCapBounded ev p q := by
  rw [mem_evFeasibleSet_iff, batteryConstraint_iff hΔ, isInverterCapBounded_iff, and_assoc,
    and_assoc, and_assoc]

private def constraintRowLinear {T : ℕ} (ev : EVCharger) (r : EVConstraintRow T) :
    ((Fin T → ℝ) × (Fin T → ℝ)) →ₗ[ℝ] ℝ where
  toFun pq := (batteryConstraintMatrix T ev *ᵥ Sum.elim pq.1 pq.2) r
  map_add' pq₁ pq₂ := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Prod.fst_add, Prod.snd_add,
      Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c pq := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Prod.smul_fst, Prod.smul_snd,
      Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem continuous_constraintRow {T : ℕ} (ev : EVCharger) (r : EVConstraintRow T) :
    Continuous (constraintRowLinear ev r) := by
  have hcont : Continuous fun pq : (Fin T → ℝ) × (Fin T → ℝ) ↦
      (∑ j : Fin T, batteryConstraintMatrix T ev r (.inl j) * pq.1 j) +
        (∑ j : Fin T, batteryConstraintMatrix T ev r (.inr j) * pq.2 j) :=
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp continuous_snd))
  simpa [constraintRowLinear, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hcont

private theorem evFeasibleSet_eq_inter (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    evFeasibleSet T ev Δ =
      (⋂ r : EVConstraintRow T,
          { pq : (Fin T → ℝ) × (Fin T → ℝ) |
            batteryConstraintRhs T ev Δ r ≤ constraintRowLinear ev r pq }) ∩
        (⋂ t : Fin T,
          { pq : (Fin T → ℝ) × (Fin T → ℝ) |
            pq.1 t ^ 2 + pq.2 t ^ 2 ≤ ev.inverterCap ^ 2 }) := by
  ext ⟨p, q⟩
  simp [constraintRowLinear]

private theorem isClosed_evFeasibleSet (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    IsClosed (evFeasibleSet T ev Δ) := by
  rw [evFeasibleSet_eq_inter]
  refine (isClosed_iInter fun r ↦ ?_).inter (isClosed_iInter fun t ↦ ?_)
  · exact isClosed_le continuous_const (continuous_constraintRow ev r)
  · have hcont : Continuous fun pq : (Fin T → ℝ) × (Fin T → ℝ) ↦ pq.1 t ^ 2 + pq.2 t ^ 2 :=
      (((continuous_apply t).comp continuous_fst).pow 2).add
        (((continuous_apply t).comp continuous_snd).pow 2)
    exact isClosed_le hcont continuous_const

/-- Proposition `P:compact` (compactness): `evFeasibleSet T ev Δ` is compact. -/
theorem isCompact_evFeasibleSet (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    IsCompact (evFeasibleSet T ev Δ) := by
  let lo : (Fin T → ℝ) × (Fin T → ℝ) := (fun _ ↦ -|ev.inverterCap|, fun _ ↦ -|ev.inverterCap|)
  let hi : (Fin T → ℝ) × (Fin T → ℝ) := (fun _ ↦ |ev.inverterCap|, fun _ ↦ |ev.inverterCap|)
  refine (isCompact_Icc (a := lo) (b := hi)).of_isClosed_subset (isClosed_evFeasibleSet T ev Δ) ?_
  rintro ⟨p, q⟩ hpq
  rw [mem_evFeasibleSet_iff] at hpq
  have h1 : ∀ t : Fin T, -|ev.inverterCap| ≤ p t ∧ p t ≤ |ev.inverterCap| := by
    intro t
    rw [← abs_le, ← sq_le_sq]
    have hq := sq_nonneg (q t)
    linarith [hpq.2 t]
  have h2 : ∀ t : Fin T, -|ev.inverterCap| ≤ q t ∧ q t ≤ |ev.inverterCap| := by
    intro t
    rw [← abs_le, ← sq_le_sq]
    have hp := sq_nonneg (p t)
    linarith [hpq.2 t]
  exact ⟨⟨fun t ↦ (h1 t).1, fun t ↦ (h2 t).1⟩, ⟨fun t ↦ (h1 t).2, fun t ↦ (h2 t).2⟩⟩

/-- Proposition `P:compact` (convexity): `evFeasibleSet T ev Δ` is convex. -/
theorem convex_evFeasibleSet (T : ℕ) (ev : EVCharger) (Δ : ℝ) :
    Convex ℝ (evFeasibleSet T ev Δ) := by
  rw [evFeasibleSet_eq_inter]
  refine (convex_iInter fun r ↦ ?_).inter (convex_iInter fun t ↦ ?_)
  · exact convex_halfSpace_ge (constraintRowLinear ev r).isLinear _
  · intro x hx y hy a b ha hb hab
    have hsq : (a * x.1 t + b * y.1 t) ^ 2 + (a * x.2 t + b * y.2 t) ^ 2 =
        a * (x.1 t ^ 2 + x.2 t ^ 2) + b * (y.1 t ^ 2 + y.2 t ^ 2) -
          a * b * ((x.1 t - y.1 t) ^ 2 + (x.2 t - y.2 t) ^ 2) := by
      have h1 : (a + b) * (a * (x.1 t ^ 2 + x.2 t ^ 2) + b * (y.1 t ^ 2 + y.2 t ^ 2)) -
          a * b * ((x.1 t - y.1 t) ^ 2 + (x.2 t - y.2 t) ^ 2) =
          (a * x.1 t + b * y.1 t) ^ 2 + (a * x.2 t + b * y.2 t) ^ 2 := by ring
      rw [hab, one_mul] at h1
      exact h1.symm
    have hnonneg : 0 ≤ a * b * ((x.1 t - y.1 t) ^ 2 + (x.2 t - y.2 t) ^ 2) := by positivity
    have hx' : x.1 t ^ 2 + x.2 t ^ 2 ≤ ev.inverterCap ^ 2 := hx
    have hy' : y.1 t ^ 2 + y.2 t ^ 2 ≤ ev.inverterCap ^ 2 := hy
    have hle : a * (x.1 t ^ 2 + x.2 t ^ 2) + b * (y.1 t ^ 2 + y.2 t ^ 2) ≤
        ev.inverterCap ^ 2 := by nlinarith
    simpa [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using le_trans (by linarith) hle

end FeasibleSet

section OperationCost

/-- Operational cost $\Omega_n(p_n) = \Delta \eta^\top p_n + \kappa_n p_n^\top p_n$
(`eq:cost_func`). -/
def evOperationCost (T : ℕ) (ev : EVCharger) (Δ : ℝ) (price p : Fin T → ℝ) : ℝ :=
  Δ * dotProduct price p + ev.regCoeff * dotProduct p p

theorem evOperationCost_def (T : ℕ) (ev : EVCharger) (Δ : ℝ) (price : Fin T → ℝ) :
    evOperationCost T ev Δ price =
      fun p ↦ Δ * dotProduct price p + ev.regCoeff * dotProduct p p := by rfl

@[simp, grind =]
theorem evOperationCost_apply (T : ℕ) (ev : EVCharger) (Δ : ℝ) (price p : Fin T → ℝ) :
    evOperationCost T ev Δ price p =
      Δ * dotProduct price p + ev.regCoeff * dotProduct p p := by rfl

/-- Strict convexity of `evOperationCost` when the regularization parameter `ev.regCoeff` is
strictly positive. -/
theorem strictConvexOn_evOperationCost (T : ℕ) (ev : EVCharger) (Δ : ℝ) (price : Fin T → ℝ)
    (hκ : 0 < ev.regCoeff) :
    StrictConvexOn ℝ Set.univ (evOperationCost T ev Δ price) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [evOperationCost_apply, smul_eq_mul]
  have hlin : dotProduct price (a • x + b • y) =
      a * dotProduct price x + b * dotProduct price y := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hquad :
      (a * dotProduct x x + b * dotProduct y y) - dotProduct (a • x + b • y) (a • x + b • y) =
        a * b * ∑ t : Fin T, (x t - y t) ^ 2 := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    calc
      a * (x t * x t) + b * (y t * y t) - (a * x t + b * y t) * (a * x t + b * y t)
          = (a + b) * (a * (x t * x t) + b * (y t * y t)) -
              (a * x t + b * y t) * (a * x t + b * y t) := by rw [hab, one_mul]
      _ = a * b * (x t - y t) ^ 2 := by ring
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hxy
  have hpos_sum : 0 < ∑ t : Fin T, (x t - y t) ^ 2 :=
    Finset.sum_pos' (fun t _ ↦ sq_nonneg _)
      ⟨t₀, Finset.mem_univ t₀, sq_pos_of_ne_zero (sub_ne_zero.mpr ht₀)⟩
  have hdiff : 0 < ev.regCoeff * (a * b * ∑ t : Fin T, (x t - y t) ^ 2) :=
    mul_pos hκ (mul_pos (mul_pos ha hb) hpos_sum)
  have hcomb :
      a * (Δ * dotProduct price x + ev.regCoeff * dotProduct x x) +
          b * (Δ * dotProduct price y + ev.regCoeff * dotProduct y y) -
          (Δ * dotProduct price (a • x + b • y) +
            ev.regCoeff * dotProduct (a • x + b • y) (a • x + b • y)) =
        ev.regCoeff * (a * b * ∑ t : Fin T, (x t - y t) ^ 2) := by
    rw [hlin, ← hquad]
    ring
  linarith

/-- Convexity of `evOperationCost` when `0 ≤ ev.regCoeff`. -/
theorem convexOn_evOperationCost (T : ℕ) (ev : EVCharger) (Δ : ℝ) (price : Fin T → ℝ)
    (hκ : 0 ≤ ev.regCoeff) :
    ConvexOn ℝ Set.univ (evOperationCost T ev Δ price) := by
  rcases hκ.eq_or_lt with h0 | hpos
  · let L : (Fin T → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ Δ * dotProduct price p
        map_add' := fun p₁ p₂ ↦ by
          simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c p ↦ by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring }
    have heq : evOperationCost T ev Δ price = L := by
      ext p
      simp [evOperationCost_apply, ← h0, L]
      rfl
    rw [heq]
    exact L.convexOn convex_univ
  · exact (strictConvexOn_evOperationCost T ev Δ price hpos).convexOn

/-- Continuity of `evOperationCost`. -/
theorem continuous_evOperationCost (T : ℕ) (ev : EVCharger) (Δ : ℝ) (price : Fin T → ℝ) :
    Continuous (evOperationCost T ev Δ price) := by
  have hcont : Continuous fun p : Fin T → ℝ ↦
      Δ * (∑ t : Fin T, price t * p t) + ev.regCoeff * (∑ t : Fin T, p t * p t) :=
    (continuous_const.mul (continuous_finsetSum _ fun t _ ↦
      continuous_const.mul (continuous_apply t))).add
      (continuous_const.mul (continuous_finsetSum _ fun t _ ↦
        (continuous_apply t).mul (continuous_apply t)))
  rw [evOperationCost_def]
  simpa [dotProduct] using hcont

end OperationCost

end Papers.arxiv_2207_12664

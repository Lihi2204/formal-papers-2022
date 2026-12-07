module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2206_07006.MarginalAndNecessity
public import Papers.arxiv_2206_07006.FluidStability
public import Papers.arxiv_2206_07006.QueueingAndFluidLimit
public import Papers.arxiv_2206_07006.SlottedRing
public import Papers.arxiv_2206_07006.RelatedModels

/-!
# Stochastic Ring Network: Necessary and Sufficient Condition for Stability

Formalization of the main stability theorem (`\label{Thm: (main) stability of the model}` in
`Stability1_9_sec3.tex:189-198`), capacity monotonicity (`Stability1_9_sec1.tex:48-53`),
convexity of the stability region (`Stability1_9_sec3.tex:217-219`), explicit `L = 1`, `L = 2`,
and Figure 1 (`StableRegion.pdf`, `Stability1_9_sec3.tex:109-123, 200-228`) specializations and
intended-domain witnesses, unconditional global stability corollaries for the related models of
Section 6 (`Stability1_9_sec6.tex:65-69, 151-158`), and the supercritical divergence, transience,
and fixed-point properties of Section 7 (`Stability1_9_sec7.tex:38-76`, `\eqref{Eqn: unstable
system}`) of *Stability of a Stochastic Ring Network* (`arXiv:2206.07006v2`, Pieter Jacob Storm,
Wouter Kager, Michel Mandjes, Sem Borst), proved under standard Lean axioms.

## Main declarations

* `sufficiency_of_stability_condition`, `isStable_iff_forall_p_lt_marginal`,
  `isStable_iff_forall_p_lt_one_sub_sum`, `isStable_iff_forall_stationLoad_lt_one`,
  `multiclassKernel_isPositiveRecurrent_iff_forall_stationLoad_lt_one`: sufficiency and exact
  equivalence of `net.IsStable` with `∀ i, p_i < π_{i0} = 1 - ∑_j b_{ij} p_j` and `∀ i, ρ_i < 1`.
* `isStable_mono_arrivalProb`, `stabilityRegion`, `convex_stabilityRegion`,
  `zero_mem_stabilityRegion`, `stabilityRegion_subset_Ico`: capacity monotonicity in the arrival
  rates `p` and convexity of the stability polytope in `[0, 1)^L`.
* `oldRoundaboutKernel_isPositiveRecurrent_iff`, `slottedRingToRingNetworkLe_isStable_iff`:
  unconditional necessary and sufficient stability regions for the immediate-entry roundabout
  model and the `n ≤ c` slotted-ring model.
* `b_finOne`, `isStable_finOne_iff`, `b_finTwo_zero_one`, `b_finTwo_one_one`, `isStable_finTwo_iff`,
  `figure1Network`, `isStable_figure1Network_iff`,
  `exists_nondegenerate_figure1_stable_and_unstable`: explicit `L = 1` and `L = 2` formulas and
  concrete Figure 1 intended-domain witnesses.
* `ae_tendsto_multiclassNorm_atTop_of_one_lt_stationLoad`,
  `isTransient_multiclassKernel_of_one_lt_stationLoad`,
  `isTransient_roundaboutKernel_of_one_lt_stationLoad`,
  `marginalStationaryProb_solves_unstableSystem_of_isStable`: almost-sure linear queue divergence
  and Markov-chain transience in the supercritical regime `∃ i, 1 < ρ_i`, together with the
  Section 7 fixed-point characterization.

## Source correspondence

In `arXiv:2206.07006`:
* `Stability1_9_sec3.tex` (`\label{Thm: (main) stability of the model}`,
  `\label{fig: stable region}`): `sufficiency_of_stability_condition`,
  `isStable_iff_forall_p_lt_marginal`, `isStable_iff_forall_p_lt_one_sub_sum`,
  `isStable_iff_forall_stationLoad_lt_one`, `stabilityRegion`, `convex_stabilityRegion`,
  `b_finOne`, `isStable_finOne_iff`, `b_finTwo_zero_one`, `b_finTwo_one_one`, `isStable_finTwo_iff`,
  `figure1Network`, `isStable_figure1Network_iff`.
* `Stability1_9_sec1.tex` (system capacity monotonicity, lines 48–53): `isStable_mono_arrivalProb`.
* `Stability1_9_sec6.tex` (global stability of related models, lines 65–69 and 151–158):
  `slottedRingToRingNetworkLe_isStable_iff`, `oldRoundaboutKernel_isPositiveRecurrent_iff`.
* `Stability1_9_sec7.tex` (supercritical transience and `\eqref{Eqn: unstable system}`,
  lines 38–76): `ae_tendsto_multiclassNorm_atTop_of_one_lt_stationLoad`,
  `isTransient_multiclassKernel_of_one_lt_stationLoad`,
  `isTransient_roundaboutKernel_of_one_lt_stationLoad`,
  `marginalStationaryProb_solves_unstableSystem_of_isStable`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology Matrix Fin.NatCast

namespace Papers.arxiv_2206_07006

/-! ### 1. Main Stability Theorem -/

section MainTheorem

variable {L : ℕ} [NeZero L]

/-- **Sufficiency of the stability condition**: if `net.p i < marginalStationaryProb net i 0` for
every cell `i : Fin L`, then the stochastic ring network `net` is stable (`net.IsStable`). -/
theorem sufficiency_of_stability_condition (net : RingNetwork L)
    (h : ∀ i : Fin L, net.p i < marginalStationaryProb net i 0) : net.IsStable :=
  isStable_of_isFluidStable (stability_fluid_limit_model fun i ↦
    (stationLoad_lt_one_iff net i).mpr (h i))

/-- **Necessary and sufficient condition for stability**: the stochastic ring network `net` is
stable (`(roundaboutKernel net).IsPositiveRecurrent (emptyRoundaboutState L)`) if and only if
`net.p i < marginalStationaryProb net i 0` for every cell `i : Fin L`. -/
theorem isStable_iff_forall_p_lt_marginal (net : RingNetwork L) :
    net.IsStable ↔ ∀ i : Fin L, net.p i < marginalStationaryProb net i 0 :=
  ⟨necessity_of_stability_condition net, sufficiency_of_stability_condition net⟩

/-- **Explicit offered-load form of the main stability theorem**: `net.IsStable` holds if and only
if `net.p i < 1 - ∑ j : Fin L, b net i j * net.p j` for every cell `i : Fin L`. -/
theorem isStable_iff_forall_p_lt_one_sub_sum (net : RingNetwork L) :
    net.IsStable ↔ ∀ i : Fin L, net.p i < 1 - ∑ j : Fin L, b net i j * net.p j := by
  simp_rw [← marginalStationaryProb_zero]
  exact isStable_iff_forall_p_lt_marginal net

/-- **Multiclass load characterization of stability**: `net.IsStable` holds if and only if
`stationLoad net i < 1` for every station `i : Fin L`. -/
theorem isStable_iff_forall_stationLoad_lt_one (net : RingNetwork L) :
    net.IsStable ↔ ∀ i : Fin L, stationLoad net i < 1 := by
  rw [isStable_iff_forall_p_lt_marginal]
  exact forall_congr' fun i ↦ (stationLoad_lt_one_iff net i).symm

/-- **Multiclass positive recurrence characterization**: `multiclassKernel net` is positive
recurrent at `emptyMulticlassState L` if and only if `stationLoad net i < 1` for every `i`. -/
theorem multiclassKernel_isPositiveRecurrent_iff_forall_stationLoad_lt_one (net : RingNetwork L) :
    (multiclassKernel net).IsPositiveRecurrent (emptyMulticlassState L) ↔
      ∀ i : Fin L, stationLoad net i < 1 := by
  rw [← isStable_iff_multiclassKernel_isPositiveRecurrent, isStable_iff_forall_stationLoad_lt_one]

end MainTheorem

/-! ### 2. Capacity Monotonicity and Convexity of the Stability Polytope -/

section MonotonicityAndPolytope

variable {L : ℕ} [NeZero L]

private lemma sojournSurv_congr_q {net₁ net₂ : RingNetwork L} (hq : net₁.q = net₂.q)
    (j : Fin L) (k : ℕ) : sojournSurv net₁ j k = sojournSurv net₂ j k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sojournSurv_succ, sojournSurv_succ, ih, hq]

/-- Expected visit counts `b net i j` depend only on the departure probability matrix `net.q`. -/
theorem b_congr_q {net₁ net₂ : RingNetwork L} (hq : net₁.q = net₂.q) (i j : Fin L) :
    b net₁ i j = b net₂ i j := by
  rw [b_def, b_def, sojournSurv_congr_q hq, hq]

/-- **System capacity monotonicity**: if two ring networks `net₁` and `net₂` share the same
departure probabilities `q` and satisfy `net₁.p ≤ net₂.p` coordinatewise, then stability of `net₂`
implies stability of `net₁`. -/
theorem isStable_mono_arrivalProb {net₁ net₂ : RingNetwork L} (hq : net₁.q = net₂.q)
    (hp : ∀ i : Fin L, net₁.p i ≤ net₂.p i) (h₂ : net₂.IsStable) : net₁.IsStable := by
  rw [isStable_iff_forall_p_lt_one_sub_sum] at h₂ ⊢
  intro i
  have hsum : ∑ j : Fin L, b net₁ i j * net₁.p j ≤ ∑ j : Fin L, b net₂ i j * net₂.p j :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [b_congr_q hq i j]
      exact mul_le_mul_of_nonneg_left (hp j) (b_nonneg net₂ i j)
  linarith [hp i, h₂ i]

/-- Stability region `{p : Fin L → ℝ | (∀ i, 0 ≤ p i) ∧ ∀ i, p i < 1 - ∑ j, b net i j * p j}` of
arrival-rate vectors determined by the routing matrix `net.q`. -/
def stabilityRegion (net : RingNetwork L) : Set (Fin L → ℝ) :=
  {p | (∀ i : Fin L, 0 ≤ p i) ∧ ∀ i : Fin L, p i < 1 - ∑ j : Fin L, b net i j * p j}

/-- Membership in `stabilityRegion net` unfolds to nonnegativity and subcritical empty-cell
marginals. -/
theorem mem_stabilityRegion_iff (net : RingNetwork L) (p : Fin L → ℝ) :
    p ∈ stabilityRegion net ↔
      (∀ i : Fin L, 0 ≤ p i) ∧ ∀ i : Fin L, p i < 1 - ∑ j : Fin L, b net i j * p j := Iff.rfl

/-- Any `RingNetwork L` with routing matrix `net.q` is stable if and only if its arrival-rate
vector belongs to `stabilityRegion net`. -/
theorem isStable_iff_mem_stabilityRegion {net net' : RingNetwork L} (hq : net'.q = net.q) :
    net'.IsStable ↔ net'.p ∈ stabilityRegion net := by
  rw [isStable_iff_forall_p_lt_one_sub_sum, mem_stabilityRegion_iff]
  simp_rw [b_congr_q hq]
  exact ⟨fun h ↦ ⟨net'.p_nonneg, h⟩, fun h ↦ h.2⟩

/-- The stability region is contained in the half-open unit cube `[0, 1)^L`. -/
theorem stabilityRegion_subset_Ico (net : RingNetwork L) :
    stabilityRegion net ⊆ Set.univ.pi fun _ : Fin L ↦ Ico (0 : ℝ) 1 := by
  rintro p ⟨hp0, hp1⟩ i -
  refine ⟨hp0 i, ?_⟩
  have hsum_nn : 0 ≤ ∑ j : Fin L, b net i j * p j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (b_nonneg net i j) (hp0 j)
  linarith [hp1 i]

/-- The zero arrival-rate vector is a corner of `stabilityRegion net`. -/
theorem zero_mem_stabilityRegion (net : RingNetwork L) : (0 : Fin L → ℝ) ∈ stabilityRegion net :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- **Convexity of the stability region**: `stabilityRegion net` is a convex subset of `Fin L → ℝ`.
-/
theorem convex_stabilityRegion (net : RingNetwork L) : Convex ℝ (stabilityRegion net) := by
  rintro p₁ ⟨hp₁0, hp₁1⟩ p₂ ⟨hp₂0, hp₂1⟩ u v hu hv huv
  refine ⟨fun i ↦ add_nonneg (mul_nonneg hu (hp₁0 i)) (mul_nonneg hv (hp₂0 i)), fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : ∑ j : Fin L, b net i j * (u * p₁ j + v * p₂ j) =
      u * ∑ j : Fin L, b net i j * p₁ j + v * ∑ j : Fin L, b net i j * p₂ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simp [hp₂1 i]
  · have hu_lt := mul_lt_mul_of_pos_left (hp₁1 i) hu_pos
    have hv_le := mul_le_mul_of_nonneg_left (hp₂1 i).le hv
    linarith

end MonotonicityAndPolytope

/-! ### 3. Unconditional Stability Regions for Related Models (Section 6) -/

section RelatedModelCorollaries

/-- **Global stability region of the immediate-entry roundabout model**: for every `RingNetwork L`,
`oldRoundaboutKernel net` is positive recurrent at `emptyRoundaboutState L` if and only if
`net.p i < 1 - ∑ j : Fin L, b net i j * net.p j` for all `i : Fin L`. -/
theorem oldRoundaboutKernel_isPositiveRecurrent_iff {L : ℕ} [NeZero L] (net : RingNetwork L) :
    (oldRoundaboutKernel net).IsPositiveRecurrent (emptyRoundaboutState L) ↔
      ∀ i : Fin L, net.p i < 1 - ∑ j : Fin L, b net i j * net.p j := by
  rw [← isStable_iff_oldRoundaboutKernel_isPositiveRecurrent, isStable_iff_forall_p_lt_one_sub_sum]

/-- **Unconditional `τ`-stability criterion for the `n ≤ c` slotted-ring model**: for `n ≤ c` and
sub-unit arrival intensities `sr.lam i < 1`, the embedded ring network
`slottedRingToRingNetworkLe sr hnc hlam` is stable if and only if
`sr.lam i < 1 - ∑ j : Fin n, slottedVisitProb sr i j * sr.lam j` for all `i : Fin n`. -/
theorem slottedRingToRingNetworkLe_isStable_iff {n c : ℕ} [NeZero n] [NeZero c]
    (sr : SlottedRingNetwork n c) (hnc : n ≤ c) (hlam : ∀ i : Fin n, sr.lam i < 1) :
    (slottedRingToRingNetworkLe sr hnc hlam).IsStable ↔
      ∀ i : Fin n, sr.lam i < 1 - ∑ j : Fin n, slottedVisitProb sr i j * sr.lam j := by
  rw [isStable_iff_forall_p_lt_marginal, slottedRingToRingNetworkLe_stability_iff]

end RelatedModelCorollaries

/-! ### 4. Explicit `L = 1`, `L = 2`, and Figure 1 Specializations & Witnesses -/

section SpecializationsAndFigure1

/-- For `L = 1`, the expected cell occupancy time of each vehicle is `b net 0 0 = (net.q 0 0)⁻¹`. -/
theorem b_finOne (net : RingNetwork 1) : b net 0 0 = (net.q 0 0)⁻¹ := by
  rw [b_def]
  have hsub : (0 - (0 + 1) : Fin 1).val = 0 := rfl
  rw [hsub, sojournSurv_zero, Fin.prod_univ_one]
  ring_nf

/-- For `L = 1`, `net` is stable if and only if `net.p 0 < 1 / (1 + (net.q 0 0)⁻¹)`. -/
theorem isStable_finOne_iff (net : RingNetwork 1) :
    net.IsStable ↔ net.p 0 < 1 / (1 + (net.q 0 0)⁻¹) := by
  rw [isStable_iff_forall_p_lt_one_sub_sum, Fin.forall_fin_one, Fin.sum_univ_one, b_finOne]
  have hq_pos : 0 < net.q 0 0 := by
    have hp := net.one_sub_prod_pos 0
    rw [Fin.prod_univ_one] at hp
    linarith
  have hden_pos : 0 < 1 + (net.q 0 0)⁻¹ := add_pos zero_lt_one (inv_pos.mpr hq_pos)
  rw [lt_div_iff₀ hden_pos]
  constructor <;> intro h <;> nlinarith

/-- For `L = 2`, the expected number of visits to cell `0` by a type-`1` vehicle (`b_{12}` in
1-based indexing) is `1 / (1 - (1 - q_{01}) (1 - q_{11}))`. -/
theorem b_finTwo_zero_one (net : RingNetwork 2) :
    b net 0 1 = 1 / (1 - (1 - net.q 0 1) * (1 - net.q 1 1)) := by
  rw [b_def]
  have hsub : (0 - (1 + 1) : Fin 2).val = 0 := rfl
  rw [hsub, sojournSurv_zero, Fin.prod_univ_two]

/-- For `L = 2`, the expected number of visits to cell `1` by a type-`1` vehicle (`b_{22}` in
1-based indexing) is `(1 - q_{01}) / (1 - (1 - q_{01}) (1 - q_{11}))`. -/
theorem b_finTwo_one_one (net : RingNetwork 2) :
    b net 1 1 = (1 - net.q 0 1) / (1 - (1 - net.q 0 1) * (1 - net.q 1 1)) := by
  rw [b_def]
  have hsub : (1 - (1 + 1) : Fin 2).val = 1 := rfl
  have hidx : (1 + 1 + (0 : Fin 2) : Fin 2) = 0 := rfl
  rw [hsub, sojournSurv_succ, sojournSurv_zero, one_mul, Nat.cast_zero, hidx, Fin.prod_univ_two]

/-- For `L = 2`, the expected number of visits to cell `1` by a type-`0` vehicle (`b_{21}` in
1-based indexing) is `1 / (1 - (1 - q_{00}) (1 - q_{10}))`. -/
theorem b_finTwo_one_zero (net : RingNetwork 2) :
    b net 1 0 = 1 / (1 - (1 - net.q 0 0) * (1 - net.q 1 0)) := by
  rw [b_def]
  have hsub : (1 - (0 + 1) : Fin 2).val = 0 := rfl
  rw [hsub, sojournSurv_zero, Fin.prod_univ_two]

/-- For `L = 2`, the expected number of visits to cell `0` by a type-`0` vehicle (`b_{11}` in
1-based indexing) is `(1 - q_{10}) / (1 - (1 - q_{00}) (1 - q_{10}))`. -/
theorem b_finTwo_zero_zero (net : RingNetwork 2) :
    b net 0 0 = (1 - net.q 1 0) / (1 - (1 - net.q 0 0) * (1 - net.q 1 0)) := by
  rw [b_def]
  have hsub : (0 - (0 + 1) : Fin 2).val = 1 := rfl
  have hidx : (0 + 1 + (0 : Fin 2) : Fin 2) = 1 := rfl
  rw [hsub, sojournSurv_succ, sojournSurv_zero, one_mul, Nat.cast_zero, hidx, Fin.prod_univ_two]

/-- For `L = 2`, `net` is stable if and only if
`p_0 < (1 - b_{01} p_1) (1 + b_{00})⁻¹` and `p_1 < (1 - b_{10} p_0) (1 + b_{11})⁻¹`. -/
theorem isStable_finTwo_iff (net : RingNetwork 2) :
    net.IsStable ↔
      net.p 0 < (1 - b net 0 1 * net.p 1) * (1 + b net 0 0)⁻¹ ∧
        net.p 1 < (1 - b net 1 0 * net.p 0) * (1 + b net 1 1)⁻¹ := by
  rw [isStable_iff_forall_p_lt_one_sub_sum, Fin.forall_fin_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hb00 : 0 < 1 + b net 0 0 := by linarith [b_nonneg net 0 0]
  have hb11 : 0 < 1 + b net 1 1 := by linarith [b_nonneg net 1 1]
  simp only [← div_eq_mul_inv, lt_div_iff₀ hb00, lt_div_iff₀ hb11]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1⟩; exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete two-cell ring network from Figure 1 (`StableRegion.pdf`): `L = 2`, `q_{11} = q_{12} =
3/4`, and `q_{21} = q_{22} = 1/2`, parameterized by external arrival rates `(p₁, p₂) ∈ [0, 1)²`. -/
noncomputable def figure1Network (p₁ p₂ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ < 1) : RingNetwork 2 where
  p := fun i ↦ if i = 0 then p₁ else p₂
  q := fun i _ ↦ if i = 0 then 3 / 4 else 1 / 2
  p_nonneg i := by split_ifs <;> assumption
  p_lt_one i := by split_ifs <;> assumption
  q_nonneg i _ := by split_ifs <;> norm_num
  q_le_one i _ := by split_ifs <;> norm_num
  prod_one_sub_q_lt_one _ := by rw [Fin.prod_univ_two]; norm_num

/-- **Exact linear inequalities for the Figure 1 stability region**: `figure1Network p₁ p₂ ...` is
stable if and only if `11 * p₁ + 8 * p₂ < 7` and `8 * p₁ + 9 * p₂ < 7` (bounding the polygon with
extreme corner `(1/5, 3/5)`). -/
theorem isStable_figure1Network_iff (p₁ p₂ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ < 1) :
    (figure1Network p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).IsStable ↔
      11 * p₁ + 8 * p₂ < 7 ∧ 8 * p₁ + 9 * p₂ < 7 := by
  let net := figure1Network p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1
  have hb00 : b net 0 0 = 4 / 7 := by rw [b_finTwo_zero_zero]; norm_num [net, figure1Network]
  have hb01 : b net 0 1 = 8 / 7 := by rw [b_finTwo_zero_one]; norm_num [net, figure1Network]
  have hb10 : b net 1 0 = 8 / 7 := by rw [b_finTwo_one_zero]; norm_num [net, figure1Network]
  have hb11 : b net 1 1 = 2 / 7 := by rw [b_finTwo_one_one]; norm_num [net, figure1Network]
  rw [isStable_iff_forall_p_lt_one_sub_sum, Fin.forall_fin_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change (net.p 0 < 1 - (b net 0 0 * net.p 0 + b net 0 1 * net.p 1) ∧
    net.p 1 < 1 - (b net 1 0 * net.p 0 + b net 1 1 * net.p 1)) ↔ _
  rw [hb00, hb01, hb10, hb11]
  have hp0 : net.p 0 = p₁ := by simp [net, figure1Network]
  have hp1 : net.p 1 = p₂ := by simp [net, figure1Network]
  rw [hp0, hp1]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Intended-domain joint non-vacuity witness**: there exist two non-degenerate multi-cell
(`L = 2`) networks with Figure 1 routing (`0 < q_{ij} < 1` and `p_i > 0` at every cell) such that
the interior point `(p₁, p₂) = (1/10, 1/2)` is stable, fluid-stable, and admits a unique invariant
probability measure with cell marginals `marginalStationaryProb`, while `(p₁, p₂) = (1/2, 1/2)` has
supercritical load `1 < stationLoad` and is unstable. -/
theorem exists_nondegenerate_figure1_stable_and_unstable :
    ∃ (net_stab net_unstab : RingNetwork 2),
      (∀ i : Fin 2, 0 < net_stab.p i) ∧
      (∀ i j : Fin 2, 0 < net_stab.q i j ∧ net_stab.q i j < 1) ∧
      net_stab.IsStable ∧ IsFluidStable net_stab ∧
      (∃! π : Measure (RoundaboutState 2),
        IsProbabilityMeasure π ∧ (roundaboutKernel net_stab).Invariant π ∧
          ∀ (i : Fin 2) (c : Fin 3),
            π.real {s | (s i).2 = c} = marginalStationaryProb net_stab i c) ∧
      (∀ i : Fin 2, 0 < net_unstab.p i) ∧
      net_unstab.q = net_stab.q ∧
      (∃ i : Fin 2, 1 < stationLoad net_unstab i) ∧
      ¬ net_unstab.IsStable := by
  let net_stab := figure1Network (1 / 10) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let net_unstab := figure1Network (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hstab : net_stab.IsStable :=
    (isStable_figure1Network_iff _ _ _ _ _ _).mpr ⟨by norm_num, by norm_num⟩
  have hunstab : ¬ net_unstab.IsStable := by
    rw [isStable_figure1Network_iff]; norm_num
  have hrho_gt : 1 < stationLoad net_unstab 0 := by
    rw [stationLoad_eq_add_sum, Fin.sum_univ_two, b_finTwo_zero_zero, b_finTwo_zero_one]
    norm_num [net_unstab, figure1Network]
  refine ⟨net_stab, net_unstab, ?_, ?_, hstab,
    stability_fluid_limit_model ((isStable_iff_forall_stationLoad_lt_one net_stab).mp hstab),
    marginal_stationary_distribution net_stab hstab, ?_, rfl, ⟨0, hrho_gt⟩, hunstab⟩
  · intro i; fin_cases i <;> norm_num [net_stab, figure1Network]
  · intro i j; fin_cases i <;> norm_num [net_stab, figure1Network]
  · intro i; fin_cases i <;> norm_num [net_unstab, figure1Network]

end SpecializationsAndFigure1

/-! ### 5. Section 7 Concluding Remarks: Supercritical Divergence, Transience, and Fixed Point -/

section SupercriticalAndUnstableSystem

variable {L : ℕ} [NeZero L]

private lemma tendsto_sum_finset_atTop {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (F i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, F i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma serviceCount_le_time (net : RingNetwork L) (x : MulticlassState L)
    (ω : QueueingSampleSpace L) (t : ℕ) (c : NetworkClass L) :
    serviceCount net x ω t c ≤ t := by
  induction t with
  | zero => simp [(queueing_eq_three net x ω c).2.2]
  | succ t ih =>
    have hstep := (queueing_eq_three net x ω c).2.1 t
    omega

private lemma cumRouting_le_steps (net : RingNetwork L) (ω : QueueingSampleSpace L)
    (kl c : NetworkClass L) (n : ℕ) : cumRouting net ω kl c n ≤ n := by
  rw [cumRouting_def]
  calc ∑ m ∈ Finset.range n, routingVec net ω kl m c
      ≤ ∑ _m ∈ Finset.range n, 1 := Finset.sum_le_sum fun m _ ↦ by
        rcases kl with ⟨k, jkl⟩
        induction jkl using Fin.cases with
        | zero => rw [routingVec_zero]; split_ifs <;> omega
        | succ j => rw [routingVec_succ]; split_ifs <;> omega
    _ = n := by simp

private lemma tendsto_routing_error_div_atTop {T : ℕ → ℕ} (hT : ∀ t, T t ≤ t)
    {C : ℕ → ℕ} (hC_le : ∀ n, C n ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hlim : Tendsto (fun n : ℕ ↦ (C n : ℝ) / (n : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun t : ℕ ↦ ((C (T t) : ℝ) - p * (T t : ℝ)) / (t : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hlim (ε / 2) (half_pos hε)
  let M : ℕ := max M₀ 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((1 + p) * (M : ℝ)) / (ε / 2))
  let N : ℕ := max N₀ 1
  refine ⟨N, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right N₀ 1).trans ht))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos]
  by_cases hM : T t < M
  · have hCT : (C (T t) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr ((hC_le (T t)).trans hM.le)
    have hTt : (T t : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM.le
    have hpT : 0 ≤ p * (T t : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
    have hpM : p * (T t : ℝ) ≤ p * (M : ℝ) := mul_le_mul_of_nonneg_left hTt hp0
    have hC0 : (0 : ℝ) ≤ (C (T t) : ℝ) := Nat.cast_nonneg _
    have habs : |(C (T t) : ℝ) - p * (T t : ℝ)| ≤ (1 + p) * (M : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have htN₀ : (N₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ((le_max_left N₀ 1).trans ht)
    have hdiv_lt : ((1 + p) * (M : ℝ)) / (t : ℝ) < ε / 2 := by
      have hnum_nn : 0 ≤ (1 + p) * (M : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg M)
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := (div_nonneg hnum_nn (half_pos hε).le).trans_lt hN₀
      have hN₀_lt : ((1 + p) * (M : ℝ)) / (N₀ : ℝ) < ε / 2 := by
        have h1 := (div_lt_iff₀ (half_pos hε)).mp hN₀
        exact (div_lt_iff₀ hN₀_pos).mpr (by linarith)
      exact (div_le_div_of_nonneg_left hnum_nn hN₀_pos htN₀).trans_lt hN₀_lt
    exact (div_le_div_of_nonneg_right habs ht_pos.le).trans_lt (hdiv_lt.trans (half_lt_self hε))
  · have hTM : M ≤ T t := not_lt.mp hM
    have hTM₀ : M₀ ≤ T t := (le_max_left M₀ 1).trans hTM
    have hT_pos : (0 : ℝ) < (T t : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M₀ 1).trans hTM))
    have hclose := hM₀ (T t) hTM₀
    rw [Real.dist_eq] at hclose
    have hrew : |(C (T t) : ℝ) - p * (T t : ℝ)| / (t : ℝ) =
        |(C (T t) : ℝ) / (T t : ℝ) - p| * ((T t : ℝ) / (t : ℝ)) := by
      have hsub : (C (T t) : ℝ) - p * (T t : ℝ) =
          ((C (T t) : ℝ) / (T t : ℝ) - p) * (T t : ℝ) := by field_simp [hT_pos.ne']
      rw [hsub, abs_mul, abs_of_pos hT_pos, mul_div_assoc]
    have hrat_le : (T t : ℝ) / (t : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (hT t)) ht_pos.le
    rw [hrew]
    exact (mul_le_of_le_one_right (abs_nonneg _) hrat_le).trans_lt (hclose.trans (half_lt_self hε))

private lemma discrete_residual_eq (net : RingNetwork L) (x : MulticlassState L)
    (ω : QueueingSampleSpace L) (t : ℕ) (i₀ : Fin L) :
    let qVec : ℕ → NetworkClass L → ℝ := fun s c ↦ (queueLength net x ω s c : ℝ)
    let eVec : NetworkClass L → ℝ := fun c ↦ (exogArrivals net ω c t : ℝ)
    let errVec : NetworkClass L → ℝ := fun c ↦ ∑ kl : NetworkClass L,
      ((cumRouting net ω kl c (serviceCount net x ω t kl) : ℝ) -
        routingMatrix net kl c * (serviceCount net x ω t kl : ℝ))
    (incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ qVec t)) i₀ =
      (incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ qVec 0)) i₀ +
        (incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ eVec)) i₀ -
        ((t : ℝ) - (stationIdleTime net x ω t i₀ : ℝ)) +
        (incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ errVec)) i₀ := by
  intro qVec eVec errVec
  let tVec : NetworkClass L → ℝ := fun c ↦ (serviceCount net x ω t c : ℝ)
  have hq : qVec t = qVec 0 + eVec - ((1 - (routingMatrix net)ᵀ) *ᵥ tVec) + errVec := by
    ext c
    simp only [qVec, eVec, errVec, tVec, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [queueing_eq_one net x ω t c, Finset.sum_sub_distrib]
    ring
  have hF : (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ qVec t =
      (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ qVec 0 + (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ eVec -
        tVec + (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ errVec := by
    rw [hq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      inv_one_sub_routingMatrix_transpose, fundamentalMatrix_mul_one_sub_routingMatrix_transpose,
      Matrix.one_mulVec]
  have hC := congrFun (congrArg (incidenceMatrix L *ᵥ ·) hF) i₀
  rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
    Pi.add_apply] at hC
  have hinc : (incidenceMatrix L *ᵥ tVec) i₀ = (t : ℝ) - (stationIdleTime net x ω t i₀ : ℝ) := by
    rw [incidenceMatrix_mulVec_apply]
    dsimp [tVec]
    linarith [(queueing_eq_four net x ω i₀).1 t]
  linarith [hC, hinc]

private lemma discrete_residual_le_mul_norm (net : RingNetwork L) (y : MulticlassState L)
    (i₀ : Fin L) :
    (incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ
      fun c ↦ (multiclassQueue y c : ℝ))) i₀ ≤
      (1 + ∑ d : NetworkClass L, ∑ c : NetworkClass L, |fundamentalMatrix net d c|) *
        (multiclassNorm y : ℝ) := by
  let K : ℝ := 1 + ∑ d : NetworkClass L, ∑ c : NetworkClass L, |fundamentalMatrix net d c|
  rw [inv_one_sub_routingMatrix_transpose, incidenceMatrix_mulVec_apply]
  have hrow (j : Fin (L + 1)) :
      (fundamentalMatrix net *ᵥ fun c ↦ (multiclassQueue y c : ℝ)) (i₀, j) ≤
        ∑ c : NetworkClass L, |fundamentalMatrix net (i₀, j) c| * (multiclassQueue y c : ℝ) := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  calc ∑ j : Fin (L + 1), (fundamentalMatrix net *ᵥ fun c ↦ (multiclassQueue y c : ℝ)) (i₀, j)
      ≤ ∑ j : Fin (L + 1), ∑ c : NetworkClass L,
          |fundamentalMatrix net (i₀, j) c| * (multiclassQueue y c : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hrow j
    _ ≤ ∑ d : NetworkClass L, ∑ c : NetworkClass L,
          |fundamentalMatrix net d c| * (multiclassQueue y c : ℝ) := by
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun i : Fin L ↦ ∑ j : Fin (L + 1), ∑ c : NetworkClass L,
            |fundamentalMatrix net (i, j) c| * (multiclassQueue y c : ℝ))
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun c _ ↦
            mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
          (Finset.mem_univ i₀)
    _ = ∑ c : NetworkClass L,
          (∑ d : NetworkClass L, |fundamentalMatrix net d c|) * (multiclassQueue y c : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ c : NetworkClass L, K * (multiclassQueue y c : ℝ) := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hle : ∑ d : NetworkClass L, |fundamentalMatrix net d c| ≤
            ∑ d : NetworkClass L, ∑ c' : NetworkClass L, |fundamentalMatrix net d c'| :=
          Finset.sum_le_sum fun d _ ↦
            Finset.single_le_sum (f := fun c' : NetworkClass L ↦ |fundamentalMatrix net d c'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)
        dsimp [K]; linarith
    _ = K * (multiclassNorm y : ℝ) := by
        rw [← Finset.mul_sum, multiclassNorm_def, Nat.cast_sum]

/-- **Supercritical almost-sure queue divergence**: if `1 < stationLoad net i₀` at some station
`i₀ : Fin L`, then for every initial state `x : MulticlassState L`, almost surely under
`queueingMeasure L` the total queue length `multiclassNorm (queueStateProcess net x ω t)` tends to
`∞` as `t → ∞`. -/
theorem ae_tendsto_multiclassNorm_atTop_of_one_lt_stationLoad {net : RingNetwork L} {i₀ : Fin L}
    (hi₀ : 1 < stationLoad net i₀) (x : MulticlassState L) :
    ∀ᵐ ω ∂queueingMeasure L,
      Tendsto (fun t : ℕ ↦ multiclassNorm (queueStateProcess net x ω t)) atTop atTop := by
  filter_upwards [ae_slln_exogArrivals_and_cumRouting net] with ω ⟨hA, hR⟩
  let W : (NetworkClass L → ℝ) → ℝ :=
    fun v ↦ (incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ v)) i₀
  have hW_eq (v : NetworkClass L → ℝ) :
      W v = ∑ j : Fin (L + 1), ∑ c : NetworkClass L,
        ((1 - (routingMatrix net)ᵀ)⁻¹) (i₀, j) c * v c := by
    dsimp [W]; rw [incidenceMatrix_mulVec_apply]; rfl
  have hW_tendsto {u : ℕ → NetworkClass L → ℝ} {v : NetworkClass L → ℝ}
      (hu : ∀ c, Tendsto (fun t ↦ u t c) atTop (𝓝 (v c))) :
      Tendsto (fun t ↦ W (u t)) atTop (𝓝 (W v)) := by
    simp_rw [hW_eq]
    exact tendsto_sum_finset_atTop _ fun j _ ↦ tendsto_sum_finset_atTop _ fun c _ ↦
      tendsto_const_nhds.mul (hu c)
  have hW_smul (a : ℝ) (v : NetworkClass L → ℝ) : W (a • v) = a * W v := by
    dsimp [W]; rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  let qVec : ℕ → NetworkClass L → ℝ := fun s c ↦ (queueLength net x ω s c : ℝ)
  let eDiv : ℕ → NetworkClass L → ℝ := fun t c ↦ (exogArrivals net ω c t : ℝ) / (t : ℝ)
  let errDiv : ℕ → NetworkClass L → ℝ := fun t c ↦ ∑ kl : NetworkClass L,
    (((cumRouting net ω kl c (serviceCount net x ω t kl) : ℝ) -
      routingMatrix net kl c * (serviceCount net x ω t kl : ℝ)) / (t : ℝ))
  have he_lim : Tendsto (fun t ↦ W (eDiv t)) atTop (𝓝 (stationLoad net i₀)) := by
    have h := hW_tendsto hA
    rwa [show W (fluidArrivalVec net) = stationLoad net i₀ by
      dsimp [W]; rw [← trafficRate_def, ← stationLoad_def]] at h
  have herr_lim : Tendsto (fun t ↦ W (errDiv t)) atTop (𝓝 0) := by
    have h0 : ∀ c : NetworkClass L, Tendsto (fun t ↦ errDiv t c) atTop (𝓝 ((0 : NetworkClass L → ℝ)
        c)) := fun c ↦ by
      rw [Pi.zero_apply]
      simpa only [Finset.sum_const_zero] using tendsto_sum_finset_atTop Finset.univ fun kl _ ↦
        tendsto_routing_error_div_atTop (serviceCount_le_time net x ω · kl)
          (cumRouting_le_steps net ω kl c) (routingMatrix_nonneg net kl c) (hR kl c)
    have h := hW_tendsto h0
    have hW0 : W 0 = 0 := by simpa using hW_smul 0 0
    rwa [hW0] at h
  have h0_lim : Tendsto (fun t : ℕ ↦ W (qVec 0) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun t : ℕ ↦ W (qVec 0) / (t : ℝ) + W (eDiv t) - 1 + W (errDiv t))
      atTop (𝓝 (stationLoad net i₀ - 1)) := by
    have h := ((h0_lim.add he_lim).sub (tendsto_const_nhds (x := (1 : ℝ)))).add herr_lim
    simpa only [zero_add, add_zero] using h
  let δ : ℝ := (stationLoad net i₀ - 1) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hi₀)
  have hev_ge : ∀ᶠ t : ℕ in atTop, δ * (t : ℝ) ≤ W (qVec t) := by
    filter_upwards [eventually_ge_atTop 1,
      hcomb.eventually (eventually_gt_nhds (by dsimp [δ]; linarith : δ < stationLoad net i₀ - 1))]
      with t ht1 hgt
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht1)
    let eVec : NetworkClass L → ℝ := fun c ↦ (exogArrivals net ω c t : ℝ)
    let errVec : NetworkClass L → ℝ := fun c ↦ ∑ kl : NetworkClass L,
      ((cumRouting net ω kl c (serviceCount net x ω t kl) : ℝ) -
        routingMatrix net kl c * (serviceCount net x ω t kl : ℝ))
    have hid : W (qVec t) = W (qVec 0) + W eVec -
        ((t : ℝ) - (stationIdleTime net x ω t i₀ : ℝ)) + W errVec :=
      discrete_residual_eq net x ω t i₀
    have he_eq : W (eDiv t) * (t : ℝ) = W eVec := by
      have hsc : eDiv t = (t : ℝ)⁻¹ • eVec := by ext c; simp [eDiv, eVec, div_eq_inv_mul]
      rw [hsc, hW_smul, mul_comm _ (W eVec), inv_mul_cancel_right₀ ht_pos.ne']
    have herr_eq : W (errDiv t) * (t : ℝ) = W errVec := by
      have hsc : errDiv t = (t : ℝ)⁻¹ • errVec := by
        ext c
        simp only [errDiv, errVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, div_eq_inv_mul]
      rw [hsc, hW_smul, mul_comm _ (W errVec), inv_mul_cancel_right₀ ht_pos.ne']
    have hmul_gt := mul_lt_mul_of_pos_right hgt ht_pos
    have hexpand : (W (qVec 0) / (t : ℝ) + W (eDiv t) - 1 + W (errDiv t)) * (t : ℝ) =
        W (qVec 0) + W eVec - (t : ℝ) + W errVec := by
      rw [add_mul, sub_mul, add_mul, one_mul, div_mul_cancel₀ _ ht_pos.ne', he_eq, herr_eq]
    have hidle_nn : (0 : ℝ) ≤ (stationIdleTime net x ω t i₀ : ℝ) := Nat.cast_nonneg _
    linarith
  let K : ℝ := 1 + ∑ d : NetworkClass L, ∑ c : NetworkClass L, |fundamentalMatrix net d c|
  have hK_pos : 0 < K := by
    dsimp [K]
    have hnn : 0 ≤ ∑ d : NetworkClass L, ∑ c : NetworkClass L, |fundamentalMatrix net d c| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hev_ge
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt ((K * (B : ℝ)) / δ)
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have hWq : δ * (t : ℝ) ≤ W (qVec t) := hT₁ t ((le_max_left T₁ T₂).trans ht)
  have ht2 : T₂ ≤ t := (le_max_right T₁ T₂).trans ht
  have hup : W (qVec t) ≤ K * (multiclassNorm (queueStateProcess net x ω t) : ℝ) := by
    simpa [W, qVec, queueLength_def, K] using
      discrete_residual_le_mul_norm net (queueStateProcess net x ω t) i₀
  have hKB : K * (B : ℝ) < δ * (t : ℝ) := by
    have hlt : K * (B : ℝ) < δ * (T₂ : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hT₂
      linarith
    exact hlt.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht2) hδ_pos.le)
  have hnorm_gt : (B : ℝ) < (multiclassNorm (queueStateProcess net x ω t) : ℝ) := by
    nlinarith
  exact (Nat.cast_lt.mp hnorm_gt).le

/-- **Supercritical transience of the multiclass queueing network**: if `1 < stationLoad net i₀`
at some station `i₀ : Fin L`, then every state `x : MulticlassState L` is transient under
`multiclassKernel net`. -/
theorem isTransient_multiclassKernel_of_one_lt_stationLoad {net : RingNetwork L} {i₀ : Fin L}
    (hi₀ : 1 < stationLoad net i₀) (x : MulticlassState L) :
    (multiclassKernel net).IsTransient x := by
  rw [Kernel.isTransient_iff]
  intro hrec
  have hlaw := hasLaw_queueStateProcess net x
  have hset : MeasurableSet {ω : ℕ → MulticlassState L |
      Tendsto (fun t : ℕ ↦ multiclassNorm (ω t)) atTop atTop} := by
    have heq : {ω : ℕ → MulticlassState L |
        Tendsto (fun t : ℕ ↦ multiclassNorm (ω t)) atTop atTop} =
        ⋂ B : ℕ, ⋃ T : ℕ, ⋂ t ≥ T, (fun ω : ℕ → MulticlassState L ↦ ω t) ⁻¹'
          {y : MulticlassState L | B ≤ multiclassNorm y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, tendsto_atTop_atTop, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_preimage]
    rw [heq]
    exact MeasurableSet.iInter fun B ↦ MeasurableSet.iUnion fun T ↦
      MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
        (Set.to_countable _).measurableSet.preimage (measurable_pi_apply t)
  have hae_div : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (multiclassKernel net),
      Tendsto (fun t : ℕ ↦ multiclassNorm (ω t)) atTop atTop := by
    rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable hset]
    exact ae_tendsto_multiclassNorm_atTop_of_one_lt_stationLoad hi₀ x
  have hae_inf := (multiclassKernel net).ae_infinite_setOf_eq_markovChainLaw_dirac
    (Kernel.isRecurrent_iff.mp hrec)
  obtain ⟨ω, hdiv, hinf⟩ := (hae_div.and hae_inf).exists
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hdiv (multiclassNorm x + 1)
  obtain ⟨t, htx, htT⟩ := hinf.exists_gt T
  have hle := hT t htT.le
  simp only [Set.mem_ofPred_eq] at htx
  rw [htx] at hle
  omega

/-- **Supercritical transience of the roundabout cellular automaton**: if `1 < stationLoad net i₀`
at some station `i₀ : Fin L`, then every state `s : RoundaboutState L` is transient under
`roundaboutKernel net`. -/
theorem isTransient_roundaboutKernel_of_one_lt_stationLoad {net : RingNetwork L} {i₀ : Fin L}
    (hi₀ : 1 < stationLoad net i₀) (s : RoundaboutState L) :
    (roundaboutKernel net).IsTransient s := by
  have htr := isTransient_multiclassKernel_of_one_lt_stationLoad hi₀ (stateEquiv L s)
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff] at htr ⊢
  intro hrec
  apply htr
  rw [← markovChainLaw_roundaboutKernel_map_stateEquiv net s]
  have hset : MeasurableSet {ω : ℕ → MulticlassState L |
      hittingAfter (fun n ω' ↦ ω' n) {stateEquiv L s} 1 ω ≠ ⊤} :=
    TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top
      (measurableSet_singleton (stateEquiv L s)) 1
  have hm_map : Measurable (fun (ω : ℕ → RoundaboutState L) t ↦ stateEquiv L (ω t)) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_of_countable _).comp (measurable_pi_apply t)
  rw [Measure.map_apply hm_map hset]
  convert hrec using 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff,
    Set.mem_singleton_iff, (stateEquiv L).injective.eq_iff]

-- `Stability1_9_sec7.tex:64-76` (`\eqref{Eqn: unstable system}`).
/-- When `net` is stable, the vector `i ↦ marginalStationaryProb net i 0` solves the truncated-rate
fixed-point system `π̃_{i0} = 1 - ∑_j b_{ij} min(π̃_{j0}, p_j)` with empty supercritical queue set
`{i | marginalStationaryProb net i 0 < net.p i} = ∅`. -/
theorem marginalStationaryProb_solves_unstableSystem_of_isStable {net : RingNetwork L}
    (hstab : net.IsStable) :
    (∀ i : Fin L, marginalStationaryProb net i 0 =
      1 - ∑ j : Fin L, b net i j * min (marginalStationaryProb net j 0) (net.p j)) ∧
      {i : Fin L | marginalStationaryProb net i 0 < net.p i} = ∅ := by
  have hp := (isStable_iff_forall_p_lt_marginal net).mp hstab
  refine ⟨fun i ↦ ?_, Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ lt_asymm (hp i) hi⟩
  rw [marginalStationaryProb_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [min_eq_right (hp j).le]

end SupercriticalAndUnstableSystem

end Papers.arxiv_2206_07006

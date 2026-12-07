module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
public import «Papers».arxiv_2206_03328.PoissonRemainder

/-!
# Stochastic Shortest Path (SSP) Bellman Equation and Hitting-Time Contraction

Formalizes the standing proper unichain MDP condition, the average-cost Q-factor optimality
equation and its equivalence with `ProbabilityTheory.IsAvgBellmanSol`, the Tsitsiklis–Bertsekas
hitting-time Lyapunov weight and policy-uniform taboo contraction modulus, the parametric SSP
Bellman operator and coupled SSP value iteration, piecewise-linear concavity and two-sided slope
bounds of the SSP fixed point `V_λ^*`, and equivalence with the average-cost Bellman equation at
`λ = β` from Sections 2.1–2.2 and 4.2 of `arXiv:2206.03328v2`.

## Main declarations

* `Papers.«arxiv-2206.03328».IsProperUnichainMDP`,
  `Papers.«arxiv-2206.03328».IsAvgQFactorSol`,
  `Papers.«arxiv-2206.03328».isAvgQFactorSol_of_isAvgBellmanSol`,
  `Papers.«arxiv-2206.03328».isAvgBellmanSol_of_isAvgQFactorSol`,
  `Papers.«arxiv-2206.03328».eq_optimalAverageCost_of_isAvgQFactorSol`:
  standing unichain reference-state condition and equivalence between average-cost Bellman and
  Q-factor solutions.
* `Papers.«arxiv-2206.03328».policyHitTime`,
  `Papers.«arxiv-2206.03328».sspStateWeight`,
  `Papers.«arxiv-2206.03328».one_add_sum_erase_mul_sspStateWeight_le`,
  `Papers.«arxiv-2206.03328».sspQWeight`,
  `Papers.«arxiv-2206.03328».sspContractionFactor`,
  `Papers.«arxiv-2206.03328».sum_erase_mul_sspStateWeight_le`:
  algebraic hitting-time Lyapunov weight and policy-uniform taboo contraction modulus.
* `Papers.«arxiv-2206.03328».sspValueOp`,
  `Papers.«arxiv-2206.03328».sspCoupledVI`,
  `Papers.«arxiv-2206.03328».sspVStar`,
  `Papers.«arxiv-2206.03328».policyHitCost`,
  `Papers.«arxiv-2206.03328».sspVStar_eq_inf'`,
  `Papers.«arxiv-2206.03328».concaveOn_sspVStar_apply`,
  `Papers.«arxiv-2206.03328».antitone_sspVStar_apply`,
  `Papers.«arxiv-2206.03328».sspVStar_sub_bounds`,
  `Papers.«arxiv-2206.03328».sspVStar_i₀_eq_zero_iff`,
  `Papers.«arxiv-2206.03328».isAvgBellmanSol_sspVStar_optimalAverageCost`:
  SSP Bellman contraction, piecewise-linear envelope representation, concavity, two-sided slope
  bounds, and average-cost Bellman equivalence at `λ = β`.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 2.1 (`\label{avg_v}`, lines 88–102): `IsProperUnichainMDP`, `IsAvgQFactorSol`, and
    equivalence with `ProbabilityTheory.IsAvgBellmanSol`.
  * Section 2.2 (`\label{ssp}`, `\label{ssp_vi}`, lines 110–125, 148–150) & Section 4.2
    (lines 387–394): `policyHitTime`, `sspStateWeight`, `sspContractionFactor`, `sspValueOp`,
    `sspCoupledVI`, `sspVStar`, `policyHitCost`, `sspVStar_eq_inf'`, `sspVStar_sub_bounds`,
    `sspVStar_i₀_eq_zero_iff`, `isAvgBellmanSol_sspVStar_optimalAverageCost`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2206_03328

/-! ### 1. Standing Proper Unichain Assumption & Average-Cost Q-Factors -/

section ProperUnichain

variable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]

/-- Standing proper unichain condition (`main.tex`, lines 94–95): `P` is a unichain MDP and the
designated reference state `i₀` has strictly positive stationary probability under every
deterministic stationary policy `d : S → U`. -/
def IsProperUnichainMDP (P : S → U → S → ℝ) (i₀ : S) : Prop :=
  ∃ hU : IsUnichainMDP P,
    ∀ d : S → U, 0 < policyStationary (hU.isUnichain_deterministic d) i₀

lemma isProperUnichainMDP_def (P : S → U → S → ℝ) (i₀ : S) :
    IsProperUnichainMDP P i₀ =
      (∃ hU : IsUnichainMDP P,
        ∀ d : S → U, 0 < policyStationary (hU.isUnichain_deterministic d) i₀) := by
  rfl

@[simp, grind =]
lemma isProperUnichainMDP_iff (P : S → U → S → ℝ) (i₀ : S) :
    IsProperUnichainMDP P i₀ ↔
      ∃ hU : IsUnichainMDP P,
        ∀ d : S → U, 0 < policyStationary (hU.isUnichain_deterministic d) i₀ := by
  rfl

/-- Underlying `IsUnichainMDP` proof extracted from `IsProperUnichainMDP`. -/
lemma IsProperUnichainMDP.isUnichainMDP {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) : IsUnichainMDP P :=
  let ⟨hU, _⟩ := hProp; hU

/-- Underlying transition-kernel proof extracted from `IsProperUnichainMDP`. -/
lemma IsProperUnichainMDP.isMDPTransitionKernel {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) : IsMDPTransitionKernel P :=
  hProp.isUnichainMDP.isMDPTransitionKernel

/-- Positivity of the stationary probability at `i₀` under any deterministic policy `d : S → U`. -/
lemma IsProperUnichainMDP.policyStationary_pos {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) :
    0 < policyStationary (hProp.isUnichainMDP.isUnichain_deterministic d) i₀ := by
  obtain ⟨_, hpos⟩ := hProp; exact hpos d

end ProperUnichain

section FinsetHelpers

private lemma inf'_sub_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    s.inf' hs (fun u ↦ f u - c) = s.inf' hs f - c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hmin]
    exact Finset.inf'_le (fun v ↦ f v - c) hu
  · exact Finset.le_inf' hs _ fun u hu ↦ by linarith [Finset.inf'_le f hu]

private lemma abs_inf'_sub_inf'_le_of_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {B : ℝ} (h : ∀ u ∈ s, |f u - g u| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  obtain ⟨u₁, hu₁, hmin₁⟩ := Finset.exists_mem_eq_inf' hs f
  obtain ⟨u₂, hu₂, hmin₂⟩ := Finset.exists_mem_eq_inf' hs g
  rw [abs_sub_le_iff]
  exact ⟨by linarith [Finset.inf'_le f hu₂, (abs_sub_le_iff.mp (h u₂ hu₂)).1],
    by linarith [Finset.inf'_le g hu₁, (abs_sub_le_iff.mp (h u₁ hu₁)).2]⟩

private lemma sum_mul_sub_eq {α : Type*} (s : Finset α) (w u v : α → ℝ) :
    (∑ j ∈ s, w j * u j) - (∑ j ∈ s, w j * v j) = ∑ j ∈ s, w j * (u j - v j) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm

end FinsetHelpers

section AvgQFactor

variable {S U : Type*} [Fintype S] [Fintype U] [Nonempty U]

/-- Average-cost Q-factor optimality equation (`main.tex`, line 100):
`Q(i, u) = k(i, u) + ∑_j P(i, u, j) min_v Q(j, v) - β` for all `(i, u) ∈ S × U`. -/
def IsAvgQFactorSol (P : S → U → S → ℝ) (k : S → U → ℝ) (β : ℝ) (Q : S × U → ℝ) : Prop :=
  ∀ i u, Q (i, u) =
    k i u + (∑ j : S, P i u j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) - β

lemma isAvgQFactorSol_def (P : S → U → S → ℝ) (k : S → U → ℝ) (β : ℝ) (Q : S × U → ℝ) :
    IsAvgQFactorSol P k β Q = (∀ i u, Q (i, u) =
      k i u + (∑ j : S, P i u j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) - β) :=
  by rfl

@[simp, grind =]
lemma isAvgQFactorSol_iff (P : S → U → S → ℝ) (k : S → U → ℝ) (β : ℝ) (Q : S × U → ℝ) :
    IsAvgQFactorSol P k β Q ↔ ∀ i u, Q (i, u) =
      k i u + (∑ j : S, P i u j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) - β :=
  by rfl

/-- An average-cost Bellman solution `(β, V)` induces an average-cost Q-factor solution
`Q(i, u) = k(i, u) + ∑_j P(i, u, j) V(j) - β` whose actionwise minimum recovers `V`. -/
theorem isAvgQFactorSol_of_isAvgBellmanSol {P : S → U → S → ℝ} {k : S → U → ℝ} {β : ℝ}
    {V : S → ℝ} (hV : IsAvgBellmanSol P k β V) :
    let Q : S × U → ℝ := fun p ↦ k p.1 p.2 + (∑ j : S, P p.1 p.2 j * V j) - β
    IsAvgQFactorSol P k β Q ∧
      ∀ i : S, Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (i, v)) = V i := by
  intro Q
  have hmin : ∀ i : S, Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (i, v)) = V i := fun i ↦ by
    dsimp only [Q]
    rw [inf'_sub_const, ← (isAvgBellmanSol_iff P k β V).mp hV i]
    ring
  refine ⟨(isAvgQFactorSol_iff P k β Q).mpr fun i u ↦ ?_, hmin⟩
  simp_rw [hmin]
  rfl

/-- Any average-cost Q-factor solution `(β, Q)` projects via `V(i) = min_v Q(i, v)` to an
average-cost Bellman solution `(β, V)`. -/
theorem isAvgBellmanSol_of_isAvgQFactorSol {P : S → U → S → ℝ} {k : S → U → ℝ} {β : ℝ}
    {Q : S × U → ℝ} (hQ : IsAvgQFactorSol P k β Q) :
    IsAvgBellmanSol P k β (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (i, v))) := by
  rw [isAvgBellmanSol_iff]
  intro i
  let V : S → ℝ := fun j ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))
  have hVi : V i = Finset.univ.inf' Finset.univ_nonempty
      (fun u ↦ (k i u + ∑ j : S, P i u j * V j) - β) :=
    congrArg (Finset.univ.inf' Finset.univ_nonempty)
      (funext fun u ↦ (isAvgQFactorSol_iff P k β Q).mp hQ i u)
  rw [inf'_sub_const] at hVi
  linarith

/-- On a unichain MDP, the scalar gain `β` of any average-cost Q-factor solution equals
`optimalAverageCost hU k`. -/
theorem eq_optimalAverageCost_of_isAvgQFactorSol [DecidableEq S] {P : S → U → S → ℝ}
    (hU : IsUnichainMDP P) {k : S → U → ℝ} {β : ℝ} {Q : S × U → ℝ}
    (hQ : IsAvgQFactorSol P k β Q) :
    β = optimalAverageCost hU k :=
  eq_optimalAverageCost_of_isAvgBellmanSol hU (isAvgBellmanSol_of_isAvgQFactorSol hQ)

end AvgQFactor

/-! ### 2. Tsitsiklis–Bertsekas Hitting-Time Weight & SSP Contraction -/

section PolicyHitTime

variable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]

private noncomputable def policyAuxCharge {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (j : S) : ℝ :=
  if j = i₀ then 1 - 1 / (hProp.isUnichainMDP.isUnichain_deterministic d).stationary i₀ else 1

private lemma stationary_dotProduct_policyAuxCharge {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) :
    (hProp.isUnichainMDP.isUnichain_deterministic d).stationary ⬝ᵥ
      policyAuxCharge hProp d = 0 := by
  let hPd := hProp.isUnichainMDP.isUnichain_deterministic d
  have hπ_pos : 0 < hPd.stationary i₀ := hProp.policyStationary_pos d
  have hrew : ∀ j : S, hPd.stationary j * policyAuxCharge hProp d j =
      hPd.stationary j - if j = i₀ then hPd.stationary j * (1 / hPd.stationary i₀) else 0 := by
    intro j; dsimp only [policyAuxCharge]; split_ifs <;> ring
  change ∑ j : S, hPd.stationary j * policyAuxCharge hProp d j = 0
  simp_rw [hrew, Finset.sum_sub_distrib, hPd.isProbDist_stationary.sum_eq_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_div, mul_inv_cancel₀ hπ_pos.ne', sub_self]

private noncomputable def policyZeroedHitTime {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (i : S) : ℝ :=
  let hPd := hProp.isUnichainMDP.isUnichain_deterministic d
  let h₀ := hPd.deviationMatrix *ᵥ policyAuxCharge hProp d
  h₀ i - h₀ i₀

private lemma policyZeroedHitTime_sub_sum_erase {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (i : S) :
    policyZeroedHitTime hProp d i -
        ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * policyZeroedHitTime hProp d j =
      policyAuxCharge hProp d i := by
  let hPd := hProp.isUnichainMDP.isUnichain_deterministic d
  let h₀ := hPd.deviationMatrix *ᵥ policyAuxCharge hProp d
  have hpoiss := congrFun (hPd.one_sub_mulVec_deviationMatrix_mulVec (policyAuxCharge hProp d)) i
  rw [stationary_dotProduct_policyAuxCharge hProp d, zero_smul, sub_zero,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hpoiss
  have hfull : ∑ j : S, P i (d i) j * policyZeroedHitTime hProp d j =
      ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * policyZeroedHitTime hProp d j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : policyZeroedHitTime hProp d i₀ = 0 := sub_self _
    rw [hi₀, mul_zero, zero_add]
  rw [← hfull]
  have hsplit : ∑ j : S, P i (d i) j * (h₀ j - h₀ i₀) =
      (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) *ᵥ h₀) i - h₀ i₀ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hProp.isMDPTransitionKernel.sum_eq_one i (d i), one_mul,
      Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  change (h₀ i - h₀ i₀) - ∑ j : S, P i (d i) j * (h₀ j - h₀ i₀) = _
  rw [hsplit]
  linarith

private lemma policyZeroedHitTime_nonneg {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (i : S) :
    0 ≤ policyZeroedHitTime hProp d i := by
  let τ := policyZeroedHitTime hProp d
  have hne : (Finset.univ : Finset S).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i_min, -, hmin_eq⟩ := Finset.exists_mem_eq_inf' hne τ
  have hle : ∀ j : S, τ i_min ≤ τ j := fun j ↦ hmin_eq ▸ Finset.inf'_le τ (Finset.mem_univ j)
  suffices 0 ≤ τ i_min from this.trans (hle i)
  by_contra hneg
  push Not at hneg
  have hne_i₀ : i_min ≠ i₀ := fun heq ↦ by
    have h0 : τ i₀ = 0 := sub_self _
    linarith [heq ▸ hneg]
  have heq_one : τ i_min - ∑ j ∈ Finset.univ.erase i₀, P i_min (d i_min) j * τ j = 1 := by
    simpa [policyAuxCharge, hne_i₀] using policyZeroedHitTime_sub_sum_erase hProp d i_min
  have hsum_ge : (∑ j ∈ Finset.univ.erase i₀, P i_min (d i_min) j) * τ i_min ≤
      ∑ j ∈ Finset.univ.erase i₀, P i_min (d i_min) j * τ j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hle j) (hProp.isMDPTransitionKernel.nonneg i_min (d i_min) j)
  have hP_le_one : ∑ j ∈ Finset.univ.erase i₀, P i_min (d i_min) j ≤ 1 := by
    have h1 := hProp.isMDPTransitionKernel.sum_eq_one i_min (d i_min)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h1
    linarith [hProp.isMDPTransitionKernel.nonneg i_min (d i_min) i₀]
  nlinarith

/-- Positive mean hitting time `h_d(i) ≥ 1` to the reference state `i₀` under deterministic
policy `d : S → U`, constructed algebraically from the deviation matrix of `P_d`. -/
noncomputable def policyHitTime {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (i : S) : ℝ :=
  1 + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * policyZeroedHitTime hProp d j

/-- Every state `i : S` has `1 ≤ policyHitTime hProp d i`. -/
theorem one_le_policyHitTime {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (i : S) :
    1 ≤ policyHitTime hProp d i := by
  rw [policyHitTime]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i₀) ↦
    mul_nonneg (hProp.isMDPTransitionKernel.nonneg i (d i) j)
      (policyZeroedHitTime_nonneg hProp d j)]

/-- Taboo first-step recurrence `h_d(i) = 1 + ∑_{j ≠ i₀} P(i, d(i), j) h_d(j)` for all `i : S`. -/
theorem policyHitTime_eq {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (i : S) :
    policyHitTime hProp d i =
      1 + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * policyHitTime hProp d j := by
  rw [policyHitTime]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun j hj ↦ congrArg (P i (d i) j * ·) ?_)
  have h := policyZeroedHitTime_sub_sum_erase hProp d j
  simp only [policyAuxCharge, Finset.ne_of_mem_erase hj, ↓reduceIte] at h
  rw [policyHitTime]; linarith

/-- Kac's return-time identity at `i₀`: `policyHitTime hProp d i₀ = 1 / π_d(i₀)`. -/
theorem policyHitTime_i₀ {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) :
    policyHitTime hProp d i₀ =
      1 / policyStationary (hProp.isUnichainMDP.isUnichain_deterministic d) i₀ := by
  have h := policyZeroedHitTime_sub_sum_erase hProp d i₀
  have hi₀ : policyZeroedHitTime hProp d i₀ = 0 := sub_self _
  rw [hi₀] at h
  simp only [policyAuxCharge, ↓reduceIte, policyStationary_apply] at h ⊢
  rw [policyHitTime]; linarith

end PolicyHitTime

section SSPWeightAndContraction

variable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [Nonempty U]

/-- Tsitsiklis–Bertsekas policy-uniform hitting-time Lyapunov weight
`w(i) = max_{d : S → U} h_d(i)` (`main.tex`, lines 148–149). -/
noncomputable def sspStateWeight {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (i : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun d : S → U ↦ policyHitTime hProp d i)

lemma sspStateWeight_def {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (i : S) :
    sspStateWeight hProp i =
      Finset.univ.sup' Finset.univ_nonempty (fun d : S → U ↦ policyHitTime hProp d i) := by
  rfl

lemma policyHitTime_le_sspStateWeight {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) (i : S) :
    policyHitTime hProp d i ≤ sspStateWeight hProp i :=
  Finset.le_sup' (fun d' : S → U ↦ policyHitTime hProp d' i) (Finset.mem_univ d)

/-- Lower bound `1 ≤ sspStateWeight hProp i` at every state `i : S`. -/
theorem one_le_sspStateWeight {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (i : S) :
    1 ≤ sspStateWeight hProp i := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact (one_le_policyHitTime hProp (fun _ ↦ u₀) i).trans
    (policyHitTime_le_sspStateWeight hProp (fun _ ↦ u₀) i)

/-- Strict positivity `IsPosWeight` instance for `sspStateWeight hProp`. -/
instance instIsPosWeight_sspStateWeight {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) :
    MeasureTheory.IsPosWeight (sspStateWeight hProp) :=
  MeasureTheory.isPosWeight_iff.mpr fun i ↦
    lt_of_lt_of_le zero_lt_one (one_le_sspStateWeight hProp i)

/-- **Bellman Lyapunov drift inequality** for `sspStateWeight`: for every state `i` and action `u`,
`1 + ∑_{j ≠ i₀} P(i, u, j) w(j) ≤ w(i)`. -/
theorem one_add_sum_erase_mul_sspStateWeight_le {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (i : S) (u : U) :
    1 + ∑ j ∈ Finset.univ.erase i₀, P i u j * sspStateWeight hProp j ≤
      sspStateWeight hProp i := by
  let w := sspStateWeight hProp
  have hex_max : ∀ s : S, ∃ a : U, ∀ b : U,
      ∑ j ∈ Finset.univ.erase i₀, P s b j * w j ≤
        ∑ j ∈ Finset.univ.erase i₀, P s a j * w j := fun s ↦ by
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun b : U ↦ ∑ j ∈ Finset.univ.erase i₀, P s b j * w j)
    exact ⟨a, fun b ↦ ha ▸ Finset.le_sup'
      (fun b' : U ↦ ∑ j ∈ Finset.univ.erase i₀, P s b' j * w j) (Finset.mem_univ b)⟩
  choose dStar hdStar using hex_max
  have hw_le_dStar : ∀ s : S,
      w s ≤ 1 + ∑ j ∈ Finset.univ.erase i₀, P s (dStar s) j * w j := fun s ↦ by
    refine Finset.sup'_le Finset.univ_nonempty _ fun d _ ↦ ?_
    rw [policyHitTime_eq hProp d s]
    have hmono : ∑ j ∈ Finset.univ.erase i₀, P s (d s) j * policyHitTime hProp d j ≤
        ∑ j ∈ Finset.univ.erase i₀, P s (d s) j * w j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (policyHitTime_le_sspStateWeight hProp d j)
        (hProp.isMDPTransitionKernel.nonneg s (d s) j)
    linarith [hdStar s (d s)]
  let hStar := policyHitTime hProp dStar
  let δ : S → ℝ := fun s ↦ w s - hStar s
  have hδ_le : ∀ s : S, δ s ≤ ∑ j ∈ Finset.univ.erase i₀, P s (dStar s) j * δ j := fun s ↦ by
    have hsub := sum_mul_sub_eq (Finset.univ.erase i₀) (P s (dStar s)) w hStar
    linarith [hw_le_dStar s, policyHitTime_eq hProp dStar s]
  let r : S → ℝ := fun s ↦ δ s / hStar s
  obtain ⟨s_max, -, hs_max⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩ r
  have hr_le : ∀ s : S, r s ≤ r s_max := fun s ↦ hs_max ▸ Finset.le_sup' r (Finset.mem_univ s)
  have hr_nonpos : r s_max ≤ 0 := by
    by_contra hr_pos
    push Not at hr_pos
    have hh_pos : 0 < hStar s_max :=
      lt_of_lt_of_le zero_lt_one (one_le_policyHitTime hProp dStar s_max)
    have hδ_eq : δ s_max = r s_max * hStar s_max := (div_mul_cancel₀ _ hh_pos.ne').symm
    have hsum_r : ∑ j ∈ Finset.univ.erase i₀, P s_max (dStar s_max) j * δ j ≤
        r s_max * (hStar s_max - 1) := by
      calc ∑ j ∈ Finset.univ.erase i₀, P s_max (dStar s_max) j * δ j
          ≤ ∑ j ∈ Finset.univ.erase i₀, P s_max (dStar s_max) j * (r s_max * hStar j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_policyHitTime hProp dStar j))).mp
                (hr_le j))
              (hProp.isMDPTransitionKernel.nonneg s_max (dStar s_max) j)
        _ = r s_max * ∑ j ∈ Finset.univ.erase i₀, P s_max (dStar s_max) j * hStar j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = r s_max * (hStar s_max - 1) := by
            congr 1; linarith [policyHitTime_eq hProp dStar s_max]
    linarith [hδ_le s_max]
  have hw_eq : ∀ s : S, w s = hStar s := fun s ↦ by
    have hhs : 0 < hStar s := lt_of_lt_of_le zero_lt_one (one_le_policyHitTime hProp dStar s)
    have hle1 : δ s ≤ 0 * hStar s := (div_le_iff₀ hhs).mp ((hr_le s).trans hr_nonpos)
    have hge1 : 0 ≤ δ s := sub_nonneg.mpr (policyHitTime_le_sspStateWeight hProp dStar s)
    dsimp only [δ] at hle1 hge1; linarith
  calc 1 + ∑ j ∈ Finset.univ.erase i₀, P i u j * w j
      ≤ 1 + ∑ j ∈ Finset.univ.erase i₀, P i (dStar i) j * w j := by linarith [hdStar i u]
    _ = 1 + ∑ j ∈ Finset.univ.erase i₀, P i (dStar i) j * hStar j := by simp_rw [hw_eq]
    _ = hStar i := (policyHitTime_eq hProp dStar i).symm
    _ = w i := (hw_eq i).symm

/-- State-action Lyapunov weight `sspQWeight hProp (i, u) = sspStateWeight hProp i` on `S × U`. -/
noncomputable def sspQWeight {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (p : S × U) : ℝ :=
  sspStateWeight hProp p.1

lemma sspQWeight_def {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (p : S × U) :
    sspQWeight hProp p = sspStateWeight hProp p.1 := by
  rfl

@[simp, grind =]
lemma sspQWeight_apply {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (p : S × U) :
    sspQWeight hProp p = sspStateWeight hProp p.1 := by
  rfl

/-- Lower bound `1 ≤ sspQWeight hProp p` at every state-action pair `p : S × U`. -/
theorem one_le_sspQWeight {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (p : S × U) :
    1 ≤ sspQWeight hProp p :=
  one_le_sspStateWeight hProp p.1

/-- Strict positivity `IsPosWeight` instance for `sspQWeight hProp`. -/
instance instIsPosWeight_sspQWeight {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) :
    MeasureTheory.IsPosWeight (sspQWeight hProp) :=
  MeasureTheory.isPosWeight_iff.mpr fun p ↦
    lt_of_lt_of_le zero_lt_one (one_le_sspQWeight hProp p)

/-- Policy-uniform SSP contraction modulus `γ = 1 - 1 / max_i w(i) ∈ [0, 1)`. -/
noncomputable def sspContractionFactor {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) : ℝ :=
  let _ : Nonempty S := ⟨i₀⟩
  1 - 1 / CoupledMarkovSA.maxWeight (sspStateWeight hProp)

lemma sspContractionFactor_def [Nonempty S] {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) :
    sspContractionFactor hProp = 1 - 1 / CoupledMarkovSA.maxWeight (sspStateWeight hProp) := by
  rfl

/-- Nonnegativity `0 ≤ sspContractionFactor hProp`. -/
theorem sspContractionFactor_nonneg {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) :
    0 ≤ sspContractionFactor hProp := by
  let _ : Nonempty S := ⟨i₀⟩
  have h1 : 1 ≤ CoupledMarkovSA.maxWeight (sspStateWeight hProp) :=
    (one_le_sspStateWeight hProp i₀).trans
      (CoupledMarkovSA.weight_le_maxWeight (sspStateWeight hProp) i₀)
  have hdiv : 1 / CoupledMarkovSA.maxWeight (sspStateWeight hProp) ≤ 1 :=
    div_le_one_of_le₀ h1 (by linarith)
  rw [sspContractionFactor_def]; linarith

/-- Strict contraction `sspContractionFactor hProp < 1`. -/
theorem sspContractionFactor_lt_one {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) :
    sspContractionFactor hProp < 1 := by
  let _ : Nonempty S := ⟨i₀⟩
  have hpos : 0 < 1 / CoupledMarkovSA.maxWeight (sspStateWeight hProp) :=
    div_pos zero_lt_one (CoupledMarkovSA.maxWeight_pos (sspStateWeight hProp))
  rw [sspContractionFactor_def]; linarith

/-- **Weighted taboo contraction inequality:** for every state `i` and action `u`,
`∑_{j ≠ i₀} P(i, u, j) w(j) ≤ sspContractionFactor hProp * w(i)`. -/
theorem sum_erase_mul_sspStateWeight_le {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (i : S) (u : U) :
    ∑ j ∈ Finset.univ.erase i₀, P i u j * sspStateWeight hProp j ≤
      sspContractionFactor hProp * sspStateWeight hProp i := by
  let _ : Nonempty S := ⟨i₀⟩
  let M := CoupledMarkovSA.maxWeight (sspStateWeight hProp)
  have hwi_le : sspStateWeight hProp i / M ≤ 1 :=
    (div_le_one (CoupledMarkovSA.maxWeight_pos (sspStateWeight hProp))).mpr
      (CoupledMarkovSA.weight_le_maxWeight (sspStateWeight hProp) i)
  have hlyap := one_add_sum_erase_mul_sspStateWeight_le hProp i u
  rw [sspContractionFactor_def]
  calc ∑ j ∈ Finset.univ.erase i₀, P i u j * sspStateWeight hProp j
      ≤ sspStateWeight hProp i - 1 := by linarith
    _ ≤ sspStateWeight hProp i - sspStateWeight hProp i / M := by linarith
    _ = (1 - 1 / M) * sspStateWeight hProp i := by ring

end SSPWeightAndContraction

/-! ### 3. SSP Value Iteration, Bellman Fixed Point, Concavity & Equivalence at `λ = β` -/

section SSPBellman

variable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [Nonempty U]

/-- Parametric SSP Bellman operator `T_λ` on `WeightedSupFun S (sspStateWeight hProp)`:
`(T_λ V)(i) = min_u [k(i, u) + ∑_{j ≠ i₀} P(i, u, j) V(j) - λ]` (`main.tex`, lines 115, 122). -/
noncomputable def sspValueOp {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    (V : WeightedSupFun S (sspStateWeight hProp)) :
    WeightedSupFun S (sspStateWeight hProp) :=
  (WeightedSupFun.toFunLinearEquiv S (sspStateWeight hProp)).symm fun i ↦
    Finset.univ.inf' Finset.univ_nonempty fun u ↦
      k i u + (∑ j ∈ Finset.univ.erase i₀, P i u j * V j) - lam

@[simp, grind =]
lemma sspValueOp_apply {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    (V : WeightedSupFun S (sspStateWeight hProp)) (i : S) :
    sspValueOp hProp k lam V i =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        k i u + (∑ j ∈ Finset.univ.erase i₀, P i u j * V j) - lam := by
  rfl

/-- Coupled SSP value iteration `(V_k, λ_k)` (`\label{ssp_vi}`, `main.tex`, lines 122–123):
`V_{n+1} = sspValueOp hProp k λ_n V_n` and `λ_{n+1} = λ_n + a(n) V_n(i₀)`. -/
noncomputable def sspCoupledVI {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (a : ℕ → ℝ)
    (V₀ : WeightedSupFun S (sspStateWeight hProp)) (lam₀ : ℝ) :
    ℕ → WeightedSupFun S (sspStateWeight hProp) × ℝ
  | 0 => (V₀, lam₀)
  | n + 1 =>
      let p := sspCoupledVI hProp k a V₀ lam₀ n
      (sspValueOp hProp k p.2 p.1, p.2 + a n * p.1 i₀)

@[simp, grind =]
lemma sspCoupledVI_zero {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (a : ℕ → ℝ)
    (V₀ : WeightedSupFun S (sspStateWeight hProp)) (lam₀ : ℝ) :
    sspCoupledVI hProp k a V₀ lam₀ 0 = (V₀, lam₀) := by
  rfl

@[simp, grind =]
lemma sspCoupledVI_succ {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (a : ℕ → ℝ)
    (V₀ : WeightedSupFun S (sspStateWeight hProp)) (lam₀ : ℝ) (n : ℕ) :
    sspCoupledVI hProp k a V₀ lam₀ (n + 1) =
      (sspValueOp hProp k (sspCoupledVI hProp k a V₀ lam₀ n).2
          (sspCoupledVI hProp k a V₀ lam₀ n).1,
        (sspCoupledVI hProp k a V₀ lam₀ n).2 +
          a n * (sspCoupledVI hProp k a V₀ lam₀ n).1 i₀) := by
  rfl

private lemma abs_sum_erase_mul_le {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (i : S) (u : U) {f : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j : S, |f j| ≤ C * sspStateWeight hProp j) :
    |∑ j ∈ Finset.univ.erase i₀, P i u j * f j| ≤
      (sspContractionFactor hProp * C) * sspStateWeight hProp i := by
  calc |∑ j ∈ Finset.univ.erase i₀, P i u j * f j|
      ≤ ∑ j ∈ Finset.univ.erase i₀, |P i u j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i₀, P i u j * |f j| :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hProp.isMDPTransitionKernel.nonneg i u j)]
    _ ≤ ∑ j ∈ Finset.univ.erase i₀, P i u j * (C * sspStateWeight hProp j) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hf j) (hProp.isMDPTransitionKernel.nonneg i u j)
    _ = C * ∑ j ∈ Finset.univ.erase i₀, P i u j * sspStateWeight hProp j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C * (sspContractionFactor hProp * sspStateWeight hProp i) :=
        mul_le_mul_of_nonneg_left (sum_erase_mul_sspStateWeight_le hProp i u) hC
    _ = (sspContractionFactor hProp * C) * sspStateWeight hProp i := by ring

/-- **Weighted supremum-norm contraction** of `sspValueOp`:
`‖sspValueOp hProp k lam V₁ - sspValueOp hProp k lam V₂‖ ≤ sspContractionFactor hProp * ‖V₁ - V₂‖`.
-/
theorem norm_sspValueOp_sub_le {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    (V₁ V₂ : WeightedSupFun S (sspStateWeight hProp)) :
    ‖sspValueOp hProp k lam V₁ - sspValueOp hProp k lam V₂‖ ≤
      sspContractionFactor hProp * ‖V₁ - V₂‖ := by
  refine (WeightedSupFun.norm_le_iff
    (mul_nonneg (sspContractionFactor_nonneg hProp) (norm_nonneg _))).mpr fun i ↦ ?_
  rw [WeightedSupFun.coe_sub, sspValueOp_apply, sspValueOp_apply]
  refine abs_inf'_sub_inf'_le_of_le Finset.univ_nonempty fun u _ ↦ ?_
  have hsub : (k i u + (∑ j ∈ Finset.univ.erase i₀, P i u j * V₁ j) - lam) -
      (k i u + (∑ j ∈ Finset.univ.erase i₀, P i u j * V₂ j) - lam) =
      ∑ j ∈ Finset.univ.erase i₀, P i u j * (V₁ - V₂) j := by
    have hsum := sum_mul_sub_eq (Finset.univ.erase i₀) (P i u) V₁ V₂
    simp_rw [WeightedSupFun.coe_sub]; linarith
  rw [hsub]
  exact abs_sum_erase_mul_le hProp i u (norm_nonneg _)
    (WeightedSupFun.abs_apply_le_norm_mul (V₁ - V₂))

/-- `ContractingWith` witness for `sspValueOp hProp k lam`. -/
theorem contractingWith_sspValueOp {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    ContractingWith ⟨sspContractionFactor hProp, sspContractionFactor_nonneg hProp⟩
      (sspValueOp hProp k lam) :=
  ⟨by exact_mod_cast sspContractionFactor_lt_one hProp,
    LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_sspValueOp_sub_le hProp k lam V₁ V₂⟩

/-- Unique fixed point `V_λ^*` of the SSP Bellman operator `sspValueOp hProp k lam`. -/
noncomputable def sspVStar {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    WeightedSupFun S (sspStateWeight hProp) :=
  let _ : Nonempty (WeightedSupFun S (sspStateWeight hProp)) := ⟨0⟩
  ContractingWith.fixedPoint (sspValueOp hProp k lam) (contractingWith_sspValueOp hProp k lam)

/-- Fixed-point identity `sspValueOp hProp k lam (sspVStar hProp k lam) = sspVStar hProp k lam`. -/
@[simp]
theorem sspValueOp_sspVStar {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    sspValueOp hProp k lam (sspVStar hProp k lam) = sspVStar hProp k lam :=
  let _ : Nonempty (WeightedSupFun S (sspStateWeight hProp)) := ⟨0⟩
  (contractingWith_sspValueOp hProp k lam).fixedPoint_isFixedPt

/-- Pointwise SSP Bellman equation satisfied by `sspVStar hProp k lam`. -/
theorem sspVStar_apply_eq {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) (i : S) :
    sspVStar hProp k lam i =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        k i u + (∑ j ∈ Finset.univ.erase i₀, P i u j * sspVStar hProp k lam j) - lam := by
  simpa only [sspValueOp_apply] using
    congrArg (fun V : WeightedSupFun S (sspStateWeight hProp) ↦ V i)
      (sspValueOp_sspVStar hProp k lam).symm

/-- Uniqueness of the fixed point of `sspValueOp hProp k lam`. -/
theorem eq_sspVStar_of_fixedPt {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    {V : WeightedSupFun S (sspStateWeight hProp)} (hV : sspValueOp hProp k lam V = V) :
    V = sspVStar hProp k lam :=
  let _ : Nonempty (WeightedSupFun S (sspStateWeight hProp)) := ⟨0⟩
  (contractingWith_sspValueOp hProp k lam).fixedPoint_unique hV

private lemma le_of_sub_le_sum_erase {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (d : S → U) {u v : S → ℝ}
    (hsub : ∀ s : S, u s - v s ≤ ∑ j ∈ Finset.univ.erase i₀, P s (d s) j * (u j - v j)) :
    ∀ s : S, u s ≤ v s := by
  let w := sspStateWeight hProp
  let δ : S → ℝ := fun s ↦ u s - v s
  let r : S → ℝ := fun s ↦ δ s / w s
  obtain ⟨s_max, -, hs_max⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩ r
  have hr_le : ∀ s : S, r s ≤ r s_max := fun s ↦ hs_max ▸ Finset.le_sup' r (Finset.mem_univ s)
  have hr_nonpos : r s_max ≤ 0 := by
    by_contra hr_pos
    push Not at hr_pos
    have hw_pos : 0 < w s_max := lt_of_lt_of_le zero_lt_one (one_le_sspStateWeight hProp s_max)
    have hδ_eq : δ s_max = r s_max * w s_max := (div_mul_cancel₀ _ hw_pos.ne').symm
    have hsum_le : ∑ j ∈ Finset.univ.erase i₀, P s_max (d s_max) j * δ j ≤
        r s_max * (sspContractionFactor hProp * w s_max) := by
      calc ∑ j ∈ Finset.univ.erase i₀, P s_max (d s_max) j * δ j
          ≤ ∑ j ∈ Finset.univ.erase i₀, P s_max (d s_max) j * (r s_max * w j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_sspStateWeight hProp j))).mp
                (hr_le j))
              (hProp.isMDPTransitionKernel.nonneg s_max (d s_max) j)
        _ = r s_max * ∑ j ∈ Finset.univ.erase i₀, P s_max (d s_max) j * w j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ r s_max * (sspContractionFactor hProp * w s_max) :=
            mul_le_mul_of_nonneg_left (sum_erase_mul_sspStateWeight_le hProp s_max (d s_max))
              hr_pos.le
    have hstrict : r s_max * (sspContractionFactor hProp * w s_max) < r s_max * w s_max :=
      mul_lt_mul_of_pos_left
        (mul_lt_of_lt_one_left hw_pos (sspContractionFactor_lt_one hProp)) hr_pos
    linarith [hsub s_max]
  intro s
  have hws : 0 < w s := lt_of_lt_of_le zero_lt_one (one_le_sspStateWeight hProp s)
  have hδs : δ s ≤ 0 * w s := (div_le_iff₀ hws).mp ((hr_le s).trans hr_nonpos)
  dsimp only [δ] at hδs; linarith

private noncomputable def policyTabooCostOp {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (d : S → U)
    (V : WeightedSupFun S (sspStateWeight hProp)) :
    WeightedSupFun S (sspStateWeight hProp) :=
  (WeightedSupFun.toFunLinearEquiv S (sspStateWeight hProp)).symm fun i ↦
    k i (d i) + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * V j

private lemma contractingWith_policyTabooCostOp {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (d : S → U) :
    ContractingWith ⟨sspContractionFactor hProp, sspContractionFactor_nonneg hProp⟩
      (policyTabooCostOp hProp k d) := by
  refine ⟨by exact_mod_cast sspContractionFactor_lt_one hProp,
    LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖policyTabooCostOp hProp k d V₁ - policyTabooCostOp hProp k d V₂‖ ≤
    sspContractionFactor hProp * ‖V₁ - V₂‖
  refine (WeightedSupFun.norm_le_iff
    (mul_nonneg (sspContractionFactor_nonneg hProp) (norm_nonneg _))).mpr fun i ↦ ?_
  have hsub : (policyTabooCostOp hProp k d V₁ - policyTabooCostOp hProp k d V₂) i =
      ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * (V₁ - V₂) j := by
    change (k i (d i) + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * V₁ j) -
        (k i (d i) + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * V₂ j) = _
    have hsum := sum_mul_sub_eq (Finset.univ.erase i₀) (P i (d i)) V₁ V₂
    simp_rw [WeightedSupFun.coe_sub]; linarith
  rw [hsub]
  exact abs_sum_erase_mul_le hProp i (d i) (norm_nonneg _)
    (WeightedSupFun.abs_apply_le_norm_mul (V₁ - V₂))

/-- Expected total cost until first return to `i₀` under deterministic policy `d : S → U`,
defined as the unique fixed point of `V(i) = k(i, d(i)) + ∑_{j ≠ i₀} P(i, d(i), j) V(j)`. -/
noncomputable def policyHitCost {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (d : S → U) (i : S) : ℝ :=
  let _ : Nonempty (WeightedSupFun S (sspStateWeight hProp)) := ⟨0⟩
  ContractingWith.fixedPoint (policyTabooCostOp hProp k d)
    (contractingWith_policyTabooCostOp hProp k d) i

/-- Taboo cost Bellman equation `C_d(i) = k(i, d(i)) + ∑_{j ≠ i₀} P(i, d(i), j) C_d(j)`. -/
theorem policyHitCost_eq {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (d : S → U) (i : S) :
    policyHitCost hProp k d i =
      k i (d i) + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * policyHitCost hProp k d j := by
  let _ : Nonempty (WeightedSupFun S (sspStateWeight hProp)) := ⟨0⟩
  exact congrArg (fun V : WeightedSupFun S (sspStateWeight hProp) ↦ V i)
    (contractingWith_policyTabooCostOp hProp k d).fixedPoint_isFixedPt.symm

/-- Uniqueness of `policyHitCost hProp k d` for the taboo cost equation. -/
theorem eq_policyHitCost_of_eq {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (d : S → U) {C : S → ℝ}
    (hC : ∀ i : S, C i = k i (d i) + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * C j) :
    C = policyHitCost hProp k d := by
  funext i
  refine le_antisymm (le_of_sub_le_sum_erase hProp d (fun s ↦ ?_) i)
    (le_of_sub_le_sum_erase hProp d (fun s ↦ ?_) i)
  · linarith [hC s, policyHitCost_eq hProp k d s,
      sum_mul_sub_eq (Finset.univ.erase i₀) (P s (d s)) C (policyHitCost hProp k d)]
  · linarith [hC s, policyHitCost_eq hProp k d s,
      sum_mul_sub_eq (Finset.univ.erase i₀) (P s (d s)) (policyHitCost hProp k d) C]

/-- Renewal-reward cycle-cost identity at `i₀` (`main.tex`, line 110):
`policyHitCost hProp k d i₀ = policyAverageCost k hPd / π_d(i₀)`. -/
theorem policyHitCost_i₀ {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (d : S → U) :
    policyHitCost hProp k d i₀ =
      policyAverageCost k (hProp.isUnichainMDP.isUnichain_deterministic d) /
        policyStationary (hProp.isUnichainMDP.isUnichain_deterministic d) i₀ := by
  let hPd := hProp.isUnichainMDP.isUnichain_deterministic d
  let g_d := policyAverageCost k hPd
  let π_d := hPd.stationary
  have hπ_pos : 0 < π_d i₀ := hProp.policyStationary_pos d
  let c_aux : S → ℝ := fun j ↦ if j = i₀ then k i₀ (d i₀) - g_d / π_d i₀ else k j (d j)
  have hdot : π_d ⬝ᵥ c_aux = 0 := by
    have hrew : ∀ j : S, π_d j * c_aux j =
        π_d j * k j (d j) - if j = i₀ then π_d j * (g_d / π_d i₀) else 0 := fun j ↦ by
      dsimp only [c_aux]; split_ifs with hj
      · subst hj; ring
      · ring
    change ∑ j : S, π_d j * c_aux j = 0
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_div_cancel₀ _ hπ_pos.ne']
    simp only [g_d, π_d, policyAverageCost_deterministic, policyStationary_apply, sub_self]
  let w₀ := hPd.deviationMatrix *ᵥ c_aux
  let u_d : S → ℝ := fun i ↦ w₀ i - w₀ i₀
  have hu_eq : ∀ i : S,
      u_d i - ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * u_d j = c_aux i := fun i ↦ by
    have hpoiss := congrFun (hPd.one_sub_mulVec_deviationMatrix_mulVec c_aux) i
    rw [hdot, zero_smul, sub_zero, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hpoiss
    have hu_i₀ : u_d i₀ = 0 := sub_self _
    have hfull : ∑ j : S, P i (d i) j * u_d j =
        ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * u_d j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hu_i₀, mul_zero, zero_add]
    rw [← hfull]
    have hsplit : ∑ j : S, P i (d i) j * (w₀ j - w₀ i₀) =
        (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) *ᵥ w₀) i - w₀ i₀ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hProp.isMDPTransitionKernel.sum_eq_one i (d i), one_mul,
        Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    change (w₀ i - w₀ i₀) - ∑ j : S, P i (d i) j * (w₀ j - w₀ i₀) = _
    rw [hsplit]; linarith
  let H_d : S → ℝ := fun i ↦ k i (d i) + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * u_d j
  have hH_fp : ∀ i : S, H_d i = k i (d i) + ∑ j ∈ Finset.univ.erase i₀, P i (d i) j * H_d j :=
    fun i ↦ congrArg (k i (d i) + ·) (Finset.sum_congr rfl fun j hj ↦ congrArg (P i (d i) j * ·)
      (by
        have h := hu_eq j
        simp only [c_aux, Finset.ne_of_mem_erase hj, ↓reduceIte] at h
        dsimp only [H_d]; linarith))
  have hi₀ := hu_eq i₀
  have hu_i₀ : u_d i₀ = 0 := sub_self _
  rw [hu_i₀] at hi₀
  simp only [c_aux, ↓reduceIte] at hi₀
  rw [← eq_policyHitCost_of_eq hProp k d hH_fp]
  dsimp only [H_d, g_d, π_d, policyStationary_apply] at hi₀ ⊢
  linarith

/-- **Explicit finite piecewise-linear envelope representation** (`main.tex`, line 119):
`sspVStar hProp k lam i = min_{d : S → U} (policyHitCost hProp k d i - lam * policyHitTime d i)`. -/
theorem sspVStar_eq_inf' {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) (i : S) :
    sspVStar hProp k lam i =
      Finset.univ.inf' Finset.univ_nonempty fun d : S → U ↦
        policyHitCost hProp k d i - lam * policyHitTime hProp d i := by
  let w_pol : (S → U) → S → ℝ := fun d s ↦
    policyHitCost hProp k d s - lam * policyHitTime hProp d s
  have hw_pol_eq : ∀ (d : S → U) (s : S),
      w_pol d s = k s (d s) + (∑ j ∈ Finset.univ.erase i₀, P s (d s) j * w_pol d j) - lam := by
    intro d s
    have hC := policyHitCost_eq hProp k d s
    have hlamT := congrArg (lam * ·) (policyHitTime_eq hProp d s)
    have hsum : ∑ j ∈ Finset.univ.erase i₀, P s (d s) j * w_pol d j =
        (∑ j ∈ Finset.univ.erase i₀, P s (d s) j * policyHitCost hProp k d j) -
          lam * ∑ j ∈ Finset.univ.erase i₀, P s (d s) j * policyHitTime hProp d j := by
      dsimp only [w_pol]
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    dsimp only [w_pol]
    rw [hsum]; linarith
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦
      le_of_sub_le_sum_erase hProp d (u := sspVStar hProp k lam) (v := w_pol d) (fun s ↦ ?_) i
    have hV_le : sspVStar hProp k lam s ≤
        k s (d s) + (∑ j ∈ Finset.univ.erase i₀, P s (d s) j * sspVStar hProp k lam j) - lam := by
      rw [sspVStar_apply_eq hProp k lam s]
      exact Finset.inf'_le _ (Finset.mem_univ (d s))
    linarith [hw_pol_eq d s,
      sum_mul_sub_eq (Finset.univ.erase i₀) (P s (d s)) (sspVStar hProp k lam) (w_pol d)]
  · have hex : ∀ s : S, ∃ u : U, sspVStar hProp k lam s =
        k s u + (∑ j ∈ Finset.univ.erase i₀, P s u j * sspVStar hProp k lam j) - lam := fun s ↦ by
      obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun u ↦
        k s u + (∑ j ∈ Finset.univ.erase i₀, P s u j * sspVStar hProp k lam j) - lam
      exact ⟨u, (sspVStar_apply_eq hProp k lam s).trans hu⟩
    choose dStar hdStar using hex
    refine (Finset.inf'_le (fun d : S → U ↦ w_pol d i) (Finset.mem_univ dStar)).trans
      (le_of_sub_le_sum_erase hProp dStar (u := w_pol dStar) (v := sspVStar hProp k lam)
        (fun s ↦ ?_) i)
    linarith [hw_pol_eq dStar s, hdStar s,
      sum_mul_sub_eq (Finset.univ.erase i₀) (P s (dStar s)) (w_pol dStar) (sspVStar hProp k lam)]

/-- Each component `λ ↦ sspVStar hProp k λ i` is concave on `ℝ` (`main.tex`, line 119). -/
theorem concaveOn_sspVStar_apply {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (i : S) :
    ConcaveOn ℝ Set.univ (fun lam ↦ sspVStar hProp k lam i) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, sspVStar_eq_inf']
  refine Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦ ?_
  have h1 := Finset.inf'_le
    (fun d' : S → U ↦ policyHitCost hProp k d' i - lam₁ * policyHitTime hProp d' i)
    (Finset.mem_univ d)
  have h2 := Finset.inf'_le
    (fun d' : S → U ↦ policyHitCost hProp k d' i - lam₂ * policyHitTime hProp d' i)
    (Finset.mem_univ d)
  have hlin : a * (policyHitCost hProp k d i - lam₁ * policyHitTime hProp d i) +
      b * (policyHitCost hProp k d i - lam₂ * policyHitTime hProp d i) =
      policyHitCost hProp k d i - (a * lam₁ + b * lam₂) * policyHitTime hProp d i := by
    calc a * (policyHitCost hProp k d i - lam₁ * policyHitTime hProp d i) +
          b * (policyHitCost hProp k d i - lam₂ * policyHitTime hProp d i)
        = (a + b) * policyHitCost hProp k d i -
            (a * lam₁ + b * lam₂) * policyHitTime hProp d i := by ring
      _ = policyHitCost hProp k d i - (a * lam₁ + b * lam₂) * policyHitTime hProp d i := by
            rw [hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Each component `λ ↦ sspVStar hProp k λ i` is antitone in `λ` (`main.tex`, line 119). -/
theorem antitone_sspVStar_apply {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (i : S) :
    Antitone (fun lam ↦ sspVStar hProp k lam i) := by
  intro lam₂ lam₁ hle
  simp only [sspVStar_eq_inf']
  refine Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦ ?_
  have hmin := Finset.inf'_le
    (fun d' : S → U ↦ policyHitCost hProp k d' i - lam₁ * policyHitTime hProp d' i)
    (Finset.mem_univ d)
  have hT : 0 ≤ policyHitTime hProp d i := zero_le_one.trans (one_le_policyHitTime hProp d i)
  nlinarith

/-- **Two-sided piecewise-linear slope bounds** (`main.tex`, lines 387–394): for every state
`i : S` and `lam₂ ≤ lam₁`,
`-sspStateWeight hProp i * (lam₁ - lam₂) ≤ sspVStar hProp k lam₁ i - sspVStar hProp k lam₂ i`
and `sspVStar hProp k lam₁ i - sspVStar hProp k lam₂ i ≤ -(lam₁ - lam₂)`. -/
theorem sspVStar_sub_bounds {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (i : S) {lam₁ lam₂ : ℝ}
    (hle : lam₂ ≤ lam₁) :
    -sspStateWeight hProp i * (lam₁ - lam₂) ≤
        sspVStar hProp k lam₁ i - sspVStar hProp k lam₂ i ∧
      sspVStar hProp k lam₁ i - sspVStar hProp k lam₂ i ≤ -(lam₁ - lam₂) := by
  have hdiff : 0 ≤ lam₁ - lam₂ := sub_nonneg.mpr hle
  constructor
  · obtain ⟨d₁, -, hd₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun d : S → U ↦
      policyHitCost hProp k d i - lam₁ * policyHitTime hProp d i
    have hV₁ := (sspVStar_eq_inf' hProp k lam₁ i).trans hd₁
    have hV₂ : sspVStar hProp k lam₂ i ≤
        policyHitCost hProp k d₁ i - lam₂ * policyHitTime hProp d₁ i := by
      rw [sspVStar_eq_inf' hProp k lam₂ i]; exact Finset.inf'_le _ (Finset.mem_univ d₁)
    have hT_le := policyHitTime_le_sspStateWeight hProp d₁ i
    nlinarith
  · obtain ⟨d₂, -, hd₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun d : S → U ↦
      policyHitCost hProp k d i - lam₂ * policyHitTime hProp d i
    have hV₂ := (sspVStar_eq_inf' hProp k lam₂ i).trans hd₂
    have hV₁ : sspVStar hProp k lam₁ i ≤
        policyHitCost hProp k d₂ i - lam₁ * policyHitTime hProp d₂ i := by
      rw [sspVStar_eq_inf' hProp k lam₁ i]; exact Finset.inf'_le _ (Finset.mem_univ d₂)
    have hT_ge := one_le_policyHitTime hProp d₂ i
    nlinarith

/-- Specialization of `sspVStar_sub_bounds` at the reference state `i₀` (`main.tex`, lines 387–394)
with `L₅ = 1` and `L₆ = sspStateWeight hProp i₀ = max_d policyHitTime hProp d i₀`. -/
theorem sspVStar_i₀_sub_bounds {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) {lam₁ lam₂ : ℝ} (hle : lam₂ ≤ lam₁) :
    -sspStateWeight hProp i₀ * (lam₁ - lam₂) ≤
        sspVStar hProp k lam₁ i₀ - sspVStar hProp k lam₂ i₀ ∧
      sspVStar hProp k lam₁ i₀ - sspVStar hProp k lam₂ i₀ ≤ -(lam₁ - lam₂) :=
  sspVStar_sub_bounds hProp k i₀ hle

/-- **Root characterization at `i₀`** (`\label{ssp}`, `main.tex`, lines 115–119):
`sspVStar hProp k lam i₀ = 0 ↔ lam = optimalAverageCost hProp.isUnichainMDP k`. -/
theorem sspVStar_i₀_eq_zero_iff {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    sspVStar hProp k lam i₀ = 0 ↔ lam = optimalAverageCost hProp.isUnichainMDP k := by
  let hU := hProp.isUnichainMDP
  have hterm : ∀ (μ : ℝ) (d : S → U),
      policyHitCost hProp k d i₀ - μ * policyHitTime hProp d i₀ =
        (policyAverageCost k (hU.isUnichain_deterministic d) - μ) /
          policyStationary (hU.isUnichain_deterministic d) i₀ := fun μ d ↦ by
    rw [policyHitCost_i₀, policyHitTime_i₀]; ring
  constructor
  · intro hzero
    rw [sspVStar_eq_inf'] at hzero
    simp_rw [hterm] at hzero
    let dOpt := optimalAvgGreedyRule hU k
    have hdOpt_pos : 0 < policyStationary (hU.isUnichain_deterministic dOpt) i₀ :=
      hProp.policyStationary_pos dOpt
    have hle_opt : 0 ≤ (policyAverageCost k (hU.isUnichain_deterministic dOpt) - lam) /
        policyStationary (hU.isUnichain_deterministic dOpt) i₀ := by
      rw [← hzero]; exact Finset.inf'_le _ (Finset.mem_univ dOpt)
    have hlam_le : lam ≤ optimalAverageCost hU k := by
      have hnum : 0 * policyStationary (hU.isUnichain_deterministic dOpt) i₀ ≤
          policyAverageCost k (hU.isUnichain_deterministic dOpt) - lam :=
        (le_div_iff₀ hdOpt_pos).mp hle_opt
      rw [policyAverageCost_optimalAvgGreedyRule hU k] at hnum
      linarith
    obtain ⟨dMin, -, hdMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun d : S → U ↦
      (policyAverageCost k (hU.isUnichain_deterministic d) - lam) /
        policyStationary (hU.isUnichain_deterministic d) i₀
    rw [hzero] at hdMin
    have hnum_zero : policyAverageCost k (hU.isUnichain_deterministic dMin) - lam = 0 :=
      (div_eq_zero_iff.mp hdMin.symm).resolve_right (hProp.policyStationary_pos dMin).ne'
    have hopt_le := optimalAverageCost_le_policyAverageCost hU k
      (isStochasticMatrix_deterministicPolicyMatrix dMin)
    linarith
  · rintro rfl
    rw [sspVStar_eq_inf']
    simp_rw [hterm]
    refine le_antisymm ?_ ?_
    · let dOpt := optimalAvgGreedyRule hU k
      have h1 := Finset.inf'_le (fun d : S → U ↦
        (policyAverageCost k (hU.isUnichain_deterministic d) - optimalAverageCost hU k) /
          policyStationary (hU.isUnichain_deterministic d) i₀) (Finset.mem_univ dOpt)
      have hopt_eq : (policyAverageCost k (hU.isUnichain_deterministic dOpt) -
          optimalAverageCost hU k) /
          policyStationary (hU.isUnichain_deterministic dOpt) i₀ = 0 := by
        rw [policyAverageCost_optimalAvgGreedyRule hU k, sub_self, zero_div]
      exact hopt_eq ▸ h1
    · refine Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦
        div_nonneg ?_ (hProp.policyStationary_pos d).le
      exact sub_nonneg.mpr (optimalAverageCost_le_policyAverageCost hU k
        (isStochasticMatrix_deterministicPolicyMatrix d))

/-- At `β = optimalAverageCost hProp.isUnichainMDP k`, the SSP fixed point vanishes at `i₀`. -/
@[simp]
theorem sspVStar_optimalAverageCost_i₀ {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) :
    sspVStar hProp k (optimalAverageCost hProp.isUnichainMDP k) i₀ = 0 :=
  (sspVStar_i₀_eq_zero_iff hProp k _).mpr rfl

/-- **Equivalence of SSP and average-cost Bellman equations at `λ = β`**
(`\label{ssp}` ↔ `\label{avg_v}`, `main.tex`, lines 115–119): `sspVStar hProp k β` satisfies
`IsAvgBellmanSol P k β (sspVStar hProp k β)` where `β = optimalAverageCost hProp.isUnichainMDP k`.
-/
theorem isAvgBellmanSol_sspVStar_optimalAverageCost {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) :
    IsAvgBellmanSol P k (optimalAverageCost hProp.isUnichainMDP k)
      (sspVStar hProp k (optimalAverageCost hProp.isUnichainMDP k)) := by
  let β := optimalAverageCost hProp.isUnichainMDP k
  let V := sspVStar hProp k β
  rw [isAvgBellmanSol_iff]
  intro i
  have hVi₀ : V i₀ = 0 := sspVStar_optimalAverageCost_i₀ hProp k
  have hsum_eq : ∀ u : U, ∑ j ∈ Finset.univ.erase i₀, P i u j * V j =
      ∑ j : S, P i u j * V j := fun u ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hVi₀, mul_zero, zero_add]
  have hVi := sspVStar_apply_eq hProp k β i
  change V i = Finset.univ.inf' Finset.univ_nonempty
    (fun u ↦ (k i u + ∑ j ∈ Finset.univ.erase i₀, P i u j * V j) - β) at hVi
  simp_rw [hsum_eq] at hVi
  rw [inf'_sub_const] at hVi
  linarith

end SSPBellman

end Papers.arxiv_2206_03328

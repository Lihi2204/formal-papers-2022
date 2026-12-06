module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Henrique Inacio de Souza, Jose Carlos
   Marinello, Abolfazl Amiri, Taufik Abrao, "QoS-Aware User Scheduling in Crowded XL-MIMO
   Systems Under Non-Stationary Multi-State LoS/NLoS Channels", arXiv:2205.06861 (v1),
   https://arxiv.org/abs/2205.06861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Waterfilling
public import Papers.arxiv_2205_06861.ChannelAndSignalModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# User Scheduling Formulations, Water-Filling Power Allocation, and Infeasibility Test

Formalizes Section III of `arXiv:2205.06861v1`
under standard Lean axioms: scheduling/power formulations, Remark 1
feasibility, water-filling optimality/uniqueness via
`PaperLib.Optimization.Waterfilling`, single-user capacity, Schur-complement bound, Lemma 1
infeasibility tests, orthogonal equality
witness, and 2-user non-necessity witness.

## Formalization Notes

Lemma 1 equality boundary (`paper.tex:367–391`) requires non-orthogonality plus a positive rate
target at a non-orthogonal user (or `0 < Pmax` when all users are non-orthogonal), as witnessed by
`exists_orthogonal_sum_su_eq_feasible`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_06861

open scoped BigOperators Matrix _root_.ComplexOrder

/-! ### Scheduling and Power Allocation Formulations -/

section SubchannelAndP2

variable {M : ℕ} {κ ι : Type*} [Fintype κ] [DecidableEq κ]

/-- Channel matrix of scheduled user subset `s` extracted from cell channel vectors `a`. -/
@[nolint defsWithUnderscore]
def scheduledSubchannelMatrix (a : ι → Fin M → ℂ) (s : Finset ι) : Matrix (Fin M) s ℂ :=
  scheduledChannelMatrix fun k : s ↦ a k.1
lemma scheduledSubchannelMatrix_def (a : ι → Fin M → ℂ) (s : Finset ι) :
    scheduledSubchannelMatrix a s = scheduledChannelMatrix fun k : s ↦ a k.1 := by
  unfold scheduledSubchannelMatrix; rfl
@[simp, grind =]
lemma scheduledSubchannelMatrix_apply (a : ι → Fin M → ℂ) (s : Finset ι) (m : Fin M) (k : s) :
    scheduledSubchannelMatrix a s m k = a k.1 m := by
  rw [scheduledSubchannelMatrix_def, scheduledChannelMatrix_apply]

/-- Minimum power required for user `k` to attain rate `Rbar k` under ZF precoding. -/
@[nolint defsWithUnderscore]
noncomputable def minRequiredPower (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (k : κ) :
    ℝ := σSq * (2 ^ Rbar k - 1) * ((gramMatrix A)⁻¹ k k).re
lemma minRequiredPower_def (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) :
    minRequiredPower A σSq Rbar = fun k ↦ σSq * (2 ^ Rbar k - 1) * ((gramMatrix A)⁻¹ k k).re :=
  by unfold minRequiredPower; rfl
lemma minRequiredPower_apply (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (k : κ) :
    minRequiredPower A σSq Rbar k = σSq * (2 ^ Rbar k - 1) * ((gramMatrix A)⁻¹ k k).re := by
  rw [minRequiredPower_def]

/-- Effective zero-forcing channel-to-noise gain `(σSq * [(Aᴴ A)⁻¹]_{k,k})⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def zfChannelGain (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (k : κ) : ℝ :=
  (σSq * ((gramMatrix A)⁻¹ k k).re)⁻¹
lemma zfChannelGain_def (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) :
    zfChannelGain A σSq = fun k ↦ (σSq * ((gramMatrix A)⁻¹ k k).re)⁻¹ := by
  unfold zfChannelGain; rfl
lemma zfChannelGain_apply (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (k : κ) :
    zfChannelGain A σSq k = (σSq * ((gramMatrix A)⁻¹ k k).re)⁻¹ := by rw [zfChannelGain_def]

theorem zfChannelGain_pos {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hA : Function.Injective A.mulVec) (k : κ) : 0 < zfChannelGain A σSq k := by
  rw [zfChannelGain_apply]; exact inv_pos.mpr (mul_pos hσ (gramMatrix_inv_diag_pos hA k).1)

theorem zfSinr_eq_zfChannelGain_mul (A : Matrix (Fin M) κ ℂ) (p : κ → ℝ) (σSq : ℝ) (k : κ) :
    zfSinr A p σSq k = zfChannelGain A σSq k * p k := by
  rw [zfSinr_def, zfChannelGain_apply, div_eq_inv_mul]

theorem minRequiredPower_nonneg {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ} (hσ : 0 ≤ σSq)
    (hA : Function.Injective A.mulVec) {k : κ} (hR : 0 ≤ Rbar k) :
    0 ≤ minRequiredPower A σSq Rbar k := by
  rw [minRequiredPower_apply]
  exact mul_nonneg (mul_nonneg hσ (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)))
    (gramMatrix_inv_diag_pos hA k).1.le

theorem minRequiredPower_pos {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ} (hσ : 0 < σSq)
    (hA : Function.Injective A.mulVec) {k : κ} (hR : 0 < Rbar k) :
    0 < minRequiredPower A σSq Rbar k := by
  rw [minRequiredPower_apply]
  exact mul_pos (mul_pos hσ (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)))
    (gramMatrix_inv_diag_pos hA k).1

/-- Allocating `minRequiredPower` achieves exactly `Rbar k` under ZF precoding. -/
theorem zfRate_minRequiredPower {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hA : Function.Injective A.mulVec) (Rbar : κ → ℝ) (k : κ) :
    zfRate A (minRequiredPower A σSq Rbar) σSq k = Rbar k := by
  rw [zfRate_def, zfSinr_def, minRequiredPower_apply]
  have hsinr : 1 + σSq * (2 ^ Rbar k - 1) * ((gramMatrix A)⁻¹ k k).re /
      (σSq * ((gramMatrix A)⁻¹ k k).re) = (2 : ℝ) ^ Rbar k := by
    field_simp [hσ.ne', (gramMatrix_inv_diag_pos hA k).1.ne']; ring
  rw [hsinr, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Feasible power allocations for the QoS-constrained ZF sum-rate problem over `s`. -/
@[nolint defsWithUnderscore]
def p2FeasibleSet (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (Pmax : ℝ)
    (s : Finset κ) : Set (κ → ℝ) :=
  {p : κ → ℝ | (∀ k ∈ s, Rbar k ≤ zfRate A p σSq k) ∧ ∑ k ∈ s, p k ≤ Pmax ∧ ∀ k ∈ s, 0 ≤ p k}
@[simp, grind =]
lemma mem_p2FeasibleSet_iff (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (Pmax : ℝ)
    (s : Finset κ) (p : κ → ℝ) : p ∈ p2FeasibleSet A σSq Rbar Pmax s ↔
      (∀ k ∈ s, Rbar k ≤ zfRate A p σSq k) ∧ ∑ k ∈ s, p k ≤ Pmax ∧ ∀ k ∈ s, 0 ≤ p k := by
  unfold p2FeasibleSet; rfl

/-- Optimality predicate for the fixed-set QoS-constrained ZF sum-rate power allocation problem. -/
@[nolint defsWithUnderscore]
def IsP2Optimal (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (Pmax : ℝ) (s : Finset κ)
    (pStar : κ → ℝ) : Prop := pStar ∈ p2FeasibleSet A σSq Rbar Pmax s ∧
  IsMaxOn (fun p : κ → ℝ ↦ ∑ k ∈ s, zfRate A p σSq k) (p2FeasibleSet A σSq Rbar Pmax s) pStar
@[simp, grind =]
lemma isP2Optimal_iff (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (Pmax : ℝ) (s : Finset κ)
    (pStar : κ → ℝ) : IsP2Optimal A σSq Rbar Pmax s pStar ↔
      pStar ∈ p2FeasibleSet A σSq Rbar Pmax s ∧ IsMaxOn
        (fun p : κ → ℝ ↦ ∑ k ∈ s, zfRate A p σSq k) (p2FeasibleSet A σSq Rbar Pmax s) pStar := by
  unfold IsP2Optimal; rfl

end SubchannelAndP2

section JointSchedulingProblems

variable {M : ℕ} {ι : Type*} [DecidableEq ι]

/-- Joint feasible pairs `(s, p)` of scheduled users and power allocations under full-rank ZF. -/
@[nolint defsWithUnderscore]
def p0FeasibleSet (a : ι → Fin M → ℂ) (σSq : ℝ) (Rbar : ι → ℝ) (Pmax : ℝ) :
    Set (Finset ι × (ι → ℝ)) :=
  {sp : Finset ι × (ι → ℝ) | Function.Injective (scheduledSubchannelMatrix a sp.1).mulVec ∧
    (fun i : sp.1 ↦ sp.2 i.1) ∈ p2FeasibleSet (scheduledSubchannelMatrix a sp.1) σSq
      (fun i : sp.1 ↦ Rbar i.1) Pmax Finset.univ}
@[simp, grind =]
lemma mem_p0FeasibleSet_iff (a : ι → Fin M → ℂ) (σSq : ℝ) (Rbar : ι → ℝ) (Pmax : ℝ)
    (s : Finset ι) (p : ι → ℝ) : (s, p) ∈ p0FeasibleSet a σSq Rbar Pmax ↔
      Function.Injective (scheduledSubchannelMatrix a s).mulVec ∧ (∀ k (hk : k ∈ s),
        Rbar k ≤ zfRate (scheduledSubchannelMatrix a s) (fun i : s ↦ p i.1) σSq ⟨k, hk⟩) ∧
        ∑ k ∈ s, p k ≤ Pmax ∧ ∀ k ∈ s, 0 ≤ p k := by
  unfold p0FeasibleSet; rw [Set.mem_ofPred_eq, mem_p2FeasibleSet_iff]
  simp [Subtype.forall, Finset.sum_attach]

/-- Downlink sum-rate objective for the joint user-scheduling and power-allocation problem. -/
@[nolint defsWithUnderscore]
noncomputable def p0SumRate (a : ι → Fin M → ℂ) (σSq : ℝ) (sp : Finset ι × (ι → ℝ)) : ℝ :=
  ∑ k : sp.1, zfRate (scheduledSubchannelMatrix a sp.1) (fun i : sp.1 ↦ sp.2 i.1) σSq k
lemma p0SumRate_def (a : ι → Fin M → ℂ) (σSq : ℝ) (sp : Finset ι × (ι → ℝ)) :
    p0SumRate a σSq sp = ∑ k : sp.1,
      zfRate (scheduledSubchannelMatrix a sp.1) (fun i : sp.1 ↦ sp.2 i.1) σSq k := by
  unfold p0SumRate; rfl

/-- Joint optimality predicate for user subset `sStar` and power allocation `pStar`. -/
@[nolint defsWithUnderscore]
def IsP0Optimal (a : ι → Fin M → ℂ) (σSq : ℝ) (Rbar : ι → ℝ) (Pmax : ℝ) (sStar : Finset ι)
    (pStar : ι → ℝ) : Prop := (sStar, pStar) ∈ p0FeasibleSet a σSq Rbar Pmax ∧
  IsMaxOn (p0SumRate a σSq) (p0FeasibleSet a σSq Rbar Pmax) (sStar, pStar)
@[simp, grind =]
lemma isP0Optimal_iff (a : ι → Fin M → ℂ) (σSq : ℝ) (Rbar : ι → ℝ) (Pmax : ℝ) (sStar : Finset ι)
    (pStar : ι → ℝ) : IsP0Optimal a σSq Rbar Pmax sStar pStar ↔
      (sStar, pStar) ∈ p0FeasibleSet a σSq Rbar Pmax ∧
        IsMaxOn (p0SumRate a σSq) (p0FeasibleSet a σSq Rbar Pmax) (sStar, pStar) := by
  unfold IsP0Optimal; rfl

/-- Any joint optimum `(sStar, pStar)` restricts to an optimal power allocation on `sStar`. -/
theorem isP2Optimal_of_isP0Optimal {a : ι → Fin M → ℂ} {σSq : ℝ} {Rbar : ι → ℝ} {Pmax : ℝ}
    {sStar : Finset ι} {pStar : ι → ℝ} (hopt : IsP0Optimal a σSq Rbar Pmax sStar pStar) :
    IsP2Optimal (scheduledSubchannelMatrix a sStar) σSq (fun i : sStar ↦ Rbar i.1) Pmax
      Finset.univ (fun i : sStar ↦ pStar i.1) := by
  classical
  rcases hopt with ⟨hfeas, hmax⟩; unfold p0FeasibleSet at hfeas; rw [Set.mem_ofPred_eq] at hfeas
  refine ⟨hfeas.2, fun q hq ↦ ?_⟩
  let qExt : ι → ℝ := fun k ↦ if hk : k ∈ sStar then q ⟨k, hk⟩ else 0
  have hqExt : (fun i : sStar ↦ qExt i.1) = q := by ext i; simp [qExt, i.2]
  have hmem : (sStar, qExt) ∈ p0FeasibleSet a σSq Rbar Pmax := by
    unfold p0FeasibleSet; rw [Set.mem_ofPred_eq]; exact ⟨hfeas.1, by simpa [hqExt] using hq⟩
  simpa [p0SumRate_def, hqExt] using hmax hmem

end JointSchedulingProblems

/-- Optimality predicate for user grouping maximizing spatial compatibility `compat` over `U`. -/
@[nolint defsWithUnderscore]
def IsP1Optimal {ι : Type*} (compat : Finset ι → ℝ) (U : Finset ι) (sStar : Finset ι) : Prop :=
  sStar ⊆ U ∧ IsMaxOn compat {s : Finset ι | s ⊆ U} sStar
@[simp, grind =]
lemma isP1Optimal_iff {ι : Type*} (compat : Finset ι → ℝ) (U : Finset ι) (sStar : Finset ι) :
    IsP1Optimal compat U sStar ↔ sStar ⊆ U ∧ IsMaxOn compat {s : Finset ι | s ⊆ U} sStar := by
  unfold IsP1Optimal; rfl

/-- The finite user-grouping problem always admits at least one optimal subset of `U`. -/
theorem exists_isP1Optimal {ι : Type*} (compat : Finset ι → ℝ) (U : Finset ι) :
    ∃ sStar : Finset ι, IsP1Optimal compat U sStar := by
  obtain ⟨sStar, hm, hmax⟩ := Finset.exists_max_image U.powerset compat
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset U)⟩
  exact ⟨sStar, Finset.mem_powerset.mp hm, fun s hs ↦ hmax s (Finset.mem_powerset.mpr hs)⟩

/-! ### Feasibility Criterion (Remark 1) and Water-Filling Optimality -/

section WaterfillingPowerAllocation

variable {M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Characterization of `p2FeasibleSet` in terms of per-user minimum power thresholds. -/
theorem p2Feasible_iff_minPower_le {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ} {Pmax : ℝ}
    {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) (p : κ → ℝ) : p ∈ p2FeasibleSet A σSq Rbar Pmax s ↔
      (∀ k ∈ s, minRequiredPower A σSq Rbar k ≤ p k) ∧ ∑ k ∈ s, p k ≤ Pmax := by
  rw [mem_p2FeasibleSet_iff]
  have hd : ∀ k : κ, 0 < σSq * ((gramMatrix A)⁻¹ k k).re :=
    fun k ↦ mul_pos hσ (gramMatrix_inv_diag_pos hA k).1
  refine ⟨fun ⟨hr, hs, hn⟩ ↦ ⟨fun k hk ↦ ?_, hs⟩, fun ⟨hm, hs⟩ ↦ ?_⟩
  · have hpos : 0 < 1 + p k / (σSq * ((gramMatrix A)⁻¹ k k).re) :=
      by linarith [div_nonneg (hn k hk) (hd k).le]
    have hkr := hr k hk; rw [zfRate_def, zfSinr_def] at hkr
    have := (Real.le_logb_iff_rpow_le one_lt_two hpos).mp hkr
    have := (le_div_iff₀ (hd k)).mp (by linarith : 2 ^ Rbar k - 1 ≤ p k / _)
    rw [minRequiredPower_apply]; linarith
  · have hn : ∀ k ∈ s, 0 ≤ p k :=
      fun k hk ↦ (minRequiredPower_nonneg hσ.le hA (hRbar k hk)).trans (hm k hk)
    refine ⟨fun k hk ↦ ?_, hs, hn⟩
    have hpos : 0 < 1 + p k / (σSq * ((gramMatrix A)⁻¹ k k).re) :=
      by linarith [div_nonneg (hn k hk) (hd k).le]
    have hkm := hm k hk; rw [minRequiredPower_apply] at hkm
    have := (le_div_iff₀ (hd k)).mpr (show (2 ^ Rbar k - 1) * _ ≤ p k by linarith)
    rw [zfRate_def, zfSinr_def]; exact (Real.le_logb_iff_rpow_le one_lt_two hpos).mpr (by linarith)

/-- Remark 1: `p2FeasibleSet` is nonempty iff the sum of minimum required powers is `≤ Pmax`. -/
theorem p2FeasibleSet_nonempty_iff {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ}
    {Pmax : ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) :
    (p2FeasibleSet A σSq Rbar Pmax s).Nonempty ↔ ∑ k ∈ s, minRequiredPower A σSq Rbar k ≤ Pmax :=
  ⟨fun ⟨p, hp⟩ ↦ have hp' := (p2Feasible_iff_minPower_le hσ hA hRbar p).mp hp
      (Finset.sum_le_sum hp'.1).trans hp'.2,
    fun hb ↦ ⟨minRequiredPower A σSq Rbar,
      (p2Feasible_iff_minPower_le hσ hA hRbar _).mpr ⟨fun _ _ ↦ le_rfl, hb⟩⟩⟩

theorem p2FeasibleSet_eq_empty_iff {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ}
    {Pmax : ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) :
    p2FeasibleSet A σSq Rbar Pmax s = ∅ ↔ Pmax < ∑ k ∈ s, minRequiredPower A σSq Rbar k := by
  rw [← Set.not_nonempty_iff_eq_empty, p2FeasibleSet_nonempty_iff hσ hA hRbar, not_le]

/-- Water-filling allocation `max (minRequiredPower A σSq Rbar k) (mu - d_k)` at level `mu`. -/
@[nolint defsWithUnderscore]
noncomputable def p2WaterfillingAlloc (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ)
    (mu : ℝ) (k : κ) : ℝ :=
  max (minRequiredPower A σSq Rbar k) (mu - σSq * ((gramMatrix A)⁻¹ k k).re)
lemma p2WaterfillingAlloc_def (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (mu : ℝ) :
    p2WaterfillingAlloc A σSq Rbar mu = fun k ↦
      max (minRequiredPower A σSq Rbar k) (mu - σSq * ((gramMatrix A)⁻¹ k k).re) := by
  unfold p2WaterfillingAlloc; rfl
lemma p2WaterfillingAlloc_apply (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (mu : ℝ)
    (k : κ) : p2WaterfillingAlloc A σSq Rbar mu k =
    max (minRequiredPower A σSq Rbar k) (mu - σSq * ((gramMatrix A)⁻¹ k k).re) := by
  rw [p2WaterfillingAlloc_def]

/-- Total allocated power across `s` under water level `mu`. -/
@[nolint defsWithUnderscore]
noncomputable def p2WaterLevelTotal (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ)
    (s : Finset κ) (mu : ℝ) : ℝ := ∑ k ∈ s, p2WaterfillingAlloc A σSq Rbar mu k
lemma p2WaterLevelTotal_def (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (s : Finset κ)
    (mu : ℝ) : p2WaterLevelTotal A σSq Rbar s mu = ∑ k ∈ s, p2WaterfillingAlloc A σSq Rbar mu k :=
  by unfold p2WaterLevelTotal; rfl
@[simp, grind =]
lemma p2WaterLevelTotal_empty (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (mu : ℝ) :
    p2WaterLevelTotal A σSq Rbar ∅ mu = 0 := by simp [p2WaterLevelTotal_def]

private noncomputable def shiftedGain (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ)
    (k : κ) : ℝ := (σSq * ((gramMatrix A)⁻¹ k k).re * (2 : ℝ) ^ Rbar k)⁻¹

private lemma shiftedGain_pos {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hA : Function.Injective A.mulVec) (Rbar : κ → ℝ) (k : κ) : 0 < shiftedGain A σSq Rbar k :=
  inv_pos.mpr (mul_pos (mul_pos hσ (gramMatrix_inv_diag_pos hA k).1)
    (Real.rpow_pos_of_pos zero_lt_two _))

private lemma p2WaterfillingAlloc_eq_add_wf (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ)
    {lam : ℝ} : p2WaterfillingAlloc A σSq Rbar (1 / lam) = fun k ↦ minRequiredPower A σSq Rbar k +
      Optimization.waterfillingAlloc (fun _ ↦ (1 : ℝ)) (shiftedGain A σSq Rbar) lam k := by
  ext k; have h1 : 1 / shiftedGain A σSq Rbar k =
      σSq * ((gramMatrix A)⁻¹ k k).re + minRequiredPower A σSq Rbar k := by
    unfold shiftedGain; rw [one_div, inv_inv, minRequiredPower_apply]; ring
  rw [p2WaterfillingAlloc_apply, Optimization.waterfillingAlloc_apply, h1, add_max, add_zero]
  congr 1; ring

private lemma p2WaterfillingAlloc_sub_min (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ)
    (mu : ℝ) : (fun k ↦ p2WaterfillingAlloc A σSq Rbar mu k - minRequiredPower A σSq Rbar k) =
      Optimization.waterfillingAlloc (fun _ ↦ (1 : ℝ)) (shiftedGain A σSq Rbar) (1 / mu) := by
  ext k; have h1 := congrFun (p2WaterfillingAlloc_eq_add_wf A σSq Rbar (lam := 1 / mu)) k
  rw [one_div_one_div] at h1; linarith

private lemma p2WaterLevelTotal_eq_add_wf (A : Matrix (Fin M) κ ℂ) (σSq : ℝ) (Rbar : κ → ℝ)
    (s : Finset κ) (lam : ℝ) : p2WaterLevelTotal A σSq Rbar s (1 / lam) =
      (∑ k ∈ s, minRequiredPower A σSq Rbar k) +
        Optimization.waterLevelTotal (fun _ ↦ (1 : ℝ)) (shiftedGain A σSq Rbar) s lam := by
  rw [p2WaterLevelTotal_def, Optimization.waterLevelTotal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [Optimization.waterfillingAlloc_apply] using
    congrFun (p2WaterfillingAlloc_eq_add_wf A σSq Rbar (lam := lam)) k

private lemma sum_zfRate_eq_add_shifted {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hA : Function.Injective A.mulVec) {Rbar p : κ → ℝ} {s : Finset κ}
    (hp : ∀ k ∈ s, minRequiredPower A σSq Rbar k ≤ p k) :
    ∑ k ∈ s, zfRate A p σSq k = (∑ k ∈ s, Rbar k) + ∑ k ∈ s, (1 : ℝ) *
      Real.logb 2 (1 + shiftedGain A σSq Rbar k * (p k - minRequiredPower A σSq Rbar k)) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  set d : ℝ := σSq * ((gramMatrix A)⁻¹ k k).re
  have hd : 0 < d := mul_pos hσ (gramMatrix_inv_diag_pos hA k).1
  have h2p : (0 : ℝ) < (2 : ℝ) ^ Rbar k := Real.rpow_pos_of_pos zero_lt_two _
  have harg : 0 < 1 + shiftedGain A σSq Rbar k * (p k - minRequiredPower A σSq Rbar k) := by
    linarith [mul_nonneg (shiftedGain_pos hσ hA Rbar k).le (sub_nonneg.mpr (hp k hk))]
  have hmin : minRequiredPower A σSq Rbar k = (2 ^ Rbar k - 1) * d := by
    rw [minRequiredPower_apply]; dsimp only [d]; ring
  have hprod : 1 + zfSinr A p σSq k = (2 : ℝ) ^ Rbar k *
      (1 + shiftedGain A σSq Rbar k * (p k - minRequiredPower A σSq Rbar k)) := by
    rw [zfSinr_def, hmin]; change 1 + p k / d =
      (2 : ℝ) ^ Rbar k * (1 + (d * (2 : ℝ) ^ Rbar k)⁻¹ * (p k - (2 ^ Rbar k - 1) * d))
    field_simp [hd.ne', h2p.ne']; ring
  rw [zfRate_def, hprod, Real.logb_mul h2p.ne' harg.ne', Real.logb_rpow (by norm_num) (by norm_num),
    one_mul]

private lemma p2Waterfilling_excess_setup {A : Matrix (Fin M) κ ℂ} {σSq Pmax mu : ℝ}
    {Rbar : κ → ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) (htot : p2WaterLevelTotal A σSq Rbar s mu = Pmax)
    (hlt : ∑ k ∈ s, minRequiredPower A σSq Rbar k < Pmax) :
    0 < 1 / mu ∧ Optimization.waterLevelTotal (fun _ ↦ (1 : ℝ)) (shiftedGain A σSq Rbar) s
      (1 / mu) = Pmax - ∑ k ∈ s, minRequiredPower A σSq Rbar k := by
  have hmu_pos : 0 < mu := by
    by_contra hle; push Not at hle
    have : p2WaterLevelTotal A σSq Rbar s mu = ∑ k ∈ s, minRequiredPower A σSq Rbar k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have := mul_pos hσ (gramMatrix_inv_diag_pos hA k).1
        have := minRequiredPower_nonneg hσ.le hA (hRbar k hk)
        rw [p2WaterfillingAlloc_apply, max_eq_left (by linarith)]
    linarith
  have h1 := p2WaterLevelTotal_eq_add_wf A σSq Rbar s (1 / mu)
  rw [one_div_one_div, htot] at h1; exact ⟨one_div_pos.mpr hmu_pos, by linarith⟩

private lemma isMaxOn_p2_iff_shifted {A : Matrix (Fin M) κ ℂ} {σSq Pmax : ℝ} {Rbar : κ → ℝ}
    {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) {p : κ → ℝ} (hp : p ∈ p2FeasibleSet A σSq Rbar Pmax s) :
    IsMaxOn (fun q : κ → ℝ ↦ ∑ k ∈ s, zfRate A q σSq k) (p2FeasibleSet A σSq Rbar Pmax s) p ↔
      IsMaxOn (fun y : κ → ℝ ↦
          ∑ k ∈ s, (1 : ℝ) * Real.logb 2 (1 + shiftedGain A σSq Rbar k * y k))
        {y : κ → ℝ | (∀ k ∈ s, 0 ≤ y k) ∧
          ∑ k ∈ s, y k ≤ Pmax - ∑ k ∈ s, minRequiredPower A σSq Rbar k}
        (fun k ↦ p k - minRequiredPower A σSq Rbar k) := by
  have hp' := (p2Feasible_iff_minPower_le hσ hA hRbar p).mp hp
  have hrate_p := sum_zfRate_eq_add_shifted hσ hA hp'.1
  refine ⟨fun hmax y hy ↦ ?_, fun hmax q hq ↦ ?_⟩
  · let pY : κ → ℝ := fun k ↦ minRequiredPower A σSq Rbar k + y k
    have hpY : ∀ k ∈ s, minRequiredPower A σSq Rbar k ≤ pY k :=
      fun k hk ↦ by dsimp [pY]; linarith [hy.1 k hk]
    have hle : ∑ k ∈ s, zfRate A pY σSq k ≤ ∑ k ∈ s, zfRate A p σSq k := hmax <|
      (p2Feasible_iff_minPower_le hσ hA hRbar pY).mpr
        ⟨hpY, by simp only [pY, Finset.sum_add_distrib]; linarith [hy.2]⟩
    have hrate_pY := sum_zfRate_eq_add_shifted hσ hA hpY
    have hsub : ∀ k, pY k - minRequiredPower A σSq Rbar k = y k := fun k ↦ by dsimp [pY]; ring
    simp only [hsub] at hrate_pY; change ∑ k ∈ s, (1 : ℝ) * Real.logb 2 _ ≤ _; linarith
  · have hq' := (p2Feasible_iff_minPower_le hσ hA hRbar q).mp hq
    have hle : ∑ k ∈ s, (1 : ℝ) * Real.logb 2 (1 + shiftedGain A σSq Rbar k *
          (q k - minRequiredPower A σSq Rbar k)) ≤ _ := hmax ⟨fun k hk ↦ sub_nonneg.mpr
      (hq'.1 k hk), by rw [Finset.sum_sub_distrib]; exact sub_le_sub_right hq'.2 _⟩
    have hrate_q := sum_zfRate_eq_add_shifted hσ hA hq'.1
    change ∑ k ∈ s, zfRate A q σSq k ≤ ∑ k ∈ s, zfRate A p σSq k; linarith

private lemma p2WaterfillingAlloc_mem_feasible {A : Matrix (Fin M) κ ℂ} {σSq Pmax mu : ℝ}
    {Rbar : κ → ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) (htot : p2WaterLevelTotal A σSq Rbar s mu = Pmax) :
    p2WaterfillingAlloc A σSq Rbar mu ∈ p2FeasibleSet A σSq Rbar Pmax s ∧
      ∑ k ∈ s, minRequiredPower A σSq Rbar k ≤ Pmax := by
  have hmin : ∀ k ∈ s, minRequiredPower A σSq Rbar k ≤ p2WaterfillingAlloc A σSq Rbar mu k :=
    fun k _ ↦ le_max_left _ _
  exact ⟨(p2Feasible_iff_minPower_le hσ hA hRbar _).mpr
      ⟨hmin, by rw [← p2WaterLevelTotal_def, htot]⟩,
    (Finset.sum_le_sum hmin).trans (by rw [← p2WaterLevelTotal_def, htot])⟩

/-- When minimum required powers exhaust `Pmax`, any feasible vector equals `minRequiredPower`.
-/
theorem eq_minPower_on_of_sum_eq {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ} {Pmax : ℝ}
    {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) (heq : ∑ k ∈ s, minRequiredPower A σSq Rbar k = Pmax)
    {p : κ → ℝ} (hp : p ∈ p2FeasibleSet A σSq Rbar Pmax s) :
    Set.EqOn p (minRequiredPower A σSq Rbar) s := by
  have hp' := (p2Feasible_iff_minPower_le hσ hA hRbar p).mp hp
  have hdiff : ∑ k ∈ s, (p k - minRequiredPower A σSq Rbar k) = 0 := by
    rw [Finset.sum_sub_distrib, heq]
    linarith [hp'.2, show Pmax ≤ ∑ k ∈ s, p k from heq ▸ Finset.sum_le_sum hp'.1]
  intro k hk
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ sub_nonneg.mpr (hp'.1 j hj)).mp hdiff k hk]

/-- When minimum required powers equal `Pmax`, `minRequiredPower` is optimal. -/
theorem isP2Optimal_minRequiredPower_of_sum_eq {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ}
    {Pmax : ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) (heq : ∑ k ∈ s, minRequiredPower A σSq Rbar k = Pmax) :
    IsP2Optimal A σSq Rbar Pmax s (minRequiredPower A σSq Rbar) := by
  refine ⟨(p2Feasible_iff_minPower_le hσ hA hRbar _).mpr ⟨fun _ _ ↦ le_rfl, heq.le⟩,
    fun p hp ↦ (Finset.sum_congr rfl fun k hk ↦ ?_).le⟩
  rw [zfRate_def, zfSinr_def, zfRate_def, zfSinr_def,
    eq_minPower_on_of_sum_eq hσ hA hRbar heq hp hk]

/-- Existence and uniqueness of a positive water level `mu > 0` saturating `Pmax` when excess
power budget is strictly positive on nonempty `s`. -/
theorem existsUnique_p2WaterLevel {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ} {Pmax : ℝ}
    {s : Finset κ} (hs : s.Nonempty) (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hEx : ∑ k ∈ s, minRequiredPower A σSq Rbar k < Pmax) :
    ∃! mu : ℝ, 0 < mu ∧ p2WaterLevelTotal A σSq Rbar s mu = Pmax := by
  obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, hlam_uniq⟩ := Optimization.existsUnique_waterLevel hs
    (fun _ _ ↦ zero_lt_one) (fun k _ ↦ shiftedGain_pos hσ hA Rbar k) (sub_pos.mpr hEx)
  refine ⟨1 / lam, ⟨one_div_pos.mpr hlam_pos, by rw [p2WaterLevelTotal_eq_add_wf, hlam_eq]; ring⟩,
    fun mu' ⟨hmu'_pos, hmu'_eq⟩ ↦ ?_⟩
  have htot := p2WaterLevelTotal_eq_add_wf A σSq Rbar s (1 / mu')
  rw [one_div_one_div, hmu'_eq] at htot
  rw [← one_div_one_div mu', hlam_uniq (1 / mu') ⟨one_div_pos.mpr hmu'_pos, by linarith⟩]

/-- Any feasible nonempty `s` admits a positive water level `mu > 0` saturating `Pmax`. -/
theorem exists_p2WaterLevel_of_feasible {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ}
    {Pmax : ℝ} {s : Finset κ} (hs : s.Nonempty) (hσ : 0 < σSq)
    (hA : Function.Injective A.mulVec) (hRbar : ∀ k ∈ s, 0 ≤ Rbar k)
    (hfeas : ∑ k ∈ s, minRequiredPower A σSq Rbar k ≤ Pmax) :
    ∃ mu : ℝ, 0 < mu ∧ p2WaterLevelTotal A σSq Rbar s mu = Pmax := by
  rcases lt_or_eq_of_le hfeas with hlt | heq
  · exact (existsUnique_p2WaterLevel hs hσ hA hlt).exists
  · let f : κ → ℝ := fun k ↦ minRequiredPower A σSq Rbar k + σSq * ((gramMatrix A)⁻¹ k k).re
    obtain ⟨k₀, hk₀, hinf⟩ := Finset.exists_mem_eq_inf' hs f
    refine ⟨s.inf' hs f, lt_of_lt_of_eq (add_pos_of_nonneg_of_pos
      (minRequiredPower_nonneg hσ.le hA (hRbar k₀ hk₀))
      (mul_pos hσ (gramMatrix_inv_diag_pos hA k₀).1)) hinf.symm, ?_⟩
    rw [p2WaterLevelTotal_def, ← heq]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : s.inf' hs f ≤ f k := Finset.inf'_le f hk
    rw [p2WaterfillingAlloc_apply, max_eq_left (by dsimp only [f] at hle; linarith)]

/-- Global optimality of `p2WaterfillingAlloc` whenever `p2WaterLevelTotal A σSq Rbar s mu = Pmax`.
-/
theorem isP2Optimal_waterfillingAlloc {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ}
    {Pmax mu : ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) (htot : p2WaterLevelTotal A σSq Rbar s mu = Pmax) :
    IsP2Optimal A σSq Rbar Pmax s (p2WaterfillingAlloc A σSq Rbar mu) := by
  obtain ⟨hpStar_feas, hsum_le⟩ := p2WaterfillingAlloc_mem_feasible hσ hA hRbar htot
  refine ⟨hpStar_feas, ?_⟩
  rcases lt_or_eq_of_le hsum_le with hlt | heq
  · rw [isMaxOn_p2_iff_shifted hσ hA hRbar hpStar_feas, p2WaterfillingAlloc_sub_min]
    obtain ⟨hlam_pos, hlam_tot⟩ := p2Waterfilling_excess_setup hσ hA hRbar htot hlt
    exact Optimization.isMaxOn_waterfillingAlloc_logb (fun _ _ ↦ zero_lt_one)
      (fun k _ ↦ shiftedGain_pos hσ hA Rbar k) hlam_pos hlam_tot
  · exact fun p hp ↦ (Finset.sum_congr rfl fun k hk ↦ by
      rw [zfRate_def, zfSinr_def, zfRate_def, zfSinr_def,
        eq_minPower_on_of_sum_eq hσ hA hRbar heq hp hk,
        eq_minPower_on_of_sum_eq hσ hA hRbar heq hpStar_feas hk]).le

/-- Uniqueness on `s` of the optimal power allocation solving the QoS-constrained ZF sum-rate
problem. -/
theorem eq_on_of_isP2Optimal {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ} {Pmax mu : ℝ}
    {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) (htot : p2WaterLevelTotal A σSq Rbar s mu = Pmax)
    {p : κ → ℝ} (hp : IsP2Optimal A σSq Rbar Pmax s p) :
    Set.EqOn p (p2WaterfillingAlloc A σSq Rbar mu) s := by
  obtain ⟨hpStar_feas, hsum_le⟩ := p2WaterfillingAlloc_mem_feasible hσ hA hRbar htot
  rcases lt_or_eq_of_le hsum_le with hlt | heq
  · obtain ⟨hlam_pos, hlam_tot⟩ := p2Waterfilling_excess_setup hσ hA hRbar htot hlt
    have hp' := (p2Feasible_iff_minPower_le hσ hA hRbar p).mp hp.1
    have hq_eq := Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb (fun _ _ ↦ zero_lt_one)
      (fun k _ ↦ shiftedGain_pos hσ hA Rbar k) hlam_pos hlam_tot
      ⟨fun k hk ↦ sub_nonneg.mpr (hp'.1 k hk),
        by rw [Finset.sum_sub_distrib]; exact sub_le_sub_right hp'.2 _⟩
      ((isMaxOn_p2_iff_shifted hσ hA hRbar hp.1).mp hp.2)
    intro k hk; have hwf := hq_eq hk
    have hsub := congrFun (p2WaterfillingAlloc_sub_min A σSq Rbar mu) k; linarith
  · exact fun k hk ↦ (eq_minPower_on_of_sum_eq hσ hA hRbar heq hp.1 hk).trans
      (eq_minPower_on_of_sum_eq hσ hA hRbar heq hpStar_feas hk).symm

end WaterfillingPowerAllocation

/-! ### Single-User Capacity, Schur-Complement Bound, and Lemma 1 Infeasibility Test -/

section SingleUserCapacity

variable {M : ℕ} {κ ι : Type*}

/-- Squared Euclidean channel norm `‖v‖₂² = ∑ m, ‖v m‖²`. -/
@[nolint defsWithUnderscore]
noncomputable def channelPower (v : Fin M → ℂ) : ℝ := ∑ m : Fin M, ‖v m‖ ^ 2
lemma channelPower_def (v : Fin M → ℂ) : channelPower v = ∑ m : Fin M, ‖v m‖ ^ 2 := by
  unfold channelPower; rfl
theorem channelPower_nonneg (v : Fin M → ℂ) : 0 ≤ channelPower v := by
  rw [channelPower_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem channelPower_eq_zero_iff (v : Fin M → ℂ) : channelPower v = 0 ↔ v = 0 := by
  rw [channelPower_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]
theorem channelPower_pos_iff (v : Fin M → ℂ) : 0 < channelPower v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_eq, eq_comm, channelPower_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨channelPower_nonneg v, h⟩⟩
theorem dotProduct_self_eq_channelPower (v : Fin M → ℂ) : star v ⬝ᵥ v = (channelPower v : ℂ) := by
  rw [channelPower_def, dotProduct]; push_cast
  exact Finset.sum_congr rfl fun m _ ↦
    by rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']
theorem channelPower_eq_re_dotProduct (v : Fin M → ℂ) : channelPower v = (star v ⬝ᵥ v).re := by
  rw [dotProduct_self_eq_channelPower, Complex.ofReal_re]

/-- Single-user capacity `log₂(1 + p k * ‖a k‖₂² / σSq)` when transmitting solely to user `k`. -/
@[nolint defsWithUnderscore]
noncomputable def singleUserRate (a : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ) (k : κ) : ℝ :=
  Real.logb 2 (1 + p k * channelPower (a k) / σSq)
lemma singleUserRate_def (a : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ) :
    singleUserRate a p σSq = fun k ↦ Real.logb 2 (1 + p k * channelPower (a k) / σSq) := by
  unfold singleUserRate; rfl
lemma singleUserRate_apply (a : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ) (k : κ) :
    singleUserRate a p σSq k = Real.logb 2 (1 + p k * channelPower (a k) / σSq) := by
  rw [singleUserRate_def]

/-- Minimum power `(σSq / ‖a k‖₂²) * (2 ^ Rbar k - 1)` for user `k` in single-user mode. -/
@[nolint defsWithUnderscore]
noncomputable def singleUserMinPower (a : κ → Fin M → ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (k : κ) : ℝ :=
  σSq / channelPower (a k) * (2 ^ Rbar k - 1)
lemma singleUserMinPower_def (a : κ → Fin M → ℂ) (σSq : ℝ) (Rbar : κ → ℝ) :
    singleUserMinPower a σSq Rbar = fun k ↦ σSq / channelPower (a k) * (2 ^ Rbar k - 1) := by
  unfold singleUserMinPower; rfl
lemma singleUserMinPower_apply (a : κ → Fin M → ℂ) (σSq : ℝ) (Rbar : κ → ℝ) (k : κ) :
    singleUserMinPower a σSq Rbar k = σSq / channelPower (a k) * (2 ^ Rbar k - 1) := by
  rw [singleUserMinPower_def]

theorem singleUserMinPower_nonneg {a : κ → Fin M → ℂ} {σSq : ℝ} {Rbar : κ → ℝ} (hσ : 0 ≤ σSq)
    {k : κ} (hR : 0 ≤ Rbar k) : 0 ≤ singleUserMinPower a σSq Rbar k := by
  rw [singleUserMinPower_apply]
  exact mul_nonneg (div_nonneg hσ (channelPower_nonneg _))
    (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR))

theorem singleUserMinPower_pos {a : κ → Fin M → ℂ} {σSq : ℝ} {Rbar : κ → ℝ} (hσ : 0 < σSq)
    {k : κ} (ha : a k ≠ 0) (hR : 0 < Rbar k) : 0 < singleUserMinPower a σSq Rbar k := by
  rw [singleUserMinPower_apply]
  exact mul_pos (div_pos hσ ((channelPower_pos_iff _).mpr ha))
    (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))

theorem singleUserRate_singleUserMinPower {a : κ → Fin M → ℂ} {σSq : ℝ} (hσ : 0 < σSq) {k : κ}
    (ha : a k ≠ 0) (Rbar : κ → ℝ) :
    singleUserRate a (singleUserMinPower a σSq Rbar) σSq k = Rbar k := by
  have hcp : 0 < channelPower (a k) := (channelPower_pos_iff _).mpr ha
  rw [singleUserRate_apply, singleUserMinPower_apply]
  have hsinr : 1 + σSq / channelPower (a k) * (2 ^ Rbar k - 1) * channelPower (a k) / σSq =
      (2 : ℝ) ^ Rbar k := by field_simp [hσ.ne', hcp.ne']; ring
  rw [hsinr, Real.logb_rpow (by norm_num) (by norm_num)]

theorem le_singleUserRate_iff {a : κ → Fin M → ℂ} {p : κ → ℝ} {σSq : ℝ} (hσ : 0 < σSq) {k : κ}
    (ha : a k ≠ 0) (hp : 0 ≤ p k) (Rbar : κ → ℝ) :
    Rbar k ≤ singleUserRate a p σSq k ↔ singleUserMinPower a σSq Rbar k ≤ p k := by
  have hcp : 0 < channelPower (a k) := (channelPower_pos_iff _).mpr ha
  have hpos_arg : 0 < 1 + p k * channelPower (a k) / σSq :=
    by linarith [div_nonneg (mul_nonneg hp hcp.le) hσ.le]
  rw [singleUserRate_apply, singleUserMinPower_apply,
    Real.le_logb_iff_rpow_le one_lt_two hpos_arg,
    show σSq / channelPower (a k) * (2 ^ Rbar k - 1) =
      (2 ^ Rbar k - 1) * σSq / channelPower (a k) from by ring, div_le_iff₀ hcp]
  exact ⟨fun h ↦ (le_div_iff₀ hσ).mp (by linarith), fun h ↦ by linarith [(le_div_iff₀ hσ).mpr h]⟩

/-- Channel submatrix obtained by removing the column of scheduled user `k`. -/
@[nolint defsWithUnderscore]
def omitUserChannelMatrix (A : Matrix (Fin M) κ ℂ) (k : κ) :
    Matrix (Fin M) {i : κ // i ≠ k} ℂ := A.submatrix id Subtype.val
lemma omitUserChannelMatrix_def (A : Matrix (Fin M) κ ℂ) (k : κ) :
    omitUserChannelMatrix A k = A.submatrix id Subtype.val := by unfold omitUserChannelMatrix; rfl
@[simp, grind =]
lemma omitUserChannelMatrix_apply (A : Matrix (Fin M) κ ℂ) (k : κ) (m : Fin M)
    (i : {i : κ // i ≠ k}) : omitUserChannelMatrix A k m i = A m i.1 := by
  rw [omitUserChannelMatrix_def, Matrix.submatrix_apply, id_eq]

theorem omitUserChannelMatrix_conjTranspose_mulVec_eq_zero_iff (A : Matrix (Fin M) κ ℂ) (k : κ) :
    (omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k) = 0 ↔
      ∀ i : κ, i ≠ k → star (fun m ↦ A m i) ⬝ᵥ (fun m ↦ A m k) = 0 :=
  ⟨fun h0 i hik ↦ by simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      omitUserChannelMatrix_apply] using congrFun h0 ⟨i, hik⟩,
   fun horth ↦ by ext i; simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      omitUserChannelMatrix_apply] using horth i.1 i.2⟩

theorem sum_singleUserMinPower_subchannel (a : ι → Fin M → ℂ) (σSq : ℝ) (Rbar : ι → ℝ)
    (s : Finset ι) : ∑ k : s, singleUserMinPower (fun i m ↦ scheduledSubchannelMatrix a s m i) σSq
      (fun i ↦ Rbar i.1) k = ∑ k ∈ s, singleUserMinPower a σSq Rbar k := by
  simpa [singleUserMinPower_apply] using Finset.sum_coe_sort s (singleUserMinPower a σSq Rbar)

end SingleUserCapacity

section SchurAndLemma1

variable {M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma omitUserChannelMatrix_mulVec_injective {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    Function.Injective (omitUserChannelMatrix A k).mulVec := by
  intro x y hxy
  let x' : κ → ℂ := fun i ↦ if hi : i = k then 0 else x ⟨i, hi⟩
  let y' : κ → ℂ := fun i ↦ if hi : i = k then 0 else y ⟨i, hi⟩
  have hsplit : ∀ (z : {i : κ // i ≠ k} → ℂ) (z' : κ → ℂ),
      (∀ i, z' i.1 = z i) → z' k = 0 → A *ᵥ z' = (omitUserChannelMatrix A k) *ᵥ z := by
    intro z z' hne hk0; ext m; simp only [Matrix.mulVec, dotProduct, omitUserChannelMatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ≠ k) (fun i ↦ A m i * z' i)]
    have h0 : ∑ i : {i : κ // ¬i ≠ k}, A m i.1 * z' i.1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [not_not.mp i.2, hk0]
    rw [h0, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hne i]
  have hmul : A *ᵥ x' = A *ᵥ y' := by
    rw [hsplit x x' (fun i ↦ by simp [x', i.2]) (by simp [x']),
      hsplit y y' (fun i ↦ by simp [y', i.2]) (by simp [y']), hxy]
  ext i; simpa [x', y', i.2] using congrFun (hA hmul) i.1

private def omitEquiv (k : κ) : {i : κ // i ≠ k} ⊕ Unit ≃ κ where
  toFun x := match x with | Sum.inl i => i.1 | Sum.inr () => k
  invFun i := if hi : i = k then Sum.inr () else Sum.inl ⟨i, hi⟩
  left_inv x := by rcases x with ⟨i, hi⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv i := by by_cases hi : i = k <;> simp [hi]

/-- Exact Schur-complement formula for the effective ZF channel gain `([(Aᴴ A)⁻¹]_{k,k})⁻¹`. -/
theorem zfEffectiveGain_eq_schurComplement {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    (((gramMatrix A)⁻¹ k k).re)⁻¹ = channelPower (fun m ↦ A m k) -
      (star ((omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k)) ⬝ᵥ
        ((gramMatrix (omitUserChannelMatrix A k))⁻¹ *ᵥ
          ((omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k)))).re := by
  let B := omitUserChannelMatrix A k; let ak : Fin M → ℂ := fun m ↦ A m k; let v := Bᴴ *ᵥ ak
  let G11 := gramMatrix B; let G12 : Matrix {i : κ // i ≠ k} Unit ℂ := Matrix.of fun i _ ↦ v i
  let G21 : Matrix Unit {i : κ // i ≠ k} ℂ := Matrix.of fun _ i ↦ star (v i)
  let G22 : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ star ak ⬝ᵥ ak
  have hsub : (gramMatrix A).submatrix (omitEquiv k) (omitEquiv k) =
      Matrix.fromBlocks G11 G12 G21 G22 := by
    ext (i | ⟨⟨⟩⟩) (j | ⟨⟨⟩⟩) <;> simp [Matrix.submatrix_apply, gramMatrix_def, Matrix.mul_apply,
      Matrix.conjTranspose_apply, omitEquiv, G11, G12, G21, G22, B, v, ak, Matrix.mulVec,
      dotProduct, star_sum, star_mul', mul_comm]
  let _i1 : Invertible G11 :=
    (gramMatrix_posDef (omitUserChannelMatrix_mulVec_injective hA k)).isUnit.invertible
  let _i2 : Invertible (Matrix.fromBlocks G11 G12 G21 G22) :=
    (hsub ▸ (gramMatrix_posDef hA).submatrix (omitEquiv k).injective).isUnit.invertible
  let _i3 : Invertible (G22 - G21 * ⅟G11 * G12) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible G11 G12 G21 G22
  have hinv_sub : ⅟(Matrix.fromBlocks G11 G12 G21 G22) =
      (gramMatrix A)⁻¹.submatrix (omitEquiv k) (omitEquiv k) := by
    rw [Matrix.invOf_eq_nonsing_inv]; refine Matrix.inv_eq_right_inv ?_
    rw [← hsub, Matrix.submatrix_mul_equiv (gramMatrix A) (gramMatrix A)⁻¹ _ (omitEquiv k),
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (gramMatrix_posDef hA).isUnit),
      Matrix.submatrix_one_equiv]
  have hentry_eq : (gramMatrix A)⁻¹ k k = (⅟(G22 - G21 * ⅟G11 * G12)) () () := by
    have h1 := congrFun (congrFun (Matrix.invOf_fromBlocks₁₁_eq G11 G12 G21 G22)
      (Sum.inr ())) (Sum.inr ())
    rw [hinv_sub, Matrix.submatrix_apply] at h1; exact h1
  have hmul_S : (G22 - G21 * ⅟G11 * G12) () () * (⅟(G22 - G21 * ⅟G11 * G12)) () () = 1 := by
    have h1 := Matrix.mul_inv_of_invertible (G22 - G21 * ⅟G11 * G12)
    rw [← Matrix.invOf_eq_nonsing_inv] at h1
    simpa [Matrix.mul_apply] using congrFun (congrFun h1 ()) ()
  have hquad : (G21 * ⅟G11 * G12) () () = star v ⬝ᵥ (G11⁻¹ *ᵥ v) := by
    rw [Matrix.invOf_eq_nonsing_inv G11]
    simp only [Matrix.mul_apply, G21, G12, Matrix.of_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  have hS_val :
      (G22 - G21 * ⅟G11 * G12) () () = (channelPower ak : ℂ) - star v ⬝ᵥ (G11⁻¹ *ᵥ v) := by
    rw [Matrix.sub_apply, hquad]
    change star ak ⬝ᵥ ak - star v ⬝ᵥ (G11⁻¹ *ᵥ v) = _; rw [dotProduct_self_eq_channelPower]
  have hcast : (gramMatrix A)⁻¹ k k = (((gramMatrix A)⁻¹ k k).re : ℂ) :=
    Complex.ext rfl (gramMatrix_inv_diag_pos hA k).2
  have hre := congrArg Complex.re (eq_inv_of_mul_eq_one_left (hentry_eq ▸ hmul_S))
  rw [hS_val, Complex.sub_re, Complex.ofReal_re] at hre
  conv_rhs at hre => rw [hcast, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact hre.symm

/-- Schur-complement expression for minimum ZF power `p_k` (`paper.tex:551`). -/
theorem minRequiredPower_eq_div_schurComplement {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (σSq : ℝ) (Rbar : κ → ℝ) (k : κ) :
    minRequiredPower A σSq Rbar k = σSq * (2 ^ Rbar k - 1) /
      (channelPower (fun m ↦ A m k) -
        (star ((omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k)) ⬝ᵥ
          ((gramMatrix (omitUserChannelMatrix A k))⁻¹ *ᵥ
            ((omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k)))).re) := by
  rw [minRequiredPower_apply, ← zfEffectiveGain_eq_schurComplement hA k, div_inv_eq_mul]

/-- Upper bound `([(Aᴴ A)⁻¹]_{k,k})⁻¹ ≤ ‖a_k‖₂²` on the effective ZF channel gain. -/
theorem zfEffectiveGain_le_channelPower {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    (((gramMatrix A)⁻¹ k k).re)⁻¹ ≤ channelPower (fun m ↦ A m k) := by
  rw [zfEffectiveGain_eq_schurComplement hA k]
  have hnn := (gramMatrix_inv_posDef
    (omitUserChannelMatrix_mulVec_injective hA k)).posSemidef.re_dotProduct_nonneg
    ((omitUserChannelMatrix A k)ᴴ *ᵥ fun m ↦ A m k)
  change 0 ≤ (star ((omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k)) ⬝ᵥ
      ((gramMatrix (omitUserChannelMatrix A k))⁻¹ *ᵥ
        ((omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k)))).re at hnn
  linarith

/-- Strict inequality `([(Aᴴ A)⁻¹]_{k,k})⁻¹ < ‖a_k‖₂²` iff user `k` is not orthogonal to all
other scheduled users. -/
theorem zfEffectiveGain_lt_channelPower_iff {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    (((gramMatrix A)⁻¹ k k).re)⁻¹ < channelPower (fun m ↦ A m k) ↔
      (omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k) ≠ 0 := by
  rw [zfEffectiveGain_eq_schurComplement hA k, sub_lt_self_iff]
  have hB_pd := gramMatrix_inv_posDef (omitUserChannelMatrix_mulVec_injective hA k)
  exact ⟨fun hpos hzero ↦ by rw [hzero] at hpos; simp at hpos, hB_pd.re_dotProduct_pos⟩

theorem zfEffectiveGain_eq_channelPower_iff {A : Matrix (Fin M) κ ℂ}
    (hA : Function.Injective A.mulVec) (k : κ) :
    (((gramMatrix A)⁻¹ k k).re)⁻¹ = channelPower (fun m ↦ A m k) ↔
      (omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k) = 0 := by
  have hle := zfEffectiveGain_le_channelPower hA k
  have hlt := zfEffectiveGain_lt_channelPower_iff hA k
  exact ⟨fun heq ↦ by by_contra hne; linarith [hlt.mpr hne],
    fun hzero ↦ by by_contra hne; exact (hlt.mp (lt_of_le_of_ne hle hne)) hzero⟩

/-- Single-user minimum power lower-bounds the ZF minimum required power for each user. -/
theorem singleUserMinPower_le_minRequiredPower {A : Matrix (Fin M) κ ℂ} {σSq : ℝ} {Rbar : κ → ℝ}
    (hσ : 0 ≤ σSq) (hA : Function.Injective A.mulVec) {k : κ} (hR : 0 ≤ Rbar k) :
    singleUserMinPower (fun i m ↦ A m i) σSq Rbar k ≤ minRequiredPower A σSq Rbar k := by
  have hinv_le : (channelPower (fun m ↦ A m k))⁻¹ ≤ ((gramMatrix A)⁻¹ k k).re := by
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr (gramMatrix_inv_diag_pos hA k).1)
      (zfEffectiveGain_le_channelPower hA k)
  rw [singleUserMinPower_apply, minRequiredPower_apply, div_eq_mul_inv, mul_right_comm]
  exact mul_le_mul_of_nonneg_left hinv_le
    (mul_nonneg hσ (sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)))

/-- Strict comparison `singleUserMinPower < minRequiredPower` iff user `k` is not orthogonal to
all other scheduled users (when `0 < σSq` and `0 < Rbar k`). -/
theorem singleUserMinPower_lt_minRequiredPower_iff {A : Matrix (Fin M) κ ℂ} {σSq : ℝ}
    {Rbar : κ → ℝ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec) {k : κ} (hR : 0 < Rbar k) :
    singleUserMinPower (fun i m ↦ A m i) σSq Rbar k < minRequiredPower A σSq Rbar k ↔
      (omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k) ≠ 0 := by
  have hgpos := (gramMatrix_inv_diag_pos hA k).1
  have hcp := lt_of_lt_of_le (inv_pos.mpr hgpos) (zfEffectiveGain_le_channelPower hA k)
  have hcoeff : 0 < σSq * (2 ^ Rbar k - 1) :=
    mul_pos hσ (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))
  rw [singleUserMinPower_apply, minRequiredPower_apply, div_eq_mul_inv, mul_right_comm,
    mul_lt_mul_iff_right₀ hcoeff, ← zfEffectiveGain_lt_channelPower_iff hA k]
  exact ⟨fun h ↦ by simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hcp) h,
    fun h ↦ by simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hgpos) h⟩

theorem sum_singleUserMinPower_le_sum_minRequiredPower {A : Matrix (Fin M) κ ℂ} {σSq : ℝ}
    {Rbar : κ → ℝ} {s : Finset κ} (hσ : 0 ≤ σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k) : ∑ k ∈ s, singleUserMinPower (fun i m ↦ A m i) σSq Rbar k ≤
      ∑ k ∈ s, minRequiredPower A σSq Rbar k :=
  Finset.sum_le_sum fun k hk ↦ singleUserMinPower_le_minRequiredPower hσ hA (hRbar k hk)

theorem sum_singleUserMinPower_lt_sum_minRequiredPower {A : Matrix (Fin M) κ ℂ} {σSq : ℝ}
    {Rbar : κ → ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k)
    (hNonOrth : ∃ k ∈ s, 0 < Rbar k ∧ (omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k) ≠ 0) :
    ∑ k ∈ s, singleUserMinPower (fun i m ↦ A m i) σSq Rbar k <
      ∑ k ∈ s, minRequiredPower A σSq Rbar k := by
  obtain ⟨k₀, hk₀, hR₀, hne₀⟩ := hNonOrth
  exact Finset.sum_lt_sum
    (fun k hk ↦ singleUserMinPower_le_minRequiredPower hσ.le hA (hRbar k hk))
    ⟨k₀, hk₀, (singleUserMinPower_lt_minRequiredPower_iff hσ hA hR₀).mpr hne₀⟩

/-- Unconditional infeasibility test: if `∑ singleUserMinPower > Pmax`, `p2FeasibleSet = ∅`. -/
theorem lemma1_infeasible_of_sum_su_gt {A : Matrix (Fin M) κ ℂ} {σSq Pmax : ℝ} {Rbar : κ → ℝ}
    {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k)
    (hgt : Pmax < ∑ k ∈ s, singleUserMinPower (fun i m ↦ A m i) σSq Rbar k) :
    p2FeasibleSet A σSq Rbar Pmax s = ∅ := by
  rw [p2FeasibleSet_eq_empty_iff hσ hA hRbar]
  exact lt_of_lt_of_le hgt (sum_singleUserMinPower_le_sum_minRequiredPower hσ.le hA hRbar)

/-- Infeasibility test at weak inequality under non-orthogonality and a positive rate target at a
non-orthogonal user. -/
theorem lemma1_infeasible_of_sum_su_ge {A : Matrix (Fin M) κ ℂ} {σSq Pmax : ℝ} {Rbar : κ → ℝ}
    {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 ≤ Rbar k)
    (hNonOrth : ∃ k ∈ s, 0 < Rbar k ∧ (omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k) ≠ 0)
    (hge : Pmax ≤ ∑ k ∈ s, singleUserMinPower (fun i m ↦ A m i) σSq Rbar k) :
    p2FeasibleSet A σSq Rbar Pmax s = ∅ := by
  rw [p2FeasibleSet_eq_empty_iff hσ hA hRbar]
  exact lt_of_le_of_lt hge (sum_singleUserMinPower_lt_sum_minRequiredPower hσ hA hRbar hNonOrth)

/-- Infeasibility test at weak inequality for `Pmax > 0` when every user in `s` is non-orthogonal
to the remaining scheduled users. -/
theorem lemma1_infeasible_of_sum_su_ge_of_pos_budget {A : Matrix (Fin M) κ ℂ} {σSq Pmax : ℝ}
    {Rbar : κ → ℝ} {s : Finset κ} (hσ : 0 < σSq) (hP : 0 < Pmax)
    (hA : Function.Injective A.mulVec) (hRbar : ∀ k ∈ s, 0 ≤ Rbar k)
    (hNonOrth : ∀ k ∈ s, (omitUserChannelMatrix A k)ᴴ *ᵥ (fun m ↦ A m k) ≠ 0)
    (hge : Pmax ≤ ∑ k ∈ s, singleUserMinPower (fun i m ↦ A m i) σSq Rbar k) :
    p2FeasibleSet A σSq Rbar Pmax s = ∅ := by
  obtain ⟨k₀, hk₀, hpos₀⟩ : ∃ k ∈ s, 0 < singleUserMinPower (fun i m ↦ A m i) σSq Rbar k := by
    by_contra hno; push Not at hno; linarith [Finset.sum_nonpos hno]
  have hR₀ : 0 < Rbar k₀ := by
    by_contra hle; push Not at hle; have h0 := le_antisymm hle (hRbar k₀ hk₀)
    rw [singleUserMinPower_apply, h0, Real.rpow_zero, sub_self, mul_zero] at hpos₀
    exact lt_irrefl 0 hpos₀
  exact lemma1_infeasible_of_sum_su_ge hσ hA hRbar ⟨k₀, hk₀, hR₀, hNonOrth k₀ hk₀⟩ hge

/-- Infeasibility test at weak inequality from pairwise non-orthogonality when all scheduled users
have strictly positive minimum rate targets. -/
theorem lemma1_infeasible_of_sum_su_ge_of_all_pos {A : Matrix (Fin M) κ ℂ} {σSq Pmax : ℝ}
    {Rbar : κ → ℝ} {s : Finset κ} (hσ : 0 < σSq) (hA : Function.Injective A.mulVec)
    (hRbar : ∀ k ∈ s, 0 < Rbar k)
    (hPair : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ star (fun m ↦ A m i) ⬝ᵥ (fun m ↦ A m j) ≠ 0)
    (hge : Pmax ≤ ∑ k ∈ s, singleUserMinPower (fun i m ↦ A m i) σSq Rbar k) :
    p2FeasibleSet A σSq Rbar Pmax s = ∅ := by
  obtain ⟨i, _, j, hj, hij, hdot⟩ := hPair
  refine lemma1_infeasible_of_sum_su_ge hσ hA (fun k hk ↦ (hRbar k hk).le)
    ⟨j, hj, hRbar j hj, ?_⟩ hge
  rw [ne_eq, omitUserChannelMatrix_conjTranspose_mulVec_eq_zero_iff]
  exact fun horth ↦ hdot (horth i hij)

end SchurAndLemma1

/-- Any full-column-rank channel matrix has strictly positive channel power in every column. -/
theorem channelPower_pos_of_mulVec_injective {M : ℕ} {κ : Type*} [Fintype κ]
    {A : Matrix (Fin M) κ ℂ} (hA : Function.Injective A.mulVec) (k : κ) :
    0 < channelPower (fun m ↦ A m k) := by
  classical
  exact lt_of_lt_of_le (inv_pos.mpr (gramMatrix_inv_diag_pos hA k).1)
    (zfEffectiveGain_le_channelPower hA k)

/-! ### Boundary Witness and Two-User Non-Necessity Witness -/

section Witnesses

private lemma fin2_mulVec_inj (a : Fin 2 → Fin 2 → ℂ) (h0 : a 0 = ![1, 0]) (h1 : a 1 1 = 1) :
    Function.Injective (scheduledChannelMatrix a).mulVec := by
  intro x y hxy; have r0 := congrFun hxy 0; have r1 := congrFun hxy 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, scheduledChannelMatrix_apply, h0,
    Matrix.cons_val_zero, Matrix.cons_val_one, h1, one_mul, zero_mul] at r0 r1
  have hxy1 : x 1 = y 1 := by simpa using r1
  have hxy0 : x 0 + a 1 0 * y 1 = y 0 + a 1 0 * y 1 := by simpa [hxy1] using r0
  ext i; fin_cases i <;> [exact add_right_cancel hxy0; exact hxy1]

/-- Orthogonal 2-user witness showing `∑ singleUserMinPower = Pmax` with positive rates can be
feasible when channels are mutually orthogonal. -/
theorem exists_orthogonal_sum_su_eq_feasible : ∃ (a : Fin 2 → Fin 2 → ℂ) (Rbar : Fin 2 → ℝ),
      Function.Injective (scheduledChannelMatrix a).mulVec ∧ (∀ k : Fin 2, 0 < Rbar k) ∧
      ∑ k : Fin 2, singleUserMinPower a 1 Rbar k = 2 ∧
      (p2FeasibleSet (scheduledChannelMatrix a) 1 Rbar 2 Finset.univ).Nonempty := by
  let a : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 0] else ![0, 1]
  let Rbar : Fin 2 → ℝ := fun _ ↦ 1; let A := scheduledChannelMatrix a
  have hA : Function.Injective A.mulVec := fin2_mulVec_inj a rfl rfl
  have hinv : (gramMatrix A)⁻¹ = 1 := by
    have hg : gramMatrix A = 1 := by
      rw [gramMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, a, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hg, inv_one]
  refine ⟨a, Rbar, hA, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · have h0 : channelPower (a 0) = 1 := by simp [channelPower_def, a, Fin.sum_univ_two]
    have h1 : channelPower (a 1) = 1 := by simp [channelPower_def, a, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, singleUserMinPower_apply, Rbar, h0, h1]; norm_num
  · refine ⟨fun _ ↦ 1, (p2Feasible_iff_minPower_le zero_lt_one hA
      (fun _ _ ↦ zero_le_one) _).mpr ⟨fun k _ ↦ ?_, by norm_num⟩⟩
    fin_cases k <;> simp [minRequiredPower_apply, hinv] <;> norm_num

/-- Concrete 2-user witness proving non-necessity of Lemma 1: `∑ singleUserMinPower = 3/2 < 2`,
yet `p2FeasibleSet = ∅` because `∑ minRequiredPower = 3 > 2`. -/
theorem exists_twoUser_su_lt_infeasible : ∃ (a : Fin 2 → Fin 2 → ℂ) (Rbar : Fin 2 → ℝ),
      Function.Injective (scheduledChannelMatrix a).mulVec ∧ (∀ k : Fin 2, 0 < Rbar k) ∧
      ∑ k : Fin 2, singleUserMinPower a 1 Rbar k < 2 ∧
      p2FeasibleSet (scheduledChannelMatrix a) 1 Rbar 2 Finset.univ = ∅ := by
  let a : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 0] else ![1, 1]
  let Rbar : Fin 2 → ℝ := fun _ ↦ 1; let A := scheduledChannelMatrix a
  have hA : Function.Injective A.mulVec := fin2_mulVec_inj a rfl rfl
  let invCand : Matrix (Fin 2) (Fin 2) ℂ := !![2, -1; -1, 1]
  have hinv : (gramMatrix A)⁻¹ = invCand := Matrix.inv_eq_right_inv (by
    rw [gramMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, a, invCand, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  refine ⟨a, Rbar, hA, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · have h0 : channelPower (a 0) = 1 := by simp [channelPower_def, a, Fin.sum_univ_two]
    have h1 : channelPower (a 1) = 2 := by simp [channelPower_def, a, Fin.sum_univ_two]; norm_num
    rw [Fin.sum_univ_two, singleUserMinPower_apply, singleUserMinPower_apply, h0, h1]
    simp only [Rbar]; norm_num
  · rw [p2FeasibleSet_eq_empty_iff zero_lt_one hA (fun _ _ ↦ zero_le_one)]
    have : ∑ k : Fin 2, minRequiredPower A 1 Rbar k = 3 := by
      rw [Fin.sum_univ_two, minRequiredPower_apply, minRequiredPower_apply, hinv]
      simp [invCand, Rbar]; norm_num
    linarith

/-- Non-orthogonal 2-user witness showing `∑ singleUserMinPower = Pmax` (`= 0`) can remain
feasible when all minimum rate targets are zero (`Rbar = 0`), witnessing necessity of the
positivity side conditions in `lemma1_infeasible_of_sum_su_ge*`. -/
theorem exists_nonOrthogonal_zeroRate_sum_su_eq_feasible :
    ∃ (a : Fin 2 → Fin 2 → ℂ) (Rbar : Fin 2 → ℝ),
      Function.Injective (scheduledChannelMatrix a).mulVec ∧
      star (a 0) ⬝ᵥ a 1 ≠ 0 ∧ (∀ k : Fin 2, 0 ≤ Rbar k) ∧
      ∑ k : Fin 2, singleUserMinPower a 1 Rbar k = 0 ∧
      (p2FeasibleSet (scheduledChannelMatrix a) 1 Rbar 0 Finset.univ).Nonempty := by
  let a : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 0] else ![1, 1]
  let Rbar : Fin 2 → ℝ := fun _ ↦ 0; let A := scheduledChannelMatrix a
  have hA : Function.Injective A.mulVec := fin2_mulVec_inj a rfl rfl
  have hdot : star (a 0) ⬝ᵥ a 1 ≠ 0 := by simp [a, dotProduct, Fin.sum_univ_two]
  refine ⟨a, Rbar, hA, hdot, fun _ ↦ le_rfl, ?_, ?_⟩
  · simp [singleUserMinPower_apply, Rbar]
  · refine ⟨fun _ ↦ 0, (p2Feasible_iff_minPower_le zero_lt_one hA
      (fun _ _ ↦ le_rfl) _).mpr ⟨fun k _ ↦ ?_, by norm_num⟩⟩
    fin_cases k <;> simp [minRequiredPower_apply]

end Witnesses

end Papers.arxiv_2205_06861

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Limit Cycles of AdaBoost",
   arXiv:2209.06928 (v1), https://arxiv.org/abs/2209.06928. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_06928.WeightCycles

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Rudin Three-Point Cyclic Example and Joint Non-Vacuity Witnesses

Formalizes the Rudin three-point cyclic example (`main.tex` L210–220, L230, L320–322) and
provides compiling joint intended-domain non-vacuity witnesses:

1. **Rudin three-point mistake lattice (`rudinEta`)**:
   verification of `IsMistakeDichotomy` and `HasPeriodicLearningCondition`.
2. **Stationary golden-ratio limit cycle (`rudinStatW`)**:
   explicit `IsAdaBoostTrajectoryFrom` with strictly positive weights, unique optimal
   weak-classifier selection over `{rudinEta 0, rudinEta 1, rudinEta 2}`, constant Farey-map
   edge cycle `r ≡ Real.goldenRatio⁻¹`, and constant rational alternative weights `β ≡ 1`,
   serving as a joint intended-domain non-vacuity witness for Theorems `thm:3wgt`, `prop:wvals`,
   `def:altw`, `rem:rat`, and `thm:gencyc`.
3. **Uniform-initialization Optimal AdaBoost run (`rudinUnifW`)**:
   verification of `IsOptimalAdaBoostRun` starting from `(1 / 3, 1 / 3, 1 / 3)` on `rudinEta`,
   together with exact Farey contraction `r (t + 1) = Dynamics.fareyRight (r t)` for `t ≥ 2`
   and convergence `Tendsto r atTop (𝓝 Real.goldenRatio⁻¹)`.

## Main declarations

- `rudinEta`, `rudinEta_dichotomy`, `rudinEta_nabla`.
- `rudinStatW`, `rudinStatW_pos`, `rudinStatW_mem_probSimplex`, `rudinStatW_edge`,
  `rudinStatW_weightUpdate`, `rudinStat_isAdaBoostTrajectoryFrom`, `rudinStat_isFareyMapCycle`,
  `rudinStat_hasRationalAltWeightsFrom`, `rudinStat_argmax_strict`,
  `rudinStat_isOptimalAdaBoostTrajectoryFrom`, `optimalTrajectory_nonvacuity_witness`,
  `joint_nonvacuity_witness`.
- `rudinUnifW`, `rudinUnifEdge`, `rudinUnif_isOptimalAdaBoostRun`,
  `rudinUnifEdge_succ_eq_fareyRight`, `rudinUnifEdge_tendsto_goldenRatio_inv`,
  `optimalRun_nonvacuity_witness`.

## Source correspondence

- `main.tex`:
  - Example (L210–220): `rudinEta`, `rudinStatW`, `rudinStat_isOptimalAdaBoostTrajectoryFrom`,
    `optimalTrajectory_nonvacuity_witness`, `rudinUnifW`, `optimalRun_nonvacuity_witness`.
  - Section 3 asymptotic convergence (L230, L320–322): `rudinUnifEdge_succ_eq_fareyRight`,
    `rudinUnifEdge_tendsto_goldenRatio_inv`.

## Formalization notes

None in this module (see `Papers/arxiv-2209.06928/SharpnessCounterexamples.lean` and
`Papers/arxiv-2209.06928/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2209_06928

open Filter Finset Function Set Topology

/-! ### Rudin Three-Point Mistake Lattice and Stationary Golden-Ratio Cycle -/

section RudinExample

/-- Cyclic three-point mistake lattice (`main.tex` L210–220):
at step `t`, coordinate `2 - t % 3` is `-1` and the other two coordinates are `1`. -/
def rudinEta (t : ℕ) (i : Fin 3) : ℤ :=
  if i.val = 2 - t % 3 then -1 else 1

/-- Every column `rudinEta t` is a mistake dichotomy. -/
theorem rudinEta_dichotomy (t : ℕ) : IsMistakeDichotomy (rudinEta t) := by
  rw [isMistakeDichotomy_iff]
  intro i
  rw [rudinEta]
  split_ifs <;> simp

/-- `rudinEta` satisfies the global periodic learning condition `∇`. -/
theorem rudinEta_nabla : HasPeriodicLearningCondition rudinEta := by
  rw [hasPeriodicLearningCondition_iff]
  intro t
  rw [nablaStep_iff]
  intro i hi
  rw [rudinEta] at hi ⊢
  have hne : 2 - (t + 1) % 3 ≠ 2 - t % 3 := by omega
  split_ifs with h1
  · omega
  · rfl

private lemma goldenRatio_inv_pos_r : 0 < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma goldenRatio_inv_lt_one_r : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma goldenRatio_inv_sq_eq :
    Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := by
  have hfix : 1 / (Real.goldenRatio⁻¹ + 1) = Real.goldenRatio⁻¹ := by
    simpa [Dynamics.fareyRight_def] using Dynamics.fareyRight_goldenRatio_inv
  have hpos : Real.goldenRatio⁻¹ + 1 ≠ 0 := by positivity [goldenRatio_inv_pos_r]
  have hmul : 1 = Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹ + 1) :=
    (div_eq_iff hpos).mp hfix
  linarith

private lemma goldenRatio_inv_mul_add_one :
    Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) = 1 := by
  linarith [goldenRatio_inv_sq_eq]

private lemma half_lt_goldenRatio_inv_r : (1 / 2 : ℝ) < Real.goldenRatio⁻¹ := by
  have hsq : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := goldenRatio_inv_sq_eq
  have hpos : 0 < Real.goldenRatio⁻¹ := goldenRatio_inv_pos_r
  nlinarith

/-- Stationary weight cycle on `Fin 3` (`main.tex` L230) realizing the golden-ratio fixed point
`Real.goldenRatio⁻¹`: entries cycle cyclically through `1 / 2`, `φ⁻¹ / 2`, and
`(1 - φ⁻¹) / 2`. -/
noncomputable def rudinStatW (t : ℕ) (i : Fin 3) : ℝ :=
  if (t + i.val) % 3 = 0 then 1 / 2
  else if (t + i.val) % 3 = 1 then Real.goldenRatio⁻¹ / 2
  else (1 - Real.goldenRatio⁻¹) / 2

/-- Every weight of `rudinStatW` is strictly positive. -/
theorem rudinStatW_pos (t : ℕ) (i : Fin 3) : 0 < rudinStatW t i := by
  have hpos := goldenRatio_inv_pos_r
  have hlt1 := goldenRatio_inv_lt_one_r
  rw [rudinStatW]
  split_ifs <;> linarith

private lemma sum_fin3 (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

/-- Every `rudinStatW t` belongs to `ProbSimplex (Fin 3)`. -/
theorem rudinStatW_mem_probSimplex (t : ℕ) : rudinStatW t ∈ ProbSimplex (Fin 3) := by
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ (rudinStatW_pos t i).le, ?_⟩
  rw [sum_fin3, rudinStatW, rudinStatW, rudinStatW]
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with h | h | h
  · have h1 : (t + 1) % 3 = 1 := by omega
    have h2 : (t + 2) % 3 = 2 := by omega
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, h, h1, h2,
      zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false]
    ring
  · have h1 : (t + 1) % 3 = 2 := by omega
    have h2 : (t + 2) % 3 = 0 := by omega
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, h, h1, h2,
      zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false]
    ring
  · have h1 : (t + 1) % 3 = 0 := by omega
    have h2 : (t + 2) % 3 = 1 := by omega
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, h, h1, h2,
      zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false]
    ring

/-- The edge of `rudinStatW t` under `rudinEta t` equals `Real.goldenRatio⁻¹` at every `t`. -/
theorem rudinStatW_edge (t : ℕ) : edge (rudinStatW t) (rudinEta t) = Real.goldenRatio⁻¹ := by
  rw [edge_eq_one_sub_two_mul_sum_Jset (rudinStatW_mem_probSimplex t) (rudinEta_dichotomy t)]
  have hsumJ : ∑ j ∈ Jset (rudinEta t), rudinStatW t j = (1 - Real.goldenRatio⁻¹) / 2 := by
    have heq : Jset (rudinEta t) =
        Finset.univ.filter fun j : Fin 3 ↦ j.val = 2 - t % 3 := by
      ext j
      simp [rudinEta]
    rw [heq]
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hm with h | h | h
    · have hf : (Finset.univ.filter fun j : Fin 3 ↦ j.val = 2 - t % 3) = {2} := by
        ext j; fin_cases j <;> simp [h]
      rw [hf, Finset.sum_singleton, rudinStatW]
      simp [Nat.add_mod, h]
    · have hf : (Finset.univ.filter fun j : Fin 3 ↦ j.val = 2 - t % 3) = {1} := by
        ext j; fin_cases j <;> simp [h]
      rw [hf, Finset.sum_singleton, rudinStatW]
      simp [Nat.add_mod, h]
    · have hf : (Finset.univ.filter fun j : Fin 3 ↦ j.val = 2 - t % 3) = {0} := by
        ext j; fin_cases j <;> simp [h]
      rw [hf, Finset.sum_singleton, rudinStatW]
      simp [h]
  rw [hsumJ]
  ring

/-- Algebraic weight update step for `rudinStatW`. -/
theorem rudinStatW_weightUpdate (t : ℕ) :
    rudinStatW (t + 1) = weightUpdate (rudinStatW t) (rudinEta t) Real.goldenRatio⁻¹ := by
  ext i
  have hsq : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := goldenRatio_inv_sq_eq
  have hmul : Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) = 1 :=
    goldenRatio_inv_mul_add_one
  have hpos := goldenRatio_inv_pos_r
  have hlt1 := goldenRatio_inv_lt_one_r
  rw [rudinStatW, weightUpdate_apply, rudinStatW, rudinEta]
  set φ' := Real.goldenRatio⁻¹
  have h1mr : 1 - φ' = φ' ^ 2 := hsq.symm
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with h | h | h
  · have h1 : (t + 1) % 3 = 1 := by omega
    have h2 : (t + 2) % 3 = 2 := by omega
    have h3 : (t + 3) % 3 = 0 := by omega
    fin_cases i <;>
      simp [h, h1, h2, h3, ← sub_eq_add_neg, h1mr] <;>
      field_simp [hpos.ne', (sub_pos.mpr hlt1).ne'] <;>
      nlinarith [hsq, hmul]
  · have h1 : (t + 1) % 3 = 2 := by omega
    have h2 : (t + 2) % 3 = 0 := by omega
    have h3 : (t + 3) % 3 = 1 := by omega
    fin_cases i <;>
      simp [h, h1, h2, h3, ← sub_eq_add_neg, h1mr] <;>
      field_simp [hpos.ne', (sub_pos.mpr hlt1).ne'] <;>
      nlinarith [hsq, hmul]
  · have h1 : (t + 1) % 3 = 0 := by omega
    have h2 : (t + 2) % 3 = 1 := by omega
    have h3 : (t + 3) % 3 = 2 := by omega
    fin_cases i <;>
      simp [h, h1, h2, h3, ← sub_eq_add_neg, h1mr] <;>
      field_simp [hpos.ne', (sub_pos.mpr hlt1).ne'] <;>
      nlinarith [hsq, hmul]

/-- `rudinStatW` and `rudinEta` form a complete AdaBoost trajectory at constant edge `φ⁻¹`. -/
theorem rudinStat_isAdaBoostTrajectoryFrom :
    IsAdaBoostTrajectoryFrom rudinStatW rudinEta (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
  rw [isAdaBoostTrajectoryFrom_iff]
  intro t _
  refine ⟨rudinStatW_mem_probSimplex t, rudinEta_dichotomy t, (rudinStatW_edge t).symm,
    abs_lt.mpr ⟨by linarith [goldenRatio_inv_pos_r], goldenRatio_inv_lt_one_r⟩,
    rudinStatW_weightUpdate t⟩

/-- The constant sequence `fun _ ↦ Real.goldenRatio⁻¹` is a period-`1` Farey-map cycle. -/
theorem rudinStat_isFareyMapCycle :
    IsFareyMapCycle (fun _ ↦ Real.goldenRatio⁻¹) 0 1 := by
  rw [isFareyMapCycle_iff]
  refine ⟨Nat.one_pos, fun _ _ ↦ ⟨goldenRatio_inv_pos_r, goldenRatio_inv_lt_one_r.le⟩,
    fun _ _ ↦ Or.inr Dynamics.fareyRight_goldenRatio_inv.symm, fun _ _ ↦ rfl,
    fun i j hi hj hij ↦ ?_⟩
  omega

/-- Constant `1` provides rational alternative weights (`rem:rat`) along `rudinStatW`. -/
theorem rudinStat_hasRationalAltWeightsFrom :
    HasRationalAltWeightsFrom rudinStatW rudinEta (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
  rw [hasRationalAltWeightsFrom_iff]
  intro t ht
  rw [hasRationalAltWeightsAt_iff]
  refine ⟨fun _ ↦ 1, ?_, fun _ ↦ ⟨1, by norm_num⟩⟩
  rw [isAltWeights_iff]
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hm : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hm with h | h | h
  · have hIp : IPlus (rudinEta s) (rudinEta (s + 1)) = {0} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    have hIm : IMinus (rudinEta s) (rudinEta (s + 1)) = {2} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    have hJp : JPlus (rudinEta s) (rudinEta (s + 1)) = {1} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    refine ⟨fun _ ↦ h1_mem, by simp [hIp], by simp [hIm], by simp [hJp], ?_, ?_, ?_⟩
    · intro i hi
      rw [hIp, Finset.mem_singleton] at hi
      subst hi; simp [rudinStatW, Nat.add_mod, h]
    · intro i hi
      rw [hIm, Finset.mem_singleton] at hi
      subst hi; simp [rudinStatW, Nat.add_mod, h]
    · intro j hj
      rw [hJp, Finset.mem_singleton] at hj
      subst hj; simp [rudinStatW, Nat.add_mod, h]
  · have hIp : IPlus (rudinEta s) (rudinEta (s + 1)) = {2} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    have hIm : IMinus (rudinEta s) (rudinEta (s + 1)) = {1} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    have hJp : JPlus (rudinEta s) (rudinEta (s + 1)) = {0} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    refine ⟨fun _ ↦ h1_mem, by simp [hIp], by simp [hIm], by simp [hJp], ?_, ?_, ?_⟩
    · intro i hi
      rw [hIp, Finset.mem_singleton] at hi
      subst hi; simp [rudinStatW, Nat.add_mod, h]
    · intro i hi
      rw [hIm, Finset.mem_singleton] at hi
      subst hi; simp [rudinStatW, Nat.add_mod, h]
    · intro j hj
      rw [hJp, Finset.mem_singleton] at hj
      subst hj; simp [rudinStatW, Nat.add_mod, h]
  · have hIp : IPlus (rudinEta s) (rudinEta (s + 1)) = {1} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    have hIm : IMinus (rudinEta s) (rudinEta (s + 1)) = {0} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    have hJp : JPlus (rudinEta s) (rudinEta (s + 1)) = {2} := by
      ext i; fin_cases i <;> simp [rudinEta, Nat.add_mod, h]
    refine ⟨fun _ ↦ h1_mem, by simp [hIp], by simp [hIm], by simp [hJp], ?_, ?_, ?_⟩
    · intro i hi
      rw [hIp, Finset.mem_singleton] at hi
      subst hi; simp [rudinStatW, Nat.add_mod, h]
    · intro i hi
      rw [hIm, Finset.mem_singleton] at hi
      subst hi; simp [rudinStatW, Nat.add_mod, h]
    · intro j hj
      rw [hJp, Finset.mem_singleton] at hj
      subst hj; simp [rudinStatW, Nat.add_mod, h]

/-- At every iteration `t`, `rudinEta t` strictly maximizes the edge among the three dichotomies
`{rudinEta 0, rudinEta 1, rudinEta 2}` with respect to `rudinStatW t`. -/
theorem rudinStat_argmax_strict (t : ℕ) {h' : Fin 3 → ℤ}
    (hh' : h' ∈ ({rudinEta 0, rudinEta 1, rudinEta 2} : Set (Fin 3 → ℤ)))
    (hne : h' ≠ rudinEta t) :
    edge (rudinStatW t) h' < edge (rudinStatW t) (rudinEta t) := by
  have hphi := half_lt_goldenRatio_inv_r
  have hlt1 := goldenRatio_inv_lt_one_r
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hh' with rfl | rfl | rfl <;> rcases hm with h | h | h
  · exfalso; apply hne; ext i; fin_cases i <;> simp [rudinEta, h]
  · rw [rudinStatW_edge, edge_eq_sum_mul _ (rudinEta_dichotomy 0), sum_fin3]
    simp only [rudinStatW, rudinEta, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.add_zero, Nat.add_mod, h, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false,
      Int.cast_one, Int.cast_neg]
    linarith
  · rw [rudinStatW_edge, edge_eq_sum_mul _ (rudinEta_dichotomy 0), sum_fin3]
    simp only [rudinStatW, rudinEta, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.add_zero, Nat.add_mod, h, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false,
      Int.cast_one, Int.cast_neg]
    linarith
  · rw [rudinStatW_edge, edge_eq_sum_mul _ (rudinEta_dichotomy 1), sum_fin3]
    simp only [rudinStatW, rudinEta, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.add_zero, Nat.add_mod, h, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false,
      Int.cast_one, Int.cast_neg]
    linarith
  · exfalso; apply hne; ext i; fin_cases i <;> simp [rudinEta, h]
  · rw [rudinStatW_edge, edge_eq_sum_mul _ (rudinEta_dichotomy 1), sum_fin3]
    simp only [rudinStatW, rudinEta, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.add_zero, Nat.add_mod, h, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false,
      Int.cast_one, Int.cast_neg]
    linarith
  · rw [rudinStatW_edge, edge_eq_sum_mul _ (rudinEta_dichotomy 2), sum_fin3]
    simp only [rudinStatW, rudinEta, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.add_zero, Nat.add_mod, h, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false,
      Int.cast_one, Int.cast_neg]
    linarith
  · rw [rudinStatW_edge, edge_eq_sum_mul _ (rudinEta_dichotomy 2), sum_fin3]
    simp only [rudinStatW, rudinEta, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.add_zero, Nat.add_mod, h, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, zero_ne_one, Nat.reduceEqDiff, ite_true, ite_false,
      Int.cast_one, Int.cast_neg]
    linarith
  · exfalso; apply hne; ext i; fin_cases i <;> simp [rudinEta, h]

/-- `(rudinStatW, rudinEta, fun _ ↦ Real.goldenRatio⁻¹)` is a complete Optimal AdaBoost
trajectory from iteration `0` over `{rudinEta 0, rudinEta 1, rudinEta 2}`. -/
theorem rudinStat_isOptimalAdaBoostTrajectoryFrom :
    IsOptimalAdaBoostTrajectoryFrom (id : Fin 3 → Fin 3) (fun _ ↦ 1)
      ({rudinEta 0, rudinEta 1, rudinEta 2} : Set (Fin 3 → ℤ))
      rudinEta rudinStatW rudinEta (fun _ ↦ Real.goldenRatio⁻¹) 0 := by
  rw [isOptimalAdaBoostTrajectoryFrom_iff]
  refine ⟨isMistakeDichotomy_iff.mpr (by intro _; exact Or.inl rfl), ?_,
    rudinStatW_mem_probSimplex 0, fun i ↦ rudinStatW_pos 0 i, ?_⟩
  · rintro h (rfl | rfl | rfl) z
    · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy 0) z
    · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy 1) z
    · exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy 2) z
  intro t _
  have hmemH : rudinEta t ∈ ({rudinEta 0, rudinEta 1, rudinEta 2} : Set (Fin 3 → ℤ)) := by
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hm with h | h | h
    · left; ext i; simp [rudinEta, h]
    · right; left; ext i; simp [rudinEta, h]
    · right; right; ext i; simp [rudinEta, h]
  have habs : |edge (rudinStatW t) (rudinEta t)| < 1 := by
    rw [rudinStatW_edge]
    exact abs_lt.mpr ⟨by linarith [goldenRatio_inv_pos_r], goldenRatio_inv_lt_one_r⟩
  refine ⟨hmemH, by ext i; simp, (rudinStatW_edge t).symm,
    goldenRatio_inv_pos_r, goldenRatio_inv_lt_one_r, ?_, ?_⟩
  · intro h' hh'
    have hh_eq : (fun i : Fin 3 ↦ (1 : ℤ) * h' (id i)) = h' := by ext i; simp
    rw [hh_eq, ← rudinStatW_edge t]
    by_cases heq : h' = rudinEta t
    · subst heq; exact le_rfl
    · exact (rudinStat_argmax_strict t hh' heq).le
  · rw [expWeightUpdate_eq_weightUpdate (rudinStatW_mem_probSimplex t)
      (rudinEta_dichotomy t) habs, rudinStatW_edge]
    exact rudinStatW_weightUpdate t

/-- **Joint non-vacuity witness for `IsOptimalAdaBoostTrajectoryFrom.eq_of_eq_at` (`thm:gencyc`)**:
`rudinStatW`, `rudinEta`, and the constant golden-ratio edge `Real.goldenRatio⁻¹` simultaneously
satisfy all hypotheses of `IsOptimalAdaBoostTrajectoryFrom.eq_of_eq_at`. -/
theorem optimalTrajectory_nonvacuity_witness :
    ∃ (H : Set (Fin 3 → ℤ)) (hseq : ℕ → Fin 3 → ℤ) (w : ℕ → Fin 3 → ℝ)
      (η : ℕ → Fin 3 → ℤ) (r : ℕ → ℝ) (l k : ℕ),
      IsOptimalAdaBoostTrajectoryFrom (id : Fin 3 → Fin 3) (fun _ ↦ 1) H hseq w η r l ∧
        IsFareyMapCycle r l k ∧
        HasPeriodicLearningConditionFrom η l ∧
        HasRationalAltWeightsFrom w η r l := by
  have hnabla0 : HasPeriodicLearningConditionFrom rudinEta 0 :=
    hasPeriodicLearningConditionFrom_iff.mpr
      (by intro t _; exact hasPeriodicLearningCondition_iff.mp rudinEta_nabla t)
  exact ⟨{rudinEta 0, rudinEta 1, rudinEta 2}, rudinEta, rudinStatW, rudinEta,
    fun _ ↦ Real.goldenRatio⁻¹, 0, 1,
    rudinStat_isOptimalAdaBoostTrajectoryFrom, rudinStat_isFareyMapCycle,
    hnabla0, rudinStat_hasRationalAltWeightsFrom⟩

/-- **Joint intended-domain non-vacuity witness**: `rudinStatW`, `rudinEta`, and the constant
golden-ratio edge `Real.goldenRatio⁻¹` simultaneously satisfy all hypotheses of `IsFareyMapCycle`,
`IsAdaBoostTrajectoryFrom`, `HasPeriodicLearningConditionFrom`, strict weight positivity,
`HasRationalAltWeightsFrom`, and `HasSimplifiedEdgeUpdate`. -/
theorem joint_nonvacuity_witness :
    ∃ (w : ℕ → Fin 3 → ℝ) (η : ℕ → Fin 3 → ℤ) (r : ℕ → ℝ) (l k : ℕ),
      IsFareyMapCycle r l k ∧
        IsAdaBoostTrajectoryFrom w η r l ∧
        HasPeriodicLearningConditionFrom η l ∧
        (∀ t, l ≤ t → ∀ i, 0 < w t i) ∧
        HasRationalAltWeightsFrom w η r l ∧
        (∀ t, l ≤ t → HasSimplifiedEdgeUpdate (w t) (η t) (η (t + 1)) (r t) (r (t + 1))) := by
  have hnabla0 : HasPeriodicLearningConditionFrom rudinEta 0 :=
    hasPeriodicLearningConditionFrom_iff.mpr fun t _ ↦
      hasPeriodicLearningCondition_iff.mp rudinEta_nabla t
  refine ⟨rudinStatW, rudinEta, fun _ ↦ Real.goldenRatio⁻¹, 0, 1,
    rudinStat_isFareyMapCycle, rudinStat_isAdaBoostTrajectoryFrom, hnabla0,
    fun t _ i ↦ rudinStatW_pos t i, rudinStat_hasRationalAltWeightsFrom, ?_⟩
  exact (hasPeriodicLearningConditionFrom_iff_forall_edge_update
    rudinStat_isAdaBoostTrajectoryFrom (fun i ↦ rudinStatW_pos 0 i)).mp hnabla0

end RudinExample

/-! ### Uniform-Initialization Optimal AdaBoost Run on the Rudin Example -/

section RudinUniformRun

/-- Weight sequence of Algorithm 1 (`alg:adaboost`) initialized uniformly at `(1 / 3, 1 / 3, 1 / 3)`
on the Rudin three-point mistake lattice `rudinEta`. -/
noncomputable def rudinUnifW : ℕ → Fin 3 → ℝ
  | 0 => fun _ ↦ (1 : ℝ) / 3
  | t + 1 => expWeightUpdate (rudinUnifW t) (rudinEta t)

/-- Edge sequence `rudinUnifEdge t = edge (rudinUnifW t) (rudinEta t)` for the uniform-init
Rudin run. -/
noncomputable def rudinUnifEdge (t : ℕ) : ℝ :=
  edge (rudinUnifW t) (rudinEta t)

private lemma rudinUnif_step0 :
    rudinUnifW 0 ∈ ProbSimplex (Fin 3) ∧ rudinUnifEdge 0 = 1 / 3 ∧
      rudinUnifW 1 = fun i : Fin 3 ↦ if i = 0 then 1 / 4 else if i = 1 then 1 / 4 else 1 / 2 := by
  have hmem : rudinUnifW 0 ∈ ProbSimplex (Fin 3) := by
    rw [mem_probSimplex_iff]
    refine ⟨fun _ ↦ by simp only [rudinUnifW]; norm_num, ?_⟩
    rw [sum_fin3]
    simp only [rudinUnifW]
    norm_num
  have hedge : rudinUnifEdge 0 = 1 / 3 := by
    rw [rudinUnifEdge, edge_eq_sum_mul _ (rudinEta_dichotomy 0), sum_fin3]
    simp [rudinUnifW, rudinEta]
  have hupd : rudinUnifW 1 = weightUpdate (rudinUnifW 0) (rudinEta 0) (rudinUnifEdge 0) := by
    conv_lhs => rw [rudinUnifW]
    rw [expWeightUpdate_eq_weightUpdate hmem (rudinEta_dichotomy 0)
      (by rw [← rudinUnifEdge, hedge]; norm_num)]
    rfl
  refine ⟨hmem, hedge, ?_⟩
  ext i
  rw [hupd, weightUpdate_apply, hedge]
  fin_cases i <;> simp [rudinUnifW, rudinEta] <;> norm_num

private lemma rudinUnif_step1 :
    rudinUnifW 1 ∈ ProbSimplex (Fin 3) ∧ rudinUnifEdge 1 = 1 / 2 ∧
      rudinUnifW 2 = fun i : Fin 3 ↦ if i = 0 then 1 / 6 else if i = 1 then 1 / 2 else 1 / 3 := by
  obtain ⟨_, _, hw1⟩ := rudinUnif_step0
  have hmem : rudinUnifW 1 ∈ ProbSimplex (Fin 3) := by
    rw [mem_probSimplex_iff, hw1]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [sum_fin3]
    norm_num
  have hedge : rudinUnifEdge 1 = 1 / 2 := by
    rw [rudinUnifEdge, edge_eq_sum_mul _ (rudinEta_dichotomy 1), sum_fin3, hw1]
    simp [rudinEta]
  have hupd : rudinUnifW 2 = weightUpdate (rudinUnifW 1) (rudinEta 1) (rudinUnifEdge 1) := by
    conv_lhs => rw [rudinUnifW]
    rw [expWeightUpdate_eq_weightUpdate hmem (rudinEta_dichotomy 1)
      (by rw [← rudinUnifEdge, hedge]; norm_num)]
    rfl
  refine ⟨hmem, hedge, ?_⟩
  ext i
  rw [hupd, weightUpdate_apply, hw1, hedge]
  fin_cases i <;> simp [rudinEta] <;> norm_num

private lemma rudinUnif_step2 :
    rudinUnifW 2 ∈ ProbSimplex (Fin 3) ∧ rudinUnifEdge 2 = 2 / 3 ∧
      rudinUnifW 3 = fun i : Fin 3 ↦
        if i = 0 then 1 / 2 else if i = 1 then 3 / 10 else 1 / 5 := by
  obtain ⟨_, _, hw2⟩ := rudinUnif_step1
  have hmem : rudinUnifW 2 ∈ ProbSimplex (Fin 3) := by
    rw [mem_probSimplex_iff, hw2]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [sum_fin3]
    norm_num
  have hedge : rudinUnifEdge 2 = 2 / 3 := by
    rw [rudinUnifEdge, edge_eq_sum_mul _ (rudinEta_dichotomy 2), sum_fin3, hw2]
    simp [rudinEta]
    norm_num
  have hupd : rudinUnifW 3 = weightUpdate (rudinUnifW 2) (rudinEta 2) (rudinUnifEdge 2) := by
    conv_lhs => rw [rudinUnifW]
    rw [expWeightUpdate_eq_weightUpdate hmem (rudinEta_dichotomy 2)
      (by rw [← rudinUnifEdge, hedge]; norm_num)]
    rfl
  refine ⟨hmem, hedge, ?_⟩
  ext i
  rw [hupd, weightUpdate_apply, hw2, hedge]
  fin_cases i <;> simp [rudinEta] <;> norm_num

private lemma rudinUnif_tail_invariant (n : ℕ) :
    rudinUnifW (n + 3) ∈ ProbSimplex (Fin 3) ∧
      (1 / 2 : ℝ) < rudinUnifEdge (n + 3) ∧ rudinUnifEdge (n + 3) < 1 ∧
        (∀ i : Fin 3, rudinUnifW (n + 3) i =
          if (n + 3 + i.val) % 3 = 0 then 1 / 2
          else if (n + 3 + i.val) % 3 = 1 then rudinUnifEdge (n + 3) / 2
          else (1 - rudinUnifEdge (n + 3)) / 2) ∧
        rudinUnifEdge (n + 4) = Dynamics.fareyRight (rudinUnifEdge (n + 3)) := by
  induction n with
  | zero =>
    obtain ⟨_, _, hw3⟩ := rudinUnif_step2
    have hmem : rudinUnifW 3 ∈ ProbSimplex (Fin 3) := by
      rw [mem_probSimplex_iff, hw3]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      rw [sum_fin3]
      norm_num
    have hedge : rudinUnifEdge 3 = 3 / 5 := by
      rw [rudinUnifEdge, edge_eq_sum_mul _ (rudinEta_dichotomy 3), sum_fin3, hw3]
      simp [rudinEta]
      norm_num
    have hcoord : ∀ i : Fin 3, rudinUnifW 3 i =
        if (0 + 3 + i.val) % 3 = 0 then 1 / 2
        else if (0 + 3 + i.val) % 3 = 1 then rudinUnifEdge 3 / 2
        else (1 - rudinUnifEdge 3) / 2 := by
      intro i
      rw [hw3, hedge]
      fin_cases i <;> simp <;> norm_num
    have hupd4 : rudinUnifW 4 = weightUpdate (rudinUnifW 3) (rudinEta 3) (rudinUnifEdge 3) := by
      conv_lhs => rw [rudinUnifW]
      rw [expWeightUpdate_eq_weightUpdate hmem (rudinEta_dichotomy 3)
        (by rw [← rudinUnifEdge, hedge]; norm_num)]
      rfl
    have hedge4 : rudinUnifEdge 4 = Dynamics.fareyRight (rudinUnifEdge 3) := by
      rw [rudinUnifEdge, edge_eq_sum_mul _ (rudinEta_dichotomy 4), sum_fin3, hupd4,
        Dynamics.fareyRight_def, hedge]
      simp [weightUpdate_apply, hw3, rudinEta]
      norm_num
    exact ⟨hmem, by rw [hedge]; norm_num, by rw [hedge]; norm_num, hcoord, hedge4⟩
  | succ n ih =>
    obtain ⟨hmem_n, hgt_n, hlt_n, hcoord_n, hedge_succ⟩ := ih
    have habs_n : |rudinUnifEdge (n + 3)| < 1 :=
      abs_lt.mpr ⟨by linarith, hlt_n⟩
    have hupd : rudinUnifW (n + 1 + 3) =
        weightUpdate (rudinUnifW (n + 3)) (rudinEta (n + 3)) (rudinUnifEdge (n + 3)) := by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega]
      conv_lhs => rw [rudinUnifW]
      rw [expWeightUpdate_eq_weightUpdate hmem_n (rudinEta_dichotomy (n + 3)) habs_n]
      rfl
    have hmem_s : rudinUnifW (n + 1 + 3) ∈ ProbSimplex (Fin 3) := by
      rw [hupd]
      exact weightUpdate_mem_probSimplex hmem_n (rudinEta_dichotomy (n + 3)) habs_n
    have hedge_s : rudinUnifEdge (n + 1 + 3) = 1 / (1 + rudinUnifEdge (n + 3)) := by
      rw [show n + 1 + 3 = n + 4 by omega, hedge_succ, Dynamics.fareyRight_def, add_comm]
    have hgt_s : (1 / 2 : ℝ) < rudinUnifEdge (n + 1 + 3) := by
      rw [hedge_s]
      have hpos : 0 < 1 + rudinUnifEdge (n + 3) := by linarith
      rw [lt_div_iff₀ hpos]
      linarith
    have hlt_s : rudinUnifEdge (n + 1 + 3) < 1 := by
      rw [hedge_s]
      have hpos : 0 < 1 + rudinUnifEdge (n + 3) := by linarith
      rw [div_lt_one hpos]
      linarith
    have h1pr : 1 + rudinUnifEdge (n + 3) ≠ 0 := by linarith
    have h1mr : 1 - rudinUnifEdge (n + 3) ≠ 0 := by linarith
    have hcoord_s : ∀ i : Fin 3, rudinUnifW (n + 1 + 3) i =
        if (n + 1 + 3 + i.val) % 3 = 0 then 1 / 2
        else if (n + 1 + 3 + i.val) % 3 = 1 then rudinUnifEdge (n + 1 + 3) / 2
        else (1 - rudinUnifEdge (n + 1 + 3)) / 2 := by
      intro i
      rw [hupd, weightUpdate_apply, hcoord_n i, rudinEta, hedge_s]
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hm with h | h | h <;> fin_cases i
      all_goals
        simp only [Nat.add_zero, Nat.add_mod, h, Nat.zero_mod, Nat.one_mod, Nat.mod_self,
          Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, zero_ne_one, Nat.reduceEqDiff,
          ite_true, ite_false, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
          ← sub_eq_add_neg]
      all_goals field_simp [h1pr, h1mr]
      all_goals ring
    have habs_s : |rudinUnifEdge (n + 1 + 3)| < 1 := abs_lt.mpr ⟨by linarith, hlt_s⟩
    have hupd_ss : rudinUnifW (n + 1 + 4) =
        weightUpdate (rudinUnifW (n + 1 + 3)) (rudinEta (n + 1 + 3))
          (rudinUnifEdge (n + 1 + 3)) := by
      rw [show n + 1 + 4 = (n + 1 + 3) + 1 by omega]
      conv_lhs => rw [rudinUnifW]
      rw [expWeightUpdate_eq_weightUpdate hmem_s (rudinEta_dichotomy (n + 1 + 3)) habs_s]
      rfl
    have hedge_ss : rudinUnifEdge (n + 1 + 4) =
        Dynamics.fareyRight (rudinUnifEdge (n + 1 + 3)) := by
      have hnabla : JMinus (rudinEta (n + 1 + 3)) (rudinEta (n + 1 + 4)) = ∅ :=
        (nablaStep_iff_JMinus_eq_empty rudinEta (n + 1 + 3) (rudinEta_dichotomy _)).mp
          (hasPeriodicLearningCondition_iff.mp rudinEta_nabla (n + 1 + 3))
      have hiff := edge_eq_fareyRight_iff hmem_s (rudinEta_dichotomy (n + 1 + 3))
        (rudinEta_dichotomy (n + 1 + 4)) rfl habs_s hupd_ss rfl hnabla
      refine hiff.mpr ?_
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hm with h | h | h
      · have hJp : JPlus (rudinEta (n + 1 + 3)) (rudinEta (n + 1 + 4)) = {0} := by
          ext i
          simp only [mem_JPlus, Finset.mem_singleton, rudinEta]
          fin_cases i <;> simp <;> omega
        rw [hJp, Finset.sum_singleton, hcoord_s 0]
        simp only [Fin.val_zero, Nat.add_zero]
        have hmod : (n + 1 + 3) % 3 = 1 := by omega
        simp only [hmod, ite_true]
        rfl
      · have hJp : JPlus (rudinEta (n + 1 + 3)) (rudinEta (n + 1 + 4)) = {2} := by
          ext i
          simp only [mem_JPlus, Finset.mem_singleton, rudinEta]
          fin_cases i <;> simp <;> omega
        rw [hJp, Finset.sum_singleton, hcoord_s 2]
        simp only [Fin.val_two]
        have hmod : (n + 1 + 3 + 2) % 3 = 1 := by omega
        simp only [hmod, ite_true]
        rfl
      · have hJp : JPlus (rudinEta (n + 1 + 3)) (rudinEta (n + 1 + 4)) = {1} := by
          ext i
          simp only [mem_JPlus, Finset.mem_singleton, rudinEta]
          fin_cases i <;> simp <;> omega
        rw [hJp, Finset.sum_singleton, hcoord_s 1]
        simp only [Fin.val_one]
        have hmod : (n + 1 + 3 + 1) % 3 = 1 := by omega
        simp only [hmod, ite_true]
        rfl
    exact ⟨hmem_s, hgt_s, hlt_s, hcoord_s, hedge_ss⟩

/-- The uniform-initialization Rudin sequence `(rudinUnifW, rudinEta, rudinUnifEdge)` is a full
Optimal AdaBoost run (`alg:adaboost`, `main.tex` L210–220). -/
theorem rudinUnif_isOptimalAdaBoostRun :
    IsOptimalAdaBoostRun (id : Fin 3 → Fin 3) (fun _ ↦ 1)
      ({rudinEta 0, rudinEta 1, rudinEta 2} : Set (Fin 3 → ℤ))
      rudinEta rudinUnifW rudinEta rudinUnifEdge := by
  rw [isOptimalAdaBoostRun_iff]
  refine ⟨isMistakeDichotomy_iff.mpr fun _ ↦ Or.inl rfl, ?_,
    fun _ ↦ by simp only [rudinUnifW]; norm_num, rudinUnif_step0.1, fun t ↦ ?_⟩
  · rintro h (rfl | rfl | rfl) z <;> exact isMistakeDichotomy_iff.mp (rudinEta_dichotomy _) z
  have hmemH : rudinEta t ∈ ({rudinEta 0, rudinEta 1, rudinEta 2} : Set (Fin 3 → ℤ)) := by
    have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hm with h | h | h
    · left; ext i; simp [rudinEta, h]
    · right; left; ext i; simp [rudinEta, h]
    · right; right; ext i; simp [rudinEta, h]
  refine ⟨hmemH, by ext i; simp, rfl, ?_, ?_, ?_, rfl⟩
  · rcases lt_or_ge t 3 with ht | ht
    · interval_cases t
      · rw [rudinUnif_step0.2.1]; norm_num
      · rw [rudinUnif_step1.2.1]; norm_num
      · rw [rudinUnif_step2.2.1]; norm_num
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      linarith [(rudinUnif_tail_invariant n).2.1]
  · rcases lt_or_ge t 3 with ht | ht
    · interval_cases t
      · rw [rudinUnif_step0.2.1]; norm_num
      · rw [rudinUnif_step1.2.1]; norm_num
      · rw [rudinUnif_step2.2.1]; norm_num
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact (rudinUnif_tail_invariant n).2.2.1
  · intro h' hh'
    have hh_eq : (fun i : Fin 3 ↦ (1 : ℤ) * h' (id i)) = h' := by ext i; simp
    rw [hh_eq]
    rcases lt_or_ge t 3 with ht | ht
    · interval_cases t
      · rw [rudinUnif_step0.2.1]
        rcases hh' with rfl | rfl | rfl
        · rw [edge_eq_sum_mul _ (rudinEta_dichotomy 0), sum_fin3]
          simp [rudinUnifW, rudinEta]
        · rw [edge_eq_sum_mul _ (rudinEta_dichotomy 1), sum_fin3]
          simp [rudinUnifW, rudinEta]
        · rw [edge_eq_sum_mul _ (rudinEta_dichotomy 2), sum_fin3]
          simp [rudinUnifW, rudinEta]
      · rw [rudinUnif_step1.2.1]
        rcases hh' with rfl | rfl | rfl <;>
          [rw [edge_eq_sum_mul _ (rudinEta_dichotomy 0)];
           rw [edge_eq_sum_mul _ (rudinEta_dichotomy 1)];
           rw [edge_eq_sum_mul _ (rudinEta_dichotomy 2)]] <;>
          rw [sum_fin3, rudinUnif_step0.2.2] <;> simp [rudinEta]; norm_num
      · rw [rudinUnif_step2.2.1]
        rcases hh' with rfl | rfl | rfl <;>
          [rw [edge_eq_sum_mul _ (rudinEta_dichotomy 0)];
           rw [edge_eq_sum_mul _ (rudinEta_dichotomy 1)];
           rw [edge_eq_sum_mul _ (rudinEta_dichotomy 2)]] <;>
          rw [sum_fin3, rudinUnif_step1.2.2] <;> simp [rudinEta] <;> norm_num
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      obtain ⟨_, hgt, hlt1, hcoord, _⟩ := rudinUnif_tail_invariant n
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hh' with rfl | rfl | rfl <;>
        [rw [edge_eq_sum_mul _ (rudinEta_dichotomy 0)];
         rw [edge_eq_sum_mul _ (rudinEta_dichotomy 1)];
         rw [edge_eq_sum_mul _ (rudinEta_dichotomy 2)]] <;>
        rw [sum_fin3, hcoord 0, hcoord 1, hcoord 2] <;>
        rcases hm with h | h | h <;> norm_num [rudinEta, Nat.add_mod, h] <;> linarith

/-- For every `t ≥ 2`, `rudinUnifEdge (t + 1) = Dynamics.fareyRight (rudinUnifEdge t)`. -/
theorem rudinUnifEdge_succ_eq_fareyRight {t : ℕ} (ht : 2 ≤ t) :
    rudinUnifEdge (t + 1) = Dynamics.fareyRight (rudinUnifEdge t) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · have h3 : rudinUnifEdge 3 = 3 / 5 := by
      rw [rudinUnifEdge, edge_eq_sum_mul _ (rudinEta_dichotomy 3), sum_fin3, rudinUnif_step2.2.2]
      simp [rudinEta]
      norm_num
    rw [h3, rudinUnif_step2.2.1, Dynamics.fareyRight_def]
    norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hgt
    rw [show (n + 2) + 1 = n + 3 by omega]
    exact (rudinUnif_tail_invariant n).2.2.2.2

/-- The edges of the uniform-init Rudin run converge asymptotically to `Real.goldenRatio⁻¹`
(`main.tex` L230, L320–322). -/
theorem rudinUnifEdge_tendsto_goldenRatio_inv :
    Tendsto rudinUnifEdge atTop (𝓝 Real.goldenRatio⁻¹) := by
  have hiter : ∀ m : ℕ, rudinUnifEdge (m + 2) = Dynamics.fareyRight^[m] (rudinUnifEdge 2) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, rudinUnifEdge_succ_eq_fareyRight (by omega),
        ih, Function.iterate_succ_apply']
  have htend : Tendsto (fun m : ℕ ↦ Dynamics.fareyRight^[m] (rudinUnifEdge 2))
      atTop (𝓝 Real.goldenRatio⁻¹) :=
    Dynamics.tendsto_iterate_fareyRight (by rw [rudinUnif_step2.2.1]; norm_num)
  have htend2 : Tendsto (fun m : ℕ ↦ rudinUnifEdge (m + 2)) atTop (𝓝 Real.goldenRatio⁻¹) :=
    htend.congr fun m ↦ (hiter m).symm
  exact (tendsto_add_atTop_iff_nat 2).mp htend2

/-- **Joint non-vacuity witness for
`IsOptimalAdaBoostRun.hasPeriodicLearningCondition_iff_edge_update`**:
the uniform-initialization Rudin run `(rudinUnifW, rudinEta, rudinUnifEdge)` satisfies both
`IsOptimalAdaBoostRun` and `HasPeriodicLearningCondition`. -/
theorem optimalRun_nonvacuity_witness :
    ∃ (H : Set (Fin 3 → ℤ)) (hseq : ℕ → Fin 3 → ℤ) (w : ℕ → Fin 3 → ℝ)
      (η : ℕ → Fin 3 → ℤ) (r : ℕ → ℝ),
      IsOptimalAdaBoostRun (id : Fin 3 → Fin 3) (fun _ ↦ 1) H hseq w η r ∧
        HasPeriodicLearningCondition η :=
  ⟨{rudinEta 0, rudinEta 1, rudinEta 2}, rudinEta, rudinUnifW, rudinEta, rudinUnifEdge,
    rudinUnif_isOptimalAdaBoostRun, rudinEta_nabla⟩

end RudinUniformRun

end Papers.arxiv_2209_06928

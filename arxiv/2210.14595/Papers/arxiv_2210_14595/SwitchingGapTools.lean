module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14595.TransformedFourthMoment

import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Probability.Independence.Integration

/-!
# Deterministic-Time and Backward-Renewal Auxiliary Noise Processes

This module introduces the deterministic-time auxiliary process `auxRenewalNoise` $Z_u$ and the
backward finite-maximum renewal process `backwardRenewalNoise` $Y_r(m)$, bridging the
renewal-indexed transformed system back to fixed deterministic clock times without any random-index
conditioning gap (`proof_opt.tex` lines 155, 168, 260–262).

## Main declarations

- `Papers.«arxiv-2210.14595».auxRenewalNoise`: deterministic-time auxiliary noise magnitude $Z_u$
  recording $\|w_u\|_P$ or $\|\mathrm{blockNoise}\;w\;u\;t\|_P$ at renewal times $u$.
- `Papers.«arxiv-2210.14595».auxRenewalNoise_tail_le`: unconditional tail transfer to $Z_u$.
- `Papers.«arxiv-2210.14595».auxRenewalNoise_fourth_moment_le`: deterministic-time fourth-moment
  bound $\mathbb{E}[Z_u^4] \le c_4$ (without requiring distributional symmetry).
- `Papers.«arxiv-2210.14595».backwardRenewalNoise`: backward `sup'` renewal disturbance $Y_r(m)$.
- `Papers.«arxiv-2210.14595».switchedState_norm_le_backwardRenewalSum_of_renewal`: pathwise bound
  $\|x_r\|_P \le \sum_{m=0}^{r-1} \rho^{m/2} Y_r(m)$ whenever $r = i(j)$ is a renewal index.
- `Papers.«arxiv-2210.14595».backwardRenewalNoise_tail_le`: tail bound $(m + 2) B_{\mathrm{tail}}$
  for $Y_r(m)$.
- `Papers.«arxiv-2210.14595».backwardRenewalNoise_fourth_moment_le`: fourth-moment bound
  $(m + 2) c_4$ for $Y_r(m)$.

## Source correspondence

- `proof_opt.tex` (lines 94–173, 227–265): deterministic-time
  replacement via `auxRenewalNoise` and `backwardRenewalNoise`.

## Formalization notes

None in the results proved here.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2210_14595

section AuxiliaryRenewalProcess

variable {n m : ℕ}

/-- Deterministic-time auxiliary noise norm $Z_u$ on the path space `w`:
at each step `u`, if `u` is a renewal index ($i(j) = u$ for some $j \le u$), $Z_u$ records
$\|w_u\|_P$ when $\|(K_1 - K_0) x_u\| < M$ and $\|\mathrm{blockNoise}\;w\;u\;t\|_P$ otherwise,
and `0` if `u` is not a renewal index. -/
noncomputable def auxRenewalNoise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ) : ℝ :=
  if ∃ j ≤ u, renewalIndex A B K₁ K₀ M t w j = u then
    if ‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w u)‖ < M then
      posDefVecNorm P (w u)
    else
      posDefVecNorm P (blockNoise A B K₀ w u t)
  else 0

/-- Measurability of the event `{w | ∃ j ≤ u, renewalIndex ... w j = u}`. -/
theorem measurableSet_exists_renewalIndex (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t u : ℕ) :
    MeasurableSet {w : ℕ → EuclideanSpace ℝ (Fin n) |
      ∃ j ≤ u, renewalIndex A B K₁ K₀ M t w j = u} := by
  have heq : {w : ℕ → EuclideanSpace ℝ (Fin n) |
      ∃ j ≤ u, renewalIndex A B K₁ K₀ M t w j = u} =
      ⋃ j ∈ Finset.range (u + 1), {w | renewalIndex A B K₁ K₀ M t w j = u} := by
    ext w
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun j _ ↦
    measurableSet_eq_fun (measurable_renewalIndex A B K₁ K₀ M t j) measurable_const

/-- Prefix invariance (`s < u`) of the event `∃ j ≤ u, renewalIndex ... w j = u` when `1 ≤ t`. -/
theorem exists_renewalIndex_iff_of_eq_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (u : ℕ) {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ s < u, w₁ s = w₂ s) :
    (∃ j ≤ u, renewalIndex A B K₁ K₀ M t w₁ j = u) ↔
      (∃ j ≤ u, renewalIndex A B K₁ K₀ M t w₂ j = u) :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    renewalIndex_eq_iff_of_eq_lt A B K₁ K₀ M ht hw

private def isRenewalNoFallback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t u : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ j ≤ u, renewalIndex A B K₁ K₀ M t w j = u) ∧
    ‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w u)‖ < M

private def isRenewalFallback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t u : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ j ≤ u, renewalIndex A B K₁ K₀ M t w j = u) ∧
    ¬‖Matrix.toEuclideanLin (K₁ - K₀) (switchedState A B K₁ K₀ M t w u)‖ < M

private lemma measurableSet_isRenewalNoFallback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t u : ℕ) :
    MeasurableSet {w : ℕ → EuclideanSpace ℝ (Fin n) | isRenewalNoFallback A B K₁ K₀ M t u w} :=
  (measurableSet_exists_renewalIndex A B K₁ K₀ M t u).inter
    (measurableSet_lt
      ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
        (measurable_switchedState A B K₁ K₀ M t u))
      measurable_const)

private lemma measurableSet_isRenewalFallback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t u : ℕ) :
    MeasurableSet {w : ℕ → EuclideanSpace ℝ (Fin n) | isRenewalFallback A B K₁ K₀ M t u w} :=
  (measurableSet_exists_renewalIndex A B K₁ K₀ M t u).inter
    (measurableSet_lt
      ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
        (measurable_switchedState A B K₁ K₀ M t u))
      measurable_const).compl

private lemma isRenewalNoFallback_congr (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (u : ℕ) {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ s < u, w₁ s = w₂ s) :
    isRenewalNoFallback A B K₁ K₀ M t u w₁ ↔ isRenewalNoFallback A B K₁ K₀ M t u w₂ := by
  rw [isRenewalNoFallback, isRenewalNoFallback,
    exists_renewalIndex_iff_of_eq_lt A B K₁ K₀ M ht u hw,
    switchedState_congr_of_lt A B K₁ K₀ M t hw]

private lemma isRenewalFallback_congr (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (u : ℕ) {w₁ w₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ s < u, w₁ s = w₂ s) :
    isRenewalFallback A B K₁ K₀ M t u w₁ ↔ isRenewalFallback A B K₁ K₀ M t u w₂ := by
  rw [isRenewalFallback, isRenewalFallback,
    exists_renewalIndex_iff_of_eq_lt A B K₁ K₀ M ht u hw,
    switchedState_congr_of_lt A B K₁ K₀ M t hw]

/-- Measurability of `auxRenewalNoise` on the noise path space. -/
theorem measurable_auxRenewalNoise (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t u : ℕ) :
    Measurable (fun w ↦ auxRenewalNoise A B K₁ K₀ P M t w u) := by
  have hnorm_p : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P v) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm.measurable
  refine Measurable.ite (measurableSet_exists_renewalIndex A B K₁ K₀ M t u) ?_ measurable_const
  exact Measurable.ite
    (measurableSet_lt
      ((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
        (measurable_switchedState A B K₁ K₀ M t u))
      measurable_const)
    (hnorm_p.comp (measurable_pi_apply u))
    (hnorm_p.comp (measurable_blockNoise A B K₀ u t))

/-- Nonnegativity of `auxRenewalNoise`. -/
theorem auxRenewalNoise_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ) :
    0 ≤ auxRenewalNoise A B K₁ K₀ P M t w u := by
  rw [auxRenewalNoise]
  split_ifs
  · exact posDefVecNorm_nonneg P _
  · exact posDefVecNorm_nonneg P _
  · exact le_rfl

/-- At every renewal step `i(j)`, `‖w̃_j‖_P = Z_{i(j)}`. -/
theorem posDefVecNorm_transformedNoise_eq_auxRenewalNoise (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    posDefVecNorm P (transformedNoise A B K₁ K₀ M t w j) =
      auxRenewalNoise A B K₁ K₀ P M t w (renewalIndex A B K₁ K₀ M t w j) := by
  have hex : ∃ j' ≤ renewalIndex A B K₁ K₀ M t w j,
      renewalIndex A B K₁ K₀ M t w j' = renewalIndex A B K₁ K₀ M t w j :=
    ⟨j, le_renewalIndex A B K₁ K₀ M ht w j, rfl⟩
  rw [auxRenewalNoise, ite_eq_left hex, transformedNoise_def, transformedState_def]
  split_ifs <;> rfl

/-- Unconditional tail transfer to `auxRenewalNoise`: if both `w k` and `blockNoise w k t` have
tail at most `B_tail`, then `ℙ(Z_u ≥ b) ≤ B_tail` for every `b > 0`. -/
theorem auxRenewalNoise_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) {b B_tail : ℝ} (hb : 0 < b) (hB_nn : 0 ≤ B_tail)
    (hw_tail : ∀ k, μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ B_tail)
    (hbn_tail : ∀ k,
      μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t)} ≤ B_tail)
    (u : ℕ) :
    μ.real {ω | b ≤ auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) u} ≤ B_tail := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let A₀ : Set Ω := (fun ω s ↦ w s ω) ⁻¹' {v | isRenewalNoFallback A B K₁ K₀ M t u v}
  let A₁ : Set Ω := (fun ω s ↦ w s ω) ⁻¹' {v | isRenewalFallback A B K₁ K₀ M t u v}
  let B₀ : Set Ω := {ω | b ≤ posDefVecNorm P (w u ω)}
  let B₁ : Set Ω := {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) u t)}
  have hnorm_p : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P v) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm.measurable
  have hA₀_meas : MeasurableSet A₀ :=
    (measurableSet_isRenewalNoFallback A B K₁ K₀ M t u).preimage hw_path
  have hA₁_meas : MeasurableSet A₁ :=
    (measurableSet_isRenewalFallback A B K₁ K₀ M t u).preimage hw_path
  have hB₀_meas : MeasurableSet B₀ :=
    measurableSet_le measurable_const (hnorm_p.comp (hw_meas u))
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_le measurable_const
      ((hnorm_p.comp (measurable_blockNoise A B K₀ u t)).comp hw_path)
  have hind₀ : IndepFun (A₀.indicator (fun _ ↦ (1 : ℝ))) (B₀.indicator (fun _ ↦ (1 : ℝ))) μ := by
    refine indepFun_of_factors_range_Ico hw_meas hw_indep u (u + 1)
      (f := fun v ↦ {v' | isRenewalNoFallback A B K₁ K₀ M t u v'}.indicator (fun _ ↦ (1 : ℝ)) v)
      (measurable_const.indicator (measurableSet_isRenewalNoFallback A B K₁ K₀ M t u))
      (fun v₁ v₂ hv ↦ by
        have hiff := isRenewalNoFallback_congr A B K₁ K₀ M ht u hv
        by_cases h : isRenewalNoFallback A B K₁ K₀ M t u v₁
        · have h' := hiff.mp h; simp [h, h']
        · have h' : ¬isRenewalNoFallback A B K₁ K₀ M t u v₂ := fun x ↦ h (hiff.mpr x)
          simp [h, h'])
      (g := fun v ↦ {v' : ℕ → EuclideanSpace ℝ (Fin n) | b ≤ posDefVecNorm P (v' u)}.indicator
        (fun _ ↦ (1 : ℝ)) v)
      (measurable_const.indicator
        (measurableSet_le measurable_const (hnorm_p.comp (measurable_pi_apply u))))
      (fun v₁ v₂ hv ↦ by
        have hu := hv u (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self u⟩)
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hu])
  have hind₁ : IndepFun (A₁.indicator (fun _ ↦ (1 : ℝ))) (B₁.indicator (fun _ ↦ (1 : ℝ))) μ := by
    refine indepFun_of_factors_range_Ico hw_meas hw_indep u (u + t)
      (f := fun v ↦ {v' | isRenewalFallback A B K₁ K₀ M t u v'}.indicator (fun _ ↦ (1 : ℝ)) v)
      (measurable_const.indicator (measurableSet_isRenewalFallback A B K₁ K₀ M t u))
      (fun v₁ v₂ hv ↦ by
        have hiff := isRenewalFallback_congr A B K₁ K₀ M ht u hv
        by_cases h : isRenewalFallback A B K₁ K₀ M t u v₁
        · have h' := hiff.mp h; simp [h, h']
        · have h' : ¬isRenewalFallback A B K₁ K₀ M t u v₂ := fun x ↦ h (hiff.mpr x)
          simp [h, h'])
      (g := fun v ↦ {v' : ℕ → EuclideanSpace ℝ (Fin n) |
        b ≤ posDefVecNorm P (blockNoise A B K₀ v' u t)}.indicator (fun _ ↦ (1 : ℝ)) v)
      (measurable_const.indicator
        (measurableSet_le measurable_const (hnorm_p.comp (measurable_blockNoise A B K₀ u t))))
      (fun v₁ v₂ hv ↦ by
        have hbn := blockNoise_congr_of_mem_Ico A B K₀ (k := u) (r := t) hv
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hbn])
  have hsub : {ω | b ≤ auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) u} ⊆
      (A₀ ∩ B₀) ∪ (A₁ ∩ B₁) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, auxRenewalNoise] at hω
    split_ifs at hω with hex hlt
    · exact Or.inl ⟨⟨hex, hlt⟩, hω⟩
    · exact Or.inr ⟨⟨hex, hlt⟩, hω⟩
    · linarith
  have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun ω h0 h1 ↦ h1.2 h0.2
  have hprob_sum : μ.real A₀ + μ.real A₁ ≤ 1 := by
    rw [← measureReal_union hdisj hA₁_meas]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top μ _) |>.trans_eq
      (by simp [measureReal_def])
  have hmul₀ : μ.real (A₀ ∩ B₀) = μ.real A₀ * μ.real B₀ := by
    have hprod : (A₀ ∩ B₀).indicator (1 : Ω → ℝ) =
        fun ω ↦ A₀.indicator (fun _ ↦ (1 : ℝ)) ω * B₀.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; by_cases h1 : ω ∈ A₀ <;> by_cases h2 : ω ∈ B₀ <;> simp [h1, h2]
    rw [← integral_indicator_one (hA₀_meas.inter hB₀_meas), hprod,
      hind₀.integral_fun_mul_eq_mul_integral
        ((integrable_const 1).indicator hA₀_meas).aestronglyMeasurable
        ((integrable_const 1).indicator hB₀_meas).aestronglyMeasurable,
      show ∫ ω, A₀.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real A₀ from
        integral_indicator_one hA₀_meas,
      show ∫ ω, B₀.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real B₀ from
        integral_indicator_one hB₀_meas]
  have hmul₁ : μ.real (A₁ ∩ B₁) = μ.real A₁ * μ.real B₁ := by
    have hprod : (A₁ ∩ B₁).indicator (1 : Ω → ℝ) =
        fun ω ↦ A₁.indicator (fun _ ↦ (1 : ℝ)) ω * B₁.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; by_cases h1 : ω ∈ A₁ <;> by_cases h2 : ω ∈ B₁ <;> simp [h1, h2]
    rw [← integral_indicator_one (hA₁_meas.inter hB₁_meas), hprod,
      hind₁.integral_fun_mul_eq_mul_integral
        ((integrable_const 1).indicator hA₁_meas).aestronglyMeasurable
        ((integrable_const 1).indicator hB₁_meas).aestronglyMeasurable,
      show ∫ ω, A₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real A₁ from
        integral_indicator_one hA₁_meas,
      show ∫ ω, B₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real B₁ from
        integral_indicator_one hB₁_meas]
  calc μ.real {ω | b ≤ auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) u}
      ≤ μ.real ((A₀ ∩ B₀) ∪ (A₁ ∩ B₁)) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real (A₀ ∩ B₀) + μ.real (A₁ ∩ B₁) := measureReal_union_le _ _
    _ = μ.real A₀ * μ.real B₀ + μ.real A₁ * μ.real B₁ := by rw [hmul₀, hmul₁]
    _ ≤ μ.real A₀ * B_tail + μ.real A₁ * B_tail :=
        add_le_add (mul_le_mul_of_nonneg_left (hw_tail u) ENNReal.toReal_nonneg)
          (mul_le_mul_of_nonneg_left (hbn_tail u) ENNReal.toReal_nonneg)
    _ = (μ.real A₀ + μ.real A₁) * B_tail := by ring
    _ ≤ 1 * B_tail := mul_le_mul_of_nonneg_right hprob_sum hB_nn
    _ = B_tail := one_mul B_tail

/-- Fourth-power `MemLp 4` membership for `auxRenewalNoise`. -/
theorem auxRenewalNoise_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (u : ℕ) :
    MemLp (fun ω ↦ auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) u) 4 μ := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) u) μ :=
    ((measurable_auxRenewalNoise A B K₁ K₀ P M t u).comp hw_path).aestronglyMeasurable
  have hw_p : MemLp (fun ω ↦ posDefVecNorm P (w u ω)) 4 μ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' (hw_mem4 u)).norm
  have hbn_p : MemLp (fun ω ↦ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) u t)) 4 μ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp'
      (memLp_blockNoise A B K₀ hw_mem4 u t)).norm
  refine (hw_p.add hbn_p).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (auxRenewalNoise_nonneg A B K₁ K₀ P M t _ u), auxRenewalNoise]
  split_ifs
  · exact le_add_of_nonneg_right (posDefVecNorm_nonneg P _)
  · exact le_add_of_nonneg_left (posDefVecNorm_nonneg P _)
  · exact add_nonneg (posDefVecNorm_nonneg P _) (posDefVecNorm_nonneg P _)

/-- Deterministic-time fourth-moment bound for `auxRenewalNoise` (valid without distributional
symmetry). -/
theorem auxRenewalNoise_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_mem4 : ∀ k, MemLp (w k) 4 μ) {c₄ : ℝ} (hc₄ : 0 ≤ c₄)
    (hw_four : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤ c₄)
    (hbn_four : ∀ k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 4 ∂μ ≤ c₄)
    (u : ℕ) :
    ∫ ω, auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) u ^ 4 ∂μ ≤ c₄ := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let A₀ : Set Ω := (fun ω s ↦ w s ω) ⁻¹' {v | isRenewalNoFallback A B K₁ K₀ M t u v}
  let A₁ : Set Ω := (fun ω s ↦ w s ω) ⁻¹' {v | isRenewalFallback A B K₁ K₀ M t u v}
  have hA₀_meas : MeasurableSet A₀ :=
    (measurableSet_isRenewalNoFallback A B K₁ K₀ M t u).preimage hw_path
  have hA₁_meas : MeasurableSet A₁ :=
    (measurableSet_isRenewalFallback A B K₁ K₀ M t u).preimage hw_path
  have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun ω h0 h1 ↦ h1.2 h0.2
  have hprob_sum : μ.real A₀ + μ.real A₁ ≤ 1 := by
    rw [← measureReal_union hdisj hA₁_meas]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top μ _) |>.trans_eq
      (by simp [measureReal_def])
  let X₀ : Ω → ℝ := fun ω ↦ posDefVecNorm P (w u ω) ^ 4
  let X₁ : Ω → ℝ := fun ω ↦ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) u t) ^ 4
  have hX₀_int : Integrable X₀ μ := by
    have h4 : MemLp (fun ω ↦ posDefVecNorm P (w u ω)) 4 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' (hw_mem4 u)).norm
    simpa [X₀, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      abs_of_nonneg (posDefVecNorm_nonneg P _)] using
      h4.integrable_norm_rpow (by norm_num) (by norm_num)
  have hX₁_int : Integrable X₁ μ := by
    have h4 : MemLp (fun ω ↦ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) u t)) 4 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp'
        (memLp_blockNoise A B K₀ hw_mem4 u t)).norm
    simpa [X₁, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      abs_of_nonneg (posDefVecNorm_nonneg P _)] using
      h4.integrable_norm_rpow (by norm_num) (by norm_num)
  have hnorm_p : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P v) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm.measurable
  have hind₀ : IndepFun (A₀.indicator (fun _ ↦ (1 : ℝ))) X₀ μ := by
    refine indepFun_of_factors_range_Ico hw_meas hw_indep u (u + 1)
      (f := fun v ↦ {v' | isRenewalNoFallback A B K₁ K₀ M t u v'}.indicator (fun _ ↦ (1 : ℝ)) v)
      (measurable_const.indicator (measurableSet_isRenewalNoFallback A B K₁ K₀ M t u))
      (fun v₁ v₂ hv ↦ by
        have hiff := isRenewalNoFallback_congr A B K₁ K₀ M ht u hv
        by_cases h : isRenewalNoFallback A B K₁ K₀ M t u v₁
        · have h' := hiff.mp h; simp [h, h']
        · have h' : ¬isRenewalNoFallback A B K₁ K₀ M t u v₂ := fun x ↦ h (hiff.mpr x)
          simp [h, h'])
      (g := fun v ↦ posDefVecNorm P (v u) ^ 4)
      ((hnorm_p.comp (measurable_pi_apply u)).pow_const 4)
      (fun v₁ v₂ hv ↦ by
        have hu := hv u (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self u⟩)
        simp [hu])
  have hind₁ : IndepFun (A₁.indicator (fun _ ↦ (1 : ℝ))) X₁ μ := by
    refine indepFun_of_factors_range_Ico hw_meas hw_indep u (u + t)
      (f := fun v ↦ {v' | isRenewalFallback A B K₁ K₀ M t u v'}.indicator (fun _ ↦ (1 : ℝ)) v)
      (measurable_const.indicator (measurableSet_isRenewalFallback A B K₁ K₀ M t u))
      (fun v₁ v₂ hv ↦ by
        have hiff := isRenewalFallback_congr A B K₁ K₀ M ht u hv
        by_cases h : isRenewalFallback A B K₁ K₀ M t u v₁
        · have h' := hiff.mp h; simp [h, h']
        · have h' : ¬isRenewalFallback A B K₁ K₀ M t u v₂ := fun x ↦ h (hiff.mpr x)
          simp [h, h'])
      (g := fun v ↦ posDefVecNorm P (blockNoise A B K₀ v u t) ^ 4)
      ((hnorm_p.comp (measurable_blockNoise A B K₀ u t)).pow_const 4)
      (fun _ _ hv ↦ by rw [blockNoise_congr_of_mem_Ico A B K₀ hv])
  have heq_pt : (fun ω ↦ auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) u ^ 4) =
      fun ω ↦ A₀.indicator (fun _ ↦ (1 : ℝ)) ω * X₀ ω +
        A₁.indicator (fun _ ↦ (1 : ℝ)) ω * X₁ ω := by
    ext ω
    by_cases h0 : ω ∈ A₀
    · have h1 : ω ∉ A₁ := fun h ↦ h.2 h0.2
      simp only [A₀, A₁, Set.mem_preimage, Set.mem_ofPred_eq, isRenewalNoFallback] at h0 h1
      rw [auxRenewalNoise, ite_eq_left h0.1, ite_eq_left h0.2]
      have h0' : ω ∈ A₀ := h0
      have h1' : ω ∉ A₁ := h1
      simp [h0', h1', X₀]
    · by_cases h1 : ω ∈ A₁
      · simp only [A₀, A₁, Set.mem_preimage, Set.mem_ofPred_eq, isRenewalFallback] at h0 h1
        rw [auxRenewalNoise, ite_eq_left h1.1, ite_eq_right h1.2]
        have h0' : ω ∉ A₀ := h0
        have h1' : ω ∈ A₁ := h1
        simp [h0', h1', X₁]
      · simp only [A₀, A₁, Set.mem_preimage, Set.mem_ofPred_eq, isRenewalNoFallback,
          isRenewalFallback, not_and] at h0 h1
        rw [auxRenewalNoise]
        split_ifs with hex hlt
        · exact (h0 hex hlt).elim
        · exact (h1 hex hlt).elim
        · have h0' : ω ∉ A₀ := fun hx ↦ h0 hx.1 hx.2
          have h1' : ω ∉ A₁ := fun hx ↦ h1 hx.1 hx.2
          simp [h0', h1']
  have hint₀ : Integrable (fun ω ↦ A₀.indicator (fun _ ↦ (1 : ℝ)) ω * X₀ ω) μ :=
    hind₀.integrable_mul ((integrable_const 1).indicator hA₀_meas) hX₀_int
  have hint₁ : Integrable (fun ω ↦ A₁.indicator (fun _ ↦ (1 : ℝ)) ω * X₁ ω) μ :=
    hind₁.integrable_mul ((integrable_const 1).indicator hA₁_meas) hX₁_int
  rw [heq_pt, integral_add hint₀ hint₁,
    hind₀.integral_fun_mul_eq_mul_integral
      ((integrable_const 1).indicator hA₀_meas).aestronglyMeasurable hX₀_int.aestronglyMeasurable,
    hind₁.integral_fun_mul_eq_mul_integral
      ((integrable_const 1).indicator hA₁_meas).aestronglyMeasurable hX₁_int.aestronglyMeasurable,
    show ∫ ω, A₀.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real A₀ from integral_indicator_one hA₀_meas,
    show ∫ ω, A₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real A₁ from integral_indicator_one hA₁_meas]
  calc μ.real A₀ * ∫ ω, X₀ ω ∂μ + μ.real A₁ * ∫ ω, X₁ ω ∂μ
      ≤ μ.real A₀ * c₄ + μ.real A₁ * c₄ :=
        add_le_add (mul_le_mul_of_nonneg_left (hw_four u) ENNReal.toReal_nonneg)
          (mul_le_mul_of_nonneg_left (hbn_four u) ENNReal.toReal_nonneg)
    _ = (μ.real A₀ + μ.real A₁) * c₄ := by ring
    _ ≤ 1 * c₄ := mul_le_mul_of_nonneg_right hprob_sum hc₄
    _ = c₄ := one_mul c₄

end AuxiliaryRenewalProcess

section BackwardRenewalProcess

variable {n m : ℕ}

/-- Backward finite-maximum renewal disturbance $Y_r(u, w)$ at clock index $r$ and lag $u$:
takes the maximum of $Z_{r - (kt + u + 1 - k)}(w)$ over all candidate fallback counts
$k \in \{0, \dots, u+1\}$ with $kt + u + 1 - k \le r$. -/
noncomputable def backwardRenewalNoise (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t r u : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Finset.range (u + 2)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦
    if k * t + u + 1 - k ≤ r then
      auxRenewalNoise A B K₁ K₀ P M t w (r - (k * t + u + 1 - k))
    else 0

/-- Measurability of `backwardRenewalNoise` on the noise path space. -/
theorem measurable_backwardRenewalNoise (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t r u : ℕ) :
    Measurable (fun w ↦ backwardRenewalNoise A B K₁ K₀ P M t r u w) := by
  change Measurable (fun w ↦ (Finset.range ((u + 1) + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ if k * t + u + 1 - k ≤ r then
      auxRenewalNoise A B K₁ K₀ P M t w (r - (k * t + u + 1 - k))
    else 0)
  refine Finset.measurable_range_sup'' fun k _ ↦ ?_
  by_cases hle : k * t + u + 1 - k ≤ r
  · simpa only [hle, ↓reduceIte] using
      measurable_auxRenewalNoise A B K₁ K₀ P M t (r - (k * t + u + 1 - k))
  · simpa only [hle, ↓reduceIte] using measurable_const

/-- Nonnegativity of `backwardRenewalNoise`. -/
theorem backwardRenewalNoise_nonneg (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t r u : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ backwardRenewalNoise A B K₁ K₀ P M t r u w := by
  have h0 : 0 ≤ (if 0 * t + u + 1 - 0 ≤ r then
      auxRenewalNoise A B K₁ K₀ P M t w (r - (0 * t + u + 1 - 0)) else 0) := by
    split_ifs
    · exact auxRenewalNoise_nonneg A B K₁ K₀ P M t w _
    · exact le_rfl
  exact h0.trans (Finset.le_sup' (f := fun k ↦
    if k * t + u + 1 - k ≤ r then
      auxRenewalNoise A B K₁ K₀ P M t w (r - (k * t + u + 1 - k)) else 0)
    (Finset.mem_range.mpr (Nat.succ_pos (u + 1))))

private lemma renewalIndex_sub_eq_fallbackCount (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) (w : ℕ → EuclideanSpace ℝ (Fin n)) (s j : ℕ) (hsj : s ≤ j) :
    ∃ k_fb ≤ j - s,
      renewalIndex A B K₁ K₀ M t w j - renewalIndex A B K₁ K₀ M t w s =
        k_fb * t + (j - s - k_fb) ∧
      renewalIndex A B K₁ K₀ M t w s ≤ renewalIndex A B K₁ K₀ M t w j := by
  induction j, hsj using Nat.le_induction with
  | base =>
    exact ⟨0, by simp⟩
  | succ b hsb ih =>
    obtain ⟨k_fb, hk_le, hdiff, hle⟩ := ih
    rw [renewalIndex_succ]
    split_ifs
    · have hadd : renewalIndex A B K₁ K₀ M t w b + 1 - renewalIndex A B K₁ K₀ M t w s =
          (renewalIndex A B K₁ K₀ M t w b - renewalIndex A B K₁ K₀ M t w s) + 1 := by omega
      have hsucc : b + 1 - s - k_fb = (b - s - k_fb) + 1 := by omega
      refine ⟨k_fb, by omega, ?_, by omega⟩
      rw [hadd, hdiff, hsucc]
      ring
    · have hadd : renewalIndex A B K₁ K₀ M t w b + t - renewalIndex A B K₁ K₀ M t w s =
          (renewalIndex A B K₁ K₀ M t w b - renewalIndex A B K₁ K₀ M t w s) + t := by omega
      have hsucc : b + 1 - s - (k_fb + 1) = b - s - k_fb := by omega
      refine ⟨k_fb + 1, by omega, ?_, by omega⟩
      rw [hadd, hdiff, hsucc]
      ring

/-- Pathwise bound at any renewal index $r = i(j)$ (`1 ≤ t`):
$$\|x_r\|_P \le \sum_{u \in \mathrm{range}\;r} \rho^{u/2} Y_r(u, w).$$ -/
theorem switchedState_norm_le_backwardRenewalSum_of_renewal (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    {t : ℕ} (ht : 1 ≤ t)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (M : ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) {j r : ℕ}
    (hr : renewalIndex A B K₁ K₀ M t w j = r) :
    posDefVecNorm P (switchedState A B K₁ K₀ M t w r) ≤
      ∑ u ∈ Finset.range r,
        (ρ ^ (1 / 2 : ℝ)) ^ u * backwardRenewalNoise A B K₁ K₀ P M t r u w := by
  have hx : switchedState A B K₁ K₀ M t w r = transformedState A B K₁ K₀ M t w j := by
    rw [transformedState_def, hr]
  rw [hx]
  refine (transformedState_norm_le_sum A B K₁ K₀ hP hρ_pos hdec_K₁ hdec_K₀t M w j).trans ?_
  have hjr : j ≤ r := hr ▸ le_renewalIndex A B K₁ K₀ M ht w j
  have hterm : ∀ s ∈ Finset.range j,
      (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) * posDefVecNorm P (transformedNoise A B K₁ K₀ M t w s) ≤
        (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) *
          backwardRenewalNoise A B K₁ K₀ P M t r (j - 1 - s) w := by
    intro s hs
    have hsj : s < j := Finset.mem_range.mp hs
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.rpow_nonneg hρ_pos.le _) _)
    rw [posDefVecNorm_transformedNoise_eq_auxRenewalNoise A B K₁ K₀ P M ht w s]
    obtain ⟨k_fb, hk_le, hdiff, hle_idx⟩ :=
      renewalIndex_sub_eq_fallbackCount A B K₁ K₀ M ht w s j hsj.le
    rw [hr] at hdiff hle_idx
    have hk_le' : k_fb ≤ (j - 1 - s) + 1 := by omega
    have hk_mem : k_fb ∈ Finset.range (j - 1 - s + 2) := Finset.mem_range.mpr (by omega)
    have hdiff' : r - renewalIndex A B K₁ K₀ M t w s = k_fb * t + (j - 1 - s) + 1 - k_fb := by
      have h1 : j - s = j - 1 - s + 1 := by omega
      rw [hdiff, h1]
      omega
    have hcond : k_fb * t + (j - 1 - s) + 1 - k_fb ≤ r := by omega
    have hsub_eq : r - (k_fb * t + (j - 1 - s) + 1 - k_fb) =
        renewalIndex A B K₁ K₀ M t w s := by omega
    have hsup := Finset.le_sup' (f := fun k ↦
      if k * t + (j - 1 - s) + 1 - k ≤ r then
        auxRenewalNoise A B K₁ K₀ P M t w (r - (k * t + (j - 1 - s) + 1 - k)) else 0) hk_mem
    rw [ite_eq_left hcond, hsub_eq] at hsup
    dsimp only [backwardRenewalNoise]
    exact hsup
  calc ∑ s ∈ Finset.range j,
        (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) * posDefVecNorm P (transformedNoise A B K₁ K₀ M t w s)
      ≤ ∑ s ∈ Finset.range j,
          (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) *
            backwardRenewalNoise A B K₁ K₀ P M t r (j - 1 - s) w :=
        Finset.sum_le_sum hterm
    _ = ∑ u ∈ Finset.range j,
          (ρ ^ (1 / 2 : ℝ)) ^ u * backwardRenewalNoise A B K₁ K₀ P M t r u w := by
        simpa using Finset.sum_range_reflect
          (fun u ↦ (ρ ^ (1 / 2 : ℝ)) ^ u * backwardRenewalNoise A B K₁ K₀ P M t r u w) j
    _ ≤ ∑ u ∈ Finset.range r,
          (ρ ^ (1 / 2 : ℝ)) ^ u * backwardRenewalNoise A B K₁ K₀ P M t r u w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjr) fun u _ _ ↦
          mul_nonneg (pow_nonneg (Real.rpow_nonneg hρ_pos.le _) _)
            (backwardRenewalNoise_nonneg A B K₁ K₀ P M t r u w)

/-- Tail bound for `backwardRenewalNoise`:
$\mathbb{P}(Y_r(u) \ge b) \le (u + 2) B_{\mathrm{tail}}$. -/
theorem backwardRenewalNoise_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) {b B_tail : ℝ} (hb : 0 < b) (hB_nn : 0 ≤ B_tail)
    (hw_tail : ∀ k, μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ B_tail)
    (hbn_tail : ∀ k,
      μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t)} ≤ B_tail)
    (r u : ℕ) :
    μ.real {ω | b ≤ backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω)} ≤
      ((u : ℝ) + 2) * B_tail := by
  let f : ℕ → Ω → ℝ := fun k ω ↦
    if k * t + u + 1 - k ≤ r then
      auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) (r - (k * t + u + 1 - k))
    else 0
  have hsub : {ω | b ≤ backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω)} ⊆
      ⋃ k ∈ Finset.range (u + 2), {ω | b ≤ f k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos (u + 1))⟩
      (fun k ↦ f k ω)
    exact ⟨k, hk, hmax ▸ hω⟩
  have hunion : ∀ S : Finset ℕ, μ.real (⋃ k ∈ S, {ω | b ≤ f k ω}) ≤
      ∑ k ∈ S, μ.real {ω | b ≤ f k ω} := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
  have hterm : ∀ k ∈ Finset.range (u + 2), μ.real {ω | b ≤ f k ω} ≤ B_tail := by
    intro k _
    by_cases hcond : k * t + u + 1 - k ≤ r
    · simp only [f, hcond, ↓reduceIte]
      exact auxRenewalNoise_tail_le A B K₁ K₀ P M ht hw_meas hw_indep hb hB_nn hw_tail
        hbn_tail _
    · have hempty : {ω | b ≤ f k ω} = ∅ := by
        ext ω
        simp only [f, ite_eq_right hcond, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        exact hb
      rw [hempty, measureReal_empty]
      exact hB_nn
  calc μ.real {ω | b ≤ backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω)}
      ≤ μ.real (⋃ k ∈ Finset.range (u + 2), {ω | b ≤ f k ω}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.range (u + 2), μ.real {ω | b ≤ f k ω} := hunion (Finset.range (u + 2))
    _ ≤ ∑ _k ∈ Finset.range (u + 2), B_tail := Finset.sum_le_sum hterm
    _ = ((u : ℝ) + 2) * B_tail := by simp [Nat.cast_add]

/-- `MemLp 4` membership for `backwardRenewalNoise`. -/
theorem memLp_backwardRenewalNoise_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (r u : ℕ) :
    MemLp (fun ω ↦ backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω)) 4 μ := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω)) μ :=
    ((measurable_backwardRenewalNoise A B K₁ K₀ P M t r u).comp hw_path).aestronglyMeasurable
  let f : ℕ → Ω → ℝ := fun k ω ↦
    if k * t + u + 1 - k ≤ r then
      auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) (r - (k * t + u + 1 - k))
    else 0
  have hf_mem : ∀ k, MemLp (f k) 4 μ := fun k ↦ by
    by_cases hcond : k * t + u + 1 - k ≤ r
    · simp only [f, hcond, ↓reduceIte]
      exact auxRenewalNoise_memLp_four A B K₁ K₀ P M t hw_meas hw_mem4 _
    · simp only [f, hcond, ↓reduceIte]
      exact MemLp.zero
  have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω ↦ by
    dsimp [f]; split_ifs
    · exact auxRenewalNoise_nonneg A B K₁ K₀ P M t _ _
    · exact le_rfl
  refine (memLp_finsetSum (Finset.range (u + 2)) fun k _ ↦ hf_mem k).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (backwardRenewalNoise_nonneg A B K₁ K₀ P M t r u _)]
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos (u + 1))⟩ (fun k ↦ f k ω)
  dsimp only [backwardRenewalNoise]
  rw [show ((Finset.range (u + 2)).sup' _ fun k ↦
      if k * t + u + 1 - k ≤ r then
        auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) (r - (k * t + u + 1 - k)) else 0) =
      f k ω from hmax]
  exact Finset.single_le_sum (fun i _ ↦ hf_nn i ω) hk

/-- Fourth-moment bound for `backwardRenewalNoise`: $\mathbb{E}[Y_r(u)^4] \le (u + 2) c_4$. -/
theorem backwardRenewalNoise_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_mem4 : ∀ k, MemLp (w k) 4 μ) {c₄ : ℝ} (hc₄ : 0 ≤ c₄)
    (hw_four : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤ c₄)
    (hbn_four : ∀ k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 4 ∂μ ≤ c₄)
    (r u : ℕ) :
    ∫ ω, backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω) ^ 4 ∂μ ≤
      ((u : ℝ) + 2) * c₄ := by
  let f : ℕ → Ω → ℝ := fun k ω ↦
    if k * t + u + 1 - k ≤ r then
      auxRenewalNoise A B K₁ K₀ P M t (fun s ↦ w s ω) (r - (k * t + u + 1 - k))
    else 0
  have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω ↦ by
    dsimp [f]; split_ifs
    · exact auxRenewalNoise_nonneg A B K₁ K₀ P M t _ _
    · exact le_rfl
  have hf_mem : ∀ k, MemLp (f k) 4 μ := fun k ↦ by
    by_cases hcond : k * t + u + 1 - k ≤ r
    · simp only [f, hcond, ↓reduceIte]
      exact auxRenewalNoise_memLp_four A B K₁ K₀ P M t hw_meas hw_mem4 _
    · simp only [f, hcond, ↓reduceIte]
      exact MemLp.zero
  have hf_int4 : ∀ k, Integrable (fun ω ↦ f k ω ^ 4) μ := fun k ↦ by
    have hr := (hf_mem k).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using hr
  have hY_int4 : Integrable (fun ω ↦
      backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω) ^ 4) μ := by
    have h4 := memLp_backwardRenewalNoise_four A B K₁ K₀ P M t hw_meas hw_mem4 r u
    have hr := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using hr
  have hpt : ∀ ω, backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω) ^ 4 ≤
      ∑ k ∈ Finset.range (u + 2), f k ω ^ 4 := by
    intro ω
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos (u + 1))⟩ (fun k ↦ f k ω)
    have hmax' : backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω) = f k ω := hmax
    rw [hmax']
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (hf_nn i ω) 4) hk
  have hint_term : ∀ k ∈ Finset.range (u + 2), ∫ ω, f k ω ^ 4 ∂μ ≤ c₄ := by
    intro k _
    by_cases hcond : k * t + u + 1 - k ≤ r
    · simp only [f, hcond, ↓reduceIte]
      exact auxRenewalNoise_fourth_moment_le A B K₁ K₀ P M ht hw_meas hw_indep hw_mem4 hc₄
        hw_four hbn_four _
    · simp only [f, ite_eq_right hcond, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      exact hc₄
  calc ∫ ω, backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω) ^ 4 ∂μ
      ≤ ∫ ω, ∑ k ∈ Finset.range (u + 2), f k ω ^ 4 ∂μ :=
        integral_mono hY_int4 (integrable_finsetSum _ fun k _ ↦ hf_int4 k) hpt
    _ = ∑ k ∈ Finset.range (u + 2), ∫ ω, f k ω ^ 4 ∂μ :=
        integral_finsetSum _ fun k _ ↦ hf_int4 k
    _ ≤ ∑ _k ∈ Finset.range (u + 2), c₄ := Finset.sum_le_sum hint_term
    _ = ((u : ℝ) + 2) * c₄ := by simp [Nat.cast_add]

end BackwardRenewalProcess

end Papers.arxiv_2210_14595

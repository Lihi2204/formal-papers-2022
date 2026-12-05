module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto
public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StochasticInterval

/-!
# Vector-Valued Pathwise Additive-Noise SDEs and Exponential Itô Formula Bridge

Shared stochastic analysis engine for the three-variable and six-variable interacting
ethnogenesis stochastic differential equations in Piunovskiy and Vasiev (`arXiv:2201.12873v1`),
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Pathwise vector additive-noise SDEs**:
   `Papers.arxiv_2201_12873.SolvesPathwiseVecAdditiveSDE` (requiring continuity,
   interval-integrability, and coordinatewise integral identities, with congruence and singular
   counterexample `Papers.arxiv_2201_12873.not_solvesPathwiseVecAdditiveSDE_inv`).
2. **Grönwall stability and uniqueness**:
   `Papers.arxiv_2201_12873.IsUniformVectorDrift`,
   `Papers.arxiv_2201_12873.sum_abs_sub_le_of_solvesPathwiseVecAdditiveSDE`,
   `Papers.arxiv_2201_12873.dist_le_of_solvesPathwiseVecAdditiveSDE`, and
   `Papers.arxiv_2201_12873.SolvesPathwiseVecAdditiveSDE.unique`.
3. **Bielecki–Picard iteration and global existence**:
   `Papers.arxiv_2201_12873.vecPicardAdditiveSDE`,
   `Papers.arxiv_2201_12873.vecPathwiseAdditiveSDESolution`,
   `Papers.arxiv_2201_12873.solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution`, and
   `Papers.arxiv_2201_12873.existsUnique_solvesPathwiseVecAdditiveSDE`.
4. **Filtration adaptedness**:
   `Papers.arxiv_2201_12873.measurable_intervalIntegral_of_adapted_continuous` and
   `Papers.arxiv_2201_12873.adapted_vecPathwiseAdditiveSDESolution`.
5. **Itô exponential bridge on `MultiWienerSpace κ`**:
   `Papers.arxiv_2201_12873.integral_Ioc_nnvolume_eq_intervalIntegral`,
   `Papers.arxiv_2201_12873.isMultiLocalItoProcess_exp_of_additive_indist`,
   `Papers.arxiv_2201_12873.isMultiLocalItoProcess_exp_of_additive`, and
   `Papers.arxiv_2201_12873.isMultiLocalItoProcess_exp_of_const_additive`.
6. **General-space vector Itô SDE bridge and reverse stopped-log uniqueness**:
   `Papers.arxiv_2201_12873.SolvesVecItoSDE`,
   `Papers.arxiv_2201_12873.solvesVecItoSDE_iff`,
   `Papers.arxiv_2201_12873.solvesVecItoSDE_multiWiener_iff`,
   `Papers.arxiv_2201_12873.solvesVecItoSDE_exp_of_additive`, and
   `Papers.arxiv_2201_12873.eq_indist_exp_of_solvesVecItoSDE` on arbitrary filtered probability
   spaces `(Ω, ℱ, P)` carrying `IsFilteredIndepPreBrownian ℱ W P`.

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Section 4, Equations (10)–(11) and Lemma `l1` (lines 264–294), and Appendix proof of Lemma `l1`
    (lines 408–429): global strong existence, uniqueness, and Itô exponential transformation for
    bounded Lipschitz additive-noise SDEs.
  * Section 5, Equation (12) (lines 320–338): six-dimensional time-dependent indicator-switched
    stochastic differential system for interacting ethnoses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2201_12873

/-! ### 1. Pathwise time-dependent vector additive-noise integral SDE -/

section Definition

/-- A trajectory `X : ℝ≥0 → Fin d → ℝ` solves the pathwise time-dependent vector additive-noise
integral SDE with drift `b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)`, initial state `x₀ : Fin d → ℝ`, and
driving path `w : ℝ≥0 → Fin d → ℝ` if `X` is continuous and, for all `t : ℝ≥0` and `i : Fin d`,
`s ↦ b s (X s.toNNReal) i` is interval-integrable on `0..t` and
`X t i = x₀ i + ∫ s in 0..t, b s (X s.toNNReal) i + (w t i - w 0 i)`. -/
@[expose] def SolvesPathwiseVecAdditiveSDE {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w X : ℝ≥0 → Fin d → ℝ) : Prop :=
  Continuous X ∧
    ∀ (t : ℝ≥0) (i : Fin d),
      IntervalIntegrable (fun s : ℝ ↦ b s (X s.toNNReal) i) volume 0 (t : ℝ) ∧
      X t i = x₀ i + (∫ s in (0 : ℝ)..(t : ℝ), b s (X s.toNNReal) i) + (w t i - w 0 i)

/-- Definitional unfolding of `SolvesPathwiseVecAdditiveSDE`. -/
theorem solvesPathwiseVecAdditiveSDE_def {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w X : ℝ≥0 → Fin d → ℝ) :
    SolvesPathwiseVecAdditiveSDE b x₀ w X = (Continuous X ∧
      ∀ (t : ℝ≥0) (i : Fin d),
        IntervalIntegrable (fun s : ℝ ↦ b s (X s.toNNReal) i) volume 0 (t : ℝ) ∧
        X t i = x₀ i + (∫ s in (0 : ℝ)..(t : ℝ), b s (X s.toNNReal) i) + (w t i - w 0 i)) :=
  rfl

/-- Logical characterization of `SolvesPathwiseVecAdditiveSDE`. -/
@[grind =]
theorem solvesPathwiseVecAdditiveSDE_iff {d : ℕ} {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {w X : ℝ≥0 → Fin d → ℝ} :
    SolvesPathwiseVecAdditiveSDE b x₀ w X ↔ Continuous X ∧
      ∀ (t : ℝ≥0) (i : Fin d),
        IntervalIntegrable (fun s : ℝ ↦ b s (X s.toNNReal) i) volume 0 (t : ℝ) ∧
        X t i = x₀ i + (∫ s in (0 : ℝ)..(t : ℝ), b s (X s.toNNReal) i) + (w t i - w 0 i) :=
  Iff.rfl

namespace SolvesPathwiseVecAdditiveSDE

variable {d : ℕ} {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ} {w X : ℝ≥0 → Fin d → ℝ}

/-- Sample-path continuity of a pathwise vector additive-noise SDE solution. -/
protected theorem continuous (hX : SolvesPathwiseVecAdditiveSDE b x₀ w X) : Continuous X := hX.1

/-- Interval integrability of the drift along a pathwise vector additive-noise SDE solution. -/
protected theorem intervalIntegrable (hX : SolvesPathwiseVecAdditiveSDE b x₀ w X) (t : ℝ≥0)
    (i : Fin d) :
    IntervalIntegrable (fun s : ℝ ↦ b s (X s.toNNReal) i) volume 0 (t : ℝ) := (hX.2 t i).1

/-- Coordinatewise integral equation satisfied at time `t` and index `i`. -/
protected theorem eq_at (hX : SolvesPathwiseVecAdditiveSDE b x₀ w X) (t : ℝ≥0) (i : Fin d) :
    X t i = x₀ i + (∫ s in (0 : ℝ)..(t : ℝ), b s (X s.toNNReal) i) + (w t i - w 0 i) :=
  (hX.2 t i).2

/-- Every pathwise vector additive-noise SDE solution satisfies `X 0 = x₀`. -/
protected theorem apply_zero (hX : SolvesPathwiseVecAdditiveSDE b x₀ w X) : X 0 = x₀ := by
  ext i; simpa using hX.eq_at 0 i

/-- Congruence of `SolvesPathwiseVecAdditiveSDE` under pointwise equality of the drift, driving
path, and solution trajectory. -/
theorem congr {b' : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {w' X' : ℝ≥0 → Fin d → ℝ}
    (hX : SolvesPathwiseVecAdditiveSDE b x₀ w X)
    (hb : ∀ s x i, b s x i = b' s x i) (hw : ∀ t i, w t i = w' t i)
    (hXX' : ∀ t i, X t i = X' t i) : SolvesPathwiseVecAdditiveSDE b' x₀ w' X' := by
  have hXeq : X = X' := funext fun t ↦ funext (hXX' t); subst hXeq
  exact ⟨hX.continuous, fun t i ↦ ⟨(intervalIntegrable_congr fun s _ ↦ hb s _ i).mp
    (hX.intervalIntegrable t i), by simpa [hb, hw] using hX.eq_at t i⟩⟩

end SolvesPathwiseVecAdditiveSDE

/-- Singular drifts fail `SolvesPathwiseVecAdditiveSDE`: `s ↦ s⁻¹` is not interval-integrable on
`[0, 1]`, so the zero trajectory is not a solution even though `0 = 0 + ∫₀ᵗ s⁻¹ ds + 0` holds
when `IntervalIntegrable` is omitted. -/
theorem not_solvesPathwiseVecAdditiveSDE_inv :
    ¬ SolvesPathwiseVecAdditiveSDE (d := 1) (fun s _ _ ↦ s⁻¹) 0 0 0 := by
  intro h
  have hint := h.intervalIntegrable 1 0
  rw [NNReal.coe_one, intervalIntegrable_inv_iff, Set.uIcc_of_le zero_le_one] at hint
  exact hint.elim zero_ne_one fun hm ↦ hm ⟨le_rfl, zero_le_one⟩

end Definition

/-! ### 2. Uniform vector drift, Grönwall stability, and pathwise uniqueness -/

section Stability

/-- A time-dependent vector drift `b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)` is `(K, B)`-uniform if
`0 ≤ K`, `0 ≤ B`, `s ↦ b s (x s.toNNReal) i` is measurable along every continuous path `x`,
`|b s x i| ≤ B`, and `|b s x i - b s y i| ≤ K * ∑ j, |x j - y j|`. -/
@[expose] def IsUniformVectorDrift {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (K B : ℝ) : Prop :=
  0 ≤ K ∧ 0 ≤ B ∧
    (∀ (x : ℝ≥0 → Fin d → ℝ), Continuous x →
      ∀ i : Fin d, Measurable (fun s : ℝ ↦ b s (x s.toNNReal) i)) ∧
    (∀ (s : ℝ) (x : Fin d → ℝ) (i : Fin d), |b s x i| ≤ B) ∧
    (∀ (s : ℝ) (x y : Fin d → ℝ) (i : Fin d),
      |b s x i - b s y i| ≤ K * ∑ j : Fin d, |x j - y j|)

/-- Definitional unfolding of `IsUniformVectorDrift`. -/
theorem isUniformVectorDrift_def {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (K B : ℝ) :
    IsUniformVectorDrift b K B = (0 ≤ K ∧ 0 ≤ B ∧
      (∀ (x : ℝ≥0 → Fin d → ℝ), Continuous x →
        ∀ i : Fin d, Measurable (fun s : ℝ ↦ b s (x s.toNNReal) i)) ∧
      (∀ (s : ℝ) (x : Fin d → ℝ) (i : Fin d), |b s x i| ≤ B) ∧
      (∀ (s : ℝ) (x y : Fin d → ℝ) (i : Fin d),
        |b s x i - b s y i| ≤ K * ∑ j : Fin d, |x j - y j|)) := rfl

/-- Logical characterization of `IsUniformVectorDrift`. -/
@[grind =]
theorem isUniformVectorDrift_iff {d : ℕ} {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ} :
    IsUniformVectorDrift b K B ↔ 0 ≤ K ∧ 0 ≤ B ∧
      (∀ (x : ℝ≥0 → Fin d → ℝ), Continuous x →
        ∀ i : Fin d, Measurable (fun s : ℝ ↦ b s (x s.toNNReal) i)) ∧
      (∀ (s : ℝ) (x : Fin d → ℝ) (i : Fin d), |b s x i| ≤ B) ∧
      (∀ (s : ℝ) (x y : Fin d → ℝ) (i : Fin d),
        |b s x i - b s y i| ≤ K * ∑ j : Fin d, |x j - y j|) := Iff.rfl

namespace IsUniformVectorDrift

variable {d : ℕ} {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}

protected theorem nonneg_K (hb : IsUniformVectorDrift b K B) : 0 ≤ K := hb.1
protected theorem nonneg_B (hb : IsUniformVectorDrift b K B) : 0 ≤ B := hb.2.1
protected theorem measurable_comp (hb : IsUniformVectorDrift b K B) {x : ℝ≥0 → Fin d → ℝ}
    (hx : Continuous x) (i : Fin d) :
    Measurable (fun s : ℝ ↦ b s (x s.toNNReal) i) := hb.2.2.1 x hx i
protected theorem norm_le (hb : IsUniformVectorDrift b K B) (s : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    |b s x i| ≤ B := hb.2.2.2.1 s x i
protected theorem lipschitz_le (hb : IsUniformVectorDrift b K B)
    (s : ℝ) (x y : Fin d → ℝ) (i : Fin d) :
    |b s x i - b s y i| ≤ K * ∑ j : Fin d, |x j - y j| := hb.2.2.2.2 s x y i

protected theorem intervalIntegrable_comp (hb : IsUniformVectorDrift b K B)
    {x : ℝ≥0 → Fin d → ℝ} (hx : Continuous x) (i : Fin d) (a c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ b s (x s.toNNReal) i) volume a c :=
  (intervalIntegrable_const (c := B)).mono_fun (hb.measurable_comp hx i).aestronglyMeasurable
    (ae_of_all _ fun s ↦ by
      dsimp only; rw [Real.norm_eq_abs, Real.norm_of_nonneg hb.nonneg_B]; exact hb.norm_le s _ i)

end IsUniformVectorDrift

private lemma gronwall_integrating_factor {u : ℝ → ℝ} {L C T : ℝ}
    (hu_cont : Continuous u) (hL : 0 ≤ L)
    (hu_le : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ C + L * ∫ s in (0 : ℝ)..t, u s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u t ≤ Real.exp (L * t) * C := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · simpa using hu_le t ht
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
  let F : ℝ → ℝ := fun r ↦ Real.exp (-L * r) * I r
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (Real.exp (-L * r) * (u r - L * I r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-L * x)) (Real.exp (-L * r) * (-L)) r := by
      simpa using ((hasDerivAt_id r).const_mul (-L)).exp
    convert h1.mul (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt using 1; ring
  have hF'_cont : Continuous (fun r ↦ Real.exp (-L * r) * (u r - L * I r)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hF_deriv r) (hF'_cont.intervalIntegrable 0 t)
  have hF0 : F 0 = 0 := by simp [F, I]
  have hmono : ∫ r in (0 : ℝ)..t, Real.exp (-L * r) * (u r - L * I r) ≤
      ∫ r in (0 : ℝ)..t, C * Real.exp (-L * r) :=
    intervalIntegral.integral_mono_on ht.1 (hF'_cont.intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun r ↦ C * Real.exp (-L * r)).intervalIntegrable 0 t)
      fun r hr ↦ by have := hu_le r ⟨hr.1, hr.2.trans ht.2⟩; nlinarith [Real.exp_pos (-L * r)]
  have hexp_int : ∫ r in (0 : ℝ)..t, C * Real.exp (-L * r) =
      C / L * (1 - Real.exp (-L * t)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (neg_ne_zero.mpr hL_pos.ne'),
      integral_exp]
    simp only [mul_zero, Real.exp_zero, smul_eq_mul]; field_simp [hL_pos.ne']; ring
  have hFt_le : Real.exp (-L * t) * I t ≤ C / L * (1 - Real.exp (-L * t)) := by
    linarith [hftc, hF0, hmono, hexp_int]
  have hprod : Real.exp (L * t) * Real.exp (-L * t) = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left hFt_le (mul_nonneg hL (Real.exp_nonneg (L * t)))
  have lhs_eq : L * Real.exp (L * t) * (Real.exp (-L * t) * I t) = L * I t := by
    rw [show L * Real.exp (L * t) * (Real.exp (-L * t) * I t) =
      L * (Real.exp (L * t) * Real.exp (-L * t)) * I t by ring, hprod]; ring
  have rhs_eq : L * Real.exp (L * t) * (C / L * (1 - Real.exp (-L * t))) =
      C * (Real.exp (L * t) - 1) := by
    rw [show L * Real.exp (L * t) * (C / L * (1 - Real.exp (-L * t))) =
      (L * (C / L)) * (Real.exp (L * t) - Real.exp (L * t) * Real.exp (-L * t)) by ring,
      hprod, mul_div_cancel₀ C hL_pos.ne']
  have hLIt_le : L * I t ≤ C * (Real.exp (L * t) - 1) := by linarith
  have hut := hu_le t ht; dsimp [I] at hLIt_le; linarith

/-- Quantitative Grönwall stability for the `ℓ¹` coordinatewise discrepancy of two solutions to
a `(K, B)`-uniform vector additive-noise SDE under a uniform horizon bound `Δ`. -/
theorem sum_abs_sub_le_of_solvesPathwiseVecAdditiveSDE_of_bound {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B)
    {x₁ x₂ : Fin d → ℝ} {w₁ w₂ X₁ X₂ : ℝ≥0 → Fin d → ℝ}
    (hX₁ : SolvesPathwiseVecAdditiveSDE b x₁ w₁ X₁)
    (hX₂ : SolvesPathwiseVecAdditiveSDE b x₂ w₂ X₂)
    {T : ℝ≥0} {Δ : ℝ}
    (hΔ : ∀ s ≤ T, ∑ i : Fin d, |(w₁ s i - w₁ 0 i) - (w₂ s i - w₂ 0 i)| ≤ Δ)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∑ i : Fin d, |X₁ t i - X₂ t i| ≤
      Real.exp ((d : ℝ) * K * (t : ℝ)) * ((∑ i : Fin d, |x₁ i - x₂ i|) + Δ) := by
  let u : ℝ → ℝ := fun r ↦ ∑ i : Fin d, |X₁ r.toNNReal i - X₂ r.toNNReal i|
  have hu_cont : Continuous u := continuous_finsetSum Finset.univ fun i _ ↦
    continuous_abs.comp (((continuous_apply i).comp hX₁.continuous).comp continuous_real_toNNReal
      |>.sub (((continuous_apply i).comp hX₂.continuous).comp continuous_real_toNNReal))
  have hu_bound : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      u r ≤ ((∑ i : Fin d, |x₁ i - x₂ i|) + Δ) + ((d : ℝ) * K) * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_coe : (r₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hcoord (i : Fin d) : |X₁ r₀ i - X₂ r₀ i| ≤
        |x₁ i - x₂ i| + K * (∫ s in (0 : ℝ)..r, u s) +
          |(w₁ r₀ i - w₁ 0 i) - (w₂ r₀ i - w₂ 0 i)| := by
      have hi1 := hb.intervalIntegrable_comp hX₁.continuous i 0 r
      have hi2 := hb.intervalIntegrable_comp hX₂.continuous i 0 r
      have h1 := hX₁.eq_at r₀ i; have h2 := hX₂.eq_at r₀ i; rw [hr₀_coe] at h1 h2
      have hdiff : X₁ r₀ i - X₂ r₀ i = (x₁ i - x₂ i) +
          (∫ s in (0 : ℝ)..r, (b s (X₁ s.toNNReal) i - b s (X₂ s.toNNReal) i)) +
          ((w₁ r₀ i - w₁ 0 i) - (w₂ r₀ i - w₂ 0 i)) := by
        rw [h1, h2, intervalIntegral.integral_sub hi1 hi2]; ring
      have habs_int : |∫ s in (0 : ℝ)..r, (b s (X₁ s.toNNReal) i - b s (X₂ s.toNNReal) i)| ≤
          K * ∫ s in (0 : ℝ)..r, u s := by
        calc |∫ s in (0 : ℝ)..r, (b s (X₁ s.toNNReal) i - b s (X₂ s.toNNReal) i)|
            ≤ ∫ s in (0 : ℝ)..r, |b s (X₁ s.toNNReal) i - b s (X₂ s.toNNReal) i| :=
              intervalIntegral.abs_integral_le_integral_abs hr.1
          _ ≤ ∫ s in (0 : ℝ)..r, K * u s := intervalIntegral.integral_mono_on hr.1
              (hi1.sub hi2).abs ((hu_cont.const_mul K).intervalIntegrable 0 r)
              fun s _ ↦ hb.lipschitz_le s _ _ i
          _ = K * ∫ s in (0 : ℝ)..r, u s := intervalIntegral.integral_const_mul K _
      have habs1 : |X₁ r₀ i - X₂ r₀ i| ≤ |x₁ i - x₂ i| +
          |∫ s in (0 : ℝ)..r, (b s (X₁ s.toNNReal) i - b s (X₂ s.toNNReal) i)| +
          |(w₁ r₀ i - w₁ 0 i) - (w₂ r₀ i - w₂ 0 i)| := by
        rw [hdiff]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hsum : u r ≤ (∑ i : Fin d, |x₁ i - x₂ i|) + (d : ℝ) * (K * ∫ s in (0 : ℝ)..r, u s) +
        ∑ i : Fin d, |(w₁ r₀ i - w₁ 0 i) - (w₂ r₀ i - w₂ 0 i)| := by
      calc u r = ∑ i : Fin d, |X₁ r₀ i - X₂ r₀ i| := rfl
        _ ≤ ∑ i : Fin d, (|x₁ i - x₂ i| + K * (∫ s in (0 : ℝ)..r, u s) +
              |(w₁ r₀ i - w₁ 0 i) - (w₂ r₀ i - w₂ 0 i)|) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = _ := by
            simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hw_le := hΔ r₀ (by exact_mod_cast hr₀_coe.le.trans hr.2)
    linarith [show (d : ℝ) * (K * ∫ s in (0 : ℝ)..r, u s) =
      ((d : ℝ) * K) * ∫ s in (0 : ℝ)..r, u s by ring]
  simpa [u] using gronwall_integrating_factor hu_cont
    (mul_nonneg (Nat.cast_nonneg d) hb.nonneg_K) hu_bound
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩

/-- Quantitative Grönwall stability for the `ℓ¹` coordinatewise discrepancy on `[0, T]` with
continuous driving paths `w₁, w₂`. -/
theorem sum_abs_sub_le_of_solvesPathwiseVecAdditiveSDE {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B)
    {x₁ x₂ : Fin d → ℝ} {w₁ w₂ X₁ X₂ : ℝ≥0 → Fin d → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hX₁ : SolvesPathwiseVecAdditiveSDE b x₁ w₁ X₁)
    (hX₂ : SolvesPathwiseVecAdditiveSDE b x₂ w₂ X₂)
    {T t : ℝ≥0} (ht : t ≤ T) :
    ∑ i : Fin d, |X₁ t i - X₂ t i| ≤
      Real.exp ((d : ℝ) * K * (t : ℝ)) * ((∑ i : Fin d, |x₁ i - x₂ i|) +
        sSup ((fun s : ℝ≥0 ↦ ∑ i : Fin d, |(w₁ s i - w₁ 0 i) - (w₂ s i - w₂ 0 i)|) ''
          Icc 0 T)) := by
  let g : ℝ≥0 → ℝ := fun s ↦ ∑ i : Fin d, |(w₁ s i - w₁ 0 i) - (w₂ s i - w₂ 0 i)|
  have hg_cont : Continuous g := continuous_finsetSum Finset.univ fun i _ ↦
    continuous_abs.comp ((((continuous_apply i).comp hw₁).sub continuous_const).sub
      (((continuous_apply i).comp hw₂).sub continuous_const))
  have hIcc_ne : (Icc (0 : ℝ≥0) T).Nonempty := nonempty_Icc.mpr (by positivity)
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont.continuousOn with ⟨s₀, hs₀, hmax⟩
  have hmax_eq : g s₀ = sSup (g '' Icc (0 : ℝ≥0) T) :=
    le_antisymm (le_csSup (isCompact_Icc.image hg_cont).bddAbove (mem_image_of_mem g hs₀))
      (csSup_le (hIcc_ne.image g) (forall_mem_image.mpr hmax))
  rw [← hmax_eq]
  exact sum_abs_sub_le_of_solvesPathwiseVecAdditiveSDE_of_bound hb hX₁ hX₂
    (fun s hs ↦ hmax ⟨by positivity, hs⟩) ht

/-- Sup-norm distance bound `dist (X₁ t) (X₂ t)` on `Fin d → ℝ` for two solutions of a
`(K, B)`-uniform vector additive-noise SDE. -/
theorem dist_le_of_solvesPathwiseVecAdditiveSDE {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B)
    {x₁ x₂ : Fin d → ℝ} {w₁ w₂ X₁ X₂ : ℝ≥0 → Fin d → ℝ}
    (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (hX₁ : SolvesPathwiseVecAdditiveSDE b x₁ w₁ X₁)
    (hX₂ : SolvesPathwiseVecAdditiveSDE b x₂ w₂ X₂)
    {T t : ℝ≥0} (ht : t ≤ T) :
    dist (X₁ t) (X₂ t) ≤
      Real.exp ((d : ℝ) * K * (t : ℝ)) * ((∑ i : Fin d, |x₁ i - x₂ i|) +
        sSup ((fun s : ℝ≥0 ↦ ∑ i : Fin d, |(w₁ s i - w₁ 0 i) - (w₂ s i - w₂ 0 i)|) ''
          Icc 0 T)) :=
  ((dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ by
    rw [Real.dist_eq]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ |X₁ t j - X₂ t j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
    (sum_abs_sub_le_of_solvesPathwiseVecAdditiveSDE hb hw₁ hw₂ hX₁ hX₂ ht)

/-- Pathwise uniqueness for the vector additive-noise integral SDE under a `(K, B)`-uniform
drift: any two solutions with identical initial state `x₀` and driver `w` coincide everywhere. -/
theorem SolvesPathwiseVecAdditiveSDE.unique {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B)
    {x₀ : Fin d → ℝ} {w X₁ X₂ : ℝ≥0 → Fin d → ℝ}
    (hX₁ : SolvesPathwiseVecAdditiveSDE b x₀ w X₁)
    (hX₂ : SolvesPathwiseVecAdditiveSDE b x₀ w X₂) : X₁ = X₂ := by
  ext t i
  have hle := sum_abs_sub_le_of_solvesPathwiseVecAdditiveSDE_of_bound hb hX₁ hX₂
    (T := t) (Δ := 0) (fun _ _ ↦ by simp) le_rfl
  simp only [sub_self, abs_zero, Finset.sum_const_zero, add_zero, mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((Finset.single_le_sum (f := fun j : Fin d ↦
    |X₁ t j - X₂ t j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hle))

end Stability

/-! ### 3. Vector-valued Bielecki–Picard iteration and global existence -/

section WellPosedness

/-- Vector-valued Picard iteration sequence for the pathwise additive-noise integral SDE on
`Fin d → ℝ`: `X^{[0]}_t = x₀` and
`X^{[n+1]}_t i = x₀ i + ∫ s in 0..t, b s (X^{[n]}_{s.toNNReal}) i + (w t i - w 0 i)`. -/
@[expose] noncomputable def vecPicardAdditiveSDE {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) : ℕ → ℝ≥0 → Fin d → ℝ
  | 0 => fun _ ↦ x₀
  | n + 1 => fun t i ↦
      x₀ i + (∫ s in (0 : ℝ)..(t : ℝ), b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i) +
        (w t i - w 0 i)

/-- Definitional recursion equality for `vecPicardAdditiveSDE`. -/
theorem vecPicardAdditiveSDE_def {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) :
    vecPicardAdditiveSDE b x₀ w = Nat.rec (fun _ ↦ x₀) (fun _ Xn t i ↦
      x₀ i + (∫ s in (0 : ℝ)..(t : ℝ), b s (Xn s.toNNReal) i) + (w t i - w 0 i)) := by
  ext n t i
  induction n generalizing t i with
  | zero => rfl
  | succ n ih =>
    have hfun : vecPicardAdditiveSDE b x₀ w n = Nat.rec (fun _ ↦ x₀) (fun _ Xn u j ↦
        x₀ j + (∫ s in (0 : ℝ)..(u : ℝ), b s (Xn s.toNNReal) j) + (w u j - w 0 j)) n :=
      funext fun u ↦ funext (ih u)
    simp [vecPicardAdditiveSDE, hfun]

/-- Zeroth Picard iterate of `vecPicardAdditiveSDE` is constantly `x₀`. -/
@[simp, grind =]
theorem vecPicardAdditiveSDE_zero {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) :
    vecPicardAdditiveSDE b x₀ w 0 t = x₀ := rfl

/-- Successor step of `vecPicardAdditiveSDE`. -/
@[simp, grind =]
theorem vecPicardAdditiveSDE_succ {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) (n : ℕ) (t : ℝ≥0) (i : Fin d) :
    vecPicardAdditiveSDE b x₀ w (n + 1) t i =
      x₀ i + (∫ s in (0 : ℝ)..(t : ℝ), b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i) +
        (w t i - w 0 i) := rfl

/-- Every Picard iterate of `vecPicardAdditiveSDE` takes value `x₀` at `t = 0`. -/
@[simp, grind =]
theorem vecPicardAdditiveSDE_apply_zero {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) (n : ℕ) :
    vecPicardAdditiveSDE b x₀ w n 0 = x₀ := by ext i; cases n <;> simp

/-- Canonical pathwise solution trajectory of the vector additive-noise integral SDE, defined
coordinatewise as the limit of `vecPicardAdditiveSDE`. -/
@[expose] noncomputable def vecPathwiseAdditiveSDESolution {d : ℕ}
    (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) (i : Fin d) : ℝ :=
  limUnder atTop (fun n ↦ vecPicardAdditiveSDE b x₀ w n t i)

/-- Definitional function equality for `vecPathwiseAdditiveSDESolution`. -/
theorem vecPathwiseAdditiveSDESolution_def {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) :
    vecPathwiseAdditiveSDESolution b x₀ w =
      fun t i ↦ limUnder atTop (fun n ↦ vecPicardAdditiveSDE b x₀ w n t i) := rfl

/-- Pointwise evaluation of `vecPathwiseAdditiveSDESolution`. -/
theorem vecPathwiseAdditiveSDESolution_apply {d : ℕ} (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) (t : ℝ≥0) (i : Fin d) :
    vecPathwiseAdditiveSDESolution b x₀ w t i =
      limUnder atTop (fun n ↦ vecPicardAdditiveSDE b x₀ w n t i) := rfl

/-- The canonical pathwise solution starts at `x₀` when `t = 0`. -/
@[simp, grind =]
theorem vecPathwiseAdditiveSDESolution_apply_zero {d : ℕ}
    (b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (x₀ : Fin d → ℝ) (w : ℝ≥0 → Fin d → ℝ) :
    vecPathwiseAdditiveSDESolution b x₀ w 0 = x₀ := by
  ext i; simpa [vecPathwiseAdditiveSDESolution_apply] using
    (tendsto_const_nhds (x := x₀ i) (f := atTop (α := ℕ))).limUnder_eq

private lemma continuous_vecPicardAdditiveSDE {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B) (x₀ : Fin d → ℝ)
    {w : ℝ≥0 → Fin d → ℝ} (hw : Continuous w) :
    ∀ n : ℕ, Continuous (vecPicardAdditiveSDE b x₀ w n)
  | 0 => continuous_const
  | n + 1 => by
    have ih := continuous_vecPicardAdditiveSDE hb x₀ hw n
    refine continuous_pi fun i ↦ (continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c ↦ hb.intervalIntegrable_comp ih i a c)
        0).comp NNReal.continuous_coe)).add (((continuous_apply i).comp hw).sub continuous_const)

private lemma bielecki_vecPicard_step_bound {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B) (x₀ : Fin d → ℝ)
    {w : ℝ≥0 → Fin d → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      Real.exp (-((d : ℝ) * K + 1) * (t : ℝ)) *
          (∑ i : Fin d,
            |vecPicardAdditiveSDE b x₀ w (n + 1) t i - vecPicardAdditiveSDE b x₀ w n t i|) ≤
        M * (((d : ℝ) * K) / ((d : ℝ) * K + 1)) ^ n := by
  let lam : ℝ := (d : ℝ) * K + 1
  have hdK_nn : 0 ≤ (d : ℝ) * K := mul_nonneg (Nat.cast_nonneg d) hb.nonneg_K
  have hlam_pos : 0 < lam := by linarith
  let g₀ : ℝ≥0 → ℝ := fun t ↦ Real.exp (-lam * (t : ℝ)) *
    ∑ i : Fin d, |vecPicardAdditiveSDE b x₀ w 1 t i - vecPicardAdditiveSDE b x₀ w 0 t i|
  have hg₀_cont : Continuous g₀ :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_abs.comp
        (((continuous_apply i).comp (continuous_vecPicardAdditiveSDE hb x₀ hw 1)).sub
          ((continuous_apply i).comp (continuous_vecPicardAdditiveSDE hb x₀ hw 0))))
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity))
    hg₀_cont.continuousOn with ⟨s₀, -, hmax⟩
  refine ⟨g₀ s₀, mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    fun n ↦ ?_⟩
  induction n with
  | zero => intro t ht; simpa [g₀, lam] using hmax ht
  | succ n ih =>
    intro t ht
    have hc1 := continuous_vecPicardAdditiveSDE hb x₀ hw (n + 1)
    have hc0 := continuous_vecPicardAdditiveSDE hb x₀ hw n
    let Δn : ℝ≥0 → ℝ := fun s ↦
      ∑ j : Fin d, |vecPicardAdditiveSDE b x₀ w (n + 1) s j - vecPicardAdditiveSDE b x₀ w n s j|
    have hcoord (i : Fin d) :
        |vecPicardAdditiveSDE b x₀ w (n + 2) t i - vecPicardAdditiveSDE b x₀ w (n + 1) t i| ≤
          K * (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) *
            ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (lam * s) := by
      have hi1 := hb.intervalIntegrable_comp hc1 i 0 (t : ℝ)
      have hi0 := hb.intervalIntegrable_comp hc0 i 0 (t : ℝ)
      have h_sub : vecPicardAdditiveSDE b x₀ w (n + 2) t i -
          vecPicardAdditiveSDE b x₀ w (n + 1) t i =
          ∫ s in (0 : ℝ)..(t : ℝ), (b s (vecPicardAdditiveSDE b x₀ w (n + 1) s.toNNReal) i -
            b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i) := by
        have halg : vecPicardAdditiveSDE b x₀ w (n + 2) t i -
            vecPicardAdditiveSDE b x₀ w (n + 1) t i =
            (∫ s in (0 : ℝ)..(t : ℝ), b s (vecPicardAdditiveSDE b x₀ w (n + 1) s.toNNReal) i) -
              ∫ s in (0 : ℝ)..(t : ℝ), b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i := by
          rw [vecPicardAdditiveSDE_succ, vecPicardAdditiveSDE_succ]; ring
        rw [halg, ← intervalIntegral.integral_sub hi1 hi0]
      rw [h_sub]
      calc |∫ s in (0 : ℝ)..(t : ℝ), (b s (vecPicardAdditiveSDE b x₀ w (n + 1) s.toNNReal) i -
              b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i)|
          ≤ ∫ s in (0 : ℝ)..(t : ℝ), |b s (vecPicardAdditiveSDE b x₀ w (n + 1) s.toNNReal) i -
              b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i| :=
            intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), K * (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) *
              Real.exp (lam * s) := by
            refine intervalIntegral.integral_mono_on t.coe_nonneg (hi1.sub hi0).abs
              ((by fun_prop : Continuous fun s : ℝ ↦
                K * (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) * Real.exp (lam * s)).intervalIntegrable
                0 (t : ℝ)) fun s hs ↦ ?_
            have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
            have hstep := ih s.toNNReal ⟨by positivity,
              NNReal.coe_le_coe.mp (hs_coe.le.trans (hs.2.trans (NNReal.coe_le_coe.mpr ht.2)))⟩
            rw [hs_coe] at hstep; dsimp [lam] at hstep ⊢
            have hmul_exp := mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg (lam * s))
            have hexp_cancel : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
              rw [← Real.exp_add, show -lam * s + lam * s = 0 by ring, Real.exp_zero]
            have hΔ_le : Δn s.toNNReal ≤ (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) *
                Real.exp (lam * s) := by
              have hlhs : Real.exp (-lam * s) * Δn s.toNNReal * Real.exp (lam * s) =
                  Δn s.toNNReal := by
                calc Real.exp (-lam * s) * Δn s.toNNReal * Real.exp (lam * s)
                    = (Real.exp (-lam * s) * Real.exp (lam * s)) * Δn s.toNNReal := by ring
                  _ = Δn s.toNNReal := by rw [hexp_cancel, one_mul]
              dsimp [Δn, lam] at hlhs ⊢; linarith [hmul_exp, hlhs]
            exact (hb.lipschitz_le s _ _ i).trans (by
              simpa [Δn, mul_assoc] using mul_le_mul_of_nonneg_left hΔ_le hb.nonneg_K)
        _ = K * (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) *
              ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (lam * s) := intervalIntegral.integral_const_mul _ _
    have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (lam * s) =
        (Real.exp (lam * (t : ℝ)) - 1) / lam := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam_pos.ne', integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]; field_simp [hlam_pos.ne']
    have hsum_le : (∑ i : Fin d, |vecPicardAdditiveSDE b x₀ w (n + 2) t i -
          vecPicardAdditiveSDE b x₀ w (n + 1) t i|) ≤
        ((d : ℝ) * K) * (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) *
          ((Real.exp (lam * (t : ℝ)) - 1) / lam) := by
      calc ∑ i : Fin d, |vecPicardAdditiveSDE b x₀ w (n + 2) t i -
              vecPicardAdditiveSDE b x₀ w (n + 1) t i|
          ≤ ∑ _i : Fin d, K * (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) *
              ((Real.exp (lam * (t : ℝ)) - 1) / lam) :=
            Finset.sum_le_sum fun i _ ↦ by rw [← hexp_int]; exact hcoord i
        _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hmul_w := mul_le_mul_of_nonneg_left hsum_le (Real.exp_nonneg (-lam * (t : ℝ)))
    have hexp_prod : Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ)) = 1 := by
      rw [← Real.exp_add, show -lam * (t : ℝ) + lam * (t : ℝ) = 0 by ring, Real.exp_zero]
    have h_one_sub : Real.exp (-lam * (t : ℝ)) * (Real.exp (lam * (t : ℝ)) - 1) ≤ 1 := by
      have hexp_nn : 0 ≤ Real.exp (-lam * (t : ℝ)) := Real.exp_nonneg _
      nlinarith [hexp_prod, hexp_nn]
    have hcoeff_nn : 0 ≤ ((d : ℝ) * K) / lam * (g₀ s₀ * (((d : ℝ) * K) / lam) ^ n) := by
      positivity
    dsimp [lam] at hmul_w h_one_sub hcoeff_nn ⊢
    calc Real.exp (-((d : ℝ) * K + 1) * (t : ℝ)) * ∑ i : Fin d,
          |vecPicardAdditiveSDE b x₀ w (n + 2) t i - vecPicardAdditiveSDE b x₀ w (n + 1) t i|
        ≤ Real.exp (-((d : ℝ) * K + 1) * (t : ℝ)) *
            (((d : ℝ) * K) * (g₀ s₀ * (((d : ℝ) * K) / ((d : ℝ) * K + 1)) ^ n) *
              ((Real.exp (((d : ℝ) * K + 1) * (t : ℝ)) - 1) / ((d : ℝ) * K + 1))) := hmul_w
      _ = (((d : ℝ) * K) / ((d : ℝ) * K + 1) *
            (g₀ s₀ * (((d : ℝ) * K) / ((d : ℝ) * K + 1)) ^ n)) *
            (Real.exp (-((d : ℝ) * K + 1) * (t : ℝ)) *
              (Real.exp (((d : ℝ) * K + 1) * (t : ℝ)) - 1)) := by field_simp [hlam_pos.ne']
      _ ≤ (((d : ℝ) * K) / ((d : ℝ) * K + 1) *
            (g₀ s₀ * (((d : ℝ) * K) / ((d : ℝ) * K + 1)) ^ n)) * 1 :=
          mul_le_mul_of_nonneg_left h_one_sub hcoeff_nn
      _ = g₀ s₀ * (((d : ℝ) * K) / ((d : ℝ) * K + 1)) ^ (n + 1) := by rw [pow_succ]; ring

private lemma tendstoUniformlyOn_vecPicardAdditiveSDE {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B) (x₀ : Fin d → ℝ)
    {w : ℝ≥0 → Fin d → ℝ} (hw : Continuous w) (T : ℝ≥0) (i : Fin d) :
    TendstoUniformlyOn (fun n t ↦ vecPicardAdditiveSDE b x₀ w n t i)
      (fun t ↦ vecPathwiseAdditiveSDESolution b x₀ w t i) atTop (Icc (0 : ℝ≥0) T) := by
  rcases bielecki_vecPicard_step_bound hb x₀ hw T with ⟨M, _hM, hstep⟩
  let lam : ℝ := (d : ℝ) * K + 1
  have hdK_nn : 0 ≤ (d : ℝ) * K := mul_nonneg (Nat.cast_nonneg d) hb.nonneg_K
  let r : ℝ := ((d : ℝ) * K) / lam
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by dsimp [lam]; linarith)).mpr (by dsimp [lam]; linarith)
  let C : ℝ := Real.exp (lam * (T : ℝ)) * M
  have hdist_step : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (vecPicardAdditiveSDE b x₀ w n t i) (vecPicardAdditiveSDE b x₀ w (n + 1) t i) ≤
        C * r ^ n := fun n t ht ↦ by
    have hcoord_le :
        |vecPicardAdditiveSDE b x₀ w (n + 1) t i - vecPicardAdditiveSDE b x₀ w n t i| ≤
        ∑ j : Fin d,
          |vecPicardAdditiveSDE b x₀ w (n + 1) t j - vecPicardAdditiveSDE b x₀ w n t j| :=
      Finset.single_le_sum (f := fun j : Fin d ↦
        |vecPicardAdditiveSDE b x₀ w (n + 1) t j - vecPicardAdditiveSDE b x₀ w n t j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hcoord_le
      (Real.exp_nonneg (-lam * (t : ℝ)))).trans (hstep n t ht)) (Real.exp_nonneg (lam * (T : ℝ)))
    have hexp_ge : 1 ≤ Real.exp (lam * (T : ℝ)) * Real.exp (-lam * (t : ℝ)) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2; dsimp [lam]; nlinarith
    rw [Real.dist_eq, abs_sub_comm]
    calc |vecPicardAdditiveSDE b x₀ w (n + 1) t i - vecPicardAdditiveSDE b x₀ w n t i|
        ≤ (Real.exp (lam * (T : ℝ)) * Real.exp (-lam * (t : ℝ))) *
            |vecPicardAdditiveSDE b x₀ w (n + 1) t i - vecPicardAdditiveSDE b x₀ w n t i| :=
          le_mul_of_one_le_left (abs_nonneg _) hexp_ge
      _ = Real.exp (lam * (T : ℝ)) * (Real.exp (-lam * (t : ℝ)) *
            |vecPicardAdditiveSDE b x₀ w (n + 1) t i - vecPicardAdditiveSDE b x₀ w n t i|) := by
          ring
      _ ≤ Real.exp (lam * (T : ℝ)) * (M * r ^ n) := h1
      _ = C * r ^ n := by ring
  have hpt : ∀ t ∈ Icc (0 : ℝ≥0) T, Tendsto (fun n ↦ vecPicardAdditiveSDE b x₀ w n t i) atTop
      (𝓝 (vecPathwiseAdditiveSDESolution b x₀ w t i)) := fun t ht ↦
    (cauchySeq_of_le_geometric r C hr_lt (fun n ↦ hdist_step n t ht)).tendsto_limUnder
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ C * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C).div_const (1 - r)
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto r C hr_lt
    (fun k ↦ hdist_step k t ht) (hpt t ht) n).trans_lt hn

/-- Global pathwise existence: under a `(K, B)`-uniform drift `b`, initial state `x₀`, and
continuous driver `w`, `vecPathwiseAdditiveSDESolution b x₀ w` solves the pathwise vector
additive-noise integral SDE on `ℝ≥0`. -/
theorem solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B) (x₀ : Fin d → ℝ)
    {w : ℝ≥0 → Fin d → ℝ} (hw : Continuous w) :
    SolvesPathwiseVecAdditiveSDE b x₀ w (vecPathwiseAdditiveSDESolution b x₀ w) := by
  have hdK_nn : 0 ≤ (d : ℝ) * K := mul_nonneg (Nat.cast_nonneg d) hb.nonneg_K
  have hX_cont : Continuous (vecPathwiseAdditiveSDESolution b x₀ w) := continuous_pi fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦
      ((tendstoUniformlyOn_vecPicardAdditiveSDE hb x₀ hw (t + 1) i).continuousOn
        (Frequently.of_forall fun n ↦ ((continuous_apply i).comp
          (continuous_vecPicardAdditiveSDE hb x₀ hw n)).continuousOn)).continuousAt
        (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨by positivity, hs.le⟩)
  refine ⟨hX_cont, fun t i ↦ ⟨hb.intervalIntegrable_comp hX_cont i 0 (t : ℝ), ?_⟩⟩
  have hpt_t := (tendstoUniformlyOn_vecPicardAdditiveSDE hb x₀ hw t i).tendsto_at
    ⟨by positivity, le_rfl⟩
  have hint_conv : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), b s (vecPathwiseAdditiveSDESolution b x₀ w s.toNNReal) i)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpos : 0 < ((d : ℝ) * K + 1) * ((t : ℝ) + 1) := by positivity
    let δ : ℝ := ε / (((d : ℝ) * K + 1) * ((t : ℝ) + 1))
    have hall : ∀ᶠ n in atTop, ∀ j : Fin d, ∀ s ∈ Icc (0 : ℝ≥0) t,
        dist (vecPicardAdditiveSDE b x₀ w n s j)
          (vecPathwiseAdditiveSDESolution b x₀ w s j) < δ :=
      eventually_all.mpr fun j ↦ by
        simpa [dist_comm] using (Metric.tendstoUniformlyOn_iff.mp
          (tendstoUniformlyOn_vecPicardAdditiveSDE hb x₀ hw t j)) δ (div_pos hε hpos)
    filter_upwards [hall] with n hn
    have hi_n := hb.intervalIntegrable_comp (continuous_vecPicardAdditiveSDE hb x₀ hw n) i 0 (t : ℝ)
    have hi_X := hb.intervalIntegrable_comp hX_cont i 0 (t : ℝ)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_n hi_X]
    have hnorm_le : ‖∫ s in (0 : ℝ)..(t : ℝ),
          (b s (vecPicardAdditiveSDE b x₀ w n s.toNNReal) i -
            b s (vecPathwiseAdditiveSDESolution b x₀ w s.toNNReal) i)‖ ≤
          ((d : ℝ) * K) * δ * |(t : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le t.coe_nonneg] at hs
      have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
        ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      have hsum_le : (∑ j : Fin d, |vecPicardAdditiveSDE b x₀ w n s.toNNReal j -
            vecPathwiseAdditiveSDESolution b x₀ w s.toNNReal j|) ≤ (d : ℝ) * δ :=
        (Finset.sum_le_sum fun j _ ↦ (hn j s.toNNReal hs_mem).le).trans_eq
          (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      rw [Real.norm_eq_abs]
      exact (hb.lipschitz_le s _ _ i).trans <|
        (mul_le_mul_of_nonneg_left hsum_le hb.nonneg_K).trans_eq (by ring)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hnorm_le
    have hnum : ((d : ℝ) * K) * (t : ℝ) < ((d : ℝ) * K + 1) * ((t : ℝ) + 1) := by
      nlinarith [t.coe_nonneg]
    have hstrict : ((d : ℝ) * K) * δ * (t : ℝ) < ε := by
      calc ((d : ℝ) * K) * δ * (t : ℝ)
          = ε * ((((d : ℝ) * K) * (t : ℝ)) / (((d : ℝ) * K + 1) * ((t : ℝ) + 1))) := by
            dsimp [δ]; ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hnum) hε
        _ = ε := mul_one ε
    exact hnorm_le.trans_lt hstrict
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hpt_t)
    ((tendsto_const_nhds.add hint_conv).add tendsto_const_nhds)

/-- Any solution of the pathwise vector additive-noise integral SDE with `(K, B)`-uniform drift
and continuous driver `w` coincides with `vecPathwiseAdditiveSDESolution b x₀ w`. -/
theorem eq_vecPathwiseAdditiveSDESolution_of_solvesPathwiseVecAdditiveSDE {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B)
    {x₀ : Fin d → ℝ} {w X : ℝ≥0 → Fin d → ℝ} (hw : Continuous w)
    (hX : SolvesPathwiseVecAdditiveSDE b x₀ w X) :
    X = vecPathwiseAdditiveSDESolution b x₀ w :=
  hX.unique hb (solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution hb x₀ hw)

/-- Global pathwise existence and uniqueness for the time-dependent vector additive-noise
integral SDE under a `(K, B)`-uniform drift and continuous driving trajectory `w`. -/
theorem existsUnique_solvesPathwiseVecAdditiveSDE {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B) (x₀ : Fin d → ℝ)
    {w : ℝ≥0 → Fin d → ℝ} (hw : Continuous w) :
    ∃! X : ℝ≥0 → Fin d → ℝ, SolvesPathwiseVecAdditiveSDE b x₀ w X :=
  ⟨vecPathwiseAdditiveSDESolution b x₀ w,
    solvesPathwiseVecAdditiveSDE_vecPathwiseAdditiveSDESolution hb x₀ hw,
    fun _ hX ↦ eq_vecPathwiseAdditiveSDESolution_of_solvesPathwiseVecAdditiveSDE hb hw hX⟩

end WellPosedness

/-! ### 4. Filtration adaptedness of time integrals and Picard solutions -/

section Adaptedness

/-- Bochner interval-integral measurability helper: if `f : ℝ → (Fin d → ℝ) → ℝ` is jointly
measurable and `x : ℝ≥0 → Ω → Fin d → ℝ` has continuous sample paths and is `ℱ t`-measurable at
all times `s ≤ t`, then `ω ↦ ∫ s in 0..t, f s (x s.toNNReal ω)` is `ℱ t`-measurable. -/
theorem measurable_intervalIntegral_of_adapted_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ}
    {f : ℝ → (Fin d → ℝ) → ℝ} (hf : Measurable (Function.uncurry f))
    {x : ℝ≥0 → Ω → Fin d → ℝ}
    (hx_cont : ∀ ω, Continuous (fun s ↦ x s ω))
    (t : ℝ≥0)
    (hx_adap : ∀ s ≤ t, ∀ i : Fin d, Measurable[ℱ t] (fun ω ↦ x s ω i)) :
    Measurable[ℱ t] (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s (x s.toNNReal ω)) := by
  let : MeasurableSpace Ω := ℱ t
  let ℱ' : Filtration ℝ≥0 mΩ :=
    { seq := fun _ ↦ ℱ t, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ ℱ.le t }
  have hcoord_prog (i : Fin d) : IsStronglyProgressive ℱ' (fun s ω ↦ x (min s t) ω i) :=
    StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      (fun s ↦ (hx_adap (min s t) (min_le_right s t) i).stronglyMeasurable)
      fun ω ↦ (((continuous_apply i).comp (hx_cont ω)).comp
        (continuous_id.min continuous_const)).isRightContinuous
  have hcoord_meas (i : Fin d) : Measurable[MeasurableSpace.prod inferInstance (ℱ t)]
      (fun p : ℝ × Ω ↦ x (min p.1.toNNReal t) p.2 i) := by
    have hm1 : Measurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun q : Iic t × Ω ↦ x (q.1 : ℝ≥0) q.2 i) := by
      convert (hcoord_prog i t).measurable using 2 with q; congr 2
      have hle : (q.1 : ℝ≥0) ≤ t := q.1.2
      exact (min_eq_left hle).symm
    exact hm1.comp
      ((((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
        (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)
  have hcomp_meas : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
      (fun p : ℝ × Ω ↦ f p.1 (fun i : Fin d ↦ x (min p.1.toNNReal t) p.2 i)) :=
    (hf.comp (measurable_fst.prodMk (measurable_pi_iff.mpr hcoord_meas))).stronglyMeasurable
  convert (hcomp_meas.integral_prod_left'
    (μ := volume.restrict (Ioc 0 (t : ℝ)))).measurable using 1
  ext ω; rw [intervalIntegral.integral_of_le t.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hst : s.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hs.2
  rw [show (fun i : Fin d ↦ x (min s.toNNReal t) ω i) = x s.toNNReal ω by
    ext i; rw [min_eq_left hst]]

private lemma adapted_vecPicardAdditiveSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B)
    (hb_int : ∀ (t : ℝ≥0) (x : ℝ≥0 → Ω → Fin d → ℝ), (∀ ω, Continuous (fun s ↦ x s ω)) →
      (∀ s ≤ t, ∀ i : Fin d, Measurable[ℱ t] (fun ω ↦ x s ω i)) →
      ∀ i : Fin d, Measurable[ℱ t] (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), b s (x s.toNNReal ω) i))
    (x₀ : Fin d → ℝ) {W : ℝ≥0 → Ω → Fin d → ℝ}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin d), Measurable[ℱ t] (fun ω ↦ W t ω i)) :
    ∀ (n : ℕ) (t : ℝ≥0) (i : Fin d),
      Measurable[ℱ t] (fun ω ↦ vecPicardAdditiveSDE b x₀ (fun s ↦ W s ω) n t i)
  | 0, _, _ => measurable_const
  | n + 1, t, i => by
    have ih := adapted_vecPicardAdditiveSDE hb hb_int x₀ hW_cont hW_adap n
    have hint := hb_int t (fun s ω ↦ vecPicardAdditiveSDE b x₀ (fun r ↦ W r ω) n s)
      (fun ω ↦ continuous_vecPicardAdditiveSDE hb x₀ (hW_cont ω) n)
      (fun s hst j ↦ (ih s j).mono (ℱ.mono hst) le_rfl) i
    exact (measurable_const.add hint).add
      ((hW_adap t i).sub ((hW_adap 0 i).mono (ℱ.mono bot_le) le_rfl))

/-- Filtration adaptedness of `vecPathwiseAdditiveSDESolution`: if `W` is continuous and
`(ℱ_t)`-adapted and `b` is `(K, B)`-uniform preserving `ℱ t`-measurability under `0..t` Bochner
integration, then `ω ↦ vecPathwiseAdditiveSDESolution b x₀ (W · ω) t i` is `ℱ t`-measurable. -/
theorem adapted_vecPathwiseAdditiveSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {b : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {K B : ℝ}
    (hb : IsUniformVectorDrift b K B)
    (hb_int : ∀ (t : ℝ≥0) (x : ℝ≥0 → Ω → Fin d → ℝ), (∀ ω, Continuous (fun s ↦ x s ω)) →
      (∀ s ≤ t, ∀ i : Fin d, Measurable[ℱ t] (fun ω ↦ x s ω i)) →
      ∀ i : Fin d, Measurable[ℱ t] (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), b s (x s.toNNReal ω) i))
    (x₀ : Fin d → ℝ) {W : ℝ≥0 → Ω → Fin d → ℝ}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_adap : ∀ (t : ℝ≥0) (i : Fin d), Measurable[ℱ t] (fun ω ↦ W t ω i))
    (t : ℝ≥0) (i : Fin d) :
    Measurable[ℱ t] (fun ω ↦ vecPathwiseAdditiveSDESolution b x₀ (fun s ↦ W s ω) t i) := by
  let : MeasurableSpace Ω := ℱ t
  exact measurable_of_tendsto_metrizable
    (fun n ↦ adapted_vecPicardAdditiveSDE hb hb_int x₀ hW_cont hW_adap n t i)
    (tendsto_pi_nhds.mpr fun ω ↦
      (tendstoUniformlyOn_vecPicardAdditiveSDE hb x₀ (hW_cont ω) t i).tendsto_at
        ⟨by positivity, le_rfl⟩)

end Adaptedness

/-! ### 5. Itô exponential bridge on `MultiWienerSpace κ` -/

section ItoExponentialBridge

/-- Equality between the `TauCeti.nnvolume` set integral on `Ioc 0 t` and the real interval
integral on `0..t` for any function `f : ℝ≥0 → ℝ`. -/
theorem integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, f s ∂nnvolume) = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc 0 (t : ℝ) = Ioc 0 t := by
    ext s
    simp
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici 0 := fun _ hs ↦ hs.1.le
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    ← Measure.restrict_restrict_of_subset hsub, ← map_coe_nnvolume]
  change (∫ s in Ioc 0 t, f s ∂nnvolume) =
    ∫ x in Ioc 0 (t : ℝ), f x.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ))
  rw [he.setIntegral_map, hpre]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp

private lemma locallyBrownianIntegrable_of_ae_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ)
    (hσ_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |σ s ω| ≤ C) :
    LocallyBrownianIntegrable ℱ P σ := by
  refine locallyBrownianIntegrable_iff_nat.mpr ⟨hσ_pred, fun n ↦ ?_⟩
  filter_upwards [hσ_bdd] with ω hbdd
  obtain ⟨C, hC⟩ := hbdd (n : ℝ≥0)
  rw [← NNReal.coe_natCast n, NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hfin : Fact (nnvolume (Ioc 0 (n : ℝ≥0)) < ⊤) := ⟨by simp⟩
  refine (memLp_const (max C 0)).mono
    (((hσ_pred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
  exact (hC s hs).trans (le_max_left C 0)

/-- **Itô exponential bridge on `MultiWienerSpace κ` (indistinguishability form)**: if `V` is a
continuous, strongly predictable additive-noise process driven by coordinate Brownian motion
`k : κ` with strongly predictable, a.s. locally bounded drift `μ` and volatility `σ` satisfying
`V t ω = v₀ + ∫ s in 0..t, μ s.toNNReal ω + multiWienerLocalItoIntegral (fun j s ω' ↦ if j = k
then σ s ω' else 0) t ω` up to `multiWienerMeasure κ`-indistinguishability, then `exp V` is an
`IsMultiLocalItoProcess` starting at `exp v₀` with Itô drift `exp V * (μ + σ ^ 2 / 2)` and
diffusion `j ↦ if j = k then exp V * σ else 0`. -/
theorem isMultiLocalItoProcess_exp_of_additive_indist {κ : Type*} [Fintype κ]
    {V μ σ : ℝ≥0 → MultiWienerSpace κ → ℝ} {v₀ : ℝ} {k : κ}
    (hV_cont : ∀ ω, Continuous (fun t ↦ V t ω))
    (hV_pred : IsStronglyPredictable (multiWienerFiltration κ) V)
    (hμ_pred : IsStronglyPredictable (multiWienerFiltration κ) μ)
    (hμ_bdd : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |μ s ω| ≤ C)
    (hσ_pred : IsStronglyPredictable (multiWienerFiltration κ) σ)
    (hσ_bdd : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |σ s ω| ≤ C)
    (hV_eq : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      V t ω = v₀ + (∫ s in (0 : ℝ)..(t : ℝ), μ s.toNNReal ω) +
        multiWienerLocalItoIntegral
          (fun j s ω' ↦ by classical exact if j = k then σ s ω' else 0) t ω) :
    IsMultiLocalItoProcess (fun t ω ↦ Real.exp (V t ω)) (fun _ ↦ Real.exp v₀)
      (fun t ω ↦ Real.exp (V t ω) * (μ t ω + (σ t ω) ^ 2 / 2))
      (fun j t ω ↦ by classical exact if j = k then Real.exp (V t ω) * σ t ω else 0) := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let b_diff : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun j t ω ↦ if j = k then σ t ω else 0
  have hb_loc (j : κ) : LocallyBrownianIntegrable ℱ P (b_diff j) := by
    by_cases hjk : j = k
    · subst hjk; simpa [b_diff] using locallyBrownianIntegrable_of_ae_bdd hσ_pred hσ_bdd
    · simpa [b_diff, hjk] using
        (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hμ_bdd] with ω hbdd T; obtain ⟨C, hC⟩ := hbdd T
    refine (integrableOn_const (C := max C 0) (hs := by simp) (hC := ENNReal.coe_ne_top)).mono'
      (((hμ_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        by rw [Real.norm_eq_abs]; exact (hC s hs).trans (le_max_left C 0))
  have hV : IsMultiLocalItoProcess V (fun _ ↦ v₀) μ b_diff := by
    refine ⟨hV_pred, .of_forall hV_cont, hμ_pred, hμ_int, hb_loc, ?_⟩
    filter_upwards [hV_eq] with ω hω t
    rw [integral_Ioc_nnvolume_eq_intervalIntegral (fun s ↦ μ s ω) t]; exact hω t
  have hcomp := hV.comp_contDiff (Real.contDiff_exp.of_le le_top)
  have ha_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ Real.exp (V t ω) * (μ t ω + (σ t ω) ^ 2 / 2)) := by
    have hσ2 : IsStronglyPredictable ℱ (fun t ω ↦ (σ t ω) ^ 2) := by
      simpa only [sq] using hσ_pred.mul hσ_pred
    rw [show (fun t ω ↦ Real.exp (V t ω) * (μ t ω + (σ t ω) ^ 2 / 2)) =
        fun t ω ↦ Real.exp (V t ω) * (μ t ω + (1 / 2 : ℝ) * (σ t ω) ^ 2) by ext; ring]
    exact hcomp.isStronglyPredictable_X.mul (hμ_pred.add (hσ2.const_mul (1 / 2 : ℝ)))
  have hb'_pred (j : κ) : IsStronglyPredictable ℱ
      (fun t ω ↦ if j = k then Real.exp (V t ω) * σ t ω else 0) := by
    by_cases hjk : j = k
    · subst hjk; simpa using hcomp.isStronglyPredictable_X.mul hσ_pred
    · have heq : (fun t ω ↦ if j = k then Real.exp (V t ω) * σ t ω else 0) = fun _ _ ↦ 0 :=
        funext₂ fun _ _ ↦ ite_eq_right hjk
      rw [heq]; exact stronglyMeasurable_const
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X ha_pred hb'_pred
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ ?_)
    (fun j _ ↦ .of_forall fun ω ↦ .of_forall fun s ↦ ?_)
  · have hsum : (∑ j : κ, (b_diff j s ω) ^ 2) = (σ s ω) ^ 2 := by
      dsimp [b_diff]; rw [Finset.sum_eq_single k (fun j _ hne ↦ by simp [hne])
        (fun hm ↦ absurd (Finset.mem_univ k) hm)]; simp
    rw [Real.deriv_exp, Real.deriv_exp, hsum]; ring
  · dsimp [b_diff]; by_cases hjk : j = k <;> simp [hjk, Real.deriv_exp]

/-- **Itô exponential bridge on `MultiWienerSpace κ` (pointwise form)**: if `V` satisfies the
additive-noise integral equation with volatility `σ` in coordinate `k` for every `(t, ω)`,
then `exp V` is an `IsMultiLocalItoProcess` starting at `exp v₀` with Itô drift
`exp V * (μ + σ ^ 2 / 2)` and diffusion `j ↦ if j = k then exp V * σ else 0`. -/
theorem isMultiLocalItoProcess_exp_of_additive {κ : Type*} [Fintype κ]
    {V μ σ : ℝ≥0 → MultiWienerSpace κ → ℝ} {v₀ : ℝ} {k : κ}
    (hV_cont : ∀ ω, Continuous (fun t ↦ V t ω))
    (hV_pred : IsStronglyPredictable (multiWienerFiltration κ) V)
    (hμ_pred : IsStronglyPredictable (multiWienerFiltration κ) μ)
    (hμ_bdd : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |μ s ω| ≤ C)
    (hσ_pred : IsStronglyPredictable (multiWienerFiltration κ) σ)
    (hσ_bdd : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |σ s ω| ≤ C)
    (hV_eq : ∀ (t : ℝ≥0) (ω : MultiWienerSpace κ),
      V t ω = v₀ + (∫ s in (0 : ℝ)..(t : ℝ), μ s.toNNReal ω) +
        multiWienerLocalItoIntegral
          (fun j s ω' ↦ by classical exact if j = k then σ s ω' else 0) t ω) :
    IsMultiLocalItoProcess (fun t ω ↦ Real.exp (V t ω)) (fun _ ↦ Real.exp v₀)
      (fun t ω ↦ Real.exp (V t ω) * (μ t ω + (σ t ω) ^ 2 / 2))
      (fun j t ω ↦ by classical exact if j = k then Real.exp (V t ω) * σ t ω else 0) :=
  isMultiLocalItoProcess_exp_of_additive_indist hV_cont hV_pred hμ_pred hμ_bdd hσ_pred hσ_bdd
    (.of_forall fun ω t ↦ hV_eq t ω)

/-- Constant-volatility specialization of `isMultiLocalItoProcess_exp_of_additive`: if
`V t ω = v₀ + ∫ s in 0..t, μ s.toNNReal ω + c * multiWienerCoord k t ω`, then `exp V` is an
`IsMultiLocalItoProcess` with drift `exp V * (μ + c ^ 2 / 2)` and diffusion
`j ↦ if j = k then exp V * c else 0`. -/
theorem isMultiLocalItoProcess_exp_of_const_additive {κ : Type*} [Fintype κ]
    {V μ : ℝ≥0 → MultiWienerSpace κ → ℝ} {v₀ c : ℝ} {k : κ}
    (hV_cont : ∀ ω, Continuous (fun t ↦ V t ω))
    (hV_pred : IsStronglyPredictable (multiWienerFiltration κ) V)
    (hμ_pred : IsStronglyPredictable (multiWienerFiltration κ) μ)
    (hμ_bdd : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |μ s ω| ≤ C)
    (hV_eq : ∀ (t : ℝ≥0) (ω : MultiWienerSpace κ),
      V t ω = v₀ + (∫ s in (0 : ℝ)..(t : ℝ), μ s.toNNReal ω) + c * multiWienerCoord k t ω) :
    IsMultiLocalItoProcess (fun t ω ↦ Real.exp (V t ω)) (fun _ ↦ Real.exp v₀)
      (fun t ω ↦ Real.exp (V t ω) * (μ t ω + c ^ 2 / 2))
      (fun j t ω ↦ by classical exact if j = k then Real.exp (V t ω) * c else 0) := by
  classical
  have hW_ito : IsMultiLocalItoProcess (fun t ω ↦ c * multiWienerCoord k t ω) (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun j _ _ ↦ if j = k then c else 0) := by
    simpa [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using
      (IsMultiLocalItoProcess.of_multiWienerCoord (κ := κ) k).smul c
  have hW_rep : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, c * multiWienerCoord k t ω =
      multiWienerLocalItoIntegral (fun j _ _ ↦ if j = k then c else 0) t ω := by
    filter_upwards [hW_ito.eq_indist] with ω hω t; simpa using hω t
  exact isMultiLocalItoProcess_exp_of_additive_indist (σ := fun _ _ ↦ c) hV_cont hV_pred hμ_pred
    hμ_bdd stronglyMeasurable_const (.of_forall fun _ T ↦ ⟨|c|, fun _ _ ↦ le_rfl⟩)
    (hW_rep.mono fun ω hω t ↦ by rw [hV_eq t ω, hω t])

end ItoExponentialBridge

/-! ### 6. General-space vector Itô SDE bridge and uniqueness -/

section GeneralVecItoSDE

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma measurable_fst_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : Measurable[ℱ.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact measurable_of_Ioi fun t ↦ by
    rw [show (Prod.fst ⁻¹' Ioi t : Set (ℝ≥0 × Ω)) = Ioi t ×ˢ Set.univ by ext; simp]
    exact measurableSet_predictable_Ioi_prod (i := t) MeasurableSet.univ

private lemma isStronglyPredictable_Iic_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω ↦ (Iic T).indicator (fun _ ↦ f s ω) s) := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hS : MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
    rw [show (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) = (Ioi T ×ˢ (Set.univ : Set Ω))ᶜ by
      ext ⟨s, _⟩; simp]
    exact (measurableSet_predictable_Ioi_prod MeasurableSet.univ).compl
  have hfn : Function.uncurry (fun s ω ↦ (Iic T).indicator (fun _ ↦ f s ω) s) =
      ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry f) := by
    ext ⟨s, ω⟩; by_cases hs : s ∈ Iic T <;> simp [Function.uncurry, hs]
  change StronglyMeasurable[ℱ.predictable] _; rw [hfn]; exact hf.indicator hS

private lemma locallyBrownianIntegrable_ite_sigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {σ_fn : ℝ → Fin d → ℝ}
    (hσ_meas : ∀ i : Fin d, Measurable (fun t : ℝ ↦ σ_fn t i))
    (hσ_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T, ∀ i : Fin d, |σ_fn (s : ℝ) i| ≤ C) (i j : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s _ ↦ by classical exact if j = i then σ_fn (s : ℝ) i else 0) := by
  classical
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    have hp : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ σ_fn (s : ℝ) j) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((hσ_meas j).comp
        (NNReal.continuous_coe.measurable.comp (measurable_fst_predictable ℱ))).stronglyMeasurable
    exact locallyBrownianIntegrable_of_ae_bdd hp
      (.of_forall fun _ T ↦ let ⟨C, hC⟩ := hσ_bdd T; ⟨C, fun s hs ↦ hC s hs.2 j⟩)
  · simpa only [hji, ↓reduceIte] using
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const

private lemma locallyBrownianIntegrable_diff_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {σ_fn : ℝ → Fin d → ℝ}
    (hσ_meas : ∀ i : Fin d, Measurable (fun t : ℝ ↦ σ_fn t i))
    (hσ_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T, ∀ i : Fin d, |σ_fn (s : ℝ) i| ≤ C)
    {diff : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hdiff : ∀ s x i j, diff s x i j = by classical exact if j = i then σ_fn s i * x i else 0)
    {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX_pred : ∀ i : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (i j : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ diff (s : ℝ) (X s ω) i j) := by
  classical
  rw [show (fun (s : ℝ≥0) ω ↦ diff (s : ℝ) (X s ω) i j) =
      fun (s : ℝ≥0) ω ↦ if j = i then σ_fn (s : ℝ) i * X s ω i else 0 from
    funext₂ fun (s : ℝ≥0) ω ↦ hdiff (s : ℝ) (X s ω) i j]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    have hp : IsStronglyPredictable ℱ (fun (s : ℝ≥0) ω ↦ σ_fn (s : ℝ) j * X s ω j) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (((hσ_meas j).comp (NNReal.continuous_coe.measurable.comp
        (measurable_fst_predictable ℱ))).stronglyMeasurable).mul (hX_pred j)
    refine locallyBrownianIntegrable_of_ae_bdd hp (hX_cont.mono fun ω hcω T ↦ ?_)
    obtain ⟨C₁, hC₁⟩ := hσ_bdd T
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_apply j).comp hcω).continuousOn
    refine ⟨max C₁ 0 * max C₂ 0, fun s hs ↦ ?_⟩
    have hC2' : |X s ω j| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ s ⟨hs.1.le, hs.2⟩
    rw [abs_mul]; exact mul_le_mul ((hC₁ s hs.2 j).trans (le_max_left C₁ 0))
      (hC2'.trans (le_max_left C₂ 0)) (abs_nonneg _) (le_max_right C₁ 0)
  · simpa only [hji, ↓reduceIte] using
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const

/-- Strong solution on an arbitrary filtered probability space `(Ω, ℱ, P)` equipped with `d`
mutually independent filtered Brownian motions `hW : IsFilteredIndepPreBrownian ℱ W P`. -/
structure SolvesVecItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : Fin d → ℝ)
    (drift : ℝ → (Fin d → ℝ) → Fin d → ℝ) (diff : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  isStronglyPredictable_X : ∀ i : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i)
  ae_continuous_X : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  ae_integrableOn_drift : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    IntegrableOn (fun (s : ℝ≥0) ↦ drift (s : ℝ) (X s ω) i) (Ioc 0 T) nnvolume
  locallyBrownianIntegrable_diff : ∀ i j : Fin d,
    LocallyBrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ diff (s : ℝ) (X s ω) i j)
  eq_indist : ∀ i : Fin d, (fun t ω ↦ X t ω i) ≡ᵐ[P] fun t ω ↦
    x₀ i + (∫ (s : ℝ≥0) in Ioc 0 t, drift (s : ℝ) (X s ω) i ∂nnvolume) +
      multiLocalItoIntegral hW (fun j (s : ℝ≥0) ω' ↦ diff (s : ℝ) (X s ω') i j) t ω

/-- Logical characterization of `SolvesVecItoSDE`. -/
theorem solvesVecItoSDE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {x₀ : Fin d → ℝ}
    {drift : ℝ → (Fin d → ℝ) → Fin d → ℝ} {diff : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {X : ℝ≥0 → Ω → Fin d → ℝ} :
    SolvesVecItoSDE hW x₀ drift diff X ↔
      (∀ i : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ i : Fin d, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun (s : ℝ≥0) ↦ drift (s : ℝ) (X s ω) i) (Ioc 0 T) nnvolume) ∧
      (∀ i j : Fin d,
        LocallyBrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ diff (s : ℝ) (X s ω) i j)) ∧
      (∀ i : Fin d, (fun t ω ↦ X t ω i) ≡ᵐ[P] fun t ω ↦
        x₀ i + (∫ (s : ℝ≥0) in Ioc 0 t, drift (s : ℝ) (X s ω) i ∂nnvolume) +
          multiLocalItoIntegral hW (fun j (s : ℝ≥0) ω' ↦ diff (s : ℝ) (X s ω') i j) t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Equivalence between `SolvesVecItoSDE` on `MultiWienerSpace (Fin d)` and coordinatewise
`IsMultiLocalItoProcess` membership for jointly measurable drifts. -/
theorem solvesVecItoSDE_multiWiener_iff {d : ℕ} {x₀ : Fin d → ℝ}
    {drift : ℝ → (Fin d → ℝ) → Fin d → ℝ} {diff : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin d) → Fin d → ℝ}
    (hdrift : Measurable (Function.uncurry drift)) :
    SolvesVecItoSDE (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin d)) x₀ drift diff X ↔
      ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun _ ↦ x₀ i)
        (fun (t : ℝ≥0) ω ↦ drift (t : ℝ) (X t ω) i)
        (fun j (t : ℝ≥0) ω ↦ diff (t : ℝ) (X t ω) i j) := by
  refine ⟨fun h i ↦ ⟨h.1 i, h.2.mono fun _ hc ↦ (continuous_apply i).comp hc, ?_, h.3 i, h.4 i,
    ?_⟩, fun h ↦ ⟨fun i ↦ (h i).isStronglyPredictable_X,
    (ae_all_iff.mpr fun i ↦ (h i).ae_continuous_X).mono fun _ ↦ continuous_pi,
    fun i ↦ (h i).ae_integrableOn_drift,
    fun i j ↦ (h i).locallyBrownianIntegrable_diff j, fun i ↦ ?_⟩⟩
  · let _ : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin d)) :=
      (multiWienerFiltration (Fin d)).predictable
    have hm : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin d) ↦ ((p.1 : ℝ), X p.1 p.2)) :=
      (NNReal.continuous_coe.measurable.comp
        (measurable_fst_predictable (multiWienerFiltration (Fin d)))).prodMk
        (measurable_pi_iff.mpr fun j ↦ (h.1 j).measurable)
    exact (((continuous_apply i).measurable.comp hdrift).comp hm).stronglyMeasurable
  · filter_upwards [h.5 i] with ω hω t
    simpa only [multiLocalItoIntegral_apply, multiWienerLocalItoIntegral_apply] using hω t
  · filter_upwards [(h i).eq_indist] with ω hω t
    simpa only [multiLocalItoIntegral_apply, multiWienerLocalItoIntegral_apply] using hω t

/-- **General-space forward Itô exponential bridge**: on any filtered probability space with
independent continuous filtered Brownian motions `hW`, exponentiating a strongly predictable a.s.
continuous log-space additive-noise solution yields a `SolvesVecItoSDE` solution. -/
theorem solvesVecItoSDE_exp_of_additive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {u₀ : Fin d → ℝ} (hu₀ : ∀ i : Fin d, 0 < u₀ i) {V : ℝ≥0 → Ω → Fin d → ℝ}
    {b_log drift : ℝ → (Fin d → ℝ) → Fin d → ℝ} {σ_fn : ℝ → Fin d → ℝ}
    {diff : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hV_pred : ∀ i : Fin d, IsStronglyPredictable ℱ (fun t ω ↦ V t ω i))
    (hV_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (hb_int : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun (s : ℝ≥0) ↦ b_log (s : ℝ) (V s ω) i) (Ioc 0 T) nnvolume)
    (hσ_meas : ∀ i : Fin d, Measurable (fun t : ℝ ↦ σ_fn t i))
    (hσ_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T, ∀ i : Fin d, |σ_fn (s : ℝ) i| ≤ C)
    (hdrift : ∀ s v i, drift s (fun j ↦ Real.exp (v j)) i =
      Real.exp (v i) * (b_log s v i + (σ_fn s i) ^ 2 / 2))
    (hdiff : ∀ s x i j, diff s x i j = by classical exact if j = i then σ_fn s i * x i else 0)
    (hV_eq : ∀ i : Fin d, (fun t ω ↦ V t ω i) ≡ᵐ[P] fun t ω ↦
      Real.log (u₀ i) + (∫ (s : ℝ≥0) in Ioc 0 t, b_log (s : ℝ) (V s ω) i ∂nnvolume) +
        multiLocalItoIntegral hW
          (fun j (s : ℝ≥0) _ ↦ by classical exact if j = i then σ_fn (s : ℝ) i else 0) t ω) :
    SolvesVecItoSDE hW u₀ drift diff (fun t ω i ↦ Real.exp (V t ω i)) := by
  classical
  have := hW.isProbabilityMeasure
  let X : ℝ≥0 → Ω → Fin d → ℝ := fun t ω i ↦ Real.exp (V t ω i)
  have hX_pred (i : Fin d) : IsStronglyPredictable ℱ (fun t ω ↦ X t ω i) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Real.continuous_exp.comp_stronglyMeasurable (hV_pred i)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hV_cont.mono fun _ hc ↦
    continuous_pi fun i ↦ Real.continuous_exp.comp ((continuous_apply i).comp hc)
  refine ⟨hX_pred, hX_cont, fun i ↦ ?_,
    fun i j ↦ locallyBrownianIntegrable_diff_mul hσ_meas hσ_bdd hdiff hX_pred hX_cont i j,
    fun i ↦ ?_⟩
  · filter_upwards [hV_cont, hb_int i] with ω hcV hbw T
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Real.continuous_exp.comp ((continuous_apply i).comp hcV)).continuousOn
    obtain ⟨C₂, hC₂⟩ := hσ_bdd T
    have hσ_int : IntegrableOn (fun s : ℝ≥0 ↦ (σ_fn (s : ℝ) i) ^ 2 / 2) (Ioc 0 T) nnvolume :=
      (integrableOn_const (C := (max C₂ 0) ^ 2 / 2) (hs := by simp)
        (hC := ENNReal.coe_ne_top)).mono'
        ((((hσ_meas i).comp NNReal.continuous_coe.measurable).pow_const 2 |>.div_const 2
          ).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_sq, ← sq_abs (σ_fn (s : ℝ) i)]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) ((hC₂ s hs.2 i).trans (le_max_left C₂ 0)) 2)
            (by positivity))
    have hbound : IntegrableOn (fun s : ℝ≥0 ↦
        Real.exp (V s ω i) * (b_log (s : ℝ) (V s ω) i + (σ_fn (s : ℝ) i) ^ 2 / 2))
        (Ioc 0 T) nnvolume :=
      (((hbw T).add hσ_int).norm.const_mul (max C₁ 0)).mono'
        ((Real.continuous_exp.comp ((continuous_apply i).comp hcV)).aestronglyMeasurable.mul
          ((hbw T).add hσ_int).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          have hC1' : |Real.exp (V s ω i)| ≤ C₁ := by
            simpa [Real.norm_eq_abs] using hC₁ s ⟨hs.1.le, hs.2⟩
          dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC1'.trans (le_max_left C₁ 0)) (abs_nonneg _))
    exact hbound.congr_fun (fun s _ ↦ (hdrift (s : ℝ) (V s ω) i).symm) measurableSet_Ioc
  · have hσ_loc := locallyBrownianIntegrable_ite_sigma (P := P) (ℱ := ℱ) hσ_meas hσ_bdd i
    have hV0 : ∀ᵐ ω ∂P, V 0 ω i = Real.log (u₀ i) := by
      filter_upwards [(hV_eq i).ae_eq_eval 0,
        hW.multiLocalItoIntegral_zero_time_ae_eq hcW hσ_loc] with ω h1 h2
      rw [h1, h2]; simp
    have hito := hW.ito_formula_contDiff_multi_all_time_predictable hcW
      (Real.contDiff_exp.of_le le_top) (hV_pred i)
      (hV_cont.mono fun _ hc ↦ (continuous_apply i).comp hc) hσ_loc
      (fun T ↦ (hb_int i).mono fun ω hω ↦ by
        simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]; exact hω T)
      (by filter_upwards [hV_eq i, hV0] with ω hω h0 t
          rw [h0, hω t, nnvolume_restrict_Iic_eq_Ioc]; ring)
    have hI_eq : multiLocalItoIntegral hW (fun j (s : ℝ≥0) ω' ↦
          deriv Real.exp (V s ω' i) * (if j = i then σ_fn (s : ℝ) i else 0)) =
        multiLocalItoIntegral hW (fun j (s : ℝ≥0) ω' ↦ diff (s : ℝ) (X s ω') i j) := by
      congr 1; ext j s ω'; rw [Real.deriv_exp, hdiff (s : ℝ) (X s ω') i j]
      split_ifs <;> simp [X, mul_comm]
    filter_upwards [hito, hV0] with ω hω h0 t
    have ht := hω t
    rw [h0, Real.exp_log (hu₀ i), hI_eq, Real.deriv_exp, Real.deriv_exp,
      nnvolume_restrict_Iic_eq_Ioc] at ht
    rw [show (∫ (s : ℝ≥0) in Ioc 0 t, (Real.exp (V s ω i) * b_log (s : ℝ) (V s ω) i +
          (1 / 2) * Real.exp (V s ω i) *
            ∑ j : Fin d, (if j = i then σ_fn (s : ℝ) i else 0) ^ 2) ∂nnvolume) =
        ∫ (s : ℝ≥0) in Ioc 0 t, drift (s : ℝ) (X s ω) i ∂nnvolume from
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp only [↓reduceIte]; dsimp [X]; rw [hdrift (s : ℝ) (V s ω) i]; ring]
      at ht
    linarith

/-- **General-space reverse stopped-log uniqueness**: on any filtered probability space with
independent continuous filtered Brownian motions `hW`, any `SolvesVecItoSDE` solution `Y` (with
no a priori positivity hypothesis) is `P`-indistinguishable from
`fun t ω i ↦ Real.exp (V_sol t ω i)` whenever the logarithmic additive-noise SDE enjoys local
pathwise uniqueness on `[0, T]`. -/
theorem eq_indist_exp_of_solvesVecItoSDE {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {u₀ : Fin d → ℝ} (hu₀ : ∀ i : Fin d, 0 < u₀ i)
    {b_log drift : ℝ → (Fin d → ℝ) → Fin d → ℝ} {σ_fn : ℝ → Fin d → ℝ}
    {diff : ℝ → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hσ_meas : ∀ i : Fin d, Measurable (fun t : ℝ ↦ σ_fn t i))
    (hσ_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T, ∀ i : Fin d, |σ_fn (s : ℝ) i| ≤ C)
    {noise : ℝ≥0 → Ω → Fin d → ℝ}
    (hnoise_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ noise t ω))
    (hnoise0 : ∀ᵐ ω ∂P, noise 0 ω = 0)
    (hnoise_eq : ∀ i : Fin d, multiLocalItoIntegral hW
      (fun j (s : ℝ≥0) _ ↦ by classical exact if j = i then σ_fn (s : ℝ) i else 0) ≡ᵐ[P]
      fun t ω ↦ noise t ω i)
    (hdrift : ∀ t x, (∀ i : Fin d, 0 < x i) → ∀ i : Fin d,
      drift t x i = x i * (b_log t (fun j ↦ Real.log (x j)) i + (σ_fn t i) ^ 2 / 2))
    (hdiff : ∀ t x i j, diff t x i j = by classical exact if j = i then σ_fn t i * x i else 0)
    {V_sol : ℝ≥0 → Ω → Fin d → ℝ}
    (hV_sol : ∀ᵐ ω ∂P, SolvesPathwiseVecAdditiveSDE b_log (fun i ↦ Real.log (u₀ i))
      (fun t ↦ noise t ω) (fun t ↦ V_sol t ω))
    (huniq : ∀ (ω : Ω) (T : ℝ≥0) (V₁ V₂ : ℝ≥0 → Fin d → ℝ),
      Continuous (fun t ↦ noise t ω) → noise 0 ω = 0 → Continuous V₁ → Continuous V₂ →
      (∀ t ∈ Icc 0 T, ∀ i : Fin d, V₁ t i = Real.log (u₀ i) +
        (∫ s in (0 : ℝ)..(t : ℝ), b_log s (V₁ s.toNNReal) i) + (noise t ω i - noise 0 ω i)) →
      (∀ t ∈ Icc 0 T, ∀ i : Fin d, V₂ t i = Real.log (u₀ i) +
        (∫ s in (0 : ℝ)..(t : ℝ), b_log s (V₂ s.toNNReal) i) + (noise t ω i - noise 0 ω i)) →
      ∀ t ∈ Icc 0 T, V₁ t = V₂ t)
    {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : SolvesVecItoSDE hW u₀ drift diff Y) :
    Y ≡ᵐ[P] fun t ω i ↦ Real.exp (V_sol t ω i) := by
  classical
  have := hW.isProbabilityMeasure
  obtain rfl | _hd := eq_or_ne d 0
  · exact .of_forall fun _ _ ↦ funext fun i ↦ Fin.elim0 i
  have hY_ad : Adapted ℱ Y := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    exact measurable_pi_iff.mpr fun i ↦
      ((hY.isStronglyPredictable_X i).stronglyAdapted t).measurable
  obtain ⟨Y', hY'_ad, hY'_cont, hY'Y⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hY_ad hY.ae_continuous_X
  let ℱ' := ℱ.ambientNullAugmentation P; let hW' := hW.ambientNullAugmentation
  have hle := ℱ.le_ambientNullAugmentation P
  have hY'_pred (i : Fin d) : IsStronglyPredictable ℱ' (fun t ω ↦ Y' t ω i) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ ((continuous_apply i).measurable.comp (hY'_ad t)).stronglyMeasurable)
      fun ω ↦ (continuous_apply i).comp (hY'_cont ω)
  have hY'_drift_int (i : Fin d) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun (s : ℝ≥0) ↦ drift (s : ℝ) (Y' s ω) i) (Ioc 0 T) nnvolume :=
    (hY.ae_integrableOn_drift i).and hY'Y |>.mono fun ω ⟨hω, hYω⟩ T ↦
      (hω T).congr_fun (fun s _ ↦ by rw [hYω s]) measurableSet_Ioc
  have hdiff'_loc (i j : Fin d) := locallyBrownianIntegrable_diff_mul (P := P) (ℱ := ℱ')
    hσ_meas hσ_bdd hdiff hY'_pred (.of_forall hY'_cont) i j
  have hY'_eq (i : Fin d) : (fun t ω ↦ Y' t ω i) ≡ᵐ[P] fun t ω ↦
      u₀ i + (∫ (s : ℝ≥0) in Ioc 0 t, drift (s : ℝ) (Y' s ω) i ∂nnvolume) +
        multiLocalItoIntegral hW' (fun j (s : ℝ≥0) ω' ↦ diff (s : ℝ) (Y' s ω') i j) t ω := by
    have hmi : multiLocalItoIntegral hW (fun j (s : ℝ≥0) ω' ↦ diff (s : ℝ) (Y s ω') i j) ≡ᵐ[P]
        multiLocalItoIntegral hW' (fun j (s : ℝ≥0) ω' ↦ diff (s : ℝ) (Y' s ω') i j) := by
      have hcoord (j : Fin d) :=
        ((hW.coord_isFilteredPreBrownianReal j).localItoIntegral_ambientNullAugmentation_indist
          (hcW j) (hY.locallyBrownianIntegrable_diff i j)).symm.trans
          ((hW'.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist (hcW j)
            (locallyBrownianIntegrable_mono hle (hY.locallyBrownianIntegrable_diff i j))
            (hdiff'_loc i j).isStronglyPredictable
            (fun _ ↦ hY'Y.mono fun ω hω ↦ .of_forall fun s ↦ by rw [(hω s).symm]))
      filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
      simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j t
    filter_upwards [hY.eq_indist i, hY'Y, hmi] with ω h1 h2 h3 t
    rw [h2 t, h1 t, h3 t]; exact congrArg (· + _) (congrArg (u₀ i + ·)
      (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [h2 s]))
  have hY'0 : ∀ᵐ ω ∂P, Y' 0 ω = u₀ := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hY'_eq i).ae_eq_eval 0,
      ae_all_iff.mpr fun i ↦ hW'.multiLocalItoIntegral_zero_time_ae_eq hcW (hdiff'_loc i)]
      with ω h1 h2
    ext i; have hi := h1 i; rw [h2 i] at hi; simpa using hi
  have hnoise_eq' (i : Fin d) : multiLocalItoIntegral hW'
      (fun j (s : ℝ≥0) _ ↦ if j = i then σ_fn (s : ℝ) i else 0) ≡ᵐ[P] fun t ω ↦ noise t ω i := by
    have hcoord (j : Fin d) :=
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_ambientNullAugmentation_indist
        (hcW j) (locallyBrownianIntegrable_ite_sigma hσ_meas hσ_bdd i j)
    filter_upwards [ae_all_iff.mpr hcoord, hnoise_eq i] with ω hω hn t
    rw [← hn t]; simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hω j t
  let B_box (n : ℕ) : Set (Fin d → ℝ) :=
    {x | ∀ i : Fin d, 1 / ((n : ℝ) + 1) < x i ∧ x i < (n : ℝ) + 1}
  have hBn_open (n : ℕ) : IsOpen (B_box n) := by
    rw [show B_box n = ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹'
        Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) by ext x; simp [B_box]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  have hbox (n : ℕ) (hn : ∀ i : Fin d, 1 / ((n : ℝ) + 1) < u₀ i ∧ u₀ i < (n : ℝ) + 1)
      (M : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ M →
      (t : WithTop ℝ≥0) ≤ hittingAfter Y' (B_box n)ᶜ 0 ω →
      Y' t ω = fun i ↦ Real.exp (V_sol t ω i) := by
    let τ := hittingAfter Y' (B_box n)ᶜ 0
    have hτ_stop := hY'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hY'_cont (hBn_open n) 0
    have hlower : ∀ ω, Y' 0 ω = u₀ → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → ∀ i : Fin d,
        1 / ((n : ℝ) + 1) ≤ Y' s ω i := fun ω h0 s hsτ i ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ s)
        ((continuous_apply i).comp (hY'_cont ω)).continuousOn ⟨hlt.le, (h0 ▸ (hn i).1).le⟩
      have hrs : r < s := lt_of_le_of_ne hr.2 fun h ↦ by
        rw [h] at hreq; dsimp only [Function.comp_apply] at hreq; linarith
      exact not_le_of_gt ((WithTop.coe_lt_coe.mpr hrs).trans_le hsτ)
        (hittingAfter_le_of_mem hr.1 fun hm ↦ (hm i).1.ne' hreq)
    have hito (i : Fin d) := hW'.ito_formula_contDiffOn_multi_stopped hcW isOpen_Ioi
      (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx) (T := M) (hY'_pred i)
      (.of_forall fun ω ↦ (continuous_apply i).comp (hY'_cont ω)) hτ_stop
      (hY'0.mono fun ω h0 s hsτ _ ↦ lt_of_lt_of_le (by positivity) (hlower ω h0 s hsτ i))
      (hdiff'_loc i) ((hY'_drift_int i).mono fun ω hω ↦ by
        simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]; exact hω M)
      (by filter_upwards [hY'_eq i, hY'0] with ω hω h0 t _
          rw [h0, hω t, nnvolume_restrict_Iic_eq_Ioc]; ring)
    let H_ito (i j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ := (Iic M).indicator (fun _ ↦
      if (s : WithTop ℝ≥0) ≤ τ ω then
        (Ioi (0 : ℝ)).indicator (deriv Real.log) (Y' s ω i) * diff (s : ℝ) (Y' s ω) i j
      else 0) s
    let H_stop (i j : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ τ ω then (if j = i then σ_fn (s : ℝ) i else 0) else 0
    have hσ'_loc (i j : Fin d) := locallyBrownianIntegrable_ite_sigma (P := P) (ℱ := ℱ')
      hσ_meas hσ_bdd i j
    have hH_ito_loc (i j : Fin d) : LocallyBrownianIntegrable ℱ' P (H_ito i j) := by
      have hp : IsStronglyPredictable ℱ' (H_ito i j) := by
        refine isStronglyPredictable_Iic_indicator (IsStronglyPredictable.ite_le ?_ hτ_stop) M
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ'.predictable
        have hind : IsStronglyPredictable ℱ'
            (fun s ω ↦ (Ioi (0 : ℝ)).indicator (deriv Real.log) (Y' s ω i)) := by
          rw [show deriv Real.log = fun x : ℝ ↦ x⁻¹ from funext Real.deriv_log]
          exact ((measurable_inv.indicator measurableSet_Ioi).comp
            (hY'_pred i).measurable).stronglyMeasurable
        exact hind.mul (hdiff'_loc i j).isStronglyPredictable
      refine locallyBrownianIntegrable_of_ae_bdd hp (.of_forall fun ω T ↦ ?_)
      obtain ⟨C, hC⟩ := hσ_bdd T; refine ⟨max C 0, fun s hs ↦ ?_⟩
      simp only [H_ito, indicator_apply, Real.deriv_log, hdiff]
      split_ifs with hsM hsτ hy hji
      · rw [mul_comm (σ_fn _ _), inv_mul_cancel_left₀ (mem_Ioi.mp hy).ne']
        exact (hC s hs.2 i).trans (le_max_left C 0)
      all_goals simp
    have hI_eq (i : Fin d) : ∀ᵐ ω ∂P, ∀ t ≤ M,
        multiLocalItoIntegral hW' (H_ito i) t ω = multiLocalItoIntegral hW' (H_stop i) t ω := by
      have hpt (t : ℝ≥0) (ht : t ≤ M) :
          multiLocalItoIntegral hW' (H_ito i) t =ᵐ[P] multiLocalItoIntegral hW' (H_stop i) t := by
        have hcoord (j : Fin d) :
            (hW'.coord_isFilteredPreBrownianReal j).localItoIntegral (H_ito i j) t =ᵐ[P]
              (hW'.coord_isFilteredPreBrownianReal j).localItoIntegral (H_stop i j) t := by
          let hBj := hW'.coord_isFilteredPreBrownianReal j
          filter_upwards [(hBj.localItoIntegral_sub_indist (hcW j) (hH_ito_loc i j)
              ((hσ'_loc i j).ite_le hτ_stop)).ae_eq_eval t,
            hBj.localItoIntegral_eq_zero_on_event_ae (hcW j)
              ((hH_ito_loc i j).sub ((hσ'_loc i j).ite_le hτ_stop)) t, hY'0] with ω hsub hzero h0
          have hz := hzero fun s hs ↦ by
            dsimp only [Pi.sub_apply, H_ito, H_stop]
            rw [indicator_of_mem (show s ∈ Iic M from hs.2.trans ht)]
            simp only [hdiff]; split_ifs with hsτ hji
            · have hy : 0 < Y' s ω i := lt_of_lt_of_le (by positivity) (hlower ω h0 s hsτ i)
              rw [indicator_of_mem (mem_Ioi.mpr hy), Real.deriv_log, mul_comm (σ_fn _ _),
                inv_mul_cancel_left₀ hy.ne', sub_self]
            all_goals simp
          dsimp only [Pi.sub_apply] at hsub; linarith
        filter_upwards [ae_all_iff.mpr hcoord] with ω hω
        simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j
      exact ae_forall_Iic_of_rat_and_T
        ((hW'.ae_continuous_multiLocalItoIntegral hcW (hH_ito_loc i)).mono fun _ h ↦ h.continuousOn)
        ((hW'.ae_continuous_multiLocalItoIntegral hcW
          (fun j ↦ (hσ'_loc i j).ite_le hτ_stop)).mono fun _ h ↦ h.continuousOn)
        (hpt M le_rfl) (hpt 0 zero_le) fun q hq ↦ hpt ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
    have hstop_noise (i : Fin d) :
        multiLocalItoIntegral hW' (H_stop i) ≡ᵐ[P] stoppedProcess (fun s ω ↦ noise s ω i) τ := by
      filter_upwards [hW'.stoppedProcess_multiLocalItoIntegral_indist hcW (hσ'_loc i) hτ_stop,
        hnoise_eq' i] with ω hst hns t; rw [← hst t]; exact hns _
    let Z : ℝ≥0 → Ω → Fin d → ℝ := fun t ω k ↦
      stoppedProcess (fun s ω' ↦ Real.log (max (Y' s ω' k) (1 / ((n : ℝ) + 2)))) τ t ω
    filter_upwards [hY'0, hnoise_cont, hnoise0, hV_sol, ae_all_iff.mpr hito,
      ae_all_iff.mpr hI_eq, ae_all_iff.mpr hstop_noise] with
      ω h0 hnc hn0 hVsω hitoω hIω hsnω
    have hZ_cont : Continuous (fun t ↦ Z t ω) := continuous_pi fun k ↦
      continuous_stoppedProcess ((((continuous_apply k).comp (hY'_cont ω)).max continuous_const).log
        fun s ↦ (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne') τ
    have hZ_eq_log : ∀ {s : ℝ≥0}, (s : WithTop ℝ≥0) ≤ τ ω → ∀ k : Fin d,
        Z s ω k = Real.log (Y' s ω k) := fun {s} hsτ k ↦ by
      have hlt : 1 / ((n : ℝ) + 2) < Y' s ω k :=
        lt_of_lt_of_le (by gcongr; linarith) (hlower ω h0 s hsτ k)
      simp only [Z, stoppedProcess_eq_of_le hsτ, max_eq_left hlt.le]
    let T_n : ℝ≥0 := (min (M : WithTop ℝ≥0) (τ ω)).untopA
    have hTn_coe : (T_n : WithTop ℝ≥0) = min (M : WithTop ℝ≥0) (τ ω) := by
      cases hτw : τ ω with | top => simp [T_n, hτw]; rfl | coe c => simp [T_n, hτw]; rfl
    have hZ_sol : ∀ t ∈ Icc 0 T_n, ∀ i : Fin d, Z t ω i = Real.log (u₀ i) +
        (∫ s in (0 : ℝ)..(t : ℝ), b_log s (fun k ↦ Z s.toNNReal ω k) i) +
        (noise t ω i - noise 0 ω i) := fun t ht i ↦ by
      have htM : t ≤ M := ht.2.trans (WithTop.coe_le_coe.mp (hTn_coe.trans_le (min_le_left _ _)))
      have htτ : (t : WithTop ℝ≥0) ≤ τ ω :=
        (WithTop.coe_le_coe.mpr ht.2).trans (hTn_coe.trans_le (min_le_right _ _))
      have hi := hitoω i t htM
      rw [stoppedProcess_eq_of_le htτ, h0, ← hZ_eq_log htτ i, hIω i t htM, hsnω i t,
        stoppedProcess_eq_of_le htτ, nnvolume_restrict_Iic_eq_Ioc] at hi
      rw [show (∫ (s : ℝ≥0) in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then
            deriv Real.log (Y' s ω i) * drift (s : ℝ) (Y' s ω) i +
              (1 / 2) * deriv (deriv Real.log) (Y' s ω i) *
                ∑ j : Fin d, (diff (s : ℝ) (Y' s ω) i j) ^ 2 else 0) ∂nnvolume) =
          ∫ s in (0 : ℝ)..(t : ℝ), b_log s (fun k ↦ Z s.toNNReal ω k) i by
        rw [show (∫ (s : ℝ≥0) in Ioc 0 t, _ ∂nnvolume) =
            ∫ (s : ℝ≥0) in Ioc 0 t, b_log (s : ℝ) (fun k ↦ Z s ω k) i ∂nnvolume from
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr hs.2).trans htτ
            have hpos : ∀ k : Fin d, 0 < Y' s ω k := fun k ↦
              lt_of_lt_of_le (by positivity) (hlower ω h0 s hsτ k)
            have hdd : deriv (deriv Real.log) (Y' s ω i) = -((Y' s ω i) ^ 2)⁻¹ := by
              rw [show deriv Real.log = fun x : ℝ ↦ x⁻¹ from funext Real.deriv_log]
              exact (hasDerivAt_inv (hpos i).ne').deriv
            have hsum : (∑ j : Fin d, (diff (s : ℝ) (Y' s ω) i j) ^ 2) =
                (σ_fn (s : ℝ) i * Y' s ω i) ^ 2 := by
              simp only [hdiff]; rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
                (fun hi' ↦ absurd (Finset.mem_univ i) hi')]; simp
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsτ h), Real.deriv_log, hdd, hsum,
              hdrift (s : ℝ) (Y' s ω) hpos i, show (fun k ↦ Real.log (Y' s ω k)) =
                fun k ↦ Z s ω k from funext fun k ↦ (hZ_eq_log hsτ k).symm]
            have hne := (hpos i).ne'; field_simp [hne]; ring,
          integral_Ioc_nnvolume_eq_intervalIntegral
            (fun (s : ℝ≥0) ↦ b_log (s : ℝ) (fun k ↦ Z s ω k) i) t,
          intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_of_le t.coe_nonneg]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [Real.coe_toNNReal s hs.1.le]] at hi
      have hn0i : noise 0 ω i = 0 := congrFun hn0 i; linarith
    have huniq_res := huniq ω T_n (fun t ↦ Z t ω) (fun t ↦ V_sol t ω) hnc hn0 hZ_cont
      hVsω.continuous hZ_sol (fun t _ i ↦ hVsω.eq_at t i)
    intro t htM htτ; ext i
    have hzi := congrFun (huniq_res t
      ⟨zero_le, WithTop.coe_le_coe.mp (hTn_coe ▸ le_min (WithTop.coe_le_coe.mpr htM) htτ)⟩) i
    rw [hZ_eq_log htτ i] at hzi
    rw [← hzi, Real.exp_log (lt_of_lt_of_le (by positivity) (hlower ω h0 t htτ i))]
  let N_good := {n : ℕ // ∀ i : Fin d, 1 / ((n : ℝ) + 1) < u₀ i ∧ u₀ i < (n : ℝ) + 1}
  filter_upwards [hY'Y, hV_sol, ae_all_iff.mpr fun p : N_good × ℕ ↦
    hbox p.1.1 p.1.2 (p.2 : ℝ≥0)] with ω hYω hVsω hall t
  obtain ⟨M, htM⟩ := exists_nat_ge (t : ℝ)
  have htM' : t ≤ (M : ℝ≥0) := NNReal.coe_le_coe.mp htM
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
    hVsω.continuous.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (Real.exp R)
  have hn_box : ∀ s ∈ Icc (0 : ℝ≥0) (M : ℝ≥0), ∀ i : Fin d,
      1 / ((n : ℝ) + 1) < Real.exp (V_sol s ω i) ∧ Real.exp (V_sol s ω i) < (n : ℝ) + 1 :=
    fun s hs i ↦ by
      have hnorm : |V_sol s ω i| ≤ R := (norm_le_pi_norm (V_sol s ω) i).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_image_of_mem _ hs))
      have hlt : Real.exp R < (n : ℝ) + 1 := hn_gt.trans (lt_add_one _)
      exact ⟨lt_of_lt_of_le (one_div_lt_one_div_of_lt (Real.exp_pos R) hlt)
        (by rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (neg_le_of_abs_le hnorm)),
        (Real.exp_le_exp.mpr ((le_abs_self _).trans hnorm)).trans_lt hlt⟩
  have hn_u0 : ∀ i : Fin d, 1 / ((n : ℝ) + 1) < u₀ i ∧ u₀ i < (n : ℝ) + 1 := fun i ↦ by
    simpa only [congrFun hVsω.apply_zero i, Real.exp_log (hu₀ i)] using
      hn_box 0 ⟨le_rfl, zero_le⟩ i
  have hτ_gt : ((M : ℝ≥0) : WithTop ℝ≥0) < hittingAfter Y' (B_box n)ᶜ 0 ω := by
    by_contra hle; push Not at hle
    obtain ⟨u, hu_eq, _, hu_mem⟩ := (hBn_open n).isClosed_compl.exists_hittingAfter_eq
      (hY'_cont ω) (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have huM : u ≤ (M : ℝ≥0) := WithTop.coe_le_coe.mp (hu_eq ▸ hle)
    exact hu_mem (by rw [hall (⟨n, hn_u0⟩, M) u huM hu_eq.ge]; exact hn_box u ⟨zero_le, huM⟩)
  rw [← hYω t]
  exact hall (⟨n, hn_u0⟩, M) t htM' ((WithTop.coe_le_coe.mpr htM').trans hτ_gt.le)

end GeneralVecItoSDE

end Papers.arxiv_2201_12873

end
end

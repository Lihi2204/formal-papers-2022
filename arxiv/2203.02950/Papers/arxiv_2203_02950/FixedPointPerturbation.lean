module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.VariationalBounds
public import Papers.arxiv_2203_02950.ArchPrecession

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FinCases

/-!
# Perturbation Operators, Contraction Fixed Point, and Full Ejection Orbits

Formalizes the nonlinear perturbation operators $\bm{\mathcal{G}}$ and $\bm{\mathcal{H}}$ for both
the restricted three-body problem (RTBP) and the limiting Hill problem, the perturbation Lipschitz
estimate (Lemma 10), and the Banach contraction fixed point $\bm{\mathcal{U}}_1^e$ and full ejection
orbit $\bm{\mathcal{U}}^e = \bm{\mathcal{U}}_0^e + \bm{\mathcal{U}}_1^e$ (Lemmas 2, 3, and 4) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_02950.pertG1RTBP`, `Papers.arxiv_2203_02950.pertGRTBP`,
  `Papers.arxiv_2203_02950.pertOpHRTBP`, `Papers.arxiv_2203_02950.pertG1Hill`,
  `Papers.arxiv_2203_02950.pertGHill`, `Papers.arxiv_2203_02950.pertOpHHill`.
- `Papers.arxiv_2203_02950.unpertEjection_add_norm_sq_le_five_halves`,
  `Papers.arxiv_2203_02950.continuousOn_pertGRTBP_comp`,
  `Papers.arxiv_2203_02950.continuousOn_pertGHill_comp`,
  `Papers.arxiv_2203_02950.weightedSupNorm_pertG1RTBP_sub_le`,
  `Papers.arxiv_2203_02950.weightedSupNorm_pertG1Hill_sub_le`.
- `Papers.arxiv_2203_02950.pertM1`, `Papers.arxiv_2203_02950.pertM2`,
  `Papers.arxiv_2203_02950.pertXiMax`,
  `Papers.arxiv_2203_02950.weightedSupNorm_pertOpHRTBP_zero_le`,
  `Papers.arxiv_2203_02950.weightedSupNorm_pertOpHRTBP_sub_le`,
  `Papers.arxiv_2203_02950.pertFixedPointRTBP`, `Papers.arxiv_2203_02950.pertFixedPointHill`,
  `Papers.arxiv_2203_02950.fullEjectionRTBP`, `Papers.arxiv_2203_02950.fullEjectionHill`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1367–1508`): `\eqref{defG}`, `\eqref{defH}`, Lemma 2,
  Lemma 3, and Lemma 4.
- Appendix B (`main.tex:2129–2517`): proofs of Lemmas 2 and 3, and Lemma 10
  (, `main.tex:2395–2497`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open scoped Matrix

noncomputable section

/-! ### 1. Nonlinear perturbation operators (RTBP and Hill) -/

/-- Secondary-mass perturbation term `μ F₁(U₀^e + u)` along `unpertEjection` in the RTBP
(`\eqref{defG}`, `main.tex:2292–2294`). -/
def pertG1RTBP (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  μ • scaledF1 μ n ξ (unpertEjection n ξ θ₀ T 0 + u 0) (unpertEjection n ξ θ₀ T 1 + u 1)

/-- Definitional expansion of `pertG1RTBP`. -/
theorem pertG1RTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1RTBP μ n ξ θ₀ T u =
      μ • scaledF1 μ n ξ (unpertEjection n ξ θ₀ T 0 + u 0)
        (unpertEjection n ξ θ₀ T 1 + u 1) := by rfl

/-- First position component of `pertG1RTBP` vanishes identically. -/
@[simp] theorem pertG1RTBP_apply_zero (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1RTBP μ n ξ θ₀ T u 0 = 0 := by
  simp [pertG1RTBP_def]

/-- Second position component of `pertG1RTBP` vanishes identically. -/
@[simp] theorem pertG1RTBP_apply_one (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1RTBP μ n ξ θ₀ T u 1 = 0 := by
  simp [pertG1RTBP_def]

/-- Componentwise evaluation of `pertG1RTBP`. -/
theorem pertG1RTBP_apply (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :
    pertG1RTBP μ n ξ θ₀ T u i =
      μ * scaledF1 μ n ξ (unpertEjection n ξ θ₀ T 0 + u 0)
        (unpertEjection n ξ θ₀ T 1 + u 1) i := by rfl

/-- Total nonlinear forcing `G(u) = G₀(U₀^e, u) + G₁(u)` in the RTBP (`\eqref{defG}`). -/
def pertGRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  unpertG0 n ξ (unpertEjection n ξ θ₀ T) u + pertG1RTBP μ n ξ θ₀ T u

/-- Definitional expansion of `pertGRTBP`. -/
theorem pertGRTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGRTBP μ n ξ θ₀ T u =
      unpertG0 n ξ (unpertEjection n ξ θ₀ T) u + pertG1RTBP μ n ξ θ₀ T u := by rfl

/-- First position component of `pertGRTBP` vanishes identically. -/
@[simp] theorem pertGRTBP_apply_zero (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGRTBP μ n ξ θ₀ T u 0 = 0 := by
  simp [pertGRTBP_def]

/-- Second position component of `pertGRTBP` vanishes identically. -/
@[simp] theorem pertGRTBP_apply_one (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGRTBP μ n ξ θ₀ T u 1 = 0 := by
  simp [pertGRTBP_def]

/-- Evaluation of `pertGRTBP` at zero perturbation `u = 0`. -/
@[simp] theorem pertGRTBP_zero (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) :
    pertGRTBP μ n ξ θ₀ T 0 = pertG1RTBP μ n ξ θ₀ T 0 := by
  simp [pertGRTBP_def]

/-- Duhamel fixed-point integral operator `H{U}` for the RTBP (`\eqref{defH}`). -/
def pertOpHRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) : ℝ → (Fin 4 → ℝ) :=
  unpertDuhamel n ξ θ₀ (fun T ↦ pertGRTBP μ n ξ θ₀ T (U T))

/-- Definitional expansion of `pertOpHRTBP`. -/
theorem pertOpHRTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    pertOpHRTBP μ n ξ θ₀ U =
      unpertDuhamel n ξ θ₀ (fun T ↦ pertGRTBP μ n ξ θ₀ T (U T)) := by rfl

/-- Initial value `pertOpHRTBP μ n ξ θ₀ U 0 = 0` at `T = 0`. -/
@[simp] theorem pertOpHRTBP_zero_time (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    pertOpHRTBP μ n ξ θ₀ U 0 = 0 := by
  rw [pertOpHRTBP_def, unpertDuhamel_zero]

/-- Leading Hill perturbation term `leadF1(U₀^e + u)` along `unpertEjection`. -/
def pertG1Hill (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  leadF1 ξ (unpertEjection n ξ θ₀ T 0 + u 0) (unpertEjection n ξ θ₀ T 1 + u 1)

/-- Definitional expansion of `pertG1Hill`. -/
theorem pertG1Hill_def (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1Hill n ξ θ₀ T u =
      leadF1 ξ (unpertEjection n ξ θ₀ T 0 + u 0) (unpertEjection n ξ θ₀ T 1 + u 1) := by rfl

/-- First position component of `pertG1Hill` vanishes identically. -/
@[simp] theorem pertG1Hill_apply_zero (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1Hill n ξ θ₀ T u 0 = 0 := by
  simp [pertG1Hill_def]

/-- Second position component of `pertG1Hill` vanishes identically. -/
@[simp] theorem pertG1Hill_apply_one (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertG1Hill n ξ θ₀ T u 1 = 0 := by
  simp [pertG1Hill_def]

/-- Componentwise evaluation of `pertG1Hill`. -/
theorem pertG1Hill_apply (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :
    pertG1Hill n ξ θ₀ T u i =
      leadF1 ξ (unpertEjection n ξ θ₀ T 0 + u 0) (unpertEjection n ξ θ₀ T 1 + u 1) i := by rfl

/-- Total nonlinear forcing `G_Hill(u) = G₀(U₀^e, u) + G₁_Hill(u)` for the Hill problem. -/
def pertGHill (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  unpertG0 n ξ (unpertEjection n ξ θ₀ T) u + pertG1Hill n ξ θ₀ T u

/-- Definitional expansion of `pertGHill`. -/
theorem pertGHill_def (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGHill n ξ θ₀ T u =
      unpertG0 n ξ (unpertEjection n ξ θ₀ T) u + pertG1Hill n ξ θ₀ T u := by rfl

/-- First position component of `pertGHill` vanishes identically. -/
@[simp] theorem pertGHill_apply_zero (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGHill n ξ θ₀ T u 0 = 0 := by
  simp [pertGHill_def]

/-- Second position component of `pertGHill` vanishes identically. -/
@[simp] theorem pertGHill_apply_one (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    pertGHill n ξ θ₀ T u 1 = 0 := by
  simp [pertGHill_def]

/-- Evaluation of `pertGHill` at zero perturbation `u = 0`. -/
@[simp] theorem pertGHill_zero (n : ℕ) (ξ θ₀ T : ℝ) :
    pertGHill n ξ θ₀ T 0 = pertG1Hill n ξ θ₀ T 0 := by
  simp [pertGHill_def]

/-- Duhamel fixed-point integral operator `H_Hill{U}` for the Hill problem. -/
def pertOpHHill (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) : ℝ → (Fin 4 → ℝ) :=
  unpertDuhamel n ξ θ₀ (fun T ↦ pertGHill n ξ θ₀ T (U T))

/-- Definitional expansion of `pertOpHHill`. -/
theorem pertOpHHill_def (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    pertOpHHill n ξ θ₀ U = unpertDuhamel n ξ θ₀ (fun T ↦ pertGHill n ξ θ₀ T (U T)) := by rfl

/-- Initial value `pertOpHHill n ξ θ₀ U 0 = 0` at `T = 0`. -/
@[simp] theorem pertOpHHill_zero_time (n : ℕ) (ξ θ₀ : ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    pertOpHHill n ξ θ₀ U 0 = 0 := by
  rw [pertOpHHill_def, unpertDuhamel_zero]

/-- Congruence of `pertOpHRTBP` on `[0, T_max]`. -/
theorem pertOpHRTBP_congr_on (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ}
    {U₁ U₂ : ℝ → (Fin 4 → ℝ)} (heq : Set.EqOn U₁ U₂ (Set.Icc 0 T_max)) :
    Set.EqOn (pertOpHRTBP μ n ξ θ₀ U₁) (pertOpHRTBP μ n ξ θ₀ U₂) (Set.Icc 0 T_max) := by
  rw [pertOpHRTBP_def, pertOpHRTBP_def]
  exact fun _ hT ↦ unpertDuhamel_congr_on n ξ θ₀ (fun _ hs ↦ by rw [heq hs]) hT

/-- Congruence of `pertOpHHill` on `[0, T_max]`. -/
theorem pertOpHHill_congr_on (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ}
    {U₁ U₂ : ℝ → (Fin 4 → ℝ)} (heq : Set.EqOn U₁ U₂ (Set.Icc 0 T_max)) :
    Set.EqOn (pertOpHHill n ξ θ₀ U₁) (pertOpHHill n ξ θ₀ U₂) (Set.Icc 0 T_max) := by
  rw [pertOpHHill_def, pertOpHHill_def]
  exact fun _ hT ↦ unpertDuhamel_congr_on n ξ θ₀ (fun _ hs ↦ by rw [heq hs]) hT

/-! ### 2. Disk confinement, continuity, and Lemma 10 -/

private lemma unpertEjection_add_norm_sq_le_sq (n : ℕ) (ξ θ₀ T : ℝ) (u : Fin 4 → ℝ) :
    (unpertEjection n ξ θ₀ T 0 + u 0) ^ 2 + (unpertEjection n ξ θ₀ T 1 + u 1) ^ 2 ≤
      (1 + |u 0| + |u 1|) ^ 2 := by
  set z₀ := unpertEjection n ξ θ₀ T
  have hz01 := unpertEjection_norm_sq_le_one n ξ θ₀ T
  have hz0 := abs_unpertEjection_zero_le_one n ξ θ₀ T
  have hz1 := abs_unpertEjection_one_le_one n ξ θ₀ T
  have hprod0 : z₀ 0 * u 0 ≤ |u 0| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_of_le_one_left (abs_nonneg _) hz0))
  have hprod1 : z₀ 1 * u 1 ≤ |u 1| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_of_le_one_left (abs_nonneg _) hz1))
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≤ (|u 0| + |u 1|) ^ 2 := by
    have h0 : u 0 ^ 2 = |u 0| ^ 2 := (sq_abs _).symm
    have h1 : u 1 ^ 2 = |u 1| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (u 0), abs_nonneg (u 1)]
  calc (z₀ 0 + u 0) ^ 2 + (z₀ 1 + u 1) ^ 2
      = (z₀ 0 ^ 2 + z₀ 1 ^ 2) + 2 * (z₀ 0 * u 0 + z₀ 1 * u 1) + (u 0 ^ 2 + u 1 ^ 2) := by ring
    _ ≤ 1 + 2 * (|u 0| + |u 1|) + (|u 0| + |u 1|) ^ 2 := by linarith
    _ = (1 + |u 0| + |u 1|) ^ 2 := by ring

/-- Disk confinement of perturbed coordinates `(z₀ 0 + u 0, z₀ 1 + u 1)` inside radius `√(5 / 2)`
whenever `weightedStateNorm n u ≤ R` with `R ≤ 1 / 2`. -/
theorem unpertEjection_add_norm_sq_le_five_halves {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ)
    {u : Fin 4 → ℝ} {R : ℝ} (hu : weightedStateNorm n u ≤ R) (hR : R ≤ 1 / 2) :
    (unpertEjection n ξ θ₀ T 0 + u 0) ^ 2 + (unpertEjection n ξ θ₀ T 1 + u 1) ^ 2 ≤ 5 / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : |u 0| + |u 1| ≤ 1 / 2 := by
    have h1 := abs_pos_sum_le_weightedStateNorm hn u
    have h2 : weightedStateNorm n u / (n : ℝ) ≤ weightedStateNorm n u :=
      div_le_self (weightedStateNorm_nonneg n u) hn1
    linarith
  have h0 : 0 ≤ 1 + |u 0| + |u 1| := by positivity
  exact (unpertEjection_add_norm_sq_le_sq n ξ θ₀ T u).trans (by nlinarith)

/-- Disk confinement inside `u ^ 2 + v ^ 2 ≤ 4` for `weightedStateNorm n u ≤ R` with `R ≤ 1 / 2`. -/
theorem unpertEjection_add_norm_sq_le_four {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ)
    {u : Fin 4 → ℝ} {R : ℝ} (hu : weightedStateNorm n u ≤ R) (hR : R ≤ 1 / 2) :
    (unpertEjection n ξ θ₀ T 0 + u 0) ^ 2 + (unpertEjection n ξ θ₀ T 1 + u 1) ^ 2 ≤ 4 :=
  (unpertEjection_add_norm_sq_le_five_halves hn ξ θ₀ T hu hR).trans (by norm_num)

private lemma continuous_subtype_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {f : X → Y} (hf : ContinuousOn f s) :
    Continuous (fun x : s ↦ f x.1) :=
  hf.comp_continuous continuous_subtype_val fun x ↦ x.2

private lemma continuousOn_of_continuous_subtype {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {f : X → Y} (hf : Continuous (fun x : s ↦ f x.1)) :
    ContinuousOn f s :=
  continuousOn_iff_continuous_domRestrict.mpr hf

private lemma continuousOn_unpertF0_comp {s : Set ℝ} (n : ℕ) (ξ : ℝ) {V : ℝ → (Fin 4 → ℝ)}
    (hV : ContinuousOn V s) : ContinuousOn (fun T ↦ unpertF0 n ξ (V T)) s := by
  have h0 := continuousOn_pi.mp hV 0; have h1 := continuousOn_pi.mp hV 1
  have h2 := continuousOn_pi.mp hV 2; have h3 := continuousOn_pi.mp hV 3
  have hr2 : ContinuousOn (fun T ↦ V T 0 ^ 2 + V T 1 ^ 2) s := (h0.pow 2).add (h1.pow 2)
  rw [continuousOn_pi]; intro i; fin_cases i
  · simpa only [Fin.zero_eta, unpertF0_apply_zero] using h2
  · simpa only [Fin.mk_one, unpertF0_apply_one] using h3
  · change ContinuousOn (fun T ↦ unpertF0 n ξ (V T) 2) s
    simp only [unpertF0_apply_two]
    exact ((continuousOn_const.mul h0).add
      (((continuousOn_const.mul hr2).mul h3).mul continuousOn_const)).add
      (((continuousOn_const.mul (hr2.pow 2)).mul h0).mul continuousOn_const)
  · change ContinuousOn (fun T ↦ unpertF0 n ξ (V T) 3) s
    simp only [unpertF0_apply_three]
    exact ((continuousOn_const.mul h1).sub
      (((continuousOn_const.mul hr2).mul h2).mul continuousOn_const)).add
      (((continuousOn_const.mul (hr2.pow 2)).mul h1).mul continuousOn_const)

private lemma continuousOn_unpertG0_comp {s : Set ℝ} (n : ℕ) (ξ θ₀ : ℝ) {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U s) :
    ContinuousOn (fun T ↦ unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U T)) s := by
  have hz : ContinuousOn (unpertEjection n ξ θ₀) s :=
    (continuous_unpertEjection n ξ θ₀).continuousOn
  have hdf : ContinuousOn (fun T ↦ unpertDF0 n ξ (unpertEjection n ξ θ₀ T) (U T)) s :=
    continuousOn_of_continuous_subtype <| continuous_unpertDF0_comp n ξ
      ((continuous_unpertEjection n ξ θ₀).comp continuous_subtype_val)
      (continuous_subtype_of_continuousOn hU)
  simp_rw [unpertG0_def]
  exact ((continuousOn_unpertF0_comp n ξ (hz.add hU)).sub (continuousOn_unpertF0_comp n ξ hz)).sub
    hdf

/-- Continuity of `T ↦ pertG1RTBP μ n ξ θ₀ T (U T)` on `[0, T_max]` for `‖U‖ ≤ 1 / 2`. -/
theorem continuousOn_pertG1RTBP_comp {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) {T_max : ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 T_max)) (hUnorm : weightedSupNorm n T_max U ≤ 1 / 2) :
    ContinuousOn (fun T ↦ pertG1RTBP μ n ξ θ₀ T (U T)) (Set.Icc 0 T_max) := by
  set s := Set.Icc (0 : ℝ) T_max
  let u : s → ℝ := fun x ↦ unpertEjection n ξ θ₀ x.1 0 + U x.1 0
  let v : s → ℝ := fun x ↦ unpertEjection n ξ θ₀ x.1 1 + U x.1 1
  have hz0 : Continuous (fun x : s ↦ unpertEjection n ξ θ₀ x.1 0) :=
    ((continuous_pi_iff.mp (continuous_unpertEjection n ξ θ₀)) 0).comp continuous_subtype_val
  have hz1 : Continuous (fun x : s ↦ unpertEjection n ξ θ₀ x.1 1) :=
    ((continuous_pi_iff.mp (continuous_unpertEjection n ξ θ₀)) 1).comp continuous_subtype_val
  have hU0 : Continuous (fun x : s ↦ U x.1 0) :=
    continuous_subtype_of_continuousOn (continuousOn_pi.mp hU 0)
  have hU1 : Continuous (fun x : s ↦ U x.1 1) :=
    continuous_subtype_of_continuousOn (continuousOn_pi.mp hU 1)
  have hu : Continuous u := hz0.add hU0
  have hv : Continuous v := hz1.add hU1
  have hr2 : Continuous (fun x : s ↦ scaledR2 μ n ξ (u x) (v x)) := by
    simp_rw [scaledR2_def]; exact (continuous_scaledR2Sq_comp μ n ξ hu hv).sqrt
  have hr2_ne : ∀ x : s, scaledR2 μ n ξ (u x) (v x) ≠ 0 := fun x ↦ by
    have hpt := (weightedStateNorm_le_weightedSupNorm n hU x.2).trans hUnorm
    exact (scaledR2_pos hμ hn (unpertEjection_add_norm_sq_le_four hn ξ θ₀ x.1 hpt le_rfl) hξ).ne'
  have hr2_inv : Continuous (fun x : s ↦ (scaledR2 μ n ξ (u x) (v x))⁻¹) := hr2.inv₀ hr2_ne
  have hr2_pow3_ne : ∀ x : s, (scaledR2 μ n ξ (u x) (v x)) ^ 3 ≠ 0 :=
    fun x ↦ pow_ne_zero 3 (hr2_ne x)
  have hden_ne : ∀ x : s, (1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ (u x) (v x)) ^ 3 ≠ 0 :=
    fun x ↦ mul_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hμ.2) _).ne' (hr2_pow3_ne x)
  rw [continuousOn_pi]; intro i; refine continuousOn_of_continuous_subtype ?_
  fin_cases i
  · simp only [Fin.zero_eta, pertG1RTBP_apply_zero]; exact continuous_const
  · simp only [Fin.mk_one, pertG1RTBP_apply_one]; exact continuous_const
  · change Continuous (fun x : s ↦ pertG1RTBP μ n ξ θ₀ x.1 (U x.1) 2)
    simp only [pertG1RTBP_apply, scaledF1_apply_two]
    change Continuous (fun x : s ↦ μ * (2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) *
        ((scaledR2 μ n ξ (u x) (v x))⁻¹ - 1) * ξ ^ 2 -
      4 * (u x ^ 2 + v x ^ 2) ^ 2 / (scaledR2 μ n ξ (u x) (v x)) ^ 3 * ξ ^ 6 -
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u x ^ 2 + v x ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ (u x) (v x)) ^ 3) * ξ ^ 4 +
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * u x ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * u x))
    fun_prop (disch := assumption)
  · change Continuous (fun x : s ↦ pertG1RTBP μ n ξ θ₀ x.1 (U x.1) 3)
    simp only [pertG1RTBP_apply, scaledF1_apply_three]
    change Continuous (fun x : s ↦ μ * (2 * ((n : ℝ) ^ (4 / 3 : ℝ) / (1 - μ) ^ (2 / 3 : ℝ) *
        ((scaledR2 μ n ξ (u x) (v x))⁻¹ - 1) * ξ ^ 2 -
      4 * (u x ^ 2 + v x ^ 2) ^ 2 / (scaledR2 μ n ξ (u x) (v x)) ^ 3 * ξ ^ 6 +
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (u x ^ 2 + v x ^ 2) /
        ((1 - μ) ^ (1 / 3 : ℝ) * (scaledR2 μ n ξ (u x) (v x)) ^ 3) * ξ ^ 4 -
      4 * (n : ℝ) ^ (2 / 3 : ℝ) * v x ^ 2 / (1 - μ) ^ (1 / 3 : ℝ) * ξ ^ 4) * v x))
    fun_prop (disch := assumption)

/-- Continuity of `T ↦ pertGRTBP μ n ξ θ₀ T (U T)` on `[0, T_max]` for `‖U‖ ≤ 1 / 2`. -/
theorem continuousOn_pertGRTBP_comp {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) {T_max : ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 T_max)) (hUnorm : weightedSupNorm n T_max U ≤ 1 / 2) :
    ContinuousOn (fun T ↦ pertGRTBP μ n ξ θ₀ T (U T)) (Set.Icc 0 T_max) := by
  rw [funext fun T ↦ pertGRTBP_def μ n ξ θ₀ T (U T)]
  exact (continuousOn_unpertG0_comp n ξ θ₀ hU).add
    (continuousOn_pertG1RTBP_comp hμ hn hξ θ₀ hU hUnorm)

/-- Continuity of `T ↦ pertG1Hill n ξ θ₀ T (U T)` on `[0, T_max]`. -/
theorem continuousOn_pertG1Hill_comp (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 T_max)) :
    ContinuousOn (fun T ↦ pertG1Hill n ξ θ₀ T (U T)) (Set.Icc 0 T_max) := by
  set s := Set.Icc (0 : ℝ) T_max
  let u : s → ℝ := fun x ↦ unpertEjection n ξ θ₀ x.1 0 + U x.1 0
  let v : s → ℝ := fun x ↦ unpertEjection n ξ θ₀ x.1 1 + U x.1 1
  have hu : Continuous u :=
    (((continuous_pi_iff.mp (continuous_unpertEjection n ξ θ₀)) 0).comp continuous_subtype_val).add
      (continuous_subtype_of_continuousOn (continuousOn_pi.mp hU 0))
  have hv : Continuous v :=
    (((continuous_pi_iff.mp (continuous_unpertEjection n ξ θ₀)) 1).comp continuous_subtype_val).add
      (continuous_subtype_of_continuousOn (continuousOn_pi.mp hU 1))
  rw [continuousOn_pi]; intro i; refine continuousOn_of_continuous_subtype ?_
  fin_cases i
  · simp only [Fin.zero_eta, pertG1Hill_apply_zero]; exact continuous_const
  · simp only [Fin.mk_one, pertG1Hill_apply_one]; exact continuous_const
  · change Continuous (fun x : s ↦ pertG1Hill n ξ θ₀ x.1 (U x.1) 2)
    simp only [pertG1Hill_apply, leadF1_apply_two]
    change Continuous (fun x : s ↦ 24 * (u x ^ 4 - 2 * u x ^ 2 * v x ^ 2 - v x ^ 4) * u x * ξ ^ 6)
    fun_prop
  · change Continuous (fun x : s ↦ pertG1Hill n ξ θ₀ x.1 (U x.1) 3)
    simp only [pertG1Hill_apply, leadF1_apply_three]
    change Continuous (fun x : s ↦ 24 * (v x ^ 4 - 2 * u x ^ 2 * v x ^ 2 - u x ^ 4) * v x * ξ ^ 6)
    fun_prop

/-- Continuity of `T ↦ pertGHill n ξ θ₀ T (U T)` on `[0, T_max]`. -/
theorem continuousOn_pertGHill_comp (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 T_max)) :
    ContinuousOn (fun T ↦ pertGHill n ξ θ₀ T (U T)) (Set.Icc 0 T_max) := by
  rw [funext fun T ↦ pertGHill_def n ξ θ₀ T (U T)]
  exact (continuousOn_unpertG0_comp n ξ θ₀ hU).add (continuousOn_pertG1Hill_comp n ξ θ₀ hU)

/-- Pointwise weighted state-norm Lipschitz bound for `pertG1RTBP` (Lemma 10 ). -/
theorem weightedStateNorm_pertG1RTBP_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ T : ℝ) {u₁ u₂ : Fin 4 → ℝ} {R : ℝ} (hR : R ≤ 1 / 2)
    (hu₁ : weightedStateNorm n u₁ ≤ R) (hu₂ : weightedStateNorm n u₂ ≤ R) :
    weightedStateNorm n (pertG1RTBP μ n ξ θ₀ T u₁ - pertG1RTBP μ n ξ θ₀ T u₂) ≤
      1000000 * μ * |ξ| ^ 6 / (n : ℝ) * weightedStateNorm n (u₁ - u₂) := by
  have hd1 := unpertEjection_add_norm_sq_le_four hn ξ θ₀ T hu₁ hR
  have hd2 := unpertEjection_add_norm_sq_le_four hn ξ θ₀ T hu₂ hR
  have hpos := abs_pos_sum_le_weightedStateNorm hn (u₁ - u₂)
  have hcoord :
      |(unpertEjection n ξ θ₀ T 0 + u₁ 0) - (unpertEjection n ξ θ₀ T 0 + u₂ 0)| +
        |(unpertEjection n ξ θ₀ T 1 + u₁ 1) - (unpertEjection n ξ θ₀ T 1 + u₂ 1)| ≤
      weightedStateNorm n (u₁ - u₂) / (n : ℝ) := by
    simpa [add_sub_add_left_eq_sub] using hpos
  have hl2 := abs_scaledF1_sub_scaledF1_le hμ hn hd1 hd2 hξ 2
  have hl3 := abs_scaledF1_sub_scaledF1_le hμ hn hd1 hd2 hξ 3
  have hb2 : |(pertG1RTBP μ n ξ θ₀ T u₁ - pertG1RTBP μ n ξ θ₀ T u₂) 2| ≤
      500000 * μ * |ξ| ^ 6 / (n : ℝ) * weightedStateNorm n (u₁ - u₂) := by
    simp only [Pi.sub_apply, pertG1RTBP_apply]
    rw [← mul_sub, abs_mul, abs_of_pos hμ.1]
    exact (mul_le_mul_of_nonneg_left
      (hl2.trans (mul_le_mul_of_nonneg_left hcoord (by positivity))) hμ.1.le).trans_eq (by ring)
  have hb3 : |(pertG1RTBP μ n ξ θ₀ T u₁ - pertG1RTBP μ n ξ θ₀ T u₂) 3| ≤
      500000 * μ * |ξ| ^ 6 / (n : ℝ) * weightedStateNorm n (u₁ - u₂) := by
    simp only [Pi.sub_apply, pertG1RTBP_apply]
    rw [← mul_sub, abs_mul, abs_of_pos hμ.1]
    exact (mul_le_mul_of_nonneg_left
      (hl3.trans (mul_le_mul_of_nonneg_left hcoord (by positivity))) hμ.1.le).trans_eq (by ring)
  rw [weightedStateNorm_def]
  simp only [Pi.sub_apply, pertG1RTBP_apply_zero, pertG1RTBP_apply_one, sub_self, abs_zero,
    mul_zero, zero_add]
  exact (add_le_add hb2 hb3).trans_eq (by ring)

/-- Pointwise weighted state-norm Lipschitz bound for `pertG1Hill` (Hill counterpart of
Lemma 10). -/
theorem weightedStateNorm_pertG1Hill_sub_le {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ)
    {u₁ u₂ : Fin 4 → ℝ} {R : ℝ} (hR : R ≤ 1 / 2)
    (hu₁ : weightedStateNorm n u₁ ≤ R) (hu₂ : weightedStateNorm n u₂ ≤ R) :
    weightedStateNorm n (pertG1Hill n ξ θ₀ T u₁ - pertG1Hill n ξ θ₀ T u₂) ≤
      1000000 * |ξ| ^ 6 / (n : ℝ) * weightedStateNorm n (u₁ - u₂) := by
  have hd1 := unpertEjection_add_norm_sq_le_four hn ξ θ₀ T hu₁ hR
  have hd2 := unpertEjection_add_norm_sq_le_four hn ξ θ₀ T hu₂ hR
  have hcoord :
      |(unpertEjection n ξ θ₀ T 0 + u₁ 0) - (unpertEjection n ξ θ₀ T 0 + u₂ 0)| +
        |(unpertEjection n ξ θ₀ T 1 + u₁ 1) - (unpertEjection n ξ θ₀ T 1 + u₂ 1)| ≤
      weightedStateNorm n (u₁ - u₂) / (n : ℝ) := by
    simpa [add_sub_add_left_eq_sub] using abs_pos_sum_le_weightedStateNorm hn (u₁ - u₂)
  have hl2 := (abs_leadF1_sub_leadF1_le (ξ := ξ) hd1 hd2 2).trans
    (mul_le_mul_of_nonneg_left hcoord (by positivity))
  have hl3 := (abs_leadF1_sub_leadF1_le (ξ := ξ) hd1 hd2 3).trans
    (mul_le_mul_of_nonneg_left hcoord (by positivity))
  rw [weightedStateNorm_def]
  simp only [Pi.sub_apply, pertG1Hill_apply_zero, pertG1Hill_apply_one, sub_self, abs_zero,
    mul_zero, zero_add]
  rw [pertG1Hill_apply, pertG1Hill_apply, pertG1Hill_apply, pertG1Hill_apply]
  exact (add_le_add hl2 hl3).trans_eq (by ring)

/-- Function-space Lipschitz bound for `pertG1RTBP` on `weightedSupNorm ≤ R` with `R ≤ 1 / 2`
(Lemma 10 , `main.tex:2395–2403`). -/
theorem weightedSupNorm_pertG1RTBP_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) {T_max R : ℝ} (hR : R ≤ 1 / 2)
    {U₁ U₂ : ℝ → (Fin 4 → ℝ)} (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 T_max))
    (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 T_max))
    (hU₁ : weightedSupNorm n T_max U₁ ≤ R) (hU₂ : weightedSupNorm n T_max U₂ ≤ R) :
    weightedSupNorm n T_max
        (fun T ↦ pertG1RTBP μ n ξ θ₀ T (U₁ T) - pertG1RTBP μ n ξ θ₀ T (U₂ T)) ≤
      1000000 * μ * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) := by
  refine weightedSupNorm_le_of_forall n
    (by positivity [hμ.1.le, weightedSupNorm_nonneg n T_max (U₁ - U₂)]) _ fun T hT ↦ ?_
  have hu₁ := (weightedStateNorm_le_weightedSupNorm n hU₁_cont hT).trans hU₁
  have hu₂ := (weightedStateNorm_le_weightedSupNorm n hU₂_cont hT).trans hU₂
  have hdiff := weightedStateNorm_le_weightedSupNorm n (hU₁_cont.sub hU₂_cont) hT
  refine (weightedStateNorm_pertG1RTBP_sub_le hμ hn hξ θ₀ T hR hu₁ hu₂).trans ?_
  exact mul_le_mul_of_nonneg_left hdiff (by positivity [hμ.1.le])

/-- Function-space Lipschitz bound for `pertG1Hill` on `weightedSupNorm ≤ R` with `R ≤ 1 / 2`
(Hill counterpart of Lemma 10). -/
theorem weightedSupNorm_pertG1Hill_sub_le {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ : ℝ) {T_max R : ℝ}
    (hR : R ≤ 1 / 2) {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 T_max))
    (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 T_max))
    (hU₁ : weightedSupNorm n T_max U₁ ≤ R) (hU₂ : weightedSupNorm n T_max U₂ ≤ R) :
    weightedSupNorm n T_max
        (fun T ↦ pertG1Hill n ξ θ₀ T (U₁ T) - pertG1Hill n ξ θ₀ T (U₂ T)) ≤
      1000000 * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) := by
  refine weightedSupNorm_le_of_forall n
    (by positivity [weightedSupNorm_nonneg n T_max (U₁ - U₂)]) _ fun T hT ↦ ?_
  have hu₁ := (weightedStateNorm_le_weightedSupNorm n hU₁_cont hT).trans hU₁
  have hu₂ := (weightedStateNorm_le_weightedSupNorm n hU₂_cont hT).trans hU₂
  have hdiff := weightedStateNorm_le_weightedSupNorm n (hU₁_cont.sub hU₂_cont) hT
  exact (weightedStateNorm_pertG1Hill_sub_le hn ξ θ₀ T hR hu₁ hu₂).trans
    (mul_le_mul_of_nonneg_left hdiff (by positivity))

/-! ### 3. Lemmas 2, 3, and 4: contraction fixed point and full ejection orbit -/

/-- Uniform first-iteration bound constant `M₁ = 1.2 × 10⁹` in Lemma 2. -/
def pertM1 : ℝ := 1200000000

/-- Definitional value of `pertM1`. -/
theorem pertM1_def : pertM1 = 1200000000 := by rfl

/-- Strict positivity of `pertM1`. -/
theorem pertM1_pos : 0 < pertM1 := by norm_num [pertM1_def]

/-- Uniform Lipschitz constant `M₂ = 3 × 10¹⁰` in Lemma 3. -/
def pertM2 : ℝ := 30000000000

/-- Definitional value of `pertM2`. -/
theorem pertM2_def : pertM2 = 30000000000 := by rfl

/-- Strict positivity of `pertM2`. -/
theorem pertM2_pos : 0 < pertM2 := by norm_num [pertM2_def]

/-- Ordering `pertM1 ≤ pertM2` matching Lemma 3 (`main.tex:1451`). -/
theorem pertM1_le_pertM2 : pertM1 ≤ pertM2 := by norm_num [pertM1_def, pertM2_def]

/-- Uniform small-parameter threshold `ξ₁ = 1 / 200` for Lemmas 3 and 4. -/
def pertXiMax : ℝ := 1 / 200

/-- Definitional value of `pertXiMax`. -/
theorem pertXiMax_def : pertXiMax = 1 / 200 := by rfl

/-- Strict positivity of `pertXiMax`. -/
theorem pertXiMax_pos : 0 < pertXiMax := by norm_num [pertXiMax_def]

/-- Threshold bound `pertXiMax ≤ 1 / 12`. -/
theorem pertXiMax_le_inv_twelve : pertXiMax ≤ 1 / 12 := by norm_num [pertXiMax_def]

/-- Threshold bound `pertXiMax ≤ 1 / 5`. -/
theorem pertXiMax_le_inv_five : pertXiMax ≤ 1 / 5 := by norm_num [pertXiMax_def]

/-- Contraction threshold `pertM2 * pertXiMax ^ 6 < 1 / 2`. -/
theorem pertM2_mul_pertXiMax_pow_six_lt_half : pertM2 * pertXiMax ^ 6 < 1 / 2 := by
  norm_num [pertM2_def, pertXiMax_def]

/-- Ball-radius confinement `2 * pertM1 * pertXiMax ^ 6 ≤ 1 / 2`. -/
theorem two_mul_pertM1_mul_pertXiMax_pow_six_le_half : 2 * pertM1 * pertXiMax ^ 6 ≤ 1 / 2 := by
  norm_num [pertM1_def, pertXiMax_def]

private lemma abs_pow_six_eq (ξ : ℝ) : |ξ| ^ 6 = ξ ^ 6 := by
  rw [show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, sq_abs]

private lemma two_mul_pertM1_mu_xi_pow_six_le_two_fifths {μ ξ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hξ : |ξ| ≤ pertXiMax) : 2 * pertM1 * μ * ξ ^ 6 ≤ 2 / 5 := by
  have hξ6 : ξ ^ 6 ≤ pertXiMax ^ 6 := by
    rw [← abs_pow_six_eq]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
  have h2M1 : 0 ≤ 2 * pertM1 := by positivity [pertM1_pos.le]
  exact (mul_le_mul (mul_le_of_le_one_right h2M1 hμ.2.le) hξ6 (by positivity) h2M1).trans
    (by norm_num [pertM1_def, pertXiMax_def])

private lemma two_mul_pertM1_mu_xi_pow_six_le_half {μ ξ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hξ : |ξ| ≤ pertXiMax) : 2 * pertM1 * μ * ξ ^ 6 ≤ 1 / 2 :=
  (two_mul_pertM1_mu_xi_pow_six_le_two_fifths hμ hξ).trans (by norm_num)

private lemma abs_harmonicFundMat_entry_le (n : ℕ) (T : ℝ) (i j : Fin 4) :
    |harmonicFundMat n T i j| ≤ fundMatBlockScale n i j := by
  have hc := Real.abs_cos_le_one ((n : ℝ) * T); have hs := Real.abs_sin_le_one ((n : ℝ) * T)
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have hdiv : |Real.sin ((n : ℝ) * T) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [abs_div, hn_abs]; exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)
  have hmul : |-(n : ℝ) * Real.sin ((n : ℝ) * T)| ≤ (n : ℝ) := by
    rw [abs_mul, abs_neg, hn_abs]; exact mul_le_of_le_one_right (Nat.cast_nonneg n) hs
  rw [harmonicFundMat_def, fundMatBlockScale_def]
  fin_cases i <;> fin_cases j <;>
    (dsimp [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]
     try dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <;>
    first | exact hc | exact hdiv | exact hmul | simp [Nat.cast_nonneg]

private lemma abs_harmonicFundMatInv_entry_le (n : ℕ) (T : ℝ) (i j : Fin 4) :
    |harmonicFundMatInv n T i j| ≤ fundMatBlockScale n i j := by
  have hc := Real.abs_cos_le_one ((n : ℝ) * T); have hs := Real.abs_sin_le_one ((n : ℝ) * T)
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have hdiv : |-Real.sin ((n : ℝ) * T) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [abs_div, abs_neg, hn_abs]; exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)
  have hmul : |(n : ℝ) * Real.sin ((n : ℝ) * T)| ≤ (n : ℝ) := by
    rw [abs_mul, hn_abs]; exact mul_le_of_le_one_right (Nat.cast_nonneg n) hs
  rw [harmonicFundMatInv_def, fundMatBlockScale_def]
  fin_cases i <;> fin_cases j <;>
    (dsimp [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Matrix.cons_val]
     try dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <;>
    first | exact hc | exact hdiv | exact hmul | simp [Nat.cast_nonneg]

/-- Sharpened entrywise bound `|unpertFundMat i j| ≤ 2 * fundMatBlockScale n i j` for
`|ξ| ≤ 1 / 12` on `[0, 2π]`. -/
theorem abs_unpertFundMat_le_two {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 12)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |unpertFundMat n ξ θ₀ T i j| ≤ 2 * fundMatBlockScale n i j := by
  have hdiff := abs_unpertFundMat_sub_harmonicFundMat_le hn (hξ.trans (by norm_num)) θ₀ hT i j
  have hharm := abs_harmonicFundMat_entry_le n T i j
  have hξ3 : |ξ| ^ 3 ≤ 1 / 1728 :=
    (pow_le_pow_left₀ (abs_nonneg ξ) hξ 3).trans_eq (by norm_num)
  have hS := fundMatBlockScale_nonneg n i j
  have htri : |unpertFundMat n ξ θ₀ T i j| ≤
      |(unpertFundMat n ξ θ₀ T - harmonicFundMat n T) i j| + |harmonicFundMat n T i j| := by
    simpa [Matrix.sub_apply] using
      abs_add_le (unpertFundMat n ξ θ₀ T i j - harmonicFundMat n T i j) (harmonicFundMat n T i j)
  nlinarith

/-- Sharpened entrywise bound `|unpertFundMatInv i j| ≤ 2 * fundMatBlockScale n i j` for
`|ξ| ≤ 1 / 12` on `[0, 2π]`. -/
theorem abs_unpertFundMatInv_le_two {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 12)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) (i j : Fin 4) :
    |unpertFundMatInv n ξ θ₀ T i j| ≤ 2 * fundMatBlockScale n i j := by
  have hdiff := abs_unpertFundMatInv_sub_harmonicFundMatInv_le hn
    (hξ.trans (by norm_num)) θ₀ hT i j
  have hharm := abs_harmonicFundMatInv_entry_le n T i j
  have hξ3 : |ξ| ^ 3 ≤ 1 / 1728 :=
    (pow_le_pow_left₀ (abs_nonneg ξ) hξ 3).trans_eq (by norm_num)
  have hS := fundMatBlockScale_nonneg n i j
  have htri : |unpertFundMatInv n ξ θ₀ T i j| ≤
      |(unpertFundMatInv n ξ θ₀ T - harmonicFundMatInv n T) i j| +
        |harmonicFundMatInv n T i j| := by
    simpa [Matrix.sub_apply] using
      abs_add_le (unpertFundMatInv n ξ θ₀ T i j - harmonicFundMatInv n T i j)
        (harmonicFundMatInv n T i j)
  nlinarith

/-- Weighted state-norm operator bound for any `4 × 4` matrix bounded entrywise by
`B * fundMatBlockScale n i j`. -/
theorem weightedStateNorm_mulVec_of_blockScale_le {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ}
    (hn : 1 ≤ n) {B : ℝ} (hM : ∀ i j, |M i j| ≤ B * fundMatBlockScale n i j) (v : Fin 4 → ℝ) :
    weightedStateNorm n (M *ᵥ v) ≤ 4 * B * weightedStateNorm n v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hrow : ∀ i : Fin 4, |(M *ᵥ v) i| ≤
      B * fundMatBlockScale n i 0 * |v 0| + B * fundMatBlockScale n i 1 * |v 1| +
        B * fundMatBlockScale n i 2 * |v 2| + B * fundMatBlockScale n i 3 * |v 3| := fun i ↦ by
    have ht : ∀ k : Fin 4, |M i k * v k| ≤ B * fundMatBlockScale n i k * |v k| := fun k ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM i k) (abs_nonneg _)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact (abs_add_le _ _).trans <| add_le_add ((abs_add_le _ _).trans <| add_le_add
      ((abs_add_le _ _).trans <| add_le_add (ht 0) (ht 1)) (ht 2)) (ht 3)
  have hs0 := mul_le_mul_of_nonneg_left (hrow 0) (Nat.cast_nonneg n)
  have hs1 := mul_le_mul_of_nonneg_left (hrow 1) (Nat.cast_nonneg n)
  have hs2 := hrow 2; have hs3 := hrow 3
  simp only [fundMatBlockScale_zero_zero, fundMatBlockScale_zero_one, fundMatBlockScale_zero_two,
    fundMatBlockScale_zero_three] at hs0
  simp only [fundMatBlockScale_one_zero, fundMatBlockScale_one_one, fundMatBlockScale_one_two,
    fundMatBlockScale_one_three] at hs1
  simp only [fundMatBlockScale_two_zero, fundMatBlockScale_two_one, fundMatBlockScale_two_two,
    fundMatBlockScale_two_three] at hs2
  simp only [fundMatBlockScale_three_zero, fundMatBlockScale_three_one,
    fundMatBlockScale_three_two, fundMatBlockScale_three_three] at hs3
  have h0' : (n : ℝ) * |(M *ᵥ v) 0| ≤ B * weightedStateNorm n v :=
    hs0.trans_eq (by rw [weightedStateNorm_def]; field_simp [hn_ne])
  have h1' : (n : ℝ) * |(M *ᵥ v) 1| ≤ B * weightedStateNorm n v :=
    hs1.trans_eq (by rw [weightedStateNorm_def]; field_simp [hn_ne])
  have h2' : |(M *ᵥ v) 2| ≤ B * weightedStateNorm n v :=
    hs2.trans_eq (by rw [weightedStateNorm_def]; ring)
  have h3' : |(M *ᵥ v) 3| ≤ B * weightedStateNorm n v :=
    hs3.trans_eq (by rw [weightedStateNorm_def]; ring)
  rw [weightedStateNorm_def]; linarith

private lemma weightedStateNorm_mulVec_le_eight {M : Matrix (Fin 4) (Fin 4) ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hM : ∀ i j, |M i j| ≤ 2 * fundMatBlockScale n i j) (v : Fin 4 → ℝ) :
    weightedStateNorm n (M *ᵥ v) ≤ 8 * weightedStateNorm n v :=
  (weightedStateNorm_mulVec_of_blockScale_le hn hM v).trans_eq (by ring)

/-- Sharpened Duhamel operator norm bound `‖unpertDuhamel g‖ ≤ 64 * T_max * ‖g‖` on `|ξ| ≤ 1 / 12`
and `T_max ≤ 2π`. -/
theorem weightedSupNorm_unpertDuhamel_le_sixty_four {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ}
    (hξ : |ξ| ≤ 1 / 12) (θ₀ : ℝ) {T_max : ℝ} (_hT_max₀ : 0 ≤ T_max)
    (hT_max₁ : T_max ≤ 2 * Real.pi) {g : ℝ → (Fin 4 → ℝ)}
    (hg : ContinuousOn g (Set.Icc 0 T_max)) :
    weightedSupNorm n T_max (unpertDuhamel n ξ θ₀ g) ≤
      64 * T_max * weightedSupNorm n T_max g := by
  set F : ℝ → Fin 4 → ℝ := fun s ↦ unpertFundMatInv n ξ θ₀ s *ᵥ g s
  refine weightedSupNorm_le_of_forall n
    (by positivity [weightedSupNorm_nonneg n T_max g]) _ fun T hT ↦ ?_
  have hT_Icc : T ∈ Set.Icc 0 (2 * Real.pi) := ⟨hT.1, hT.2.trans hT_max₁⟩
  have hX := weightedStateNorm_mulVec_le_eight hn (abs_unpertFundMat_le_two hn hξ θ₀ hT_Icc)
    (fun j ↦ ∫ s in (0 : ℝ)..T, F s j)
  have hint_comp : ∀ j : Fin 4, |(∫ s in (0 : ℝ)..T, F s j)| ≤ ∫ s in (0 : ℝ)..T, |F s j| :=
    fun j ↦ intervalIntegral.abs_integral_le_integral_abs hT.1
  have hcontF : ∀ j : Fin 4, ContinuousOn (fun s ↦ F s j) (Set.Icc 0 T) := fun j ↦ by
    have ht : ∀ k : Fin 4, ContinuousOn (fun s ↦ unpertFundMatInv n ξ θ₀ s j k * g s k)
        (Set.Icc 0 T) := fun k ↦
      ((continuous_unpertFundMatInv n ξ θ₀ j k).continuousOn).mul
        (((continuousOn_pi.mp hg) k).mono (Set.Icc_subset_Icc le_rfl hT.2))
    simp only [F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
  have h_abs_int : ∀ j : Fin 4, IntervalIntegrable (fun s ↦ |F s j|) MeasureTheory.volume 0 T :=
    fun j ↦ (hcontF j).abs.intervalIntegrable_of_Icc hT.1
  have hle_pt : ∀ s ∈ Set.Icc 0 T,
      (n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3| ≤
        8 * weightedSupNorm n T_max g := fun s hs ↦ by
    have hs_max : s ∈ Set.Icc 0 T_max := ⟨hs.1, hs.2.trans hT.2⟩
    have hs_2pi : s ∈ Set.Icc 0 (2 * Real.pi) := ⟨hs.1, hs.2.trans (hT.2.trans hT_max₁)⟩
    have hinv := weightedStateNorm_mulVec_le_eight hn (abs_unpertFundMatInv_le_two hn hξ θ₀ hs_2pi)
      (g s)
    have hg_le := weightedStateNorm_le_weightedSupNorm n hg hs_max
    rw [weightedStateNorm_def] at hinv; linarith
  have hcomb_int :
      (n : ℝ) * (∫ s in (0 : ℝ)..T, |F s 0|) + (n : ℝ) * (∫ s in (0 : ℝ)..T, |F s 1|) +
        (∫ s in (0 : ℝ)..T, |F s 2|) + (∫ s in (0 : ℝ)..T, |F s 3|) =
      ∫ s in (0 : ℝ)..T, ((n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3|) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((h_abs_int 0).const_mul _) ((h_abs_int 1).const_mul _),
      ← intervalIntegral.integral_add
        (((h_abs_int 0).const_mul _).add ((h_abs_int 1).const_mul _)) (h_abs_int 2),
      ← intervalIntegral.integral_add
        ((((h_abs_int 0).const_mul _).add ((h_abs_int 1).const_mul _)).add (h_abs_int 2))
        (h_abs_int 3)]
  have hsum_int : IntervalIntegrable
      (fun s ↦ (n : ℝ) * |F s 0| + (n : ℝ) * |F s 1| + |F s 2| + |F s 3|)
      MeasureTheory.volume 0 T :=
    ((((h_abs_int 0).const_mul _).add ((h_abs_int 1).const_mul _)).add (h_abs_int 2)).add
      (h_abs_int 3)
  have hmono := intervalIntegral.integral_mono_on hT.1 hsum_int intervalIntegrable_const hle_pt
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have h0 := mul_le_mul_of_nonneg_left (hint_comp 0) (Nat.cast_nonneg n)
  have h1 := mul_le_mul_of_nonneg_left (hint_comp 1) (Nat.cast_nonneg n)
  have h2 := hint_comp 2; have h3 := hint_comp 3
  have hbound : T * (8 * weightedSupNorm n T_max g) ≤ T_max * (8 * weightedSupNorm n T_max g) :=
    mul_le_mul_of_nonneg_right hT.2 (by positivity [weightedSupNorm_nonneg n T_max g])
  have hnorm_int : weightedStateNorm n (fun j ↦ ∫ s in (0 : ℝ)..T, F s j) ≤
      8 * T_max * weightedSupNorm n T_max g := by
    rw [weightedStateNorm_def]; linarith [hcomb_int, hmono, hbound]
  rw [unpertDuhamel_def]
  exact hX.trans ((mul_le_mul_of_nonneg_left hnorm_int (by norm_num)).trans_eq (by ring))

/-- Uniform `O(μ |ξ| ^ 6)` bound on `pertOpHRTBP μ n ξ θ₀ 0` on `[0, 2π]`
(Lemma 2 , `main.tex:1436–1443`). -/
theorem weightedSupNorm_pertOpHRTBP_zero_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5) (θ₀ : ℝ) :
    weightedSupNorm n (2 * Real.pi) (pertOpHRTBP μ n ξ θ₀ 0) ≤ pertM1 * μ * |ξ| ^ 6 := by
  have h0_cont : ContinuousOn (0 : ℝ → (Fin 4 → ℝ)) (Set.Icc 0 (2 * Real.pi)) := continuousOn_const
  have h0_norm : weightedSupNorm n (2 * Real.pi) (0 : ℝ → (Fin 4 → ℝ)) ≤ 1 / 2 := by simp
  have hg_cont := continuousOn_pertGRTBP_comp hμ hn hξ θ₀ h0_cont h0_norm
  have hg_bound : weightedSupNorm n (2 * Real.pi) (fun T ↦ pertGRTBP μ n ξ θ₀ T 0) ≤
      40000 * μ * |ξ| ^ 6 := by
    refine weightedSupNorm_le_of_forall n (by positivity [hμ.1.le]) _ fun T _ ↦ ?_
    have huv : (unpertEjection n ξ θ₀ T 0) ^ 2 + (unpertEjection n ξ θ₀ T 1) ^ 2 ≤ 4 :=
      (unpertEjection_norm_sq_le_one n ξ θ₀ T).trans (by norm_num)
    have hf2 := abs_scaledF1_le hμ hn huv hξ 2
    have hf3 := abs_scaledF1_le hμ hn huv hξ 3
    rw [pertGRTBP_zero, weightedStateNorm_def, pertG1RTBP_apply_zero, pertG1RTBP_apply_one]
    simp only [abs_zero, mul_zero, zero_add, pertG1RTBP_apply, Pi.zero_apply, add_zero,
      abs_mul, abs_of_pos hμ.1]
    nlinarith [hμ.1]
  rw [pertOpHRTBP_def]
  have hduh := weightedSupNorm_unpertDuhamel_le hn hξ θ₀ (by positivity) le_rfl hg_cont
  change weightedSupNorm n (2 * Real.pi) _ ≤ 3136 * (2 * Real.pi) *
    weightedSupNorm n (2 * Real.pi) (fun T ↦ pertGRTBP μ n ξ θ₀ T 0) at hduh
  have hpi := Real.pi_lt_four
  have hnonneg : 0 ≤ μ * |ξ| ^ 6 := by positivity [hμ.1.le]
  rw [pertM1_def]
  nlinarith [weightedSupNorm_nonneg n (2 * Real.pi) (fun T ↦ pertGRTBP μ n ξ θ₀ T 0)]

/-- Existential formulation of Lemma 2 (, `main.tex:1436–1443`). -/
theorem exists_pertOpHRTBP_zero_bound :
    ∃ ξ₀ > 0, ∃ M₁ > 0, ∀ {ξ μ : ℝ} {n : ℕ}, ξ ∈ Set.Ioo 0 ξ₀ → μ ∈ Set.Ioo 0 1 → 1 ≤ n →
      ∀ θ₀ : ℝ, weightedSupNorm n (2 * Real.pi) (pertOpHRTBP μ n ξ θ₀ 0) ≤ M₁ * μ * ξ ^ 6 := by
  refine ⟨1 / 5, by norm_num, pertM1, pertM1_pos, fun {ξ μ n} hξ hμ hn θ₀ ↦ ?_⟩
  rw [← abs_pow_six_eq]
  exact weightedSupNorm_pertOpHRTBP_zero_le hμ hn (by rw [abs_of_pos hξ.1]; exact hξ.2.le) θ₀

/-- Uniform `O(|ξ| ^ 6)` bound on `pertOpHHill n ξ θ₀ 0` on `[0, 2π]` (Hill counterpart of
Lemma 2). -/
theorem weightedSupNorm_pertOpHHill_zero_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 5)
    (θ₀ : ℝ) :
    weightedSupNorm n (2 * Real.pi) (pertOpHHill n ξ θ₀ 0) ≤ pertM1 * |ξ| ^ 6 := by
  have hg_cont := continuousOn_pertGHill_comp n ξ θ₀ (T_max := 2 * Real.pi)
    (U := (0 : ℝ → (Fin 4 → ℝ))) continuousOn_const
  have hg_bound : weightedSupNorm n (2 * Real.pi) (fun T ↦ pertGHill n ξ θ₀ T 0) ≤
      1536 * |ξ| ^ 6 := by
    refine weightedSupNorm_le_of_forall n (by positivity) _ fun T _ ↦ ?_
    have huv : (unpertEjection n ξ θ₀ T 0) ^ 2 + (unpertEjection n ξ θ₀ T 1) ^ 2 ≤ 4 :=
      (unpertEjection_norm_sq_le_one n ξ θ₀ T).trans (by norm_num)
    have hf2 := abs_leadF1_le (ξ := ξ) huv 2
    have hf3 := abs_leadF1_le (ξ := ξ) huv 3
    rw [pertGHill_zero, weightedStateNorm_def, pertG1Hill_apply_zero, pertG1Hill_apply_one]
    simp only [abs_zero, mul_zero, zero_add, pertG1Hill_apply, Pi.zero_apply, add_zero]
    linarith
  rw [pertOpHHill_def]
  have hduh := weightedSupNorm_unpertDuhamel_le hn hξ θ₀ (by positivity) le_rfl hg_cont
  change weightedSupNorm n (2 * Real.pi) _ ≤ 3136 * (2 * Real.pi) *
    weightedSupNorm n (2 * Real.pi) (fun T ↦ pertGHill n ξ θ₀ T 0) at hduh
  have hpi := Real.pi_lt_four
  have hnonneg : 0 ≤ |ξ| ^ 6 := by positivity
  rw [pertM1_def]
  nlinarith [weightedSupNorm_nonneg n (2 * Real.pi) (fun T ↦ pertGHill n ξ θ₀ T 0)]

/-- Combined Lipschitz estimate on `pertGRTBP` (`main.tex:2502–2505`). -/
theorem weightedSupNorm_pertGRTBP_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T_max : ℝ} {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 T_max)) (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 T_max))
    (hU₁ : weightedSupNorm n T_max U₁ ≤ 2 * pertM1 * μ * ξ ^ 6)
    (hU₂ : weightedSupNorm n T_max U₂ ≤ 2 * pertM1 * μ * ξ ^ 6) :
    weightedSupNorm n T_max
        (fun T ↦ pertGRTBP μ n ξ θ₀ T (U₁ T) - pertGRTBP μ n ξ θ₀ T (U₂ T)) ≤
      2200000 * μ * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hR_half : 2 * pertM1 * μ * ξ ^ 6 ≤ 1 / 2 := two_mul_pertM1_mu_xi_pow_six_le_half hμ hξ
  have hg0 := weightedSupNorm_unpertG0_sub_le_of_ball hn hμ hξ5 pertM1_pos.le
    (hR_half.trans (by norm_num)) θ₀ hU₁_cont hU₂_cont hU₁ hU₂
  have hg1 := weightedSupNorm_pertG1RTBP_sub_le hμ hn hξ5 θ₀ hR_half hU₁_cont hU₂_cont hU₁ hU₂
  have hc0 : ContinuousOn
      (fun T ↦ unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₁ T) -
        unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₂ T)) (Set.Icc 0 T_max) :=
    (continuousOn_unpertG0_comp n ξ θ₀ hU₁_cont).sub (continuousOn_unpertG0_comp n ξ θ₀ hU₂_cont)
  have hc1 : ContinuousOn
      (fun T ↦ pertG1RTBP μ n ξ θ₀ T (U₁ T) - pertG1RTBP μ n ξ θ₀ T (U₂ T)) (Set.Icc 0 T_max) :=
    (continuousOn_pertG1RTBP_comp hμ hn hξ5 θ₀ hU₁_cont (hU₁.trans hR_half)).sub
      (continuousOn_pertG1RTBP_comp hμ hn hξ5 θ₀ hU₂_cont (hU₂.trans hR_half))
  have heq : Set.EqOn (fun T ↦ pertGRTBP μ n ξ θ₀ T (U₁ T) - pertGRTBP μ n ξ θ₀ T (U₂ T))
      ((fun T ↦ unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₁ T) -
          unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₂ T)) +
        (fun T ↦ pertG1RTBP μ n ξ θ₀ T (U₁ T) - pertG1RTBP μ n ξ θ₀ T (U₂ T)))
      (Set.Icc 0 T_max) := fun T _ ↦ by
    simp only [pertGRTBP_def, Pi.add_apply]; abel
  rw [weightedSupNorm_congr_on n T_max heq]
  refine (weightedSupNorm_add_le n T_max hc0 hc1).trans ?_
  have hξ3 : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  have hg0' : 8000 * pertM1 * μ / (n : ℝ) * |ξ| ^ 9 * weightedSupNorm n T_max (U₁ - U₂) ≤
      1200000 * μ * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) := by
    rw [show 8000 * pertM1 * μ / (n : ℝ) * |ξ| ^ 9 * weightedSupNorm n T_max (U₁ - U₂) =
        (8000 * pertM1 * |ξ| ^ 3) * (μ * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂))
        by ring,
      show 1200000 * μ * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) =
        1200000 * (μ * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂)) by ring]
    refine mul_le_mul_of_nonneg_right ?_
      (by positivity [hμ.1.le, weightedSupNorm_nonneg n T_max (U₁ - U₂)])
    rw [pertM1_def]; linarith
  exact (add_le_add (hg0.trans hg0') hg1).trans_eq (by ring)

/-- Combined Lipschitz estimate on `pertGHill` (Hill counterpart of `main.tex:2502–2505`). -/
theorem weightedSupNorm_pertGHill_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) {T_max : ℝ} {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 T_max)) (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 T_max))
    (hU₁ : weightedSupNorm n T_max U₁ ≤ 2 * pertM1 * ξ ^ 6)
    (hU₂ : weightedSupNorm n T_max U₂ ≤ 2 * pertM1 * ξ ^ 6) :
    weightedSupNorm n T_max
        (fun T ↦ pertGHill n ξ θ₀ T (U₁ T) - pertGHill n ξ θ₀ T (U₂ T)) ≤
      2200000 * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hξ6_le : ξ ^ 6 ≤ pertXiMax ^ 6 := by
    rw [← abs_pow_six_eq]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
  have hR₀ : 0 ≤ 2 * pertM1 * ξ ^ 6 := by positivity [pertM1_pos.le]
  have hR_half : 2 * pertM1 * ξ ^ 6 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hξ6_le (by positivity [pertM1_pos.le])).trans
      two_mul_pertM1_mul_pertXiMax_pow_six_le_half
  have hg0 := weightedSupNorm_unpertG0_sub_le hn hξ5 θ₀ hR₀ (hR_half.trans (by norm_num))
    hU₁_cont hU₂_cont hU₁ hU₂
  have hg1 := weightedSupNorm_pertG1Hill_sub_le hn ξ θ₀ hR_half hU₁_cont hU₂_cont hU₁ hU₂
  have hc0 : ContinuousOn
      (fun T ↦ unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₁ T) -
        unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₂ T)) (Set.Icc 0 T_max) :=
    (continuousOn_unpertG0_comp n ξ θ₀ hU₁_cont).sub (continuousOn_unpertG0_comp n ξ θ₀ hU₂_cont)
  have hc1 : ContinuousOn
      (fun T ↦ pertG1Hill n ξ θ₀ T (U₁ T) - pertG1Hill n ξ θ₀ T (U₂ T)) (Set.Icc 0 T_max) :=
    (continuousOn_pertG1Hill_comp n ξ θ₀ hU₁_cont).sub
      (continuousOn_pertG1Hill_comp n ξ θ₀ hU₂_cont)
  have heq : Set.EqOn (fun T ↦ pertGHill n ξ θ₀ T (U₁ T) - pertGHill n ξ θ₀ T (U₂ T))
      ((fun T ↦ unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₁ T) -
          unpertG0 n ξ (unpertEjection n ξ θ₀ T) (U₂ T)) +
        (fun T ↦ pertG1Hill n ξ θ₀ T (U₁ T) - pertG1Hill n ξ θ₀ T (U₂ T)))
      (Set.Icc 0 T_max) := fun T _ ↦ by
    simp only [pertGHill_def, Pi.add_apply]; abel
  rw [weightedSupNorm_congr_on n T_max heq]
  refine (weightedSupNorm_add_le n T_max hc0 hc1).trans ?_
  have hξ3 : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  have hg0' : 4000 / (n : ℝ) * (2 * pertM1 * ξ ^ 6) * |ξ| ^ 3 *
      weightedSupNorm n T_max (U₁ - U₂) ≤
      1200000 * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) := by
    rw [← abs_pow_six_eq,
      show 4000 / (n : ℝ) * (2 * pertM1 * |ξ| ^ 6) * |ξ| ^ 3 * weightedSupNorm n T_max (U₁ - U₂) =
        (8000 * pertM1 * |ξ| ^ 3) * (|ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂)) by ring,
      show 1200000 * |ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂) =
        1200000 * (|ξ| ^ 6 / (n : ℝ) * weightedSupNorm n T_max (U₁ - U₂)) by ring]
    refine mul_le_mul_of_nonneg_right ?_
      (by positivity [weightedSupNorm_nonneg n T_max (U₁ - U₂)])
    rw [pertM1_def]; linarith
  exact (add_le_add (hg0.trans hg0') hg1).trans_eq (by ring)

private lemma unpertDuhamel_sub (n : ℕ) (ξ θ₀ : ℝ) {T_max : ℝ} {g₁ g₂ : ℝ → (Fin 4 → ℝ)}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T_max)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T_max))
    {T : ℝ} (hT : T ∈ Set.Icc 0 T_max) :
    unpertDuhamel n ξ θ₀ g₁ T - unpertDuhamel n ξ θ₀ g₂ T =
      unpertDuhamel n ξ θ₀ (g₁ - g₂) T := by
  have hint : ∀ (g : ℝ → (Fin 4 → ℝ)), ContinuousOn g (Set.Icc 0 T_max) → ∀ j : Fin 4,
      IntervalIntegrable (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j)
        MeasureTheory.volume 0 T := fun g hg j ↦ by
    have hc : ContinuousOn (fun s ↦ (unpertFundMatInv n ξ θ₀ s *ᵥ g s) j) (Set.Icc 0 T) := by
      have ht : ∀ k : Fin 4, ContinuousOn (fun s ↦ unpertFundMatInv n ξ θ₀ s j k * g s k)
          (Set.Icc 0 T) := fun k ↦
        ((continuous_unpertFundMatInv n ξ θ₀ j k).continuousOn).mul
          (((continuousOn_pi.mp hg) k).mono (Set.Icc_subset_Icc le_rfl hT.2))
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
    exact hc.intervalIntegrable_of_Icc hT.1
  rw [unpertDuhamel_def, unpertDuhamel_def, unpertDuhamel_def, ← Matrix.mulVec_sub]
  congr 1; ext j; simp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_sub (hint g₁ hg₁ j) (hint g₂ hg₂ j)]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- Lipschitz contraction bound for `pertOpHRTBP` on the closed ball of radius
`2 * pertM1 * μ * ξ ^ 6` (Lemma 3 , `main.tex:1450–1459`). -/
theorem weightedSupNorm_pertOpHRTBP_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 (2 * Real.pi)))
    (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 (2 * Real.pi)))
    (hU₁ : weightedSupNorm n (2 * Real.pi) U₁ ≤ 2 * pertM1 * μ * ξ ^ 6)
    (hU₂ : weightedSupNorm n (2 * Real.pi) U₂ ≤ 2 * pertM1 * μ * ξ ^ 6) :
    weightedSupNorm n (2 * Real.pi) (pertOpHRTBP μ n ξ θ₀ U₁ - pertOpHRTBP μ n ξ θ₀ U₂) ≤
      pertM2 * μ * |ξ| ^ 6 * weightedSupNorm n (2 * Real.pi) (U₁ - U₂) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans pertXiMax_le_inv_twelve
  have hR_half : 2 * pertM1 * μ * ξ ^ 6 ≤ 1 / 2 := two_mul_pertM1_mu_xi_pow_six_le_half hμ hξ
  have hg₁ := continuousOn_pertGRTBP_comp hμ hn hξ5 θ₀ hU₁_cont (hU₁.trans hR_half)
  have hg₂ := continuousOn_pertGRTBP_comp hμ hn hξ5 θ₀ hU₂_cont (hU₂.trans hR_half)
  have heq : Set.EqOn (pertOpHRTBP μ n ξ θ₀ U₁ - pertOpHRTBP μ n ξ θ₀ U₂)
      (unpertDuhamel n ξ θ₀ (fun T ↦ pertGRTBP μ n ξ θ₀ T (U₁ T) - pertGRTBP μ n ξ θ₀ T (U₂ T)))
      (Set.Icc 0 (2 * Real.pi)) := fun T hT ↦ by
    simp only [Pi.sub_apply, pertOpHRTBP_def]
    exact unpertDuhamel_sub n ξ θ₀ hg₁ hg₂ hT
  rw [weightedSupNorm_congr_on n (2 * Real.pi) heq]
  have hduh := weightedSupNorm_unpertDuhamel_le_sixty_four hn hξ12 θ₀ (by positivity) le_rfl
    (hg₁.sub hg₂)
  change weightedSupNorm n (2 * Real.pi)
    (unpertDuhamel n ξ θ₀ (fun T ↦ pertGRTBP μ n ξ θ₀ T (U₁ T) - pertGRTBP μ n ξ θ₀ T (U₂ T))) ≤
    64 * (2 * Real.pi) * weightedSupNorm n (2 * Real.pi)
      (fun T ↦ pertGRTBP μ n ξ θ₀ T (U₁ T) - pertGRTBP μ n ξ θ₀ T (U₂ T)) at hduh
  have hg_sub := (weightedSupNorm_pertGRTBP_sub_le hμ hn hξ θ₀ hU₁_cont hU₂_cont hU₁ hU₂).trans
    (mul_le_mul_of_nonneg_right (div_le_self (by positivity [hμ.1.le]) hn1)
      (weightedSupNorm_nonneg n (2 * Real.pi) (U₁ - U₂)))
  have hpi := Real.pi_lt_four
  have hprod : 0 ≤ μ * |ξ| ^ 6 * weightedSupNorm n (2 * Real.pi) (U₁ - U₂) :=
    by positivity [hμ.1.le, weightedSupNorm_nonneg n (2 * Real.pi) (U₁ - U₂)]
  rw [pertM2_def]
  nlinarith [weightedSupNorm_nonneg n (2 * Real.pi)
    (fun T ↦ pertGRTBP μ n ξ θ₀ T (U₁ T) - pertGRTBP μ n ξ θ₀ T (U₂ T))]

/-- Existential formulation of Lemma 3 (, `main.tex:1450–1459`). -/
theorem exists_pertOpHRTBP_lipschitz_bound :
    ∃ ξ₁ ∈ Set.Ioc 0 (1 / 5), ∃ M₂ ≥ pertM1,
      ∀ {ξ μ : ℝ} {n : ℕ}, ξ ∈ Set.Ioo 0 ξ₁ → μ ∈ Set.Ioo 0 1 → 1 ≤ n →
        ∀ (θ₀ : ℝ) {U₁ U₂ : ℝ → (Fin 4 → ℝ)},
          ContinuousOn U₁ (Set.Icc 0 (2 * Real.pi)) →
          ContinuousOn U₂ (Set.Icc 0 (2 * Real.pi)) →
          weightedSupNorm n (2 * Real.pi) U₁ ≤ 2 * pertM1 * μ * ξ ^ 6 →
          weightedSupNorm n (2 * Real.pi) U₂ ≤ 2 * pertM1 * μ * ξ ^ 6 →
          weightedSupNorm n (2 * Real.pi) (pertOpHRTBP μ n ξ θ₀ U₁ - pertOpHRTBP μ n ξ θ₀ U₂) ≤
            M₂ * μ * ξ ^ 6 * weightedSupNorm n (2 * Real.pi) (U₁ - U₂) := by
  refine ⟨pertXiMax, ⟨pertXiMax_pos, pertXiMax_le_inv_five⟩, pertM2, pertM1_le_pertM2,
    fun {ξ μ n} hξ hμ hn θ₀ {U₁ U₂} hU₁c hU₂c hU₁ hU₂ ↦ ?_⟩
  rw [← abs_pow_six_eq]
  exact weightedSupNorm_pertOpHRTBP_sub_le hμ hn (by rw [abs_of_pos hξ.1]; exact hξ.2.le) θ₀
    hU₁c hU₂c hU₁ hU₂

/-- Lipschitz contraction bound for `pertOpHHill` on the closed ball of radius `2 * pertM1 * ξ ^ 6`
(Hill counterpart of Lemma 3). -/
theorem weightedSupNorm_pertOpHHill_sub_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (hU₁_cont : ContinuousOn U₁ (Set.Icc 0 (2 * Real.pi)))
    (hU₂_cont : ContinuousOn U₂ (Set.Icc 0 (2 * Real.pi)))
    (hU₁ : weightedSupNorm n (2 * Real.pi) U₁ ≤ 2 * pertM1 * ξ ^ 6)
    (hU₂ : weightedSupNorm n (2 * Real.pi) U₂ ≤ 2 * pertM1 * ξ ^ 6) :
    weightedSupNorm n (2 * Real.pi) (pertOpHHill n ξ θ₀ U₁ - pertOpHHill n ξ θ₀ U₂) ≤
      pertM2 * |ξ| ^ 6 * weightedSupNorm n (2 * Real.pi) (U₁ - U₂) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans pertXiMax_le_inv_twelve
  have hg₁ := continuousOn_pertGHill_comp n ξ θ₀ hU₁_cont
  have hg₂ := continuousOn_pertGHill_comp n ξ θ₀ hU₂_cont
  have heq : Set.EqOn (pertOpHHill n ξ θ₀ U₁ - pertOpHHill n ξ θ₀ U₂)
      (unpertDuhamel n ξ θ₀ (fun T ↦ pertGHill n ξ θ₀ T (U₁ T) - pertGHill n ξ θ₀ T (U₂ T)))
      (Set.Icc 0 (2 * Real.pi)) := fun T hT ↦ by
    simp only [Pi.sub_apply, pertOpHHill_def]
    exact unpertDuhamel_sub n ξ θ₀ hg₁ hg₂ hT
  rw [weightedSupNorm_congr_on n (2 * Real.pi) heq]
  have hduh := weightedSupNorm_unpertDuhamel_le_sixty_four hn hξ12 θ₀ (by positivity) le_rfl
    (hg₁.sub hg₂)
  change weightedSupNorm n (2 * Real.pi)
    (unpertDuhamel n ξ θ₀ (fun T ↦ pertGHill n ξ θ₀ T (U₁ T) - pertGHill n ξ θ₀ T (U₂ T))) ≤
    64 * (2 * Real.pi) * weightedSupNorm n (2 * Real.pi)
      (fun T ↦ pertGHill n ξ θ₀ T (U₁ T) - pertGHill n ξ θ₀ T (U₂ T)) at hduh
  have hg_sub := (weightedSupNorm_pertGHill_sub_le hn hξ θ₀ hU₁_cont hU₂_cont hU₁ hU₂).trans
    (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hn1)
      (weightedSupNorm_nonneg n (2 * Real.pi) (U₁ - U₂)))
  have hpi := Real.pi_lt_four
  have hprod : 0 ≤ |ξ| ^ 6 * weightedSupNorm n (2 * Real.pi) (U₁ - U₂) :=
    by positivity [weightedSupNorm_nonneg n (2 * Real.pi) (U₁ - U₂)]
  rw [pertM2_def]
  nlinarith [weightedSupNorm_nonneg n (2 * Real.pi)
    (fun T ↦ pertGHill n ξ θ₀ T (U₁ T) - pertGHill n ξ θ₀ T (U₂ T))]

private lemma exists_pertFixedPointRTBP {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    ∃ U : ℝ → (Fin 4 → ℝ), ContinuousOn U (Set.Icc 0 (2 * Real.pi)) ∧
      weightedSupNorm n (2 * Real.pi) U ≤ 2 * pertM1 * μ * ξ ^ 6 ∧
      (∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHRTBP μ n ξ θ₀ U T = U T) ∧
      (∀ V, ContinuousOn V (Set.Icc 0 (2 * Real.pi)) →
        weightedSupNorm n (2 * Real.pi) V ≤ 2 * pertM1 * μ * ξ ^ 6 →
        (∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHRTBP μ n ξ θ₀ V T = V T) →
        Set.EqOn V U (Set.Icc 0 (2 * Real.pi))) := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hξ6_le : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
  have hR_nonneg : 0 ≤ 2 * pertM1 * μ * ξ ^ 6 := by positivity [pertM1_pos.le, hμ.1.le]
  have hR_half : 2 * pertM1 * μ * ξ ^ 6 ≤ 1 / 2 := two_mul_pertM1_mu_xi_pow_six_le_half hμ hξ
  have hK_half : pertM2 * μ * |ξ| ^ 6 < 1 / 2 :=
    (mul_le_mul (mul_le_of_le_one_right pertM2_pos.le hμ.2.le) hξ6_le
      (by positivity) pertM2_pos.le).trans_lt pertM2_mul_pertXiMax_pow_six_lt_half
  refine exists_fixedPoint_weightedSupNorm_ball hn (by positivity) hR_nonneg
    (by positivity [pertM2_pos.le, hμ.1.le]) (hK_half.trans (by norm_num))
    (pertOpHRTBP μ n ξ θ₀) (fun _ _ heq ↦ pertOpHRTBP_congr_on μ n ξ θ₀ heq)
    (fun U hUc hUn ↦ continuousOn_unpertDuhamel n ξ θ₀ (by positivity)
      (continuousOn_pertGRTBP_comp hμ hn hξ5 θ₀ hUc (hUn.trans hR_half)))
    (fun U hUc hUn ↦ ?_)
    (fun U₁ U₂ hU₁c hU₂c hU₁n hU₂n ↦
      weightedSupNorm_pertOpHRTBP_sub_le hμ hn hξ θ₀ hU₁c hU₂c hU₁n hU₂n)
  have h0c : ContinuousOn (0 : ℝ → (Fin 4 → ℝ)) (Set.Icc 0 (2 * Real.pi)) := continuousOn_const
  have hH0c : ContinuousOn (pertOpHRTBP μ n ξ θ₀ 0) (Set.Icc 0 (2 * Real.pi)) := by
    rw [pertOpHRTBP_def]
    exact continuousOn_unpertDuhamel n ξ θ₀ (by positivity)
      (continuousOn_pertGRTBP_comp hμ hn hξ5 θ₀ h0c (by simp))
  have hHdiffc : ContinuousOn (pertOpHRTBP μ n ξ θ₀ U - pertOpHRTBP μ n ξ θ₀ 0)
      (Set.Icc 0 (2 * Real.pi)) := by
    rw [pertOpHRTBP_def μ n ξ θ₀ U]
    exact (continuousOn_unpertDuhamel n ξ θ₀ (by positivity)
      (continuousOn_pertGRTBP_comp hμ hn hξ5 θ₀ hUc (hUn.trans hR_half))).sub hH0c
  have heq : Set.EqOn (pertOpHRTBP μ n ξ θ₀ U)
      (pertOpHRTBP μ n ξ θ₀ 0 + (pertOpHRTBP μ n ξ θ₀ U - pertOpHRTBP μ n ξ θ₀ 0))
      (Set.Icc 0 (2 * Real.pi)) := fun T _ ↦ by simp
  rw [weightedSupNorm_congr_on n (2 * Real.pi) heq]
  have h0_le := weightedSupNorm_pertOpHRTBP_zero_le hμ hn hξ5 θ₀
  rw [abs_pow_six_eq] at h0_le
  have hlip := weightedSupNorm_pertOpHRTBP_sub_le hμ hn hξ θ₀ hUc h0c hUn
    (by simpa using hR_nonneg)
  have hsub0 : weightedSupNorm n (2 * Real.pi) (U - 0) = weightedSupNorm n (2 * Real.pi) U :=
    weightedSupNorm_congr_on n (2 * Real.pi) fun T _ ↦ by rw [Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [hsub0] at hlip
  have hprod : pertM2 * μ * |ξ| ^ 6 * weightedSupNorm n (2 * Real.pi) U ≤
      (1 / 2) * (2 * pertM1 * μ * ξ ^ 6) :=
    (mul_le_mul hK_half.le hUn (weightedSupNorm_nonneg _ _ _) (by norm_num)).trans_eq (by ring)
  exact (weightedSupNorm_add_le n (2 * Real.pi) hH0c hHdiffc).trans (by linarith)

private lemma exists_pertFixedPointHill {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) :
    ∃ U : ℝ → (Fin 4 → ℝ), ContinuousOn U (Set.Icc 0 (2 * Real.pi)) ∧
      weightedSupNorm n (2 * Real.pi) U ≤ 2 * pertM1 * ξ ^ 6 ∧
      (∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHHill n ξ θ₀ U T = U T) ∧
      (∀ V, ContinuousOn V (Set.Icc 0 (2 * Real.pi)) →
        weightedSupNorm n (2 * Real.pi) V ≤ 2 * pertM1 * ξ ^ 6 →
        (∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHHill n ξ θ₀ V T = V T) →
        Set.EqOn V U (Set.Icc 0 (2 * Real.pi))) := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hξ6_le : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
  have hR_nonneg : 0 ≤ 2 * pertM1 * ξ ^ 6 := by positivity [pertM1_pos.le]
  have hK_half : pertM2 * |ξ| ^ 6 < 1 / 2 :=
    (mul_le_mul_of_nonneg_left hξ6_le pertM2_pos.le).trans_lt pertM2_mul_pertXiMax_pow_six_lt_half
  refine exists_fixedPoint_weightedSupNorm_ball hn (by positivity) hR_nonneg
    (by positivity [pertM2_pos.le]) (hK_half.trans (by norm_num))
    (pertOpHHill n ξ θ₀) (fun _ _ heq ↦ pertOpHHill_congr_on n ξ θ₀ heq)
    (fun U hUc _ ↦ by
      rw [pertOpHHill_def]
      exact continuousOn_unpertDuhamel n ξ θ₀ (by positivity)
        (continuousOn_pertGHill_comp n ξ θ₀ hUc))
    (fun U hUc hUn ↦ ?_)
    (fun U₁ U₂ hU₁c hU₂c hU₁n hU₂n ↦
      weightedSupNorm_pertOpHHill_sub_le hn hξ θ₀ hU₁c hU₂c hU₁n hU₂n)
  have h0c : ContinuousOn (0 : ℝ → (Fin 4 → ℝ)) (Set.Icc 0 (2 * Real.pi)) := continuousOn_const
  have hH0c : ContinuousOn (pertOpHHill n ξ θ₀ 0) (Set.Icc 0 (2 * Real.pi)) := by
    rw [pertOpHHill_def]
    exact continuousOn_unpertDuhamel n ξ θ₀ (by positivity) (continuousOn_pertGHill_comp n ξ θ₀ h0c)
  have hHdiffc : ContinuousOn (pertOpHHill n ξ θ₀ U - pertOpHHill n ξ θ₀ 0)
      (Set.Icc 0 (2 * Real.pi)) := by
    rw [pertOpHHill_def n ξ θ₀ U]
    exact (continuousOn_unpertDuhamel n ξ θ₀ (by positivity)
      (continuousOn_pertGHill_comp n ξ θ₀ hUc)).sub hH0c
  have heq : Set.EqOn (pertOpHHill n ξ θ₀ U)
      (pertOpHHill n ξ θ₀ 0 + (pertOpHHill n ξ θ₀ U - pertOpHHill n ξ θ₀ 0))
      (Set.Icc 0 (2 * Real.pi)) := fun T _ ↦ by simp
  rw [weightedSupNorm_congr_on n (2 * Real.pi) heq]
  have h0_le := weightedSupNorm_pertOpHHill_zero_le hn hξ5 θ₀
  rw [abs_pow_six_eq] at h0_le
  have hlip := weightedSupNorm_pertOpHHill_sub_le hn hξ θ₀ hUc h0c hUn (by simpa using hR_nonneg)
  have hsub0 : weightedSupNorm n (2 * Real.pi) (U - 0) = weightedSupNorm n (2 * Real.pi) U :=
    weightedSupNorm_congr_on n (2 * Real.pi) fun T _ ↦ by rw [Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [hsub0] at hlip
  have hprod : pertM2 * |ξ| ^ 6 * weightedSupNorm n (2 * Real.pi) U ≤
      (1 / 2) * (2 * pertM1 * ξ ^ 6) :=
    (mul_le_mul hK_half.le hUn (weightedSupNorm_nonneg _ _ _) (by norm_num)).trans_eq (by ring)
  exact (weightedSupNorm_add_le n (2 * Real.pi) hH0c hHdiffc).trans (by linarith)

/-- Perturbed ejection remainder `U₁^e(θ₀, T)` solving `U₁^e = H{U₁^e}` in the RTBP
(Lemma 4 , `main.tex:1467–1486`). -/
def pertFixedPointRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) : ℝ → (Fin 4 → ℝ) :=
  if h : μ ∈ Set.Ioo 0 1 ∧ 1 ≤ n ∧ |ξ| ≤ pertXiMax then
    Classical.choose (exists_pertFixedPointRTBP h.1 h.2.1 h.2.2 θ₀)
  else 0

/-- Perturbed ejection remainder `U₁^e(θ₀, T)` solving `U₁^e = H_Hill{U₁^e}` in the Hill problem. -/
def pertFixedPointHill (n : ℕ) (ξ θ₀ : ℝ) : ℝ → (Fin 4 → ℝ) :=
  if h : 1 ≤ n ∧ |ξ| ≤ pertXiMax then
    Classical.choose (exists_pertFixedPointHill h.1 h.2 θ₀)
  else 0

/-- Complete existence, ball confinement, fixed-point, and uniqueness specification for
`pertFixedPointRTBP` (Lemma 4 ). -/
theorem pertFixedPointRTBP_spec {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    ContinuousOn (pertFixedPointRTBP μ n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) ∧
      weightedSupNorm n (2 * Real.pi) (pertFixedPointRTBP μ n ξ θ₀) ≤ 2 * pertM1 * μ * ξ ^ 6 ∧
      (∀ T ∈ Set.Icc 0 (2 * Real.pi),
        pertOpHRTBP μ n ξ θ₀ (pertFixedPointRTBP μ n ξ θ₀) T = pertFixedPointRTBP μ n ξ θ₀ T) ∧
      (∀ V, ContinuousOn V (Set.Icc 0 (2 * Real.pi)) →
        weightedSupNorm n (2 * Real.pi) V ≤ 2 * pertM1 * μ * ξ ^ 6 →
        (∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHRTBP μ n ξ θ₀ V T = V T) →
        Set.EqOn V (pertFixedPointRTBP μ n ξ θ₀) (Set.Icc 0 (2 * Real.pi))) := by
  simpa only [pertFixedPointRTBP, hμ, hn, hξ, and_self, ↓reduceDIte] using
    Classical.choose_spec (exists_pertFixedPointRTBP hμ hn hξ θ₀)

/-- Complete existence, ball confinement, fixed-point, and uniqueness specification for
`pertFixedPointHill` (Hill counterpart of Lemma 4). -/
theorem pertFixedPointHill_spec {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    ContinuousOn (pertFixedPointHill n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) ∧
      weightedSupNorm n (2 * Real.pi) (pertFixedPointHill n ξ θ₀) ≤ 2 * pertM1 * ξ ^ 6 ∧
      (∀ T ∈ Set.Icc 0 (2 * Real.pi),
        pertOpHHill n ξ θ₀ (pertFixedPointHill n ξ θ₀) T = pertFixedPointHill n ξ θ₀ T) ∧
      (∀ V, ContinuousOn V (Set.Icc 0 (2 * Real.pi)) →
        weightedSupNorm n (2 * Real.pi) V ≤ 2 * pertM1 * ξ ^ 6 →
        (∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHHill n ξ θ₀ V T = V T) →
        Set.EqOn V (pertFixedPointHill n ξ θ₀) (Set.Icc 0 (2 * Real.pi))) := by
  simpa only [pertFixedPointHill, hn, hξ, and_self, ↓reduceDIte] using
    Classical.choose_spec (exists_pertFixedPointHill hn hξ θ₀)

/-- Zero fallback of `pertFixedPointRTBP` outside the contraction parameter regime. -/
theorem pertFixedPointRTBP_of_not {μ : ℝ} {n : ℕ} {ξ : ℝ}
    (h : ¬ (μ ∈ Set.Ioo 0 1 ∧ 1 ≤ n ∧ |ξ| ≤ pertXiMax)) (θ₀ : ℝ) :
    pertFixedPointRTBP μ n ξ θ₀ = 0 := by
  simp only [pertFixedPointRTBP, h, ↓reduceDIte]

/-- Zero fallback of `pertFixedPointHill` outside the contraction parameter regime. -/
theorem pertFixedPointHill_of_not {n : ℕ} {ξ : ℝ}
    (h : ¬ (1 ≤ n ∧ |ξ| ≤ pertXiMax)) (θ₀ : ℝ) :
    pertFixedPointHill n ξ θ₀ = 0 := by
  simp only [pertFixedPointHill, h, ↓reduceDIte]

/-- Continuity of `pertFixedPointRTBP` on `[0, 2π]`. -/
theorem continuousOn_pertFixedPointRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    ContinuousOn (pertFixedPointRTBP μ n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) := by
  by_cases h : μ ∈ Set.Ioo 0 1 ∧ 1 ≤ n ∧ |ξ| ≤ pertXiMax
  · exact (pertFixedPointRTBP_spec h.1 h.2.1 h.2.2 θ₀).1
  · rw [pertFixedPointRTBP_of_not h θ₀]; exact continuousOn_const

/-- Continuity of `pertFixedPointHill` on `[0, 2π]`. -/
theorem continuousOn_pertFixedPointHill (n : ℕ) (ξ θ₀ : ℝ) :
    ContinuousOn (pertFixedPointHill n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) := by
  by_cases h : 1 ≤ n ∧ |ξ| ≤ pertXiMax
  · exact (pertFixedPointHill_spec h.1 h.2 θ₀).1
  · rw [pertFixedPointHill_of_not h θ₀]; exact continuousOn_const

/-- Ball bound `weightedSupNorm n (2π) (pertFixedPointRTBP μ n ξ θ₀) ≤ 2 * pertM1 * μ * ξ ^ 6`. -/
theorem weightedSupNorm_pertFixedPointRTBP_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedSupNorm n (2 * Real.pi) (pertFixedPointRTBP μ n ξ θ₀) ≤ 2 * pertM1 * μ * ξ ^ 6 :=
  (pertFixedPointRTBP_spec hμ hn hξ θ₀).2.1

/-- Ball bound `weightedSupNorm n (2π) (pertFixedPointHill n ξ θ₀) ≤ 2 * pertM1 * ξ ^ 6`. -/
theorem weightedSupNorm_pertFixedPointHill_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) :
    weightedSupNorm n (2 * Real.pi) (pertFixedPointHill n ξ θ₀) ≤ 2 * pertM1 * ξ ^ 6 :=
  (pertFixedPointHill_spec hn hξ θ₀).2.1

/-- Fixed-point identity `pertOpHRTBP μ n ξ θ₀ U₁^e T = U₁^e T` on `[0, 2π]`. -/
theorem pertFixedPointRTBP_fixed {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    pertOpHRTBP μ n ξ θ₀ (pertFixedPointRTBP μ n ξ θ₀) T = pertFixedPointRTBP μ n ξ θ₀ T :=
  (pertFixedPointRTBP_spec hμ hn hξ θ₀).2.2.1 T hT

/-- Fixed-point identity `pertOpHHill n ξ θ₀ U₁^e T = U₁^e T` on `[0, 2π]`. -/
theorem pertFixedPointHill_fixed {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ)
    {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    pertOpHHill n ξ θ₀ (pertFixedPointHill n ξ θ₀) T = pertFixedPointHill n ξ θ₀ T :=
  (pertFixedPointHill_spec hn hξ θ₀).2.2.1 T hT

/-- Uniqueness of `pertFixedPointRTBP` in the closed ball of radius `2 * pertM1 * μ * ξ ^ 6`. -/
theorem pertFixedPointRTBP_unique {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {V : ℝ → (Fin 4 → ℝ)}
    (hVc : ContinuousOn V (Set.Icc 0 (2 * Real.pi)))
    (hVR : weightedSupNorm n (2 * Real.pi) V ≤ 2 * pertM1 * μ * ξ ^ 6)
    (hVfp : ∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHRTBP μ n ξ θ₀ V T = V T) :
    Set.EqOn V (pertFixedPointRTBP μ n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) :=
  (pertFixedPointRTBP_spec hμ hn hξ θ₀).2.2.2 V hVc hVR hVfp

/-- Uniqueness of `pertFixedPointHill` in the closed ball of radius `2 * pertM1 * ξ ^ 6`. -/
theorem pertFixedPointHill_unique {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ)
    {V : ℝ → (Fin 4 → ℝ)} (hVc : ContinuousOn V (Set.Icc 0 (2 * Real.pi)))
    (hVR : weightedSupNorm n (2 * Real.pi) V ≤ 2 * pertM1 * ξ ^ 6)
    (hVfp : ∀ T ∈ Set.Icc 0 (2 * Real.pi), pertOpHHill n ξ θ₀ V T = V T) :
    Set.EqOn V (pertFixedPointHill n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) :=
  (pertFixedPointHill_spec hn hξ θ₀).2.2.2 V hVc hVR hVfp

/-- Initial value `pertFixedPointRTBP μ n ξ θ₀ 0 = 0` at `T = 0`. -/
@[simp] theorem pertFixedPointRTBP_zero_time (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    pertFixedPointRTBP μ n ξ θ₀ 0 = 0 := by
  by_cases h : μ ∈ Set.Ioo 0 1 ∧ 1 ≤ n ∧ |ξ| ≤ pertXiMax
  · rw [← pertFixedPointRTBP_fixed h.1 h.2.1 h.2.2 θ₀ ⟨le_rfl, by positivity⟩,
      pertOpHRTBP_zero_time]
  · simp only [pertFixedPointRTBP, h, ↓reduceDIte, Pi.zero_apply]

/-- Initial value `pertFixedPointHill n ξ θ₀ 0 = 0` at `T = 0`. -/
@[simp] theorem pertFixedPointHill_zero_time (n : ℕ) (ξ θ₀ : ℝ) :
    pertFixedPointHill n ξ θ₀ 0 = 0 := by
  by_cases h : 1 ≤ n ∧ |ξ| ≤ pertXiMax
  · rw [← pertFixedPointHill_fixed h.1 h.2 θ₀ ⟨le_rfl, by positivity⟩, pertOpHHill_zero_time]
  · simp only [pertFixedPointHill, h, ↓reduceDIte, Pi.zero_apply]

/-- First-iteration error bound `‖U₁^e - H{0}‖ ≤ 2 M₁ M₂ μ² ξ¹²` in the RTBP
(`main.tex:1495–1506`). -/
theorem weightedSupNorm_pertFixedPointRTBP_sub_pertOpHRTBP_zero_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedSupNorm n (2 * Real.pi) (pertFixedPointRTBP μ n ξ θ₀ - pertOpHRTBP μ n ξ θ₀ 0) ≤
      2 * pertM1 * pertM2 * μ ^ 2 * ξ ^ 12 := by
  set U := pertFixedPointRTBP μ n ξ θ₀
  have hUc := continuousOn_pertFixedPointRTBP μ n ξ θ₀
  have hUn := weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀
  have h0n : weightedSupNorm n (2 * Real.pi) (0 : ℝ → (Fin 4 → ℝ)) ≤ 2 * pertM1 * μ * ξ ^ 6 := by
    rw [weightedSupNorm_zero]; positivity [pertM1_pos.le, hμ.1.le]
  have heq : Set.EqOn (U - pertOpHRTBP μ n ξ θ₀ 0)
      (pertOpHRTBP μ n ξ θ₀ U - pertOpHRTBP μ n ξ θ₀ 0) (Set.Icc 0 (2 * Real.pi)) :=
    fun T hT ↦ by rw [Pi.sub_apply, Pi.sub_apply, pertFixedPointRTBP_fixed hμ hn hξ θ₀ hT]
  rw [weightedSupNorm_congr_on n (2 * Real.pi) heq]
  have hlip := weightedSupNorm_pertOpHRTBP_sub_le (U₁ := U) (U₂ := 0) hμ hn hξ θ₀
    hUc continuousOn_const hUn h0n
  have hsub0 : weightedSupNorm n (2 * Real.pi) (U - 0) = weightedSupNorm n (2 * Real.pi) U :=
    weightedSupNorm_congr_on n (2 * Real.pi) fun _ _ ↦ by rw [Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [hsub0, abs_pow_six_eq] at hlip
  exact hlip.trans ((mul_le_mul_of_nonneg_left hUn
    (by positivity [pertM2_pos.le, hμ.1.le])).trans_eq (by ring))

/-- First-iteration error bound `‖U₁^e - H_Hill{0}‖ ≤ 2 M₁ M₂ ξ¹²` in the Hill problem. -/
theorem weightedSupNorm_pertFixedPointHill_sub_pertOpHHill_zero_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    weightedSupNorm n (2 * Real.pi) (pertFixedPointHill n ξ θ₀ - pertOpHHill n ξ θ₀ 0) ≤
      2 * pertM1 * pertM2 * ξ ^ 12 := by
  set U := pertFixedPointHill n ξ θ₀
  have hUc := continuousOn_pertFixedPointHill n ξ θ₀
  have hUn := weightedSupNorm_pertFixedPointHill_le hn hξ θ₀
  have h0n : weightedSupNorm n (2 * Real.pi) (0 : ℝ → (Fin 4 → ℝ)) ≤ 2 * pertM1 * ξ ^ 6 := by
    rw [weightedSupNorm_zero]; positivity [pertM1_pos.le]
  have heq : Set.EqOn (U - pertOpHHill n ξ θ₀ 0)
      (pertOpHHill n ξ θ₀ U - pertOpHHill n ξ θ₀ 0) (Set.Icc 0 (2 * Real.pi)) :=
    fun T hT ↦ by rw [Pi.sub_apply, Pi.sub_apply, pertFixedPointHill_fixed hn hξ θ₀ hT]
  rw [weightedSupNorm_congr_on n (2 * Real.pi) heq]
  have hlip := weightedSupNorm_pertOpHHill_sub_le (U₁ := U) (U₂ := 0) hn hξ θ₀
    hUc continuousOn_const hUn h0n
  have hsub0 : weightedSupNorm n (2 * Real.pi) (U - 0) = weightedSupNorm n (2 * Real.pi) U :=
    weightedSupNorm_congr_on n (2 * Real.pi) fun _ _ ↦ by rw [Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [hsub0, abs_pow_six_eq] at hlip
  exact hlip.trans ((mul_le_mul_of_nonneg_left hUn (by positivity [pertM2_pos.le])).trans_eq
    (by ring))

/-- Variational ODE satisfied by `pertFixedPointRTBP` on `[0, 2π]` (`\eqref{eq:u1sysV2}`). -/
theorem hasDerivWithinAt_pertFixedPointRTBP {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    HasDerivWithinAt (pertFixedPointRTBP μ n ξ θ₀)
      (unpertDF0 n ξ (unpertEjection n ξ θ₀ T) (pertFixedPointRTBP μ n ξ θ₀ T) +
        pertGRTBP μ n ξ θ₀ T (pertFixedPointRTBP μ n ξ θ₀ T))
      (Set.Icc 0 (2 * Real.pi)) T := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hR_half : 2 * pertM1 * μ * ξ ^ 6 ≤ 1 / 2 := two_mul_pertM1_mu_xi_pow_six_le_half hμ hξ
  have hg_cont := continuousOn_pertGRTBP_comp hμ hn hξ5 θ₀
    (continuousOn_pertFixedPointRTBP μ n ξ θ₀)
    ((weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀).trans hR_half)
  have hd := hasDerivWithinAt_unpertDuhamel hn ξ θ₀ (by positivity) hg_cont hT
  rw [← pertOpHRTBP_def, pertFixedPointRTBP_fixed hμ hn hξ θ₀ hT] at hd
  exact hd.congr (fun s hs ↦ (pertFixedPointRTBP_fixed hμ hn hξ θ₀ hs).symm)
    (pertFixedPointRTBP_fixed hμ hn hξ θ₀ hT).symm

/-- Variational ODE satisfied by `pertFixedPointHill` on `[0, 2π]`. -/
theorem hasDerivWithinAt_pertFixedPointHill {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    HasDerivWithinAt (pertFixedPointHill n ξ θ₀)
      (unpertDF0 n ξ (unpertEjection n ξ θ₀ T) (pertFixedPointHill n ξ θ₀ T) +
        pertGHill n ξ θ₀ T (pertFixedPointHill n ξ θ₀ T))
      (Set.Icc 0 (2 * Real.pi)) T := by
  have hg_cont := continuousOn_pertGHill_comp n ξ θ₀ (continuousOn_pertFixedPointHill n ξ θ₀)
  have hd := hasDerivWithinAt_unpertDuhamel hn ξ θ₀ (by positivity) hg_cont hT
  rw [← pertOpHHill_def, pertFixedPointHill_fixed hn hξ θ₀ hT] at hd
  exact hd.congr (fun s hs ↦ (pertFixedPointHill_fixed hn hξ θ₀ hs).symm)
    (pertFixedPointHill_fixed hn hξ θ₀ hT).symm

/-- Full perturbed RTBP ejection trajectory `U^e = U₀^e + U₁^e`. -/
def fullEjectionRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) : Fin 4 → ℝ :=
  unpertEjection n ξ θ₀ T + pertFixedPointRTBP μ n ξ θ₀ T

/-- Definitional expansion of `fullEjectionRTBP`. -/
theorem fullEjectionRTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ T : ℝ) :
    fullEjectionRTBP μ n ξ θ₀ T =
      unpertEjection n ξ θ₀ T + pertFixedPointRTBP μ n ξ θ₀ T := by rfl

/-- Initial value of `fullEjectionRTBP` at `T = 0`. -/
@[simp] theorem fullEjectionRTBP_zero_time (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    fullEjectionRTBP μ n ξ θ₀ 0 =
      ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀] := by
  simp [fullEjectionRTBP_def]

/-- Continuity of `fullEjectionRTBP` on `[0, 2π]`. -/
theorem continuousOn_fullEjectionRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    ContinuousOn (fullEjectionRTBP μ n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) := by
  rw [funext (fullEjectionRTBP_def μ n ξ θ₀)]
  exact (continuous_unpertEjection n ξ θ₀).continuousOn.add
    (continuousOn_pertFixedPointRTBP μ n ξ θ₀)

/-- `fullEjectionRTBP` solves the full scaled RTBP ODE `dU/dT = F₀(U) + μ F₁(U)` on `[0, 2π]`. -/
theorem hasDerivWithinAt_fullEjectionRTBP {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    HasDerivWithinAt (fullEjectionRTBP μ n ξ θ₀)
      (unpertF0 n ξ (fullEjectionRTBP μ n ξ θ₀ T) +
        μ • scaledF1 μ n ξ (fullEjectionRTBP μ n ξ θ₀ T 0) (fullEjectionRTBP μ n ξ θ₀ T 1))
      (Set.Icc 0 (2 * Real.pi)) T := by
  have hd0 := (hasDerivAt_unpertEjection hn ξ θ₀ T).hasDerivWithinAt
    (s := Set.Icc 0 (2 * Real.pi))
  have hd1 := hasDerivWithinAt_pertFixedPointRTBP hμ hn hξ θ₀ hT
  convert hd0.add hd1 using 1
  · funext s; exact fullEjectionRTBP_def μ n ξ θ₀ s
  · simp only [fullEjectionRTBP_def, pertGRTBP_def, unpertG0_def, pertG1RTBP_def, Pi.add_apply]
    abel

/-- Disk bound `(fullEjectionRTBP 0)^2 + (fullEjectionRTBP 1)^2 ≤ 2` on `[0, 2π]`. -/
theorem fullEjectionRTBP_norm_sq_le_two {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    (fullEjectionRTBP μ n ξ θ₀ T 0) ^ 2 + (fullEjectionRTBP μ n ξ θ₀ T 1) ^ 2 ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u := pertFixedPointRTBP μ n ξ θ₀ T
  have hu_norm : weightedStateNorm n u ≤ 2 / 5 :=
    ((weightedStateNorm_le_weightedSupNorm n
      (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hT).trans
      (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀)).trans
      (two_mul_pertM1_mu_xi_pow_six_le_two_fifths hμ hξ)
  have hsum : |u 0| + |u 1| ≤ 2 / 5 :=
    (abs_pos_sum_le_weightedStateNorm hn u).trans
      ((div_le_self (weightedStateNorm_nonneg n u) hn1).trans hu_norm)
  have hsq := unpertEjection_add_norm_sq_le_sq n ξ θ₀ T u
  have hpos : 0 ≤ 1 + |u 0| + |u 1| := by positivity
  simp only [fullEjectionRTBP_def, Pi.add_apply]
  nlinarith

/-- Strict positivity of `scaledR2` along `fullEjectionRTBP` on `[0, 2π]` (no secondary
collision). -/
theorem scaledR2_fullEjectionRTBP_pos {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    0 < scaledR2 μ n ξ (fullEjectionRTBP μ n ξ θ₀ T 0) (fullEjectionRTBP μ n ξ θ₀ T 1) :=
  scaledR2_pos hμ hn ((fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hT).trans (by norm_num))
    (hξ.trans pertXiMax_le_inv_five)

/-- Velocity component bound `|fullEjectionRTBP 2| ≤ 2 * n` on `[0, 2π]`. -/
theorem abs_fullEjectionRTBP_two_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    |fullEjectionRTBP μ n ξ θ₀ T 2| ≤ 2 * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz := abs_unpertEjection_two_le n ξ θ₀ T
  have hu : |pertFixedPointRTBP μ n ξ θ₀ T 2| ≤ 1 / 2 :=
    ((abs_apply_two_le_weightedSupNorm n
      (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hT).trans
      (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀)).trans
      (two_mul_pertM1_mu_xi_pow_six_le_half hμ hξ)
  have hξ3 : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  rw [fullEjectionRTBP_def, Pi.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

/-- Velocity component bound `|fullEjectionRTBP 3| ≤ 2 * n` on `[0, 2π]`. -/
theorem abs_fullEjectionRTBP_three_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Set.Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    |fullEjectionRTBP μ n ξ θ₀ T 3| ≤ 2 * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz := abs_unpertEjection_three_le n ξ θ₀ T
  have hu : |pertFixedPointRTBP μ n ξ θ₀ T 3| ≤ 1 / 2 :=
    ((abs_apply_three_le_weightedSupNorm n
      (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hT).trans
      (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀)).trans
      (two_mul_pertM1_mu_xi_pow_six_le_half hμ hξ)
  have hξ3 : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  rw [fullEjectionRTBP_def, Pi.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

/-- Full perturbed Hill ejection trajectory `U_Hill^e = U₀^e + U_{1,Hill}^e`. -/
def fullEjectionHill (n : ℕ) (ξ θ₀ T : ℝ) : Fin 4 → ℝ :=
  unpertEjection n ξ θ₀ T + pertFixedPointHill n ξ θ₀ T

/-- Definitional expansion of `fullEjectionHill`. -/
theorem fullEjectionHill_def (n : ℕ) (ξ θ₀ T : ℝ) :
    fullEjectionHill n ξ θ₀ T = unpertEjection n ξ θ₀ T + pertFixedPointHill n ξ θ₀ T := by rfl

/-- Initial value of `fullEjectionHill` at `T = 0`. -/
@[simp] theorem fullEjectionHill_zero_time (n : ℕ) (ξ θ₀ : ℝ) :
    fullEjectionHill n ξ θ₀ 0 =
      ![0, 0, (n : ℝ) * Real.cos θ₀, (n : ℝ) * Real.sin θ₀] := by
  simp [fullEjectionHill_def]

/-- Continuity of `fullEjectionHill` on `[0, 2π]`. -/
theorem continuousOn_fullEjectionHill (n : ℕ) (ξ θ₀ : ℝ) :
    ContinuousOn (fullEjectionHill n ξ θ₀) (Set.Icc 0 (2 * Real.pi)) := by
  rw [funext (fullEjectionHill_def n ξ θ₀)]
  exact (continuous_unpertEjection n ξ θ₀).continuousOn.add
    (continuousOn_pertFixedPointHill n ξ θ₀)

/-- `fullEjectionHill` solves the full scaled Hill ODE `dU/dT = F₀(U) + leadF1(U)` on `[0, 2π]`. -/
theorem hasDerivWithinAt_fullEjectionHill {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    HasDerivWithinAt (fullEjectionHill n ξ θ₀)
      (unpertF0 n ξ (fullEjectionHill n ξ θ₀ T) +
        leadF1 ξ (fullEjectionHill n ξ θ₀ T 0) (fullEjectionHill n ξ θ₀ T 1))
      (Set.Icc 0 (2 * Real.pi)) T := by
  have hd0 := (hasDerivAt_unpertEjection hn ξ θ₀ T).hasDerivWithinAt
    (s := Set.Icc 0 (2 * Real.pi))
  have hd1 := hasDerivWithinAt_pertFixedPointHill hn hξ θ₀ hT
  convert hd0.add hd1 using 1
  · funext s; exact fullEjectionHill_def n ξ θ₀ s
  · simp only [fullEjectionHill_def, pertGHill_def, unpertG0_def, pertG1Hill_def, Pi.add_apply]
    abel

/-- Disk bound `(fullEjectionHill 0)^2 + (fullEjectionHill 1)^2 ≤ 2` on `[0, 2π]`. -/
theorem fullEjectionHill_norm_sq_le_two {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    (fullEjectionHill n ξ θ₀ T 0) ^ 2 + (fullEjectionHill n ξ θ₀ T 1) ^ 2 ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u := pertFixedPointHill n ξ θ₀ T
  have hu_norm : weightedStateNorm n u ≤ 2 / 5 := by
    have hpt := (weightedStateNorm_le_weightedSupNorm n
      (continuousOn_pertFixedPointHill n ξ θ₀) hT).trans
      (weightedSupNorm_pertFixedPointHill_le hn hξ θ₀)
    have hξ6 : ξ ^ 6 ≤ pertXiMax ^ 6 := by
      rw [← abs_pow_six_eq]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
    have hnum : 2 * pertM1 * pertXiMax ^ 6 ≤ 2 / 5 := by norm_num [pertM1_def, pertXiMax_def]
    nlinarith [pertM1_pos]
  have hsum : |u 0| + |u 1| ≤ 2 / 5 :=
    (abs_pos_sum_le_weightedStateNorm hn u).trans
      ((div_le_self (weightedStateNorm_nonneg n u) hn1).trans hu_norm)
  have hsq := unpertEjection_add_norm_sq_le_sq n ξ θ₀ T u
  have hpos : 0 ≤ 1 + |u 0| + |u 1| := by positivity
  simp only [fullEjectionHill_def, Pi.add_apply]
  nlinarith

/-- Velocity component bound `|fullEjectionHill 2| ≤ 2 * n` on `[0, 2π]`. -/
theorem abs_fullEjectionHill_two_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    |fullEjectionHill n ξ θ₀ T 2| ≤ 2 * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz := abs_unpertEjection_two_le n ξ θ₀ T
  have hu : |pertFixedPointHill n ξ θ₀ T 2| ≤ 1 / 2 := by
    have hpt := (abs_apply_two_le_weightedSupNorm n
      (continuousOn_pertFixedPointHill n ξ θ₀) hT).trans
      (weightedSupNorm_pertFixedPointHill_le hn hξ θ₀)
    have hξ6 : ξ ^ 6 ≤ pertXiMax ^ 6 := by
      rw [← abs_pow_six_eq]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
    nlinarith [pertM1_pos, two_mul_pertM1_mul_pertXiMax_pow_six_le_half]
  have hξ3 : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  rw [fullEjectionHill_def, Pi.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

/-- Velocity component bound `|fullEjectionHill 3| ≤ 2 * n` on `[0, 2π]`. -/
theorem abs_fullEjectionHill_three_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax)
    (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Set.Icc 0 (2 * Real.pi)) :
    |fullEjectionHill n ξ θ₀ T 3| ≤ 2 * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz := abs_unpertEjection_three_le n ξ θ₀ T
  have hu : |pertFixedPointHill n ξ θ₀ T 3| ≤ 1 / 2 := by
    have hpt := (abs_apply_three_le_weightedSupNorm n
      (continuousOn_pertFixedPointHill n ξ θ₀) hT).trans
      (weightedSupNorm_pertFixedPointHill_le hn hξ θ₀)
    have hξ6 : ξ ^ 6 ≤ pertXiMax ^ 6 := by
      rw [← abs_pow_six_eq]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
    nlinarith [pertM1_pos, two_mul_pertM1_mul_pertXiMax_pow_six_le_half]
  have hξ3 : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  rw [fullEjectionHill_def, Pi.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

end

end Papers.arxiv_2203_02950

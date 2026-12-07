module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Wei, Anna Zhao, "A Non-iterative
   Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation", arXiv:2203.10477v2,
   https://arxiv.org/abs/2203.10477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave1D.Reflection
public import Papers.arxiv_2203_10477.Defs
import PaperLib.Analysis.PDE.Wave1D.Cone

/-!
# Subdomain Update and Multi-Step Time-Marching Loop for Two-Subdomain RSWR (`arXiv:2203.10477v2`)

This module formalizes the subdomain update step, piecewise combination, literal subscript-typo
counterexample, and multi-step time-marching induction from Section 2.5 and Section 2.6 of Fei Wei
and Anna Zhao, *A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for Wave
Equation*, `arXiv:2203.10477v2`.

All results are proved under standard Lean axioms using the characteristic cone uniqueness and
gluing theory from `PaperLib.Analysis.PDE.Wave1D`.

## Main declarations

* `Papers.arxiv_2203_10477.IsUpdatedSol1`, `Papers.arxiv_2203_10477.IsUpdatedSol2`:
  updated subdomain initial-boundary value problems exchanging predictive boundary output fluxes
  across the overlap (`main.tex:493-523`, ,
  ).
* `Papers.arxiv_2203_10477.OverlapPartition2.gluedStepSol`,
  `Papers.arxiv_2203_10477.rswr_update_step_exact`:
  piecewise subdomain combination and exactness of the updated subdomain solutions on
  $[T_{\mathrm{start}}, T_{\mathrm{start}} + \Delta T]$ whenever $\Delta T \le \Delta \tau$
  (`main.tex:471-538`, Eq. (2.14)).
* `Papers.arxiv_2203_10477.IsUpdatedSol2LiteralEq519`,
  `Papers.arxiv_2203_10477.eq_519_literal_typo_counterexample`:
  literal self-coupled reading of `main.tex:519` and a counterexample with $\Delta T < \Delta \tau
  / 2$ demonstrating that `main.tex:519` must couple $\partial_x p_2(t, X_{2A})$ to
  $\partial_x \hat p_1(t, X_{2A})$ rather than $\partial_x \hat p_2(t, X_{2A})$.
* `Papers.arxiv_2203_10477.nextPredSpan`, `Papers.arxiv_2203_10477.nextPredSpan_pos`,
  `Papers.arxiv_2203_10477.IsRSWRStep2`, `Papers.arxiv_2203_10477.rswr_multistep_exact`,
  `Papers.arxiv_2203_10477.rswr_multistep_nonvacuous_witness`:
  adaptive predictive span update, distributed step-to-step loop transition, inductive multi-step
  exactness across $[T_k, T_{k+1}]$ for all $k \le K$, and a concrete two-step ($K = 1$)
  non-vacuity witness with nonzero transmitted interface flux (`main.tex:540-575`,
  ).

## Source correspondence

* `main.tex:464-538`: `IsUpdatedSol1`, `IsUpdatedSol2`,
  `OverlapPartition2.gluedStepSol`, `rswr_update_step_exact`, `IsUpdatedSol2LiteralEq519`,
  `eq_519_literal_typo_counterexample`.
* `main.tex:540-575`: `nextPredSpan`, `nextPredSpan_pos`,
  `IsRSWRStep2`, `rswr_multistep_exact`, `rswr_multistep_nonvacuous_witness`.

## Formalization Notes

* In `main.tex:519`, the Neumann boundary condition at $X_{2A}$
  for the updated right-subdomain problem writes $\partial \hat p_2 / \partial x |_{x = X_{2A}}$
  instead of $\partial \hat p_1 / \partial x |_{x = X_{2A}}$; since $\hat p_2$ imposes homogeneous
  Neumann data at $X_{2A}$, the literal formula forces $\partial_x p_2(t, X_{2A}) = 0$
  (`eq_519_literal_typo_counterexample`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10477

open Filter Function Set Wave1D

/-! ### 1. Subdomain Update and Piecewise Combination -/

/-- Updated solution $p_1$ on subdomain $\Omega_1 = [X_{1A}, X_{1B}]$ over the accepted window
`[T_start, T_start + ΔT]`: $p_1$ solves the 1D wave equation, matches the Cauchy data of `u` at
`T_start`, satisfies the outer Dirichlet boundary condition `f_A` at `X₁A`, and takes its right
Neumann input waveform at `X₁B` from the predictive output waveform of `pHat₂`. -/
def IsUpdatedSol1 (P : OverlapPartition2) (a T_start ΔT : ℝ) (I_u : Set ℝ)
    (f_A : ℝ → ℝ) (u pHat₂ p₁ : ℝ → ℝ → ℝ) : Prop :=
  let I_step := Icc T_start (T_start + ΔT)
  IsWave1DSolOn a I_step P.subdomain1 p₁ ∧
    (∀ x ∈ P.subdomain1, p₁ T_start x = u T_start x) ∧
    (∀ x ∈ P.subdomain1,
      timeDerivWithin I_step p₁ T_start x = timeDerivWithin I_u u T_start x) ∧
    (∀ t ∈ I_step, p₁ t P.X₁A = f_A t) ∧
    P.boundaryInputWaveform1 I_step p₁ = P.boundaryOutputWaveform2 I_step pHat₂

/-- Definitional unfolding of `IsUpdatedSol1`. -/
theorem isUpdatedSol1_def (P : OverlapPartition2) (a T_start ΔT : ℝ) (I_u : Set ℝ)
    (f_A : ℝ → ℝ) (u pHat₂ p₁ : ℝ → ℝ → ℝ) :
    IsUpdatedSol1 P a T_start ΔT I_u f_A u pHat₂ p₁ =
      (let I_step := Icc T_start (T_start + ΔT)
       IsWave1DSolOn a I_step P.subdomain1 p₁ ∧
         (∀ x ∈ P.subdomain1, p₁ T_start x = u T_start x) ∧
         (∀ x ∈ P.subdomain1,
           timeDerivWithin I_step p₁ T_start x = timeDerivWithin I_u u T_start x) ∧
         (∀ t ∈ I_step, p₁ t P.X₁A = f_A t) ∧
         P.boundaryInputWaveform1 I_step p₁ = P.boundaryOutputWaveform2 I_step pHat₂) := by
  rfl

@[simp, grind =]
theorem isUpdatedSol1_iff {P : OverlapPartition2} {a T_start ΔT : ℝ} {I_u : Set ℝ}
    {f_A : ℝ → ℝ} {u pHat₂ p₁ : ℝ → ℝ → ℝ} :
    IsUpdatedSol1 P a T_start ΔT I_u f_A u pHat₂ p₁ ↔
      IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain1 p₁ ∧
        (∀ x ∈ P.subdomain1, p₁ T_start x = u T_start x) ∧
        (∀ x ∈ P.subdomain1,
          timeDerivWithin (Icc T_start (T_start + ΔT)) p₁ T_start x =
            timeDerivWithin I_u u T_start x) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT), p₁ t P.X₁A = f_A t) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT),
          spaceDerivWithin P.subdomain1 p₁ t P.X₁B =
            spaceDerivWithin P.subdomain2 pHat₂ t P.X₁B) := by
  rw [isUpdatedSol1_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h t ht
    simpa only [P.boundaryInputWaveform1_apply, P.boundaryOutputWaveform2_apply] using
      congrFun h ⟨t, ht⟩
  · intro h
    ext ⟨t, ht⟩
    simpa only [P.boundaryInputWaveform1_apply, P.boundaryOutputWaveform2_apply] using h t ht

/-- Updated solution $p_2$ on subdomain $\Omega_2 = [X_{2A}, X_{2B}]$ over the accepted window
`[T_start, T_start + ΔT]`: $p_2$ solves the 1D wave equation, matches the Cauchy data of `u` at
`T_start`, takes its left Neumann input waveform at `X₂A` from the predictive output waveform of
`pHat₁`, and satisfies the outer Dirichlet boundary condition `f_B` at `X₂B`. -/
def IsUpdatedSol2 (P : OverlapPartition2) (a T_start ΔT : ℝ) (I_u : Set ℝ)
    (f_B : ℝ → ℝ) (u pHat₁ p₂ : ℝ → ℝ → ℝ) : Prop :=
  let I_step := Icc T_start (T_start + ΔT)
  IsWave1DSolOn a I_step P.subdomain2 p₂ ∧
    (∀ x ∈ P.subdomain2, p₂ T_start x = u T_start x) ∧
    (∀ x ∈ P.subdomain2,
      timeDerivWithin I_step p₂ T_start x = timeDerivWithin I_u u T_start x) ∧
    P.boundaryInputWaveform2 I_step p₂ = P.boundaryOutputWaveform1 I_step pHat₁ ∧
    (∀ t ∈ I_step, p₂ t P.X₂B = f_B t)

/-- Definitional unfolding of `IsUpdatedSol2`. -/
theorem isUpdatedSol2_def (P : OverlapPartition2) (a T_start ΔT : ℝ) (I_u : Set ℝ)
    (f_B : ℝ → ℝ) (u pHat₁ p₂ : ℝ → ℝ → ℝ) :
    IsUpdatedSol2 P a T_start ΔT I_u f_B u pHat₁ p₂ =
      (let I_step := Icc T_start (T_start + ΔT)
       IsWave1DSolOn a I_step P.subdomain2 p₂ ∧
         (∀ x ∈ P.subdomain2, p₂ T_start x = u T_start x) ∧
         (∀ x ∈ P.subdomain2,
           timeDerivWithin I_step p₂ T_start x = timeDerivWithin I_u u T_start x) ∧
         P.boundaryInputWaveform2 I_step p₂ = P.boundaryOutputWaveform1 I_step pHat₁ ∧
         (∀ t ∈ I_step, p₂ t P.X₂B = f_B t)) := by
  rfl

@[simp, grind =]
theorem isUpdatedSol2_iff {P : OverlapPartition2} {a T_start ΔT : ℝ} {I_u : Set ℝ}
    {f_B : ℝ → ℝ} {u pHat₁ p₂ : ℝ → ℝ → ℝ} :
    IsUpdatedSol2 P a T_start ΔT I_u f_B u pHat₁ p₂ ↔
      IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain2 p₂ ∧
        (∀ x ∈ P.subdomain2, p₂ T_start x = u T_start x) ∧
        (∀ x ∈ P.subdomain2,
          timeDerivWithin (Icc T_start (T_start + ΔT)) p₂ T_start x =
            timeDerivWithin I_u u T_start x) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT),
          spaceDerivWithin P.subdomain2 p₂ t P.X₂A =
            spaceDerivWithin P.subdomain1 pHat₁ t P.X₂A) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT), p₂ t P.X₂B = f_B t) := by
  rw [isUpdatedSol2_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  constructor
  · intro h t ht
    simpa only [P.boundaryInputWaveform2_apply, P.boundaryOutputWaveform1_apply] using
      congrFun h ⟨t, ht⟩
  · intro h
    ext ⟨t, ht⟩
    simpa only [P.boundaryInputWaveform2_apply, P.boundaryOutputWaveform1_apply] using h t ht

/-- Literal self-coupled reading of the updated $\Omega_2$ problem in which the left Neumann flux
at `X₂A` is equated to $\partial_x \hat p_2(t, X_{2A})$ instead of
$\partial_x \hat p_1(t, X_{2A})$. -/
def IsUpdatedSol2LiteralEq519 (P : OverlapPartition2) (a T_start ΔT : ℝ) (I_u : Set ℝ)
    (f_B : ℝ → ℝ) (u pHat₂ p₂ : ℝ → ℝ → ℝ) : Prop :=
  let I_step := Icc T_start (T_start + ΔT)
  IsWave1DSolOn a I_step P.subdomain2 p₂ ∧
    (∀ x ∈ P.subdomain2, p₂ T_start x = u T_start x) ∧
    (∀ x ∈ P.subdomain2,
      timeDerivWithin I_step p₂ T_start x = timeDerivWithin I_u u T_start x) ∧
    P.boundaryInputWaveform2 I_step p₂ = P.boundaryInputWaveform2 I_step pHat₂ ∧
    (∀ t ∈ I_step, p₂ t P.X₂B = f_B t)

/-- Definitional unfolding of `IsUpdatedSol2LiteralEq519`. -/
theorem isUpdatedSol2LiteralEq519_def (P : OverlapPartition2) (a T_start ΔT : ℝ) (I_u : Set ℝ)
    (f_B : ℝ → ℝ) (u pHat₂ p₂ : ℝ → ℝ → ℝ) :
    IsUpdatedSol2LiteralEq519 P a T_start ΔT I_u f_B u pHat₂ p₂ =
      (let I_step := Icc T_start (T_start + ΔT)
       IsWave1DSolOn a I_step P.subdomain2 p₂ ∧
         (∀ x ∈ P.subdomain2, p₂ T_start x = u T_start x) ∧
         (∀ x ∈ P.subdomain2,
           timeDerivWithin I_step p₂ T_start x = timeDerivWithin I_u u T_start x) ∧
         P.boundaryInputWaveform2 I_step p₂ = P.boundaryInputWaveform2 I_step pHat₂ ∧
         (∀ t ∈ I_step, p₂ t P.X₂B = f_B t)) := by
  rfl

@[simp, grind =]
theorem isUpdatedSol2LiteralEq519_iff {P : OverlapPartition2} {a T_start ΔT : ℝ} {I_u : Set ℝ}
    {f_B : ℝ → ℝ} {u pHat₂ p₂ : ℝ → ℝ → ℝ} :
    IsUpdatedSol2LiteralEq519 P a T_start ΔT I_u f_B u pHat₂ p₂ ↔
      IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain2 p₂ ∧
        (∀ x ∈ P.subdomain2, p₂ T_start x = u T_start x) ∧
        (∀ x ∈ P.subdomain2,
          timeDerivWithin (Icc T_start (T_start + ΔT)) p₂ T_start x =
            timeDerivWithin I_u u T_start x) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT),
          spaceDerivWithin P.subdomain2 p₂ t P.X₂A =
            spaceDerivWithin P.subdomain2 pHat₂ t P.X₂A) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT), p₂ t P.X₂B = f_B t) := by
  rw [isUpdatedSol2LiteralEq519_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  constructor
  · intro h t ht
    simpa only [P.boundaryInputWaveform2_apply] using congrFun h ⟨t, ht⟩
  · intro h
    ext ⟨t, ht⟩
    simpa only [P.boundaryInputWaveform2_apply] using h t ht

/-- Piecewise subdomain combination assembling $p_1$ on $[X_{1A}, X_{1B}]$ and $p_2$ on
$(X_{1B}, X_{2B}]$. -/
def OverlapPartition2.gluedStepSol (P : OverlapPartition2) (p₁ p₂ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x ≤ P.X₁B then p₁ t x else p₂ t x

/-- Definitional unfolding of `OverlapPartition2.gluedStepSol`. -/
theorem OverlapPartition2.gluedStepSol_def (P : OverlapPartition2) (p₁ p₂ : ℝ → ℝ → ℝ) :
    P.gluedStepSol p₁ p₂ = fun t x ↦ if x ≤ P.X₁B then p₁ t x else p₂ t x := by
  rfl

@[simp, grind =]
theorem OverlapPartition2.gluedStepSol_apply (P : OverlapPartition2) (p₁ p₂ : ℝ → ℝ → ℝ)
    (t x : ℝ) :
    P.gluedStepSol p₁ p₂ t x = if x ≤ P.X₁B then p₁ t x else p₂ t x := by
  rfl

/-- Exactness of the two-subdomain RSWR update step: whenever
$0 \le \Delta T \le \Delta T_{\mathrm{pred}}$ and $\Delta T \le \Delta \tau =
(X_{1B} - X_{2A}) / a$ (in particular when $\Delta T < \Delta \tau / 2$), the updated subdomain
solutions $p_1$ and $p_2$ equal the reference wave solution $u$ on $\Omega_1$ and $\Omega_2$
respectively throughout $[T_{\mathrm{start}}, T_{\mathrm{start}} + \Delta T]$, and their piecewise
combination reconstructs $u$ on all of $\Omega$. -/
theorem rswr_update_step_exact (P : OverlapPartition2) {a T_start ΔT ΔT_pred : ℝ} {I_u : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u pHat₁ pHat₂ p₁ p₂ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_nonneg : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_bound : ΔT ≤ P.minTransitTime a)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u) (hUI : UniqueDiffOn ℝ I_u)
    (hu : IsWave1DSolOn a I_u P.domain u)
    (huA : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₁A = f_A t)
    (huB : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t P.X₂B = f_B t)
    (hpHat₁ : IsPredictiveSol1 P a T_start ΔT_pred I_u f_A u pHat₁)
    (hpHat₂ : IsPredictiveSol2 P a T_start ΔT_pred I_u f_B u pHat₂)
    (hp₁ : IsUpdatedSol1 P a T_start ΔT I_u f_A u pHat₂ p₁)
    (hp₂ : IsUpdatedSol2 P a T_start ΔT I_u f_B u pHat₁ p₂) :
    (∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ P.subdomain1, p₁ t x = u t x) ∧
      (∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ P.subdomain2, p₂ t x = u t x) ∧
      (∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ P.domain,
        u t x = if x ≤ P.X₁B then p₁ t x else p₂ t x) := by
  rw [isPredictiveSol1_iff] at hpHat₁
  rw [isPredictiveSol2_iff] at hpHat₂
  rw [isUpdatedSol1_iff] at hp₁
  rw [isUpdatedSol2_iff] at hp₂
  have hsub1 : ∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ P.subdomain1, p₁ t x = u t x := by
    rcases eq_or_lt_of_le hΔT_nonneg with rfl | hΔT_pos
    · intro t ht x hx
      have ht_eq : t = T_start := le_antisymm (by linarith [ht.2]) ht.1
      subst ht_eq
      exact hp₁.2.1 x hx
    · have hΔT_pred_pos : 0 < ΔT_pred := hΔT_pos.trans_le hΔT_pred
      have hU_step : UniqueDiffOn ℝ (Icc T_start (T_start + ΔT)) :=
        uniqueDiffOn_Icc (by linarith)
      have hU_pred : UniqueDiffOn ℝ (Icc T_start (T_start + ΔT_pred)) :=
        uniqueDiffOn_Icc (by linarith)
      have hU_dom : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
      have hU_Ω1 : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
      have hU_Ω2 : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
      have hstep_sub_pred :
          Icc T_start (T_start + ΔT) ⊆ Icc T_start (T_start + ΔT_pred) :=
        Icc_subset_Icc_right (by linarith)
      have hstep_sub_u : Icc T_start (T_start + ΔT) ⊆ I_u :=
        hstep_sub_pred.trans hsubI
      have ht0_step : T_start ∈ Icc T_start (T_start + ΔT) := ⟨le_rfl, by linarith⟩
      have hu_step1 : IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain1 u :=
        hu.mono hU_step hUI hU_Ω1 hU_dom hstep_sub_u P.subdomain1_subset_domain
      have hu_step2 : IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain2 u :=
        hu.mono hU_step hUI hU_Ω2 hU_dom hstep_sub_u P.subdomain2_subset_domain
      have hpHat₂_step : IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain2 pHat₂ :=
        hpHat₂.1.mono hU_step hU_pred hU_Ω2 hU_Ω2 hstep_sub_pred Subset.rfl
      have hwidth : a * ΔT ≤ P.X₁B - P.X₂A := by
        have hbound : ΔT ≤ (P.X₁B - P.X₂A) / a := hΔT_bound
        have hmul := mul_le_mul_of_nonneg_left hbound ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at hmul
      have hflux2 : ∀ t ∈ Icc T_start (T_start + ΔT),
          spaceDerivWithin P.subdomain1 p₁ t P.X₁B =
            spaceDerivWithin P.subdomain1 u t P.X₁B := by
        intro t ht
        have h_in1 := hp₁.2.2.2.2 t ht
        have hcone : P.X₂A + a * (t - T_start) ≤ P.X₁B := by
          have ht_le : a * (t - T_start) ≤ a * ΔT :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2]) ha.le
          linarith
        have h_out2 : spaceDerivWithin P.subdomain2 pHat₂ t P.X₁B =
            spaceDerivWithin P.subdomain2 u t P.X₁B :=
          spaceDerivWithin_eqOn_rightCone_of_isWave1DSolOn ha.le (by linarith) P.lt_sub2
            hpHat₂_step hu_step2 hpHat₂.2.1
            (fun y hy ↦ by
              rw [timeDerivWithin_mono hpHat₂.1.contDiffOn hU_step hU_pred hstep_sub_pred
                ht0_step hy, hpHat₂.2.2.1 y hy,
                timeDerivWithin_mono hu.contDiffOn hU_step hUI hstep_sub_u ht0_step
                  (P.subdomain2_subset_domain hy)])
            (Or.inl fun τ hτ ↦ (hpHat₂.2.2.2.2 τ (hstep_sub_pred hτ)).trans
              (huB τ (hstep_sub_pred hτ)).symm)
            ht ⟨P.lt_overlap.le, P.lt_right.le⟩ hcone
        have h_mono_2 : spaceDerivWithin P.subdomain2 u t P.X₁B =
            spaceDerivWithin P.domain u t P.X₁B :=
          spaceDerivWithin_mono hu.contDiffOn hU_Ω2 hU_dom P.subdomain2_subset_domain
            (hstep_sub_u ht) ⟨P.lt_overlap.le, P.lt_right.le⟩
        have h_mono_1 : spaceDerivWithin P.subdomain1 u t P.X₁B =
            spaceDerivWithin P.domain u t P.X₁B :=
          spaceDerivWithin_mono hu.contDiffOn hU_Ω1 hU_dom P.subdomain1_subset_domain
            (hstep_sub_u ht) ⟨P.lt_sub1.le, le_rfl⟩
        exact h_in1.trans (h_out2.trans (h_mono_2.trans h_mono_1.symm))
      intro t ht x hx
      exact eqOn_of_isWave1DSolOn_eq_bc (by linarith) P.lt_sub1 hp₁.1 hu_step1 hp₁.2.1
        (fun y hy ↦ by
          rw [hp₁.2.2.1 y hy,
            timeDerivWithin_mono hu.contDiffOn hU_step hUI hstep_sub_u ht0_step
              (P.subdomain1_subset_domain hy)])
        (Or.inl fun τ hτ ↦ (hp₁.2.2.2.1 τ hτ).trans (huA τ (hstep_sub_pred hτ)).symm)
        (Or.inr hflux2) ht hx
  have hsub2 : ∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ P.subdomain2, p₂ t x = u t x := by
    rcases eq_or_lt_of_le hΔT_nonneg with rfl | hΔT_pos
    · intro t ht x hx
      have ht_eq : t = T_start := le_antisymm (by linarith [ht.2]) ht.1
      subst ht_eq
      exact hp₂.2.1 x hx
    · have hΔT_pred_pos : 0 < ΔT_pred := hΔT_pos.trans_le hΔT_pred
      have hU_step : UniqueDiffOn ℝ (Icc T_start (T_start + ΔT)) :=
        uniqueDiffOn_Icc (by linarith)
      have hU_pred : UniqueDiffOn ℝ (Icc T_start (T_start + ΔT_pred)) :=
        uniqueDiffOn_Icc (by linarith)
      have hU_dom : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
      have hU_Ω1 : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
      have hU_Ω2 : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
      have hstep_sub_pred :
          Icc T_start (T_start + ΔT) ⊆ Icc T_start (T_start + ΔT_pred) :=
        Icc_subset_Icc_right (by linarith)
      have hstep_sub_u : Icc T_start (T_start + ΔT) ⊆ I_u :=
        hstep_sub_pred.trans hsubI
      have ht0_step : T_start ∈ Icc T_start (T_start + ΔT) := ⟨le_rfl, by linarith⟩
      have hu_step1 : IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain1 u :=
        hu.mono hU_step hUI hU_Ω1 hU_dom hstep_sub_u P.subdomain1_subset_domain
      have hu_step2 : IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain2 u :=
        hu.mono hU_step hUI hU_Ω2 hU_dom hstep_sub_u P.subdomain2_subset_domain
      have hpHat₁_step : IsWave1DSolOn a (Icc T_start (T_start + ΔT)) P.subdomain1 pHat₁ :=
        hpHat₁.1.mono hU_step hU_pred hU_Ω1 hU_Ω1 hstep_sub_pred Subset.rfl
      have hwidth : a * ΔT ≤ P.X₁B - P.X₂A := by
        have hbound : ΔT ≤ (P.X₁B - P.X₂A) / a := hΔT_bound
        have hmul := mul_le_mul_of_nonneg_left hbound ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at hmul
      have hflux1 : ∀ t ∈ Icc T_start (T_start + ΔT),
          spaceDerivWithin P.subdomain2 p₂ t P.X₂A =
            spaceDerivWithin P.subdomain2 u t P.X₂A := by
        intro t ht
        have h_in2 := hp₂.2.2.2.1 t ht
        have hcone : P.X₂A + a * (t - T_start) ≤ P.X₁B := by
          have ht_le : a * (t - T_start) ≤ a * ΔT :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2]) ha.le
          linarith
        have h_out1 : spaceDerivWithin P.subdomain1 pHat₁ t P.X₂A =
            spaceDerivWithin P.subdomain1 u t P.X₂A :=
          spaceDerivWithin_eqOn_leftCone_of_isWave1DSolOn ha.le (by linarith) P.lt_sub1
            hpHat₁_step hu_step1 hpHat₁.2.1
            (fun y hy ↦ by
              rw [timeDerivWithin_mono hpHat₁.1.contDiffOn hU_step hU_pred hstep_sub_pred
                ht0_step hy, hpHat₁.2.2.1 y hy,
                timeDerivWithin_mono hu.contDiffOn hU_step hUI hstep_sub_u ht0_step
                  (P.subdomain1_subset_domain hy)])
            (Or.inl fun τ hτ ↦ (hpHat₁.2.2.2.1 τ (hstep_sub_pred hτ)).trans
              (huA τ (hstep_sub_pred hτ)).symm)
            ht ⟨P.lt_left.le, P.lt_overlap.le⟩ hcone
        have h_mono_1 : spaceDerivWithin P.subdomain1 u t P.X₂A =
            spaceDerivWithin P.domain u t P.X₂A :=
          spaceDerivWithin_mono hu.contDiffOn hU_Ω1 hU_dom P.subdomain1_subset_domain
            (hstep_sub_u ht) ⟨P.lt_left.le, P.lt_overlap.le⟩
        have h_mono_2 : spaceDerivWithin P.subdomain2 u t P.X₂A =
            spaceDerivWithin P.domain u t P.X₂A :=
          spaceDerivWithin_mono hu.contDiffOn hU_Ω2 hU_dom P.subdomain2_subset_domain
            (hstep_sub_u ht) ⟨le_rfl, P.lt_sub2.le⟩
        exact h_in2.trans (h_out1.trans (h_mono_1.trans h_mono_2.symm))
      intro t ht x hx
      exact eqOn_of_isWave1DSolOn_eq_bc (by linarith) P.lt_sub2 hp₂.1 hu_step2 hp₂.2.1
        (fun y hy ↦ by
          rw [hp₂.2.2.1 y hy,
            timeDerivWithin_mono hu.contDiffOn hU_step hUI hstep_sub_u ht0_step
              (P.subdomain2_subset_domain hy)])
        (Or.inr hflux1)
        (Or.inl fun τ hτ ↦ (hp₂.2.2.2.2 τ hτ).trans (huB τ (hstep_sub_pred hτ)).symm) ht hx
  refine ⟨hsub1, hsub2, fun t ht x hx ↦ ?_⟩
  split_ifs with hle
  · exact (hsub1 t ht x ⟨hx.1, hle⟩).symm
  · exact (hsub2 t ht x ⟨P.lt_overlap.le.trans (le_of_not_ge hle), hx.2⟩).symm

private lemma differentiable_posCube : Differentiable ℝ posCube :=
  fun s ↦ (hasDerivAt_posCube s).differentiableAt

/-- Counterexample showing that the literal self-coupled boundary condition at $X_{2A}$ fails even
under the strict time-step bound $\Delta T = 2 / 5 < 1 / 2 = \Delta \tau / 2$: on
$P = \langle 0, 1, 2, 3 \rangle$ with wave speed $a = 1$, $u = \mathrm{rightCausalWave}\; 1\; 0\;
\mathrm{posCube}$, and $T_{\mathrm{start}} = 1$, both predictive problems and the repaired update
problem are satisfied (with $u$ solving `IsUpdatedSol2`), the literal problem
`IsUpdatedSol2LiteralEq519` is also satisfiable, yet no solution $p_2$ of
`IsUpdatedSol2LiteralEq519` can agree with $u$ on $\Omega_2$ at $t = 1 + 2 / 5$. -/
theorem eq_519_literal_typo_counterexample :
    ∃ (P : OverlapPartition2) (u pHat₁ pHat₂ p₂_lit : ℝ → ℝ → ℝ),
      P.X₁A = 0 ∧ P.X₂A = 1 ∧ P.X₁B = 2 ∧ P.X₂B = 3 ∧
      (2 / 5 : ℝ) < P.minTransitTime 1 / 2 ∧
      IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 2) posCube 0 u ∧
      IsPredictiveSol1 P 1 1 (2 / 5) (Icc 0 2) posCube u pHat₁ ∧
      IsPredictiveSol2 P 1 1 (2 / 5) (Icc 0 2) 0 u pHat₂ ∧
      IsUpdatedSol2 P 1 1 (2 / 5) (Icc 0 2) 0 u pHat₁ u ∧
      IsUpdatedSol2LiteralEq519 P 1 1 (2 / 5) (Icc 0 2) 0 u pHat₂ p₂_lit ∧
      ∀ p₂, IsUpdatedSol2LiteralEq519 P 1 1 (2 / 5) (Icc 0 2) 0 u pHat₂ p₂ →
        ∃ x ∈ P.subdomain2, p₂ (1 + 2 / 5) x ≠ u (1 + 2 / 5) x := by
  let P : OverlapPartition2 := ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  let u : ℝ → ℝ → ℝ := rightCausalWave 1 0 posCube
  have hUI : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hU_pred : UniqueDiffOn ℝ (Icc (1 : ℝ) (1 + 2 / 5)) := uniqueDiffOn_Icc (by norm_num)
  have hU_dom : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
  have hU_Ω1 : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
  have hU_Ω2 : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
  have hpos_zero : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have hu_sol : IsWave1DSolOn 1 (Icc 0 2) (Icc 0 3) u :=
    isWave1DSolOn_rightCausalWave contDiff_posCube hUI hU_dom
  have hu_true : IsTrueSolutionOn 1 P.X₁A P.X₂B (Icc 0 2) posCube 0 u := by
    rw [isTrueSolutionOn_iff]
    refine ⟨hu_sol, fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 hx.1,
      fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
        hUI ⟨le_rfl, by norm_num⟩ hx.1,
      fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · change rightCausalWave 1 0 posCube t 0 = posCube t
      rw [rightCausalWave_self, one_mul]
    · change rightCausalWave 1 0 posCube t 3 = 0
      exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])
  have hsub_pred : Icc (1 : ℝ) (1 + 2 / 5) ⊆ Icc (0 : ℝ) 2 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpHat₁ : IsPredictiveSol1 P 1 1 (2 / 5) (Icc 0 2) posCube u u := by
    rw [isPredictiveSol1_iff]
    refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU_pred hU_Ω1,
      fun _ _ ↦ rfl,
      fun x hx ↦ timeDerivWithin_mono hu_sol.contDiffOn hU_pred hUI hsub_pred
        ⟨le_rfl, by norm_num⟩ (P.subdomain1_subset_domain hx),
      fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · change rightCausalWave 1 0 posCube t 0 = posCube t
      rw [rightCausalWave_self, one_mul]
    · change spaceDerivWithin P.subdomain1 (rightCausalWave 1 0 posCube) t 2 = 0
      rw [spaceDerivWithin_rightCausalWave differentiable_posCube hU_Ω1 t ⟨by norm_num, le_rfl⟩,
        deriv_posCube, max_eq_right (by linarith [ht.2])]
      norm_num
  have hpHat₂ : IsPredictiveSol2 P 1 1 (2 / 5) (Icc 0 2) 0 u 0 := by
    rw [isPredictiveSol2_iff]
    refine ⟨IsWave1DSolOn.zero 1 _ _, fun x hx ↦ ?_, fun x hx ↦ ?_, fun t _ ↦ ?_,
      fun _ _ ↦ rfl⟩
    · symm
      exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [hx.1])
    · rw [timeDerivWithin_zero]
      symm
      rw [timeDerivWithin_rightCausalWave differentiable_posCube hUI ⟨by norm_num, by norm_num⟩ x,
        deriv_posCube, max_eq_right (by linarith [hx.1])]
      norm_num
    · exact spaceDerivWithin_zero _ _ _
  have hp₂_rep : IsUpdatedSol2 P 1 1 (2 / 5) (Icc 0 2) 0 u u u := by
    rw [isUpdatedSol2_iff]
    refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU_pred hU_Ω2,
      fun _ _ ↦ rfl,
      fun x hx ↦ timeDerivWithin_mono hu_sol.contDiffOn hU_pred hUI hsub_pred
        ⟨le_rfl, by norm_num⟩ (P.subdomain2_subset_domain hx),
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [spaceDerivWithin_mono hu_sol.contDiffOn hU_Ω2 hU_dom P.subdomain2_subset_domain
          (hsub_pred ht) ⟨le_rfl, P.lt_sub2.le⟩,
        spaceDerivWithin_mono hu_sol.contDiffOn hU_Ω1 hU_dom P.subdomain1_subset_domain
          (hsub_pred ht) ⟨P.lt_left.le, P.lt_overlap.le⟩]
    · change rightCausalWave 1 0 posCube t 3 = 0
      exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])
  have hp₂_lit0 : IsUpdatedSol2LiteralEq519 P 1 1 (2 / 5) (Icc 0 2) 0 u 0 0 := by
    rw [isUpdatedSol2LiteralEq519_iff]
    have hpHat₂' := isPredictiveSol2_iff.mp hpHat₂
    refine ⟨IsWave1DSolOn.zero 1 _ _, hpHat₂'.2.1, hpHat₂'.2.2.1, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨P, u, u, 0, 0, rfl, rfl, rfl, rfl, ?_, hu_true, hpHat₁, hpHat₂, hp₂_rep, hp₂_lit0, ?_⟩
  · change (2 / 5 : ℝ) < ((2 - 1 : ℝ) / 1) / 2
    norm_num
  · intro p₂ hp₂
    rw [isUpdatedSol2LiteralEq519_iff] at hp₂
    by_contra! h_eq
    have ht_end : (1 + 2 / 5 : ℝ) ∈ Icc (1 : ℝ) (1 + 2 / 5) := ⟨by norm_num, le_rfl⟩
    have hx_1 : P.X₂A ∈ P.subdomain2 := ⟨le_rfl, P.lt_sub2.le⟩
    have h_deriv_zero : spaceDerivWithin P.subdomain2 p₂ (1 + 2 / 5) P.X₂A = 0 := by
      have hbc := hp₂.2.2.2.1 (1 + 2 / 5) ht_end
      rw [spaceDerivWithin_zero] at hbc
      exact hbc
    have h_congr :
        spaceDerivWithin P.subdomain2 p₂ (1 + 2 / 5) P.X₂A =
          spaceDerivWithin P.subdomain2 u (1 + 2 / 5) P.X₂A :=
      spaceDerivWithin_congrOn hx_1 h_eq
    have h_deriv_u : spaceDerivWithin P.subdomain2 u (1 + 2 / 5) P.X₂A = -12 / 25 := by
      change spaceDerivWithin P.subdomain2 (rightCausalWave 1 0 posCube) (1 + 2 / 5) 1 = -12 / 25
      rw [spaceDerivWithin_rightCausalWave differentiable_posCube hU_Ω2 (1 + 2 / 5) hx_1,
        deriv_posCube, max_eq_left (by norm_num)]
      norm_num
    linarith

/-! ### 2. Multi-Step RSWR Loop -/

/-- Adaptive predictive time-span update rule $\Delta \hat T_{\mathrm{predict}}^k =
(1 + \beta) \Delta T_{\max}^{k-1}$ for the next loop iteration. -/
def nextPredSpan (β ΔT_prev : ℝ) : ℝ :=
  (1 + β) * ΔT_prev

/-- Definitional unfolding of `nextPredSpan`. -/
theorem nextPredSpan_def : nextPredSpan = fun β ΔT_prev ↦ (1 + β) * ΔT_prev := by
  rfl

@[simp, grind =]
theorem nextPredSpan_apply (β ΔT_prev : ℝ) : nextPredSpan β ΔT_prev = (1 + β) * ΔT_prev := by
  rfl

/-- Positivity of `nextPredSpan β ΔT_prev` when $\beta > -1$ and
$\Delta T_{\mathrm{prev}} > 0$. -/
theorem nextPredSpan_pos {β ΔT_prev : ℝ} (hβ : -1 < β) (hΔ : 0 < ΔT_prev) :
    0 < nextPredSpan β ΔT_prev := by
  rw [nextPredSpan_apply]
  exact mul_pos (by linarith) hΔ

/-- Single distributed RSWR predict-and-update loop iteration `k` on `[T k, T (k + 1)]`: step `0`
initializes from homogeneous Cauchy data, while step `m + 1` initializes its Cauchy data at
`T (m + 1)` from the glued solution `P.gluedStepSol (p₁ m) (p₂ m)` computed on
`[T m, T (m + 1)]`. -/
def IsRSWRStep2 (P : OverlapPartition2) (a : ℝ) (T ΔT_pred : ℕ → ℝ) (f_A f_B : ℝ → ℝ)
    (pHat₁ pHat₂ p₁ p₂ : ℕ → ℝ → ℝ → ℝ) (k : ℕ) : Prop :=
  match k with
  | 0 =>
      IsPredictiveSol1 P a (T 0) (ΔT_pred 0) (Ici 0) f_A 0 (pHat₁ 0) ∧
        IsPredictiveSol2 P a (T 0) (ΔT_pred 0) (Ici 0) f_B 0 (pHat₂ 0) ∧
        IsUpdatedSol1 P a (T 0) (T 1 - T 0) (Ici 0) f_A 0 (pHat₂ 0) (p₁ 0) ∧
        IsUpdatedSol2 P a (T 0) (T 1 - T 0) (Ici 0) f_B 0 (pHat₁ 0) (p₂ 0)
  | m + 1 =>
      let I_prev := Icc (T m) (T (m + 1))
      let u_prev := P.gluedStepSol (p₁ m) (p₂ m)
      IsPredictiveSol1 P a (T (m + 1)) (ΔT_pred (m + 1)) I_prev f_A u_prev (pHat₁ (m + 1)) ∧
        IsPredictiveSol2 P a (T (m + 1)) (ΔT_pred (m + 1)) I_prev f_B u_prev (pHat₂ (m + 1)) ∧
        IsUpdatedSol1 P a (T (m + 1)) (T (m + 2) - T (m + 1)) I_prev f_A u_prev
          (pHat₂ (m + 1)) (p₁ (m + 1)) ∧
        IsUpdatedSol2 P a (T (m + 1)) (T (m + 2) - T (m + 1)) I_prev f_B u_prev
          (pHat₁ (m + 1)) (p₂ (m + 1))

/-- Definitional unfolding of `IsRSWRStep2` at `k = 0`. -/
@[simp, grind =]
theorem isRSWRStep2_zero_iff {P : OverlapPartition2} {a : ℝ} {T ΔT_pred : ℕ → ℝ}
    {f_A f_B : ℝ → ℝ} {pHat₁ pHat₂ p₁ p₂ : ℕ → ℝ → ℝ → ℝ} :
    IsRSWRStep2 P a T ΔT_pred f_A f_B pHat₁ pHat₂ p₁ p₂ 0 ↔
      IsPredictiveSol1 P a (T 0) (ΔT_pred 0) (Ici 0) f_A 0 (pHat₁ 0) ∧
        IsPredictiveSol2 P a (T 0) (ΔT_pred 0) (Ici 0) f_B 0 (pHat₂ 0) ∧
        IsUpdatedSol1 P a (T 0) (T 1 - T 0) (Ici 0) f_A 0 (pHat₂ 0) (p₁ 0) ∧
        IsUpdatedSol2 P a (T 0) (T 1 - T 0) (Ici 0) f_B 0 (pHat₁ 0) (p₂ 0) :=
  Iff.rfl

/-- Definitional unfolding of `IsRSWRStep2` at `k = m + 1`. -/
@[simp, grind =]
theorem isRSWRStep2_succ_iff {P : OverlapPartition2} {a : ℝ} {T ΔT_pred : ℕ → ℝ}
    {f_A f_B : ℝ → ℝ} {pHat₁ pHat₂ p₁ p₂ : ℕ → ℝ → ℝ → ℝ} {m : ℕ} :
    IsRSWRStep2 P a T ΔT_pred f_A f_B pHat₁ pHat₂ p₁ p₂ (m + 1) ↔
      IsPredictiveSol1 P a (T (m + 1)) (ΔT_pred (m + 1)) (Icc (T m) (T (m + 1))) f_A
          (P.gluedStepSol (p₁ m) (p₂ m)) (pHat₁ (m + 1)) ∧
        IsPredictiveSol2 P a (T (m + 1)) (ΔT_pred (m + 1)) (Icc (T m) (T (m + 1))) f_B
          (P.gluedStepSol (p₁ m) (p₂ m)) (pHat₂ (m + 1)) ∧
        IsUpdatedSol1 P a (T (m + 1)) (T (m + 2) - T (m + 1)) (Icc (T m) (T (m + 1))) f_A
          (P.gluedStepSol (p₁ m) (p₂ m)) (pHat₂ (m + 1)) (p₁ (m + 1)) ∧
        IsUpdatedSol2 P a (T (m + 1)) (T (m + 2) - T (m + 1)) (Icc (T m) (T (m + 1))) f_B
          (P.gluedStepSol (p₁ m) (p₂ m)) (pHat₁ (m + 1)) (p₂ (m + 1)) :=
  Iff.rfl

private lemma time_grid_nonneg {T : ℕ → ℝ} {k : ℕ} (hT0 : T 0 = 0)
    (hstep : ∀ j < k, T j < T (j + 1)) : 0 ≤ T k := by
  induction k with
  | zero => exact hT0.symm.le
  | succ m ih =>
      exact (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)).trans
        (hstep m (Nat.lt_succ_self m)).le

/-- Inductive multi-step exactness of the two-subdomain RSWR loop: if $T_0 = 0$, each step
$0 \le k \le K$ advances by $0 < T_{k+1} - T_k \le \min(\Delta T_{\mathrm{pred}, k},
\Delta \tau)$, and `(pHat₁ k, pHat₂ k, p₁ k, p₂ k)` satisfies `IsRSWRStep2`, then on every step
window $[T_k, T_{k+1}]$ ($k \le K$) the updated subdomain solutions $p_{1,k}$, $p_{2,k}$ and their
piecewise combination coincide with the true global wave solution $u$. -/
theorem rswr_multistep_exact (P : OverlapPartition2) {a : ℝ} {T ΔT_pred : ℕ → ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {pHat₁ pHat₂ p₁ p₂ : ℕ → ℝ → ℝ → ℝ} {K : ℕ}
    (ha : 0 < a) (hT0 : T 0 = 0)
    (hT_lt : ∀ k ≤ K, T k < T (k + 1))
    (hΔT_pred : ∀ k ≤ K, T (k + 1) - T k ≤ ΔT_pred k)
    (hΔT_bound : ∀ k ≤ K, T (k + 1) - T k ≤ P.minTransitTime a)
    (hu : IsTrueSolution a P.X₁A P.X₂B f_A f_B u)
    (hstep : ∀ k ≤ K, IsRSWRStep2 P a T ΔT_pred f_A f_B pHat₁ pHat₂ p₁ p₂ k) :
    ∀ k ≤ K, ∀ t ∈ Icc (T k) (T (k + 1)),
      (∀ x ∈ P.subdomain1, p₁ k t x = u t x) ∧
        (∀ x ∈ P.subdomain2, p₂ k t x = u t x) ∧
        (∀ x ∈ P.domain, u t x = if x ≤ P.X₁B then p₁ k t x else p₂ k t x) := by
  rw [isTrueSolution_iff, isTrueSolutionOn_iff] at hu
  have hUI : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  induction K with
  | zero =>
      intro k hk t ht
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      have hs0 := hstep 0 le_rfl
      rw [isRSWRStep2_zero_iff] at hs0
      have hΔ0_pos : 0 < T 1 - T 0 := sub_pos.mpr (hT_lt 0 le_rfl)
      have hsub0 : Icc (T 0) (T 0 + ΔT_pred 0) ⊆ Ici 0 := fun τ hτ ↦ by
        change 0 ≤ τ
        linarith [hτ.1, hT0]
      have hpHat₁_u : IsPredictiveSol1 P a (T 0) (ΔT_pred 0) (Ici 0) f_A u (pHat₁ 0) := by
        rw [isPredictiveSol1_iff] at hs0 ⊢
        refine ⟨hs0.1.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hs0.1.2.2.2.1, hs0.1.2.2.2.2⟩
        · rw [hs0.1.2.1 x hx, hT0, hu.2.1 x (P.subdomain1_subset_domain hx)]
          rfl
        · rw [hs0.1.2.2.1 x hx, timeDerivWithin_zero, hT0,
            hu.2.2.1 x (P.subdomain1_subset_domain hx)]
      have hpHat₂_u : IsPredictiveSol2 P a (T 0) (ΔT_pred 0) (Ici 0) f_B u (pHat₂ 0) := by
        rw [isPredictiveSol2_iff] at hs0 ⊢
        refine ⟨hs0.2.1.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hs0.2.1.2.2.2.1, hs0.2.1.2.2.2.2⟩
        · rw [hs0.2.1.2.1 x hx, hT0, hu.2.1 x (P.subdomain2_subset_domain hx)]
          rfl
        · rw [hs0.2.1.2.2.1 x hx, timeDerivWithin_zero, hT0,
            hu.2.2.1 x (P.subdomain2_subset_domain hx)]
      have hp₁_u : IsUpdatedSol1 P a (T 0) (T 1 - T 0) (Ici 0) f_A u (pHat₂ 0) (p₁ 0) := by
        rw [isUpdatedSol1_iff] at hs0 ⊢
        refine ⟨hs0.2.2.1.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hs0.2.2.1.2.2.2.1,
          hs0.2.2.1.2.2.2.2⟩
        · rw [hs0.2.2.1.2.1 x hx, hT0, hu.2.1 x (P.subdomain1_subset_domain hx)]
          rfl
        · rw [hs0.2.2.1.2.2.1 x hx, timeDerivWithin_zero, hT0,
            hu.2.2.1 x (P.subdomain1_subset_domain hx)]
      have hp₂_u : IsUpdatedSol2 P a (T 0) (T 1 - T 0) (Ici 0) f_B u (pHat₁ 0) (p₂ 0) := by
        rw [isUpdatedSol2_iff] at hs0 ⊢
        refine ⟨hs0.2.2.2.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hs0.2.2.2.2.2.2.1,
          hs0.2.2.2.2.2.2.2⟩
        · rw [hs0.2.2.2.2.1 x hx, hT0, hu.2.1 x (P.subdomain2_subset_domain hx)]
          rfl
        · rw [hs0.2.2.2.2.2.1 x hx, timeDerivWithin_zero, hT0,
            hu.2.2.1 x (P.subdomain2_subset_domain hx)]
      have ht' : t ∈ Icc (T 0) (T 0 + (T 1 - T 0)) := by
        convert ht using 2
        ring
      have hex := rswr_update_step_exact P ha hΔ0_pos.le (hΔT_pred 0 le_rfl)
        (hΔT_bound 0 le_rfl) hsub0 hUI hu.1
        (fun τ hτ ↦ hu.2.2.2.1 τ (hsub0 hτ))
        (fun τ hτ ↦ hu.2.2.2.2 τ (hsub0 hτ))
        hpHat₁_u hpHat₂_u hp₁_u hp₂_u
      exact ⟨hex.1 t ht', hex.2.1 t ht', hex.2.2 t ht'⟩
  | succ m ih =>
      have ih' := ih (fun k hk ↦ hT_lt k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hΔT_pred k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hΔT_bound k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hstep k (Nat.le_succ_of_le hk))
      intro k hk t ht
      rcases Nat.of_le_succ hk with hkm | rfl
      · exact ih' k hkm t ht
      · have hsm := hstep (m + 1) le_rfl
        rw [isRSWRStep2_succ_iff] at hsm
        have hTm_lt : T m < T (m + 1) := hT_lt m (Nat.le_succ m)
        have hTm1_nonneg : 0 ≤ T (m + 1) :=
          time_grid_nonneg hT0 fun j hj ↦ hT_lt j hj.le
        have hTm_nonneg : 0 ≤ T m :=
          time_grid_nonneg hT0 fun j hj ↦ hT_lt j (Nat.le_succ_of_le hj.le)
        have hU_prev : UniqueDiffOn ℝ (Icc (T m) (T (m + 1))) := uniqueDiffOn_Icc hTm_lt
        have hprev_sub_Ici : Icc (T m) (T (m + 1)) ⊆ Ici 0 := fun τ hτ ↦
          hTm_nonneg.trans hτ.1
        have ht_m1_prev : T (m + 1) ∈ Icc (T m) (T (m + 1)) := ⟨hTm_lt.le, le_rfl⟩
        have h_val_eq : ∀ x ∈ P.domain,
            P.gluedStepSol (p₁ m) (p₂ m) (T (m + 1)) x = u (T (m + 1)) x := by
          intro x hx
          rw [OverlapPartition2.gluedStepSol_apply]
          exact ((ih' m le_rfl (T (m + 1)) ht_m1_prev).2.2 x hx).symm
        have h_dt_eq : ∀ x ∈ P.domain,
            timeDerivWithin (Icc (T m) (T (m + 1))) (P.gluedStepSol (p₁ m) (p₂ m))
              (T (m + 1)) x = timeDerivWithin (Ici 0) u (T (m + 1)) x := by
          intro x hx
          have hcongr :
              timeDerivWithin (Icc (T m) (T (m + 1))) (P.gluedStepSol (p₁ m) (p₂ m))
                (T (m + 1)) x =
              timeDerivWithin (Icc (T m) (T (m + 1))) u (T (m + 1)) x :=
            timeDerivWithin_congrOn ht_m1_prev fun τ hτ ↦ by
              rw [OverlapPartition2.gluedStepSol_apply]
              exact ((ih' m le_rfl τ hτ).2.2 x hx).symm
          rw [hcongr,
            timeDerivWithin_mono hu.1.contDiffOn hU_prev hUI hprev_sub_Ici ht_m1_prev hx]
        have hpHat₁_u :
            IsPredictiveSol1 P a (T (m + 1)) (ΔT_pred (m + 1)) (Ici 0) f_A u
              (pHat₁ (m + 1)) := by
          rw [isPredictiveSol1_iff] at hsm ⊢
          refine ⟨hsm.1.1,
            fun x hx ↦ (hsm.1.2.1 x hx).trans (h_val_eq x (P.subdomain1_subset_domain hx)),
            fun x hx ↦ (hsm.1.2.2.1 x hx).trans (h_dt_eq x (P.subdomain1_subset_domain hx)),
            hsm.1.2.2.2.1, hsm.1.2.2.2.2⟩
        have hpHat₂_u :
            IsPredictiveSol2 P a (T (m + 1)) (ΔT_pred (m + 1)) (Ici 0) f_B u
              (pHat₂ (m + 1)) := by
          rw [isPredictiveSol2_iff] at hsm ⊢
          refine ⟨hsm.2.1.1,
            fun x hx ↦ (hsm.2.1.2.1 x hx).trans (h_val_eq x (P.subdomain2_subset_domain hx)),
            fun x hx ↦ (hsm.2.1.2.2.1 x hx).trans
              (h_dt_eq x (P.subdomain2_subset_domain hx)),
            hsm.2.1.2.2.2.1, hsm.2.1.2.2.2.2⟩
        have hp₁_u :
            IsUpdatedSol1 P a (T (m + 1)) (T (m + 2) - T (m + 1)) (Ici 0) f_A u
              (pHat₂ (m + 1)) (p₁ (m + 1)) := by
          rw [isUpdatedSol1_iff] at hsm ⊢
          refine ⟨hsm.2.2.1.1,
            fun x hx ↦
              (hsm.2.2.1.2.1 x hx).trans (h_val_eq x (P.subdomain1_subset_domain hx)),
            fun x hx ↦ (hsm.2.2.1.2.2.1 x hx).trans
              (h_dt_eq x (P.subdomain1_subset_domain hx)),
            hsm.2.2.1.2.2.2.1, hsm.2.2.1.2.2.2.2⟩
        have hp₂_u :
            IsUpdatedSol2 P a (T (m + 1)) (T (m + 2) - T (m + 1)) (Ici 0) f_B u
              (pHat₁ (m + 1)) (p₂ (m + 1)) := by
          rw [isUpdatedSol2_iff] at hsm ⊢
          refine ⟨hsm.2.2.2.1,
            fun x hx ↦
              (hsm.2.2.2.2.1 x hx).trans (h_val_eq x (P.subdomain2_subset_domain hx)),
            fun x hx ↦ (hsm.2.2.2.2.2.1 x hx).trans
              (h_dt_eq x (P.subdomain2_subset_domain hx)),
            hsm.2.2.2.2.2.2.1, hsm.2.2.2.2.2.2.2⟩
        have hsub_pred :
            Icc (T (m + 1)) (T (m + 1) + ΔT_pred (m + 1)) ⊆ Ici 0 := fun τ hτ ↦
          hTm1_nonneg.trans hτ.1
        have hΔ_pos : 0 < T (m + 2) - T (m + 1) := sub_pos.mpr (hT_lt (m + 1) le_rfl)
        have ht' : t ∈ Icc (T (m + 1)) (T (m + 1) + (T (m + 2) - T (m + 1))) := by
          convert ht using 2
          ring
        have hex := rswr_update_step_exact P ha hΔ_pos.le (hΔT_pred (m + 1) le_rfl)
          (hΔT_bound (m + 1) le_rfl) hsub_pred hUI hu.1
          (fun τ hτ ↦ hu.2.2.2.1 τ (hsub_pred hτ))
          (fun τ hτ ↦ hu.2.2.2.2 τ (hsub_pred hτ))
          hpHat₁_u hpHat₂_u hp₁_u hp₂_u
        exact ⟨hex.1 t ht', hex.2.1 t ht', hex.2.2 t ht'⟩

/-- Concrete two-step (`K = 1`, time windows `[0, 1]` and `[1, 2]`) non-vacuity witness for
`IsRSWRStep2` and `rswr_multistep_exact` on $P = \langle 0, 1, 3, 5 \rangle$ with wave speed
$a = 1$ and causal wave $u(t, x) = \mathrm{posCube}(t - x)$: both step $0$ and the inductive
glued-handoff step $1$ satisfy `IsRSWRStep2`, the transmitted interface flux at $X_{2A} = 1$ on
step $1$ is strictly nonzero (`-3 ≠ 0`), and the updated right-subdomain solution $p_{2,1}(2, 1) =
1$ matches $u(2, 1)$ while differing from $\hat p_{2,1}(2, 1) = 0$. -/
theorem rswr_multistep_nonvacuous_witness :
    ∃ (P : OverlapPartition2) (T ΔT_pred : ℕ → ℝ) (f_A f_B : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
        (pHat₁ pHat₂ p₁ p₂ : ℕ → ℝ → ℝ → ℝ),
      T 0 = 0 ∧ T 1 = 1 ∧ T 2 = 2 ∧
      (∀ k ≤ 1, T k < T (k + 1)) ∧
      (∀ k ≤ 1, T (k + 1) - T k ≤ ΔT_pred k) ∧
      (∀ k ≤ 1, T (k + 1) - T k ≤ P.minTransitTime 1) ∧
      IsTrueSolution 1 P.X₁A P.X₂B f_A f_B u ∧
      (∀ k ≤ 1, IsRSWRStep2 P 1 T ΔT_pred f_A f_B pHat₁ pHat₂ p₁ p₂ k) ∧
      (∀ k ≤ 1, ∀ t ∈ Icc (T k) (T (k + 1)),
        (∀ x ∈ P.subdomain1, p₁ k t x = u t x) ∧
          (∀ x ∈ P.subdomain2, p₂ k t x = u t x) ∧
          (∀ x ∈ P.domain, u t x = if x ≤ P.X₁B then p₁ k t x else p₂ k t x)) ∧
      spaceDerivWithin P.subdomain1 (pHat₁ 1) 2 P.X₂A ≠ 0 ∧
      p₂ 1 2 P.X₂A = 1 ∧ pHat₂ 1 2 P.X₂A = 0 := by
  let P : OverlapPartition2 := ⟨0, 1, 3, 5, by norm_num, by norm_num, by norm_num⟩
  let T : ℕ → ℝ := fun k ↦ (k : ℝ)
  let ΔT_pred : ℕ → ℝ := fun _ ↦ 1
  let f_A : ℝ → ℝ := posCube
  let f_B : ℝ → ℝ := fun t ↦ rightCausalWave 1 0 posCube t 5
  let u : ℝ → ℝ → ℝ := rightCausalWave 1 0 posCube
  let pHat₁ : ℕ → ℝ → ℝ → ℝ := fun _ ↦ u
  let pHat₂ : ℕ → ℝ → ℝ → ℝ := fun _ ↦ 0
  let p₁ : ℕ → ℝ → ℝ → ℝ := fun _ ↦ u
  let p₂ : ℕ → ℝ → ℝ → ℝ := fun _ ↦ u
  have hUI : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hU01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hU12 : UniqueDiffOn ℝ (Icc (1 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hUdom : UniqueDiffOn ℝ P.domain := uniqueDiffOn_Icc P.lt_dom
  have hUΩ1 : UniqueDiffOn ℝ P.subdomain1 := uniqueDiffOn_Icc P.lt_sub1
  have hUΩ2 : UniqueDiffOn ℝ P.subdomain2 := uniqueDiffOn_Icc P.lt_sub2
  have hpos_zero : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have hu_wave : IsWave1DSolOn 1 (Ici 0) P.domain u :=
    isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUdom
  have hu_true : IsTrueSolution 1 P.X₁A P.X₂B f_A f_B u := by
    rw [isTrueSolution_iff, isTrueSolutionOn_iff]
    refine ⟨hu_wave, fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 hx.1,
      fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
        hUI (le_rfl : (0 : ℝ) ∈ Ici 0) hx.1,
      fun t _ ↦ ?_, fun _ _ ↦ rfl⟩
    change rightCausalWave 1 0 posCube t 0 = posCube t
    rw [rightCausalWave_self, one_mul]
  have hfB_zero : ∀ t ≤ (2 : ℝ), f_B t = 0 := fun t ht ↦
    rightCausalWave_eq_zero_of_le hpos_zero (by linarith)
  have hstep0 : IsRSWRStep2 P 1 T ΔT_pred f_A f_B pHat₁ pHat₂ p₁ p₂ 0 := by
    rw [isRSWRStep2_zero_iff]
    have hI0 : Icc (T 0) (T 0 + ΔT_pred 0) = Icc 0 1 := by simp [T, ΔT_pred]
    have hI0' : Icc (T 0) (T 0 + (T 1 - T 0)) = Icc 0 1 := by simp [T]
    have hT0 : T 0 = 0 := by simp [T]
    have hflux3 : ∀ t ∈ Icc (0 : ℝ) 1, spaceDerivWithin P.subdomain1 u t P.X₁B = 0 := by
      intro t ht
      change spaceDerivWithin P.subdomain1 (rightCausalWave 1 0 posCube) t 3 = 0
      rw [spaceDerivWithin_rightCausalWave differentiable_posCube hUΩ1 t ⟨by norm_num, le_rfl⟩,
        deriv_posCube, max_eq_right (by linarith [ht.2])]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isPredictiveSol1_iff, hI0, hT0]
      refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU01 hUΩ1,
        fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 hx.1,
        fun x hx ↦ by
          rw [timeDerivWithin_zero]
          exact timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
            hU01 ⟨le_rfl, zero_le_one⟩ hx.1,
        fun t _ ↦ by
          change rightCausalWave 1 0 posCube t 0 = posCube t
          rw [rightCausalWave_self, one_mul],
        hflux3⟩
    · rw [isPredictiveSol2_iff, hI0, hT0]
      refine ⟨IsWave1DSolOn.zero 1 _ _, fun _ _ ↦ rfl,
        fun x _ ↦ by rw [timeDerivWithin_zero, timeDerivWithin_zero],
        fun _ _ ↦ spaceDerivWithin_zero _ _ _, fun t ht ↦ (hfB_zero t (by linarith [ht.2])).symm⟩
    · rw [isUpdatedSol1_iff, hI0', hT0]
      refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU01 hUΩ1,
        fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 hx.1,
        fun x hx ↦ by
          rw [timeDerivWithin_zero]
          exact timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
            hU01 ⟨le_rfl, zero_le_one⟩ hx.1,
        fun t _ ↦ by
          change rightCausalWave 1 0 posCube t 0 = posCube t
          rw [rightCausalWave_self, one_mul],
        fun t ht ↦ by rw [hflux3 t ht, spaceDerivWithin_zero]⟩
    · rw [isUpdatedSol2_iff, hI0', hT0]
      refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU01 hUΩ2,
        fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 (P.subdomain2_subset_domain hx).1,
        fun x hx ↦ by
          rw [timeDerivWithin_zero]
          exact timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
            hU01 ⟨le_rfl, zero_le_one⟩ (P.subdomain2_subset_domain hx).1,
        fun t ht ↦ by
          have hsub : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun τ hτ ↦ hτ.1
          rw [spaceDerivWithin_mono hu_wave.contDiffOn hUΩ2 hUdom P.subdomain2_subset_domain
              (hsub ht) ⟨le_rfl, P.lt_sub2.le⟩,
            spaceDerivWithin_mono hu_wave.contDiffOn hUΩ1 hUdom P.subdomain1_subset_domain
              (hsub ht) ⟨P.lt_left.le, P.lt_overlap.le⟩],
        fun _ _ ↦ rfl⟩
  have hstep1 : IsRSWRStep2 P 1 T ΔT_pred f_A f_B pHat₁ pHat₂ p₁ p₂ 1 := by
    rw [isRSWRStep2_succ_iff]
    have hglue_eq : P.gluedStepSol (p₁ 0) (p₂ 0) = u := by
      ext t x
      simp [OverlapPartition2.gluedStepSol_apply, p₁, p₂]
    have hIprev : Icc (T 0) (T 1) = Icc 0 1 := by simp [T]
    have hI1 : Icc (T 1) (T 1 + ΔT_pred 1) = Icc 1 2 := by
      simp only [T, ΔT_pred, Nat.cast_one]
      norm_num
    have hI1' : Icc (T 1) (T 1 + (T 2 - T 1)) = Icc 1 2 := by
      simp only [T, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    have hT1 : T 1 = 1 := by simp [T]
    have hsub01 : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun τ hτ ↦ hτ.1
    have hsub12 : Icc (1 : ℝ) 2 ⊆ Ici 0 := fun τ hτ ↦ (zero_le_one : (0 : ℝ) ≤ 1).trans hτ.1
    have hdt_match : ∀ x ∈ P.domain,
        timeDerivWithin (Icc 1 2) u 1 x = timeDerivWithin (Icc 0 1) u 1 x := fun x hx ↦ by
      rw [timeDerivWithin_mono hu_wave.contDiffOn hU12 hUI hsub12 ⟨le_rfl, by norm_num⟩ hx,
        timeDerivWithin_mono hu_wave.contDiffOn hU01 hUI hsub01 ⟨zero_le_one, le_rfl⟩ hx]
    have hflux3 : ∀ t ∈ Icc (1 : ℝ) 2, spaceDerivWithin P.subdomain1 u t P.X₁B = 0 := by
      intro t ht
      change spaceDerivWithin P.subdomain1 (rightCausalWave 1 0 posCube) t 3 = 0
      rw [spaceDerivWithin_rightCausalWave differentiable_posCube hUΩ1 t ⟨by norm_num, le_rfl⟩,
        deriv_posCube, max_eq_right (by linarith [ht.2])]
      norm_num
    rw [hglue_eq, hIprev]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isPredictiveSol1_iff, hI1, hT1]
      refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU12 hUΩ1,
        fun _ _ ↦ rfl, fun x hx ↦ hdt_match x (P.subdomain1_subset_domain hx),
        fun t _ ↦ by
          change rightCausalWave 1 0 posCube t 0 = posCube t
          rw [rightCausalWave_self, one_mul],
        hflux3⟩
    · rw [isPredictiveSol2_iff, hI1, hT1]
      refine ⟨IsWave1DSolOn.zero 1 _ _, fun x hx ↦ ?_, fun x hx ↦ ?_,
        fun _ _ ↦ spaceDerivWithin_zero _ _ _, fun t ht ↦ (hfB_zero t ht.2).symm⟩
      · symm
        exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [hx.1])
      · rw [timeDerivWithin_zero]
        symm
        rw [timeDerivWithin_rightCausalWave differentiable_posCube hU01 ⟨zero_le_one, le_rfl⟩ x,
          deriv_posCube, max_eq_right (by linarith [hx.1])]
        norm_num
    · rw [isUpdatedSol1_iff, hI1', hT1]
      refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU12 hUΩ1,
        fun _ _ ↦ rfl, fun x hx ↦ hdt_match x (P.subdomain1_subset_domain hx),
        fun t _ ↦ by
          change rightCausalWave 1 0 posCube t 0 = posCube t
          rw [rightCausalWave_self, one_mul],
        fun t ht ↦ by rw [hflux3 t ht, spaceDerivWithin_zero]⟩
    · rw [isUpdatedSol2_iff, hI1', hT1]
      refine ⟨isWave1DSolOn_rightCausalWave contDiff_posCube hU12 hUΩ2,
        fun _ _ ↦ rfl, fun x hx ↦ hdt_match x (P.subdomain2_subset_domain hx),
        fun t ht ↦ by
          rw [spaceDerivWithin_mono hu_wave.contDiffOn hUΩ2 hUdom P.subdomain2_subset_domain
              (hsub12 ht) ⟨le_rfl, P.lt_sub2.le⟩,
            spaceDerivWithin_mono hu_wave.contDiffOn hUΩ1 hUdom P.subdomain1_subset_domain
              (hsub12 ht) ⟨P.lt_left.le, P.lt_overlap.le⟩],
        fun _ _ ↦ rfl⟩
  have hT_lt : ∀ k ≤ 1, T k < T (k + 1) := by
    intro k _
    simp [T]
  have hΔT_pred : ∀ k ≤ 1, T (k + 1) - T k ≤ ΔT_pred k := by
    intro k _
    simp [T, ΔT_pred]
  have hΔT_bound : ∀ k ≤ 1, T (k + 1) - T k ≤ P.minTransitTime 1 := by
    intro k _
    change ((k + 1 : ℕ) : ℝ) - (k : ℝ) ≤ (3 - 1 : ℝ) / 1
    push_cast
    linarith
  have hsteps : ∀ k ≤ 1, IsRSWRStep2 P 1 T ΔT_pred f_A f_B pHat₁ pHat₂ p₁ p₂ k := by
    intro k hk
    interval_cases k
    · exact hstep0
    · exact hstep1
  have hexact := rswr_multistep_exact P zero_lt_one (by simp [T]) hT_lt hΔT_pred hΔT_bound
    hu_true hsteps
  have hflux_nz : spaceDerivWithin P.subdomain1 (pHat₁ 1) 2 P.X₂A ≠ 0 := by
    change spaceDerivWithin P.subdomain1 (rightCausalWave 1 0 posCube) 2 1 ≠ 0
    rw [spaceDerivWithin_rightCausalWave differentiable_posCube hUΩ1 2 ⟨by norm_num, by norm_num⟩,
      deriv_posCube, max_eq_left (by norm_num)]
    norm_num
  have hp2_val : p₂ 1 2 P.X₂A = 1 := by
    change rightCausalWave 1 0 posCube 2 1 = 1
    rw [rightCausalWave_apply, posCube_of_nonneg (by norm_num)]
    norm_num
  exact ⟨P, T, ΔT_pred, f_A, f_B, u, pHat₁, pHat₂, p₁, p₂,
    by simp [T], by simp [T], by simp [T], hT_lt, hΔT_pred, hΔT_bound, hu_true, hsteps, hexact,
    hflux_nz, hp2_val, rfl⟩

end Papers.arxiv_2203_10477

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16695.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Section 6: Fully Discrete Asymptotic-Preserving Scheme in 1D Slab Geometry

Formalization of Section 6 of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`):
- 1D slab even-odd parity decomposition `E_g = ρ_g + E_{Q_g}`, `O_g = Ω R_g + O_{Q_g}`
  (repaired eq. 6.5 with the exact `1/2` factor in `E_{Q_g}`), exact equivalence with the 1D
  slab decomposed multi-group PDE (eq. 6.6), and derivation of the 1D macroscopic moment system
  (eq. 6.7).
- Uniform staggered spatial grid `x_i = (i - 1) Δx`, `x_{i+1/2} = (x_i + x_{i+1}) / 2`
  (Sec. 6.1, `main.tex` L1371–1375), fully discrete macroscopic and microscopic updates
  (eqs. 6.8–6.9), boundary condition inversion (eqs. 6.10–6.11), and Algorithm 1 consistency.
- Rigorous asymptotic-preserving (AP) limits as `ε → 0⁺` for the gray diffusion regime
  (`L_a = L_s = 1/ε`, eqs. 6.15–6.18) and FDDL regime (`L_a = ε`, `L_s = 1/ε`, eqs. 6.19–6.23).
- Non-vacuity witness for the coupled fully discrete system and boundary conditions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport
open scoped Topology Interval

/-! ### 1. 1D slab moments, even-odd residuals, and PDE equivalence (Sec. 6.1, eqs. 6.2–6.7) -/

/-- Zeroth 1D slab angular moment `ρ = ⟨I⟩ = (1/2) ∫_{-1}^1 I(Ω) dΩ`. -/
noncomputable def slabRho (f : ℝ → ℝ) : ℝ :=
  slabAvg f

/-- Unfolding lemma for `slabRho`. -/
theorem slabRho_def (f : ℝ → ℝ) : slabRho f = slabAvg f := by rw [slabRho]

/-- Scaled first 1D slab angular moment `R = 3 ⟨Ω I⟩ = (3/2) ∫_{-1}^1 Ω I(Ω) dΩ`. -/
noncomputable def slabR (f : ℝ → ℝ) : ℝ :=
  3 * slabAvg (fun Ω ↦ Ω * f Ω)

/-- Unfolding lemma for `slabR`. -/
theorem slabR_def (f : ℝ → ℝ) : slabR f = 3 * slabAvg (fun Ω ↦ Ω * f Ω) := by rw [slabR]

/-- Non-hydrodynamic 1D slab residual `Q(Ω) = I(Ω) - ρ - Ω R`. -/
noncomputable def slabQ (f : ℝ → ℝ) (Ω : ℝ) : ℝ :=
  f Ω - slabRho f - Ω * slabR f

/-- Unfolding lemma for `slabQ`. -/
theorem slabQ_def (f : ℝ → ℝ) (Ω : ℝ) : slabQ f Ω = f Ω - slabRho f - Ω * slabR f := by
  rw [slabQ]

/-- Three-part 1D slab angular decomposition `I(Ω) = ρ + Ω R + Q(Ω)`. -/
theorem slab_decomp (f : ℝ → ℝ) (Ω : ℝ) : f Ω = slabRho f + Ω * slabR f + slabQ f Ω := by
  rw [slabQ_def]; ring

private lemma slabAvg_const (c : ℝ) : slabAvg (fun _ ↦ c) = c := by
  rw [slabAvg_def, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma slabAvg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    slabAvg (fun Ω ↦ c * f Ω) = c * slabAvg f := by
  rw [slabAvg_def, intervalIntegral.integral_const_mul, slabAvg_def]; ring

private lemma slabAvg_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) :
    slabAvg (fun Ω ↦ f Ω + g Ω) = slabAvg f + slabAvg g := by
  rw [slabAvg_def, intervalIntegral.integral_add hf hg, slabAvg_def, slabAvg_def]; ring

private lemma slabAvg_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) :
    slabAvg (fun Ω ↦ f Ω - g Ω) = slabAvg f - slabAvg g := by
  rw [slabAvg_def, intervalIntegral.integral_sub hf hg, slabAvg_def, slabAvg_def]; ring

private lemma integrable_neg_comp {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (fun Ω ↦ f (-Ω)) volume (-1) 1 := by
  simpa using (hf.comp_mul_left (c := (-1 : ℝ))).symm

private lemma slabAvg_neg_comp {f : ℝ → ℝ} : slabAvg (fun Ω ↦ f (-Ω)) = slabAvg f := by
  rw [slabAvg_def, slabAvg_def]
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg] at h; rw [h]

private lemma integrable_mul_id {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (fun Ω ↦ Ω * f Ω) volume (-1) 1 :=
  hf.continuousOn_mul continuous_id.continuousOn

private lemma integrable_slabQ {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (slabQ f) volume (-1) 1 := by
  have heq : slabQ f = fun Ω ↦ f Ω - slabRho f - Ω * slabR f := funext (slabQ_def f)
  rw [heq]; exact (hf.sub intervalIntegrable_const).sub
    ((continuous_id.mul continuous_const).intervalIntegrable (-1) 1)

/-- Zeroth-moment orthogonality of `slabQ`: `⟨Q⟩ = 0`. -/
theorem slabAvg_slabQ_eq_zero {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    slabAvg (slabQ f) = 0 := by
  have heq : slabQ f = fun Ω ↦ f Ω - slabRho f - Ω * slabR f := funext (slabQ_def f)
  have h2 : IntervalIntegrable (fun Ω : ℝ ↦ Ω * slabR f) volume (-1) 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable (-1) 1
  rw [heq, slabAvg_sub (hf.sub intervalIntegrable_const) h2,
    slabAvg_sub hf intervalIntegrable_const, slabAvg_const,
    show (fun Ω ↦ Ω * slabR f) = fun Ω ↦ slabR f * Ω from funext fun _ ↦ mul_comm _ _,
    slabAvg_const_mul, slabAvg_id, slabRho_def]
  ring

/-- First-moment orthogonality of `slabQ`: `⟨Ω Q⟩ = 0`. -/
theorem slabAvg_mul_slabQ_eq_zero {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    slabAvg (fun Ω ↦ Ω * slabQ f Ω) = 0 := by
  have heq : (fun Ω ↦ Ω * slabQ f Ω) = fun Ω ↦ Ω * f Ω - slabRho f * Ω - slabR f * Ω ^ 2 :=
    funext fun Ω ↦ by rw [slabQ_def]; ring
  have h1 : IntervalIntegrable (fun Ω : ℝ ↦ slabRho f * Ω) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun Ω : ℝ ↦ slabR f * Ω ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
  rw [heq, slabAvg_sub ((integrable_mul_id hf).sub h1) h2, slabAvg_sub (integrable_mul_id hf) h1,
    slabAvg_const_mul, slabAvg_const_mul, slabAvg_id, slabAvg_sq, slabR_def]
  ring

/-- Even residual `E_{Q_g}(Ω) = (1/2)(Q_g(Ω) + Q_g(-Ω))` (repaired eq. 6.5). -/
noncomputable def evenResidual (Q_g : ℝ → ℝ) (Ω : ℝ) : ℝ := evenPart Q_g Ω

/-- Unfolding lemma for `evenResidual`. -/
theorem evenResidual_def (Q_g : ℝ → ℝ) (Ω : ℝ) : evenResidual Q_g Ω = evenPart Q_g Ω := by
  rw [evenResidual]

/-- `evenResidual Q_g` is an even function of `Ω`. -/
@[simp] theorem evenResidual_neg (Q_g : ℝ → ℝ) (Ω : ℝ) :
    evenResidual Q_g (-Ω) = evenResidual Q_g Ω := by
  rw [evenResidual_def, evenResidual_def, evenPart_neg]

/-- Odd residual `O_{Q_g}(Ω) = (1/2)(Q_g(Ω) - Q_g(-Ω))` (eq. 6.5). -/
noncomputable def oddResidual (Q_g : ℝ → ℝ) (Ω : ℝ) : ℝ := oddPart Q_g Ω

/-- Unfolding lemma for `oddResidual`. -/
theorem oddResidual_def (Q_g : ℝ → ℝ) (Ω : ℝ) : oddResidual Q_g Ω = oddPart Q_g Ω := by
  rw [oddResidual]

/-- `oddResidual Q_g` is an odd function of `Ω`. -/
@[simp] theorem oddResidual_neg (Q_g : ℝ → ℝ) (Ω : ℝ) :
    oddResidual Q_g (-Ω) = -oddResidual Q_g Ω := by
  rw [oddResidual_def, oddResidual_def, oddPart_neg]

/-- Repaired even-parity decomposition (eq. 6.5):
`E_g(Ω) = ρ_g + E_{Q_g}(Ω)` where `E_{Q_g}(Ω) = (1/2)(Q_g(Ω) + Q_g(-Ω))`. -/
theorem evenPart_slabDecomp (I_g : ℝ → ℝ) (Ω : ℝ) :
    evenPart I_g Ω = slabRho I_g + evenResidual (slabQ I_g) Ω := by
  rw [evenPart_def, evenResidual_def, evenPart_def, slabQ_def, slabQ_def]; ring

/-- Odd-parity decomposition (eq. 6.5):
`O_g(Ω) = Ω R_g + O_{Q_g}(Ω)` where `O_{Q_g}(Ω) = (1/2)(Q_g(Ω) - Q_g(-Ω))`. -/
theorem oddPart_slabDecomp (I_g : ℝ → ℝ) (Ω : ℝ) :
    oddPart I_g Ω = Ω * slabR I_g + oddResidual (slabQ I_g) Ω := by
  rw [oddPart_def, oddResidual_def, oddPart_def, slabQ_def, slabQ_def]; ring

private lemma uIcc_zero_one_subset_neg_one_one : uIcc (0 : ℝ) 1 ⊆ uIcc (-1 : ℝ) 1 := by
  rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
  exact fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- Half-range zeroth moment vanishes for `evenResidual Q`: `∫_0^1 E_Q(Ω) dΩ = 0` whenever
`⟨Q⟩ = 0`. -/
theorem integral_evenResidual_eq_zero {Q : ℝ → ℝ}
    (hQ : IntervalIntegrable Q volume (-1) 1) (hzero : slabAvg Q = 0) :
    ∫ Ω in (0 : ℝ)..1, evenResidual Q Ω = 0 := by
  have heq : evenResidual Q = fun Ω ↦ (1 / 2 : ℝ) * (Q Ω + Q (-Ω)) := funext fun Ω ↦ by
    rw [evenResidual_def, evenPart_def]
  have hev_int : IntervalIntegrable (evenResidual Q) volume (-1) 1 := by
    rw [heq]; exact (hQ.add (integrable_neg_comp hQ)).const_mul _
  rw [← slabAvg_of_even (evenResidual_neg Q) (hev_int.mono_set uIcc_zero_one_subset_neg_one_one),
    heq, slabAvg_const_mul, slabAvg_add hQ (integrable_neg_comp hQ), slabAvg_neg_comp, hzero]
  ring

/-- Half-range first moment vanishes for `oddResidual Q`: `∫_0^1 Ω O_Q(Ω) dΩ = 0` whenever
`⟨Ω Q⟩ = 0`. -/
theorem integral_mul_oddResidual_eq_zero {Q : ℝ → ℝ}
    (hQ : IntervalIntegrable Q volume (-1) 1) (hzero : slabAvg (fun Ω ↦ Ω * Q Ω) = 0) :
    ∫ Ω in (0 : ℝ)..1, Ω * oddResidual Q Ω = 0 := by
  have hodd_int : IntervalIntegrable (fun Ω ↦ Ω * oddResidual Q Ω) volume (-1) 1 := by
    have heq : (fun Ω ↦ Ω * oddResidual Q Ω) = fun Ω ↦ Ω * ((1 / 2 : ℝ) * (Q Ω - Q (-Ω))) :=
      funext fun Ω ↦ by rw [oddResidual_def, oddPart_def]
    rw [heq]; exact integrable_mul_id ((hQ.sub (integrable_neg_comp hQ)).const_mul _)
  have heven : ∀ Ω, (-Ω) * oddResidual Q (-Ω) = Ω * oddResidual Q Ω := fun Ω ↦ by
    rw [oddResidual_neg]; ring
  rw [← slabAvg_of_even heven (hodd_int.mono_set uIcc_zero_one_subset_neg_one_one)]
  have hneg_mul := integrable_mul_id (integrable_neg_comp hQ)
  have heq : (fun Ω ↦ Ω * oddResidual Q Ω) = fun Ω ↦ (1 / 2 : ℝ) * (Ω * Q Ω - Ω * Q (-Ω)) :=
    funext fun Ω ↦ by rw [oddResidual_def, oddPart_def]; ring
  have hflip : slabAvg (fun Ω ↦ Ω * Q (-Ω)) = -slabAvg (fun Ω ↦ Ω * Q Ω) := by
    have h1 : (fun Ω ↦ Ω * Q (-Ω)) = fun Ω ↦ -((-Ω) * Q (-Ω)) := funext fun Ω ↦ by ring
    have h2 := slabAvg_neg_comp (f := fun Ω ↦ Ω * Q Ω)
    rw [slabAvg_def, slabAvg_def] at h2
    rw [h1, slabAvg_def, intervalIntegral.integral_neg, slabAvg_def]; linarith
  rw [heq, slabAvg_const_mul, slabAvg_sub (integrable_mul_id hQ) hneg_mul, hflip, hzero]; ring

/-- Half-range zeroth-moment orthogonality for `slabQ`: `∫_0^1 E_{Q_g}(Ω) dΩ = 0`. -/
theorem integral_evenResidual_slabQ_eq_zero {I_g : ℝ → ℝ}
    (hI : IntervalIntegrable I_g volume (-1) 1) :
    ∫ Ω in (0 : ℝ)..1, evenResidual (slabQ I_g) Ω = 0 :=
  integral_evenResidual_eq_zero (integrable_slabQ hI) (slabAvg_slabQ_eq_zero hI)

/-- Half-range first-moment orthogonality for `slabQ`: `∫_0^1 Ω O_{Q_g}(Ω) dΩ = 0`. -/
theorem integral_mul_oddResidual_slabQ_eq_zero {I_g : ℝ → ℝ}
    (hI : IntervalIntegrable I_g volume (-1) 1) :
    ∫ Ω in (0 : ℝ)..1, Ω * oddResidual (slabQ I_g) Ω = 0 :=
  integral_mul_oddResidual_eq_zero (integrable_slabQ hI) (slabAvg_mul_slabQ_eq_zero hI)

/-- 1D slab decomposed multi-group FRTE system at `(t, x)`. -/
def SolvesSlabDecomposedMultiGroup {G : ℕ} (C P_0 C_v L_a L_s : ℝ)
    (σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → ℝ → ℝ) (B_g : Fin G → ℝ → ℝ)
    (I_g : Fin G → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  (∀ (g : Fin G) (Ω : ℝ), (1 / C) * deriv (fun s ↦ I_g g s x Ω) t +
      Ω * deriv (fun y ↦ I_g g t y Ω) x = L_a * σ_a2 g x * B_g g (T t x) -
        L_a * σ_a1 g x * slabRho (I_g g t x) - (L_a + L_s) * σ_t g x * (Ω * slabR (I_g g t x)) -
        (L_a * σ_a g x + L_s * σ_s g x) * slabQ (I_g g t x) Ω) ∧
  (C_v / (C * P_0)) * deriv (fun s ↦ T s x) t = ∑ g : Fin G, 4 * Real.pi * L_a *
    (σ_a1 g x * slabRho (I_g g t x) - σ_a2 g x * B_g g (T t x))

/-- Unfolding lemma for `SolvesSlabDecomposedMultiGroup`. -/
@[simp] theorem solvesSlabDecomposedMultiGroup_iff {G : ℕ} {C P_0 C_v L_a L_s : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {t x : ℝ} :
    SolvesSlabDecomposedMultiGroup C P_0 C_v L_a L_s σ_a1 σ_a2 σ_a σ_s σ_t B_g I_g T t x ↔
      (∀ (g : Fin G) (Ω : ℝ), (1 / C) * deriv (fun s ↦ I_g g s x Ω) t +
          Ω * deriv (fun y ↦ I_g g t y Ω) x = L_a * σ_a2 g x * B_g g (T t x) -
            L_a * σ_a1 g x * slabRho (I_g g t x) -
            (L_a + L_s) * σ_t g x * (Ω * slabR (I_g g t x)) -
            (L_a * σ_a g x + L_s * σ_s g x) * slabQ (I_g g t x) Ω) ∧
      (C_v / (C * P_0)) * deriv (fun s ↦ T s x) t = ∑ g : Fin G, 4 * Real.pi * L_a *
        (σ_a1 g x * slabRho (I_g g t x) - σ_a2 g x * B_g g (T t x)) := Iff.rfl

/-- Even-odd parity form of the 1D slab decomposed multi-group system (eq. 6.6) at `(t, x)`. -/
def SolvesSlabEvenOdd {G : ℕ} (C P_0 C_v L_a L_s : ℝ)
    (σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → ℝ → ℝ) (B_g : Fin G → ℝ → ℝ)
    (ρ_g R_g : Fin G → ℝ → ℝ → ℝ) (E_Q O_Q : Fin G → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (t x : ℝ) : Prop :=
  (∀ (g : Fin G) (Ω : ℝ), (1 / C) * deriv (fun s ↦ Ω * R_g g s x + O_Q g s x Ω) t +
      Ω * deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x = -((L_a + L_s) * σ_t g x * (Ω * R_g g t x)) -
        (L_a * σ_a g x + L_s * σ_s g x) * O_Q g t x Ω) ∧
  (∀ (g : Fin G) (Ω : ℝ), (1 / C) * deriv (fun s ↦ ρ_g g s x + E_Q g s x Ω) t +
      Ω * deriv (fun y ↦ Ω * R_g g t y + O_Q g t y Ω) x =
    L_a * (σ_a2 g x * B_g g (T t x) - σ_a1 g x * ρ_g g t x) -
      (L_a * σ_a g x + L_s * σ_s g x) * E_Q g t x Ω) ∧
  (C_v / (C * P_0)) * deriv (fun s ↦ T s x) t =
    ∑ g : Fin G, 4 * Real.pi * L_a * (σ_a1 g x * ρ_g g t x - σ_a2 g x * B_g g (T t x))

/-- Unfolding lemma for `SolvesSlabEvenOdd`. -/
@[simp] theorem solvesSlabEvenOdd_iff {G : ℕ} {C P_0 C_v L_a L_s : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {ρ_g R_g : Fin G → ℝ → ℝ → ℝ} {E_Q O_Q : Fin G → ℝ → ℝ → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {t x : ℝ} :
    SolvesSlabEvenOdd C P_0 C_v L_a L_s σ_a1 σ_a2 σ_a σ_s σ_t B_g ρ_g R_g E_Q O_Q T t x ↔
      (∀ (g : Fin G) (Ω : ℝ), (1 / C) * deriv (fun s ↦ Ω * R_g g s x + O_Q g s x Ω) t +
          Ω * deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x =
        -((L_a + L_s) * σ_t g x * (Ω * R_g g t x)) -
          (L_a * σ_a g x + L_s * σ_s g x) * O_Q g t x Ω) ∧
      (∀ (g : Fin G) (Ω : ℝ), (1 / C) * deriv (fun s ↦ ρ_g g s x + E_Q g s x Ω) t +
          Ω * deriv (fun y ↦ Ω * R_g g t y + O_Q g t y Ω) x =
        L_a * (σ_a2 g x * B_g g (T t x) - σ_a1 g x * ρ_g g t x) -
          (L_a * σ_a g x + L_s * σ_s g x) * E_Q g t x Ω) ∧
      (C_v / (C * P_0)) * deriv (fun s ↦ T s x) t = ∑ g : Fin G, 4 * Real.pi * L_a *
        (σ_a1 g x * ρ_g g t x - σ_a2 g x * B_g g (T t x)) := Iff.rfl

/-- Macroscopic 1D slab moment system (eq. 6.7) at `(t, x)`. -/
def SolvesSlabMacro {G : ℕ} (C P_0 C_v L_a L_s : ℝ)
    (σ_a1 σ_a2 σ_t : Fin G → ℝ → ℝ) (B_g : Fin G → ℝ → ℝ)
    (ρ_g R_g : Fin G → ℝ → ℝ → ℝ) (E_Q : Fin G → ℝ → ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  (∀ g : Fin G, (1 / (3 * C)) * deriv (fun s ↦ R_g g s x) t +
      ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x =
    -((L_a + L_s) * σ_t g x * R_g g t x) / 3) ∧
  (∀ g : Fin G, (1 / C) * deriv (fun s ↦ ρ_g g s x) t +
      (1 / 3 : ℝ) * deriv (fun y ↦ R_g g t y) x =
    L_a * (σ_a2 g x * B_g g (T t x) - σ_a1 g x * ρ_g g t x)) ∧
  (C_v / (C * P_0)) * deriv (fun s ↦ T s x) t =
    ∑ g : Fin G, 4 * Real.pi * L_a * (σ_a1 g x * ρ_g g t x - σ_a2 g x * B_g g (T t x))

/-- Unfolding lemma for `SolvesSlabMacro`. -/
@[simp] theorem solvesSlabMacro_iff {G : ℕ} {C P_0 C_v L_a L_s : ℝ}
    {σ_a1 σ_a2 σ_t : Fin G → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {ρ_g R_g : Fin G → ℝ → ℝ → ℝ} {E_Q : Fin G → ℝ → ℝ → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {t x : ℝ} :
    SolvesSlabMacro C P_0 C_v L_a L_s σ_a1 σ_a2 σ_t B_g ρ_g R_g E_Q T t x ↔
      (∀ g : Fin G, (1 / (3 * C)) * deriv (fun s ↦ R_g g s x) t +
          ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x =
        -((L_a + L_s) * σ_t g x * R_g g t x) / 3) ∧
      (∀ g : Fin G, (1 / C) * deriv (fun s ↦ ρ_g g s x) t +
          (1 / 3 : ℝ) * deriv (fun y ↦ R_g g t y) x =
        L_a * (σ_a2 g x * B_g g (T t x) - σ_a1 g x * ρ_g g t x)) ∧
      (C_v / (C * P_0)) * deriv (fun s ↦ T s x) t = ∑ g : Fin G, 4 * Real.pi * L_a *
        (σ_a1 g x * ρ_g g t x - σ_a2 g x * B_g g (T t x)) := Iff.rfl

/-- Exact equivalence between the 1D slab decomposed multi-group PDE (evaluated at `±Ω`)
and the even-odd parity system (eq. 6.6). -/
theorem solvesSlabDecomposedMultiGroup_iff_solvesSlabEvenOdd {G : ℕ} {C P_0 C_v L_a L_s : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : ∀ g Ω, DifferentiableAt ℝ (fun s ↦ I_g g s x Ω) t)
    (hx : ∀ g Ω, DifferentiableAt ℝ (fun y ↦ I_g g t y Ω) x) :
    SolvesSlabDecomposedMultiGroup C P_0 C_v L_a L_s σ_a1 σ_a2 σ_a σ_s σ_t B_g I_g T t x ↔
      SolvesSlabEvenOdd C P_0 C_v L_a L_s σ_a1 σ_a2 σ_a σ_s σ_t B_g
        (fun g s y ↦ slabRho (I_g g s y)) (fun g s y ↦ slabR (I_g g s y))
        (fun g s y Ω ↦ evenResidual (slabQ (I_g g s y)) Ω)
        (fun g s y Ω ↦ oddResidual (slabQ (I_g g s y)) Ω) T t x := by
  have he_eq : ∀ g s y Ω, slabRho (I_g g s y) + evenResidual (slabQ (I_g g s y)) Ω =
      (1 / 2 : ℝ) * (I_g g s y Ω + I_g g s y (-Ω)) := fun g s y Ω ↦ by
    rw [← evenPart_slabDecomp, evenPart_def]
  have ho_eq : ∀ g s y Ω, Ω * slabR (I_g g s y) + oddResidual (slabQ (I_g g s y)) Ω =
      (1 / 2 : ℝ) * (I_g g s y Ω - I_g g s y (-Ω)) := fun g s y Ω ↦ by
    rw [← oddPart_slabDecomp, oddPart_def]
  have hdt_E : ∀ g Ω,
      deriv (fun s ↦ slabRho (I_g g s x) + evenResidual (slabQ (I_g g s x)) Ω) t =
        (1 / 2 : ℝ) * (deriv (fun s ↦ I_g g s x Ω) t + deriv (fun s ↦ I_g g s x (-Ω)) t) :=
    fun g Ω ↦ by simp_rw [he_eq]; exact
      (((ht g Ω).hasDerivAt.add (ht g (-Ω)).hasDerivAt).const_mul (1 / 2 : ℝ)).deriv
  have hdx_E : ∀ g Ω,
      deriv (fun y ↦ slabRho (I_g g t y) + evenResidual (slabQ (I_g g t y)) Ω) x =
        (1 / 2 : ℝ) * (deriv (fun y ↦ I_g g t y Ω) x + deriv (fun y ↦ I_g g t y (-Ω)) x) :=
    fun g Ω ↦ by simp_rw [he_eq]; exact
      (((hx g Ω).hasDerivAt.add (hx g (-Ω)).hasDerivAt).const_mul (1 / 2 : ℝ)).deriv
  have hdt_O : ∀ g Ω,
      deriv (fun s ↦ Ω * slabR (I_g g s x) + oddResidual (slabQ (I_g g s x)) Ω) t =
        (1 / 2 : ℝ) * (deriv (fun s ↦ I_g g s x Ω) t - deriv (fun s ↦ I_g g s x (-Ω)) t) :=
    fun g Ω ↦ by simp_rw [ho_eq]; exact
      (((ht g Ω).hasDerivAt.sub (ht g (-Ω)).hasDerivAt).const_mul (1 / 2 : ℝ)).deriv
  have hdx_O : ∀ g Ω,
      deriv (fun y ↦ Ω * slabR (I_g g t y) + oddResidual (slabQ (I_g g t y)) Ω) x =
        (1 / 2 : ℝ) * (deriv (fun y ↦ I_g g t y Ω) x - deriv (fun y ↦ I_g g t y (-Ω)) x) :=
    fun g Ω ↦ by simp_rw [ho_eq]; exact
      (((hx g Ω).hasDerivAt.sub (hx g (-Ω)).hasDerivAt).const_mul (1 / 2 : ℝ)).deriv
  have hE_def : ∀ g Ω, evenResidual (slabQ (I_g g t x)) Ω =
      (1 / 2 : ℝ) * (slabQ (I_g g t x) Ω + slabQ (I_g g t x) (-Ω)) := fun g Ω ↦ by
    rw [evenResidual_def, evenPart_def]
  have hO_def : ∀ g Ω, oddResidual (slabQ (I_g g t x)) Ω =
      (1 / 2 : ℝ) * (slabQ (I_g g t x) Ω - slabQ (I_g g t x) (-Ω)) := fun g Ω ↦ by
    rw [oddResidual_def, oddPart_def]
  constructor
  · rintro ⟨hpde, hT⟩
    refine ⟨fun g Ω ↦ ?_, fun g Ω ↦ ?_, hT⟩
    · dsimp only; rw [hdt_O g Ω, hdx_E g Ω, hO_def g Ω]; linarith [hpde g Ω, hpde g (-Ω)]
    · dsimp only; rw [hdt_E g Ω, hdx_O g Ω, hE_def g Ω]; linarith [hpde g Ω, hpde g (-Ω)]
  · rintro ⟨hodd, heven, hT⟩
    refine ⟨fun g Ω ↦ ?_, hT⟩
    have ho := hodd g Ω; have he := heven g Ω
    dsimp only at ho he
    rw [hdt_O g Ω, hdx_E g Ω, hO_def g Ω] at ho
    rw [hdt_E g Ω, hdx_O g Ω, hE_def g Ω] at he
    have hq : slabQ (I_g g t x) Ω =
        (1 / 2 : ℝ) * (slabQ (I_g g t x) Ω + slabQ (I_g g t x) (-Ω)) +
        (1 / 2 : ℝ) * (slabQ (I_g g t x) Ω - slabQ (I_g g t x) (-Ω)) := by ring
    linarith

/-- Deriving the 1D macroscopic system (eq. 6.7) from the even-odd parity system (eq. 6.6)
by integrating the first row against `Ω` and second row against `1` over `[0, 1]`. -/
theorem solvesSlabMacro_of_solvesSlabEvenOdd {G : ℕ} {C P_0 C_v L_a L_s : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {ρ_g R_g : Fin G → ℝ → ℝ → ℝ} {E_Q O_Q : Fin G → ℝ → ℝ → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht_R : ∀ g, DifferentiableAt ℝ (fun s ↦ R_g g s x) t)
    (ht_rho : ∀ g, DifferentiableAt ℝ (fun s ↦ ρ_g g s x) t)
    (hx_R : ∀ g, DifferentiableAt ℝ (fun y ↦ R_g g t y) x)
    (ht_OQ : ∀ g Ω, DifferentiableAt ℝ (fun s ↦ O_Q g s x Ω) t)
    (hx_OQ : ∀ g Ω, DifferentiableAt ℝ (fun y ↦ O_Q g t y Ω) x)
    (ht_EQ : ∀ g Ω, DifferentiableAt ℝ (fun s ↦ E_Q g s x Ω) t)
    (hint_dx_E : ∀ g, IntervalIntegrable
      (fun Ω ↦ deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x) volume 0 1)
    (hint_EQ : ∀ g, IntervalIntegrable (E_Q g t x) volume 0 1)
    (hint_OQ : ∀ g, IntervalIntegrable (O_Q g t x) volume 0 1)
    (hEQ_zero : ∀ g, ∫ Ω in (0 : ℝ)..1, E_Q g t x Ω = 0)
    (hOQ_zero : ∀ g, ∫ Ω in (0 : ℝ)..1, Ω * O_Q g t x Ω = 0)
    (hdt_EQ_zero : ∀ g, ∫ Ω in (0 : ℝ)..1, deriv (fun s ↦ E_Q g s x Ω) t = 0)
    (hdt_OQ_zero : ∀ g, ∫ Ω in (0 : ℝ)..1, Ω * deriv (fun s ↦ O_Q g s x Ω) t = 0)
    (hdx_OQ_zero : ∀ g, ∫ Ω in (0 : ℝ)..1, Ω * deriv (fun y ↦ O_Q g t y Ω) x = 0)
    (hint_dt_EQ : ∀ g, IntervalIntegrable (fun Ω ↦ deriv (fun s ↦ E_Q g s x Ω) t) volume 0 1)
    (hint_dt_OQ : ∀ g, IntervalIntegrable
      (fun Ω ↦ Ω * deriv (fun s ↦ O_Q g s x Ω) t) volume 0 1)
    (hint_dx_OQ : ∀ g, IntervalIntegrable
      (fun Ω ↦ Ω * deriv (fun y ↦ O_Q g t y Ω) x) volume 0 1)
    (hEO : SolvesSlabEvenOdd C P_0 C_v L_a L_s σ_a1 σ_a2 σ_a σ_s σ_t B_g
      ρ_g R_g E_Q O_Q T t x) :
    SolvesSlabMacro C P_0 C_v L_a L_s σ_a1 σ_a2 σ_t B_g ρ_g R_g E_Q T t x := by
  rcases hEO with ⟨hodd, heven, hT⟩
  have hsq : ∫ Ω in (0 : ℝ)..1, Ω ^ 2 = (1 / 3 : ℝ) := by rw [integral_pow]; norm_num
  have hint_sq : ∀ c : ℝ, IntervalIntegrable (fun Ω : ℝ ↦ c * Ω ^ 2) volume 0 1 :=
    fun _ ↦ (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, hT⟩
  · have hpt : ∀ Ω, Ω * ((1 / C) * (Ω * deriv (fun s ↦ R_g g s x) t +
          deriv (fun s ↦ O_Q g s x Ω) t) + Ω * deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x) =
        Ω * (-((L_a + L_s) * σ_t g x * (Ω * R_g g t x)) -
          (L_a * σ_a g x + L_s * σ_s g x) * O_Q g t x Ω) := fun Ω ↦ by
      have hd1 : deriv (fun s ↦ Ω * R_g g s x + O_Q g s x Ω) t =
          Ω * deriv (fun s ↦ R_g g s x) t + deriv (fun s ↦ O_Q g s x Ω) t :=
        (((ht_R g).hasDerivAt.const_mul Ω).add (ht_OQ g Ω).hasDerivAt).deriv
      have h := hodd g Ω; rw [hd1] at h; rw [h]
    have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
      fun Ω _ ↦ hpt Ω
    rw [show (fun Ω : ℝ ↦ Ω * ((1 / C) * (Ω * deriv (fun s ↦ R_g g s x) t +
          deriv (fun s ↦ O_Q g s x Ω) t) + Ω * deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x)) =
        fun Ω ↦ ((1 / C) * deriv (fun s ↦ R_g g s x) t * Ω ^ 2 +
          (1 / C) * (Ω * deriv (fun s ↦ O_Q g s x Ω) t)) +
          Ω ^ 2 * deriv (fun y ↦ ρ_g g t y + E_Q g t y Ω) x from funext fun _ ↦ by ring,
      show (fun Ω : ℝ ↦ Ω * (-((L_a + L_s) * σ_t g x * (Ω * R_g g t x)) -
          (L_a * σ_a g x + L_s * σ_s g x) * O_Q g t x Ω)) =
        fun Ω ↦ -((L_a + L_s) * σ_t g x * R_g g t x) * Ω ^ 2 -
          (L_a * σ_a g x + L_s * σ_s g x) * (Ω * O_Q g t x Ω) from funext fun _ ↦ by ring]
      at hint_eq
    have hr2 : IntervalIntegrable
        (fun Ω : ℝ ↦ (L_a * σ_a g x + L_s * σ_s g x) * (Ω * O_Q g t x Ω)) volume 0 1 := by
      simpa using ((hint_OQ g).continuousOn_mul continuousOn_id).const_mul
        (L_a * σ_a g x + L_s * σ_s g x)
    rw [intervalIntegral.integral_add ((hint_sq _).add ((hint_dt_OQ g).const_mul (1 / C)))
        ((hint_dx_E g).continuousOn_mul (continuous_pow 2).continuousOn),
      intervalIntegral.integral_add (hint_sq _) ((hint_dt_OQ g).const_mul (1 / C)),
      intervalIntegral.integral_sub (hint_sq _) hr2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hdt_OQ_zero g, hOQ_zero g, hsq] at hint_eq
    linarith [show (1 / (3 * C) : ℝ) * deriv (fun s ↦ R_g g s x) t =
      (1 / C) * deriv (fun s ↦ R_g g s x) t * (1 / 3) by ring]
  · have hpt : ∀ Ω, (1 / C) * (deriv (fun s ↦ ρ_g g s x) t + deriv (fun s ↦ E_Q g s x Ω) t) +
          (deriv (fun y ↦ R_g g t y) x * Ω ^ 2 + Ω * deriv (fun y ↦ O_Q g t y Ω) x) =
        L_a * (σ_a2 g x * B_g g (T t x) - σ_a1 g x * ρ_g g t x) -
          (L_a * σ_a g x + L_s * σ_s g x) * E_Q g t x Ω := fun Ω ↦ by
      have hd1 : deriv (fun s ↦ ρ_g g s x + E_Q g s x Ω) t =
          deriv (fun s ↦ ρ_g g s x) t + deriv (fun s ↦ E_Q g s x Ω) t :=
        ((ht_rho g).hasDerivAt.add (ht_EQ g Ω).hasDerivAt).deriv
      have hd2 : deriv (fun y ↦ Ω * R_g g t y + O_Q g t y Ω) x =
          Ω * deriv (fun y ↦ R_g g t y) x + deriv (fun y ↦ O_Q g t y Ω) x :=
        (((hx_R g).hasDerivAt.const_mul Ω).add (hx_OQ g Ω).hasDerivAt).deriv
      have h := heven g Ω; rw [hd1, hd2] at h; linarith
    have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
      fun Ω _ ↦ hpt Ω
    rw [show (fun Ω : ℝ ↦ (1 / C) * (deriv (fun s ↦ ρ_g g s x) t + deriv (fun s ↦ E_Q g s x Ω) t) +
          (deriv (fun y ↦ R_g g t y) x * Ω ^ 2 + Ω * deriv (fun y ↦ O_Q g t y Ω) x)) =
        fun Ω ↦ ((1 / C) * deriv (fun s ↦ ρ_g g s x) t +
          (1 / C) * deriv (fun s ↦ E_Q g s x Ω) t) +
          (deriv (fun y ↦ R_g g t y) x * Ω ^ 2 + Ω * deriv (fun y ↦ O_Q g t y Ω) x) from
        funext fun _ ↦ by ring] at hint_eq
    rw [intervalIntegral.integral_add
        (intervalIntegrable_const.add ((hint_dt_EQ g).const_mul (1 / C)))
        ((hint_sq _).add (hint_dx_OQ g)),
      intervalIntegral.integral_add intervalIntegrable_const ((hint_dt_EQ g).const_mul (1 / C)),
      intervalIntegral.integral_add (hint_sq _) (hint_dx_OQ g),
      intervalIntegral.integral_sub intervalIntegrable_const ((hint_EQ g).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hdt_EQ_zero g, hdx_OQ_zero g, hEQ_zero g, hsq]
      at hint_eq
    simp only [smul_eq_mul, sub_zero, one_mul, mul_zero, add_zero] at hint_eq; linarith

/-! ### 2. Staggered-grid full discretization & boundary conditions (Sec. 6.1) -/

/-- Uniform spatial grid node `x_i = (i - 1) Δx` (`1 ≤ i ≤ N_x + 1`;
Sec. 6.1, `main.tex` L1371–1375). -/
def slabNode (Δx : ℝ) (i : ℕ) : ℝ := ((i : ℝ) - 1) * Δx

/-- Unfolding lemma for `slabNode`. -/
theorem slabNode_def (Δx : ℝ) (i : ℕ) : slabNode Δx i = ((i : ℝ) - 1) * Δx := by rw [slabNode]

/-- Staggered half-cell center `x_{i+1/2} = (x_i + x_{i+1}) / 2` (`1 ≤ i ≤ N_x`;
Sec. 6.1, `main.tex` L1371–1375). -/
noncomputable def slabCenter (Δx : ℝ) (i : ℕ) : ℝ := (slabNode Δx i + slabNode Δx (i + 1)) / 2

/-- Unfolding lemma for `slabCenter`. -/
theorem slabCenter_def (Δx : ℝ) (i : ℕ) :
    slabCenter Δx i = (slabNode Δx i + slabNode Δx (i + 1)) / 2 := by rw [slabCenter]

/-- Left domain endpoint `x_1 = 0`. -/
@[simp] theorem slabNode_one (Δx : ℝ) : slabNode Δx 1 = 0 := by rw [slabNode_def]; norm_num

/-- Right domain endpoint `x_{N_x + 1} = N_x Δx`. -/
theorem slabNode_last (N_x : ℕ) (Δx : ℝ) : slabNode Δx (N_x + 1) = (N_x : ℝ) * Δx := by
  rw [slabNode_def]; push_cast; ring

/-- Half-cell center formula `x_{i+1/2} = (i - 1/2) Δx`. -/
theorem slabCenter_eq (Δx : ℝ) (i : ℕ) : slabCenter Δx i = ((i : ℝ) - 1 / 2) * Δx := by
  rw [slabCenter_def, slabNode_def, slabNode_def]; push_cast; ring

/-- Adjacent cell-center spacing `x_{i+1/2} - x_{i-1/2} = Δx`. -/
theorem slabCenter_sub_prev (Δx : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    slabCenter Δx i - slabCenter Δx (i - 1) = Δx := by
  rw [slabCenter_eq, slabCenter_eq, Nat.cast_sub hi]; push_cast; ring

/-- Fully discrete staggered-grid macroscopic backward-Euler system (eq. 6.8):
cell index `i` (`1 ≤ i ≤ N_x`) denotes `x_{i+1/2}`, and node index `i` (`1 ≤ i ≤ N_x + 1`)
denotes `x_i`. -/
def SolvesFullyDiscreteMacro {G : ℕ} (N_x : ℕ) (C P_0 C_v L_a L_s Δt Δx : ℝ)
    (σ_t σ_a1 σ_a2 : Fin G → ℕ → ℝ) (B_next : Fin G → ℕ → ℝ)
    (ρ_prev ρ_next R_prev R_next : Fin G → ℕ → ℝ)
    (E_Q_prev : Fin G → ℕ → ℝ → ℝ) (T_prev T_next : ℕ → ℝ) : Prop :=
  (∀ (g : Fin G) (i : ℕ), 2 ≤ i → i ≤ N_x →
    (1 / (3 * C)) * (R_next g i - R_prev g i) / Δt +
      (1 / (3 * Δx)) * (ρ_next g i - ρ_next g (i - 1)) +
      (1 / Δx) * ((∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev g i Ω) -
        (∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev g (i - 1) Ω)) =
    -((L_a + L_s) * σ_t g i * R_next g i) / 3) ∧
  (∀ (g : Fin G) (i : ℕ), 1 ≤ i → i ≤ N_x →
    (1 / C) * (ρ_next g i - ρ_prev g i) / Δt + (R_next g (i + 1) - R_next g i) / (3 * Δx) =
      L_a * (σ_a2 g i * B_next g i - σ_a1 g i * ρ_next g i)) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ N_x →
    (C_v / (C * P_0)) * (T_next i - T_prev i) / Δt =
      ∑ g : Fin G, 4 * Real.pi * L_a * (σ_a1 g i * ρ_next g i - σ_a2 g i * B_next g i))

/-- Unfolding lemma for `SolvesFullyDiscreteMacro`. -/
@[simp] theorem solvesFullyDiscreteMacro_iff {G : ℕ} {N_x : ℕ}
    {C P_0 C_v L_a L_s Δt Δx : ℝ} {σ_t σ_a1 σ_a2 : Fin G → ℕ → ℝ}
    {B_next ρ_prev ρ_next R_prev R_next : Fin G → ℕ → ℝ}
    {E_Q_prev : Fin G → ℕ → ℝ → ℝ} {T_prev T_next : ℕ → ℝ} :
    SolvesFullyDiscreteMacro N_x C P_0 C_v L_a L_s Δt Δx σ_t σ_a1 σ_a2 B_next
        ρ_prev ρ_next R_prev R_next E_Q_prev T_prev T_next ↔
      (∀ (g : Fin G) (i : ℕ), 2 ≤ i → i ≤ N_x →
        (1 / (3 * C)) * (R_next g i - R_prev g i) / Δt +
          (1 / (3 * Δx)) * (ρ_next g i - ρ_next g (i - 1)) +
          (1 / Δx) * ((∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev g i Ω) -
            (∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev g (i - 1) Ω)) =
        -((L_a + L_s) * σ_t g i * R_next g i) / 3) ∧
      (∀ (g : Fin G) (i : ℕ), 1 ≤ i → i ≤ N_x →
        (1 / C) * (ρ_next g i - ρ_prev g i) / Δt + (R_next g (i + 1) - R_next g i) / (3 * Δx) =
          L_a * (σ_a2 g i * B_next g i - σ_a1 g i * ρ_next g i)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N_x →
        (C_v / (C * P_0)) * (T_next i - T_prev i) / Δt =
          ∑ g : Fin G, 4 * Real.pi * L_a *
            (σ_a1 g i * ρ_next g i - σ_a2 g i * B_next g i)) := Iff.rfl

/-- Fully discrete staggered-grid microscopic linear transport update (eq. 6.9) for the
even-odd residuals `(O_{Q_g}, E_{Q_g})`. -/
def SolvesFullyDiscreteMicro {G : ℕ} (N_x : ℕ) (C L_a L_s Δt Δx : ℝ)
    (σ_a_node σ_s_node σ_t_node σ_a_cell σ_s_cell σ_a1 σ_a2 : Fin G → ℕ → ℝ)
    (B_next ρ_prev ρ_next R_prev R_next : Fin G → ℕ → ℝ)
    (E_Q_prev E_Q_next O_Q_prev O_Q_next : Fin G → ℕ → ℝ → ℝ) : Prop :=
  (∀ (g : Fin G) (i : ℕ), 2 ≤ i → i ≤ N_x → ∀ Ω : ℝ,
    (1 / C) * (O_Q_next g i Ω - O_Q_prev g i Ω) / Δt +
      (Ω / C) * (R_next g i - R_prev g i) / Δt + Ω * (ρ_next g i - ρ_next g (i - 1)) / Δx +
      Ω * (E_Q_next g i Ω - E_Q_next g (i - 1) Ω) / Δx =
    -((L_a + L_s) * σ_t_node g i * (Ω * R_next g i)) -
      (L_a * σ_a_node g i + L_s * σ_s_node g i) * O_Q_next g i Ω) ∧
  (∀ (g : Fin G) (i : ℕ), 1 ≤ i → i ≤ N_x → ∀ Ω : ℝ,
    (1 / C) * (ρ_next g i - ρ_prev g i) / Δt + (1 / C) * (E_Q_next g i Ω - E_Q_prev g i Ω) / Δt +
      Ω ^ 2 * (R_next g (i + 1) - R_next g i) / Δx +
      Ω * (O_Q_next g (i + 1) Ω - O_Q_next g i Ω) / Δx =
    L_a * (σ_a2 g i * B_next g i - σ_a1 g i * ρ_next g i) -
      (L_a * σ_a_cell g i + L_s * σ_s_cell g i) * E_Q_next g i Ω)

/-- Unfolding lemma for `SolvesFullyDiscreteMicro`. -/
@[simp] theorem solvesFullyDiscreteMicro_iff {G : ℕ} {N_x : ℕ} {C L_a L_s Δt Δx : ℝ}
    {σ_a_node σ_s_node σ_t_node σ_a_cell σ_s_cell σ_a1 σ_a2 : Fin G → ℕ → ℝ}
    {B_next ρ_prev ρ_next R_prev R_next : Fin G → ℕ → ℝ}
    {E_Q_prev E_Q_next O_Q_prev O_Q_next : Fin G → ℕ → ℝ → ℝ} :
    SolvesFullyDiscreteMicro N_x C L_a L_s Δt Δx σ_a_node σ_s_node σ_t_node
        σ_a_cell σ_s_cell σ_a1 σ_a2 B_next ρ_prev ρ_next R_prev R_next
        E_Q_prev E_Q_next O_Q_prev O_Q_next ↔
      (∀ (g : Fin G) (i : ℕ), 2 ≤ i → i ≤ N_x → ∀ Ω : ℝ,
        (1 / C) * (O_Q_next g i Ω - O_Q_prev g i Ω) / Δt +
          (Ω / C) * (R_next g i - R_prev g i) / Δt + Ω * (ρ_next g i - ρ_next g (i - 1)) / Δx +
          Ω * (E_Q_next g i Ω - E_Q_next g (i - 1) Ω) / Δx =
        -((L_a + L_s) * σ_t_node g i * (Ω * R_next g i)) -
          (L_a * σ_a_node g i + L_s * σ_s_node g i) * O_Q_next g i Ω) ∧
      (∀ (g : Fin G) (i : ℕ), 1 ≤ i → i ≤ N_x → ∀ Ω : ℝ,
        (1 / C) * (ρ_next g i - ρ_prev g i) / Δt +
          (1 / C) * (E_Q_next g i Ω - E_Q_prev g i Ω) / Δt +
          Ω ^ 2 * (R_next g (i + 1) - R_next g i) / Δx +
          Ω * (O_Q_next g (i + 1) Ω - O_Q_next g i Ω) / Δx =
        L_a * (σ_a2 g i * B_next g i - σ_a1 g i * ρ_next g i) -
          (L_a * σ_a_cell g i + L_s * σ_s_cell g i) * E_Q_next g i Ω) := Iff.rfl

/-- Incoming boundary condition in even-odd parity form (eq. 6.10). -/
def SatisfiesEvenOddBC {G : ℕ} (N_x : ℕ)
    (E_next O_next : Fin G → ℕ → ℝ → ℝ) (b_L b_R : Fin G → ℝ → ℝ) : Prop :=
  ∀ (g : Fin G) (Ω : ℝ), 0 < Ω →
    E_next g 1 Ω + (1 / 2 : ℝ) * (O_next g 2 Ω + O_next g 1 Ω) = b_L g Ω ∧
    E_next g N_x Ω - (1 / 2 : ℝ) * (O_next g N_x Ω + O_next g (N_x + 1) Ω) = b_R g (-Ω)

/-- Unfolding lemma for `SatisfiesEvenOddBC`. -/
@[simp] theorem satisfiesEvenOddBC_iff {G : ℕ} {N_x : ℕ}
    {E_next O_next : Fin G → ℕ → ℝ → ℝ} {b_L b_R : Fin G → ℝ → ℝ} :
    SatisfiesEvenOddBC N_x E_next O_next b_L b_R ↔ ∀ (g : Fin G) (Ω : ℝ), 0 < Ω →
      E_next g 1 Ω + (1 / 2 : ℝ) * (O_next g 2 Ω + O_next g 1 Ω) = b_L g Ω ∧
      E_next g N_x Ω - (1 / 2 : ℝ) * (O_next g N_x Ω + O_next g (N_x + 1) Ω) =
        b_R g (-Ω) := Iff.rfl

/-- Inverted odd boundary condition update (eq. 6.11). -/
def SatisfiesInvertedBC {G : ℕ} (N_x : ℕ)
    (E_next O_next : Fin G → ℕ → ℝ → ℝ) (b_L b_R : Fin G → ℝ → ℝ) : Prop :=
  ∀ (g : Fin G) (Ω : ℝ), 0 < Ω →
    O_next g 1 Ω = 2 * (b_L g Ω - E_next g 1 Ω) - O_next g 2 Ω ∧
    O_next g (N_x + 1) Ω = 2 * (E_next g N_x Ω - b_R g (-Ω)) - O_next g N_x Ω

/-- Unfolding lemma for `SatisfiesInvertedBC`. -/
@[simp] theorem satisfiesInvertedBC_iff {G : ℕ} {N_x : ℕ}
    {E_next O_next : Fin G → ℕ → ℝ → ℝ} {b_L b_R : Fin G → ℝ → ℝ} :
    SatisfiesInvertedBC N_x E_next O_next b_L b_R ↔ ∀ (g : Fin G) (Ω : ℝ), 0 < Ω →
      O_next g 1 Ω = 2 * (b_L g Ω - E_next g 1 Ω) - O_next g 2 Ω ∧
      O_next g (N_x + 1) Ω = 2 * (E_next g N_x Ω - b_R g (-Ω)) - O_next g N_x Ω := Iff.rfl

/-- Boundary condition inversion equivalence (eq. 6.10 ↔ eq. 6.11). -/
theorem satisfiesEvenOddBC_iff_inverted {G : ℕ} {N_x : ℕ}
    {E_next O_next : Fin G → ℕ → ℝ → ℝ} {b_L b_R : Fin G → ℝ → ℝ} :
    SatisfiesEvenOddBC N_x E_next O_next b_L b_R ↔
      SatisfiesInvertedBC N_x E_next O_next b_L b_R := by
  constructor <;> intro h g Ω hΩ <;> obtain ⟨hL, hR⟩ := h g Ω hΩ <;> constructor <;> linarith

/-- Algorithm 1 even-parity reconstruction `E_g^{n+1} = ρ_g^{n+1} + E_{Q_g}^{n+1}` (eq. 6.5). -/
def reconstructEven (ρ_g : ℝ) (E_Q : ℝ → ℝ) (Ω : ℝ) : ℝ := ρ_g + E_Q Ω

/-- Unfolding lemma for `reconstructEven`. -/
theorem reconstructEven_def (ρ_g : ℝ) (E_Q : ℝ → ℝ) (Ω : ℝ) :
    reconstructEven ρ_g E_Q Ω = ρ_g + E_Q Ω := by rw [reconstructEven]

/-- Algorithm 1 odd-parity reconstruction `O_g^{n+1} = Ω R_g^{n+1} + O_{Q_g}^{n+1}` (eq. 6.5). -/
def reconstructOdd (R_g : ℝ) (O_Q : ℝ → ℝ) (Ω : ℝ) : ℝ := Ω * R_g + O_Q Ω

/-- Unfolding lemma for `reconstructOdd`. -/
theorem reconstructOdd_def (R_g : ℝ) (O_Q : ℝ → ℝ) (Ω : ℝ) :
    reconstructOdd R_g O_Q Ω = Ω * R_g + O_Q Ω := by rw [reconstructOdd]

/-- Algorithm 1 discrete transport consistency: reconstructing `E_g = ρ_g + E_{Q_g}` and
`O_g = Ω R_g + O_{Q_g}` from solutions of (6.8)–(6.9) satisfies the staggered-grid discrete
even-odd transport system. -/
theorem algorithm1_discrete_evenOdd_consistency {G : ℕ} {N_x : ℕ} {C L_a L_s Δt Δx : ℝ}
    {σ_a_node σ_s_node σ_t_node σ_a_cell σ_s_cell σ_a1 σ_a2 : Fin G → ℕ → ℝ}
    {B_next ρ_prev ρ_next R_prev R_next : Fin G → ℕ → ℝ}
    {E_Q_prev E_Q_next O_Q_prev O_Q_next : Fin G → ℕ → ℝ → ℝ}
    (hmicro : SolvesFullyDiscreteMicro N_x C L_a L_s Δt Δx σ_a_node σ_s_node σ_t_node
      σ_a_cell σ_s_cell σ_a1 σ_a2 B_next ρ_prev ρ_next R_prev R_next
      E_Q_prev E_Q_next O_Q_prev O_Q_next) :
    (∀ (g : Fin G) (i : ℕ), 2 ≤ i → i ≤ N_x → ∀ Ω : ℝ,
      (1 / C) * (reconstructOdd (R_next g i) (O_Q_next g i) Ω -
          reconstructOdd (R_prev g i) (O_Q_prev g i) Ω) / Δt +
        Ω * (reconstructEven (ρ_next g i) (E_Q_next g i) Ω -
          reconstructEven (ρ_next g (i - 1)) (E_Q_next g (i - 1)) Ω) / Δx =
      -((L_a + L_s) * σ_t_node g i * (Ω * R_next g i)) -
        (L_a * σ_a_node g i + L_s * σ_s_node g i) * O_Q_next g i Ω) ∧
    (∀ (g : Fin G) (i : ℕ), 1 ≤ i → i ≤ N_x → ∀ Ω : ℝ,
      (1 / C) * (reconstructEven (ρ_next g i) (E_Q_next g i) Ω -
          reconstructEven (ρ_prev g i) (E_Q_prev g i) Ω) / Δt +
        Ω * (reconstructOdd (R_next g (i + 1)) (O_Q_next g (i + 1)) Ω -
          reconstructOdd (R_next g i) (O_Q_next g i) Ω) / Δx =
      L_a * (σ_a2 g i * B_next g i - σ_a1 g i * ρ_next g i) -
        (L_a * σ_a_cell g i + L_s * σ_s_cell g i) * E_Q_next g i Ω) := by
  rcases hmicro with ⟨h1, h2⟩
  refine ⟨fun g i hi1 hi2 Ω ↦ ?_, fun g i hi1 hi2 Ω ↦ ?_⟩
  · rw [reconstructOdd_def, reconstructOdd_def, reconstructEven_def, reconstructEven_def,
      ← h1 g i hi1 hi2 Ω]; ring
  · rw [reconstructEven_def, reconstructEven_def, reconstructOdd_def, reconstructOdd_def,
      ← h2 g i hi1 hi2 Ω]; ring

/-- Algorithm 1 moment preservation: if `E_{Q_g}` has zero half-range zeroth moment and `O_{Q_g}`
has zero half-range first moment, then reconstructing `E_g^{n+1}` and `O_g^{n+1}` recovers
`∫_0^1 E_g^{n+1} dΩ = ρ_g^{n+1}` and `3 ∫_0^1 Ω O_g^{n+1} dΩ = R_g^{n+1}`. -/
theorem algorithm1_moment_preservation {ρ_g R_g : ℝ} {E_Q O_Q : ℝ → ℝ}
    (hE_int : IntervalIntegrable E_Q volume 0 1) (hO_int : IntervalIntegrable O_Q volume 0 1)
    (hE_zero : ∫ Ω in (0 : ℝ)..1, E_Q Ω = 0) (hO_zero : ∫ Ω in (0 : ℝ)..1, Ω * O_Q Ω = 0) :
    ∫ Ω in (0 : ℝ)..1, reconstructEven ρ_g E_Q Ω = ρ_g ∧
      3 * ∫ Ω in (0 : ℝ)..1, Ω * reconstructOdd R_g O_Q Ω = R_g := by
  have heqE : reconstructEven ρ_g E_Q = fun Ω ↦ ρ_g + E_Q Ω :=
    funext (reconstructEven_def ρ_g E_Q)
  have heqO : (fun Ω ↦ Ω * reconstructOdd R_g O_Q Ω) = fun Ω ↦ R_g * Ω ^ 2 + Ω * O_Q Ω :=
    funext fun Ω ↦ by rw [reconstructOdd_def]; ring
  constructor
  · rw [heqE, intervalIntegral.integral_add intervalIntegrable_const hE_int,
      intervalIntegral.integral_const, hE_zero]; simp
  · have hmulO : IntervalIntegrable (fun Ω ↦ Ω * O_Q Ω) volume 0 1 := by
      simpa using hO_int.continuousOn_mul continuousOn_id
    have hr : IntervalIntegrable (fun Ω : ℝ ↦ R_g * Ω ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    rw [heqO, intervalIntegral.integral_add hr hmulO,
      intervalIntegral.integral_const_mul, hO_zero, integral_pow]
    norm_num; ring

/-- Non-vacuity witness: a non-degenerate solution of the coupled fully discrete system
(6.8)–(6.10) with `N_x = 2`, `G = 2`, strictly positive parameters, and nonzero temperature
and density increments. -/
theorem fullyDiscrete_nonvacuity :
    ∃ (N_x : ℕ) (C P_0 C_v L_a L_s Δt Δx : ℝ)
      (σ_a_node σ_s_node σ_t_node σ_a_cell σ_s_cell σ_a1 σ_a2 : Fin 2 → ℕ → ℝ)
      (B_next ρ_prev ρ_next R_prev R_next : Fin 2 → ℕ → ℝ)
      (E_Q_prev E_Q_next O_Q_prev O_Q_next : Fin 2 → ℕ → ℝ → ℝ)
      (T_prev T_next : ℕ → ℝ) (b_L b_R : Fin 2 → ℝ → ℝ),
      N_x = 2 ∧ 0 < C ∧ 0 < P_0 ∧ 0 < C_v ∧ 0 < L_a ∧ 0 < L_s ∧ 0 < Δt ∧ 0 < Δx ∧
      (∀ i, 1 ≤ i → i ≤ N_x → T_prev i ≠ T_next i) ∧
      SolvesFullyDiscreteMacro N_x C P_0 C_v L_a L_s Δt Δx σ_t_node σ_a1 σ_a2 B_next
        ρ_prev ρ_next R_prev R_next E_Q_prev T_prev T_next ∧
      SolvesFullyDiscreteMicro N_x C L_a L_s Δt Δx σ_a_node σ_s_node σ_t_node
        σ_a_cell σ_s_cell σ_a1 σ_a2 B_next ρ_prev ρ_next R_prev R_next
        E_Q_prev E_Q_next O_Q_prev O_Q_next ∧
      SatisfiesEvenOddBC N_x (fun g i ↦ reconstructEven (ρ_next g i) (E_Q_next g i))
        (fun g i ↦ reconstructOdd (R_next g i) (O_Q_next g i)) b_L b_R := by
  refine ⟨2, 1, 1, 8 * Real.pi, 1, 1, 1, 1,
    fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 3, fun _ _ ↦ 1, fun _ _ ↦ 2,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0,
    fun _ ↦ 2, fun _ ↦ 1, fun _ _ ↦ 2, fun _ _ ↦ 2,
    rfl, one_pos, one_pos, by positivity, one_pos, one_pos, one_pos, one_pos,
    fun _ _ _ ↦ by norm_num, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by norm_num, fun _ _ _ ↦ ?_⟩; simp; ring
  · exact ⟨fun _ _ _ _ _ ↦ by ring, fun _ _ _ _ _ ↦ by norm_num⟩
  · intro _ Ω _; simp [reconstructEven_def, reconstructOdd_def]

/-! ### 3. Gray radiation diffusion AP property of the fully discrete scheme (Sec. 6.2) -/

/-- Exact discrete total-energy conservation identity combining (6.8b) summed over `g` and
(6.8c) in the diffusive scaling `P_0 = 1`, `C = 1 / ε`, `L_a = 1 / ε`. -/
theorem fullyDiscrete_energy_conservation {G : ℕ} {N_x : ℕ} {ε C_v L_s Δt Δx : ℝ} (hε : ε ≠ 0)
    {σ_t σ_a1 σ_a2 : Fin G → ℕ → ℝ} {B_next ρ_prev ρ_next R_prev R_next : Fin G → ℕ → ℝ}
    {E_Q_prev : Fin G → ℕ → ℝ → ℝ} {T_prev T_next : ℕ → ℝ}
    (hmac : SolvesFullyDiscreteMacro N_x (1 / ε) 1 C_v (1 / ε) L_s Δt Δx σ_t σ_a1 σ_a2
      B_next ρ_prev ρ_next R_prev R_next E_Q_prev T_prev T_next)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N_x) :
    4 * Real.pi * (∑ g : Fin G, ρ_next g i - ∑ g : Fin G, ρ_prev g i) / Δt +
      C_v * (T_next i - T_prev i) / Δt =
    -(4 * Real.pi / (3 * ε * Δx)) * ∑ g : Fin G, (R_next g (i + 1) - R_next g i) := by
  rcases hmac with ⟨_, h2, h3⟩
  have hT := h3 i hi1 hi2
  rw [mul_one, div_div_eq_mul_div, div_one, mul_comm C_v ε] at hT
  have hT_div : C_v * (T_next i - T_prev i) / Δt = (1 / ε) * ∑ g : Fin G,
      4 * Real.pi * (1 / ε) * (σ_a1 g i * ρ_next g i - σ_a2 g i * B_next g i) := by
    rw [← hT]; field_simp [hε]
  have hcancel : ∑ g : Fin G, (4 * Real.pi / ε) *
          (ε * (ρ_next g i - ρ_prev g i) / Δt + (R_next g (i + 1) - R_next g i) / (3 * Δx)) +
        C_v * (T_next i - T_prev i) / Δt = 0 := by
    rw [hT_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hg := h2 g i hi1 hi2; rw [one_div_one_div] at hg; rw [hg]; field_simp [hε]; ring
  have hsplit : ∑ g : Fin G, (4 * Real.pi / ε) *
          (ε * (ρ_next g i - ρ_prev g i) / Δt + (R_next g (i + 1) - R_next g i) / (3 * Δx)) =
      4 * Real.pi * (∑ g : Fin G, ρ_next g i - ∑ g : Fin G, ρ_prev g i) / Δt +
        (4 * Real.pi / (3 * ε * Δx)) * ∑ g : Fin G, (R_next g (i + 1) - R_next g i) := by
    simp_rw [show ∀ g : Fin G, (4 * Real.pi / ε) *
        (ε * (ρ_next g i - ρ_prev g i) / Δt + (R_next g (i + 1) - R_next g i) / (3 * Δx)) =
      (4 * Real.pi / Δt) * (ρ_next g i - ρ_prev g i) +
        (4 * Real.pi / (3 * ε * Δx)) * (R_next g (i + 1) - R_next g i) from
      fun _ ↦ by field_simp [hε], Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  linarith

private lemma rayleigh_jeans_bound {x : ℝ} (hx : 0 < x) :
    x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2 ≤ 1 := by
  have hsub_pos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hsinh : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.exp (t / 2) - Real.exp (-(t / 2)) - t) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
          (Real.continuous_exp.comp (continuous_id.div_const 2).neg)).sub
          continuous_id |>.continuousOn
      · exact ((((Real.differentiable_exp.comp (differentiable_id.div_const 2)).sub
          (Real.differentiable_exp.comp (differentiable_id.div_const 2).neg)).sub
          differentiable_id)).differentiableOn
      · intro t _
        have hda : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
        have hdb : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s / 2)))
            (Real.exp (-(t / 2)) * (-(1 / 2))) t := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_exp (-(t / 2))).comp t ((hasDerivAt_id t).div_const 2).neg
        rw [show (fun s : ℝ ↦ Real.exp (s / 2) - Real.exp (-(s / 2)) - s) =
            ((fun s ↦ Real.exp (s / 2)) - fun s ↦ Real.exp (-(s / 2))) - id from rfl,
          ((hda.sub hdb).sub (hasDerivAt_id t)).deriv]
        have hprod : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (t / 2), sq_nonneg (Real.exp (t / 2) - 1)]
    have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by norm_num) hx.le hx.le
    simp only [zero_div, neg_zero, Real.exp_zero, sub_self] at h0; linarith
  have hsq : x ^ 2 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
    simpa [sq] using mul_self_le_mul_self hx.le hsinh
  have hid : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 * Real.exp x =
      (Real.exp x - 1) ^ 2 := by
    have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp (-(x / 2)) ^ 2 * Real.exp x = 1 := by
      rw [← h1, show Real.exp (-(x / 2)) ^ 2 * Real.exp (x / 2) ^ 2 =
        (Real.exp (-(x / 2)) * Real.exp (x / 2)) ^ 2 by ring, h2]; norm_num
    nlinarith
  rw [div_le_one (pow_pos hsub_pos 2)]
  exact (mul_le_mul_of_nonneg_right hsq (Real.exp_pos x).le).trans hid.le

private lemma dimensionlessPlanckDerivT_le_bound {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    dimensionlessPlanckDerivT ν T ≤ (15 / (4 * Real.pi ^ 5)) * ν ^ 2 := by
  rw [dimensionlessPlanckDerivT_def]
  have hrb := rayleigh_jeans_bound (div_pos hν hT)
  have hsub : 0 < Real.exp (ν / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))
  have h1 : ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2) =
      ν ^ 2 * ((ν / T) ^ 2 * Real.exp (ν / T) / (Real.exp (ν / T) - 1) ^ 2) := by
    field_simp [hT.ne', hsub.ne']
  exact mul_le_mul_of_nonneg_left (by rw [h1]; nlinarith [sq_nonneg ν]) (by positivity)

private lemma continuousAt_dimensionlessPlanckDerivT_temp {ν T₀ : ℝ} (hν : 0 < ν) (hT₀ : 0 < T₀) :
    ContinuousAt (fun T : ℝ ↦ dimensionlessPlanckDerivT ν T) T₀ := by
  have heq : (fun T : ℝ ↦ dimensionlessPlanckDerivT ν T) = fun T ↦ 15 / (4 * Real.pi ^ 5) *
      (ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2)) :=
    funext fun T ↦ dimensionlessPlanckDerivT_def ν T
  have hcont_div : ContinuousAt (fun T : ℝ ↦ ν / T) T₀ :=
    continuousAt_const.div continuousAt_id hT₀.ne'
  have hsub : 0 < Real.exp (ν / T₀) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT₀))
  rw [heq]
  exact continuousAt_const.mul ((continuousAt_const.mul
    (Real.continuous_exp.continuousAt.comp hcont_div)).div ((continuousAt_id.pow 2).mul
      (((Real.continuous_exp.continuousAt.comp hcont_div).sub continuousAt_const).pow 2))
      (by positivity))

private lemma intervalIntegrable_mul_dimensionlessPlanckDerivT {G : ℕ} (grid : FreqGrid G)
    (g : Fin G) {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc (grid.lo g) (grid.hi g)))
    {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T) volume
      (grid.lo g) (grid.hi g) := by
  have hle : grid.lo g ≤ grid.hi g := by
    rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact (grid.strictMono g.castSucc_lt_succ).le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hsub : Ioc (grid.lo g) (grid.hi g) ⊆ Ioi (0 : ℝ) :=
    fun ν hν ↦ lt_of_le_of_lt (grid.lo_nonneg g) hν.1
  have hdp_int := (integrableOn_dimensionlessPlanckDerivT hT).mono_set hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hmeas := (hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul
    hdp_int.aestronglyMeasurable
  refine (hdp_int.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
  have hpos := dimensionlessPlanckDerivT_pos (hsub hν) hT
  rw [norm_mul, Real.norm_of_nonneg hpos.le, mul_comm]
  exact (mul_le_mul_of_nonneg_left (hM ν (Ioc_subset_Icc_self hν)) hpos.le).trans_eq (mul_comm _ _)

private lemma tendsto_groupInt_mul_dimensionlessPlanckDerivT {G : ℕ} (grid : FreqGrid G)
    (g : Fin G) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {W : ι → ℝ → ℝ} {w : ℝ → ℝ} {T : ι → ℝ} {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hT : Tendsto T l (𝓝 T₀))
    (hW_meas : ∀ᶠ a in l, AEStronglyMeasurable (fun ν ↦ W a ν)
      (volume.restrict (Ioc (grid.lo g) (grid.hi g))))
    (hW_bound : ∃ M : ℝ, ∀ᶠ a in l, ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), ‖W a ν‖ ≤ M)
    (hW_lim : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), Tendsto (fun a ↦ W a ν) l (𝓝 (w ν))) :
    Tendsto (fun a ↦ grid.groupInt g (fun ν ↦ W a ν * dimensionlessPlanckDerivT ν (T a))) l
      (𝓝 (grid.groupInt g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T₀))) := by
  have hle : grid.lo g ≤ grid.hi g := by
    rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact (grid.strictMono g.castSucc_lt_succ).le
  simp_rw [FreqGrid.groupInt_def, intervalIntegral.integral_of_le hle]
  obtain ⟨M, hM⟩ := hW_bound
  have hT_pos : ∀ᶠ a in l, 0 < T a := hT.eventually (eventually_gt_nhds hT₀)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max M 0 * ((15 / (4 * Real.pi ^ 5)) * (grid.hi g) ^ 2)) ?_ ?_ ?_ ?_
  · filter_upwards [hW_meas, hT_pos] with a hWa hTa
    have hsub : Ioc (grid.lo g) (grid.hi g) ⊆ Ioi (0 : ℝ) :=
      fun ν hν ↦ lt_of_le_of_lt (grid.lo_nonneg g) hν.1
    exact hWa.mul ((integrableOn_dimensionlessPlanckDerivT hTa).mono_set hsub).aestronglyMeasurable
  · filter_upwards [hM, hT_pos] with a ha hTa
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
    have hν_pos : 0 < ν := lt_of_le_of_lt (grid.lo_nonneg g) hν.1
    have hdp_pos := dimensionlessPlanckDerivT_pos hν_pos hTa
    have hdp_le : dimensionlessPlanckDerivT ν (T a) ≤
        (15 / (4 * Real.pi ^ 5)) * (grid.hi g) ^ 2 := by
      have h1 := dimensionlessPlanckDerivT_le_bound hν_pos hTa
      have h2 : ν ^ 2 ≤ (grid.hi g) ^ 2 := pow_le_pow_left₀ hν_pos.le hν.2 2
      have hc : 0 ≤ (15 / (4 * Real.pi ^ 5) : ℝ) := by positivity
      nlinarith
    rw [norm_mul, Real.norm_of_nonneg hdp_pos.le]
    exact mul_le_mul ((ha ν hν).trans (le_max_left _ _)) hdp_le hdp_pos.le (le_max_right _ _)
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
    have hν_pos : 0 < ν := lt_of_le_of_lt (grid.lo_nonneg g) hν.1
    exact (hW_lim ν hν).mul
      ((continuousAt_dimensionlessPlanckDerivT_temp hν_pos hT₀).tendsto.comp hT)

private lemma groupPlanckDerivT_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {T : ℝ} (hT : 0 < T) : 0 < grid.groupPlanckDerivT g T := by
  rw [FreqGrid.groupPlanckDerivT_def, FreqGrid.groupInt_def]
  have hint : IntervalIntegrable (fun ν ↦ dimensionlessPlanckDerivT ν T) volume
      (grid.lo g) (grid.hi g) := by
    simpa using intervalIntegrable_mul_dimensionlessPlanckDerivT grid g (w := fun _ ↦ 1)
      continuousOn_const hT
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun ν hν ↦ dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT)
    (by rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact grid.strictMono g.castSucc_lt_succ)

private lemma tendsto_groupPlanckDerivT {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {T : ι → ℝ} {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun a ↦ grid.groupPlanckDerivT g (T a)) l (𝓝 (grid.groupPlanckDerivT g T₀)) := by
  simp_rw [FreqGrid.groupPlanckDerivT_def]
  simpa using tendsto_groupInt_mul_dimensionlessPlanckDerivT grid g hT₀ hT
    (W := fun _ _ ↦ (1 : ℝ)) (w := fun _ ↦ 1) (T := T)
    (Eventually.of_forall fun _ ↦ aestronglyMeasurable_const)
    ⟨1, Eventually.of_forall fun _ _ _ ↦ by norm_num⟩ (fun _ _ ↦ tendsto_const_nhds)

private lemma groupInt_mul_derivT_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc (grid.lo g) (grid.hi g)))
    (hw_pos : ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < w ν) {T : ℝ} (hT : 0 < T) :
    0 < grid.groupInt g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T) := by
  rw [FreqGrid.groupInt_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_mul_dimensionlessPlanckDerivT grid g hw_cont hT) ?_
    (by rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact grid.strictMono g.castSucc_lt_succ)
  exact fun ν hν ↦ mul_pos (hw_pos ν hν)
    (dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT)

private lemma abs_mul_div_le {a b d M : ℝ} (hd : 0 < d) (ha : |a| ≤ 1) (hb : |b| ≤ M) :
    |a * b / d| ≤ |M| / d := by
  rw [abs_div, abs_mul, abs_of_pos hd]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul ha (hb.trans (le_abs_self _)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
    hd.le

private lemma nhdsWithin_pos_le_one : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε ∧ ε ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε h1 h2
  exact ⟨h1, h2.le⟩

private lemma tendsto_abs_zero_and_sq_integral_zero {f : ℝ → ℝ → ℝ} (K : ℝ)
    (hK_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω ∈ Icc (0 : ℝ) 1, |f ε Ω| ≤ ε * K)
    (hf_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable (fun Ω ↦ Ω ^ 2 * f ε Ω) volume 0 1) :
    (∀ Ω ∈ Icc (0 : ℝ) 1, Tendsto (fun ε ↦ f ε Ω) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * f ε Ω) (𝓝[>] 0) (𝓝 0) := by
  have hK_tend : Tendsto (fun ε : ℝ ↦ ε * K) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const K)
  constructor
  · intro Ω hΩ
    refine squeeze_zero_norm' ?_ hK_tend
    filter_upwards [hK_bound] with ε hε; simpa [Real.norm_eq_abs] using hε Ω hΩ
  · refine squeeze_zero_norm' ?_ hK_tend
    filter_upwards [hK_bound, hf_int] with ε hε _
    have hle : ∀ Ω ∈ Ι (0 : ℝ) 1, ‖Ω ^ 2 * f ε Ω‖ ≤ ε * K := fun Ω hΩ ↦ by
      rw [uIoc_of_le zero_le_one] at hΩ
      have hsq : Ω ^ 2 ≤ 1 := by nlinarith [hΩ.1, hΩ.2]
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg Ω), Real.norm_eq_abs]
      exact (mul_le_mul hsq (hε Ω ⟨hΩ.1.le, hΩ.2⟩) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hle

/-- Fully discrete gray-regime microscopic residual asymptotics (eqs. 6.15–6.16):
from `(6.8b)` and `(6.9b)` with `L_a = L_s = 1/ε` and `C = 1/ε`, `E_{Q_g,i+1/2}^{n+1} → 0`
and `∫_0^1 Ω^2 E_{Q_g,i+1/2}^{n+1} dΩ → 0` as `ε → 0⁺`. -/
theorem fullyDiscrete_gray_eq6_15_eq6_16 {G : ℕ} {N_x : ℕ} {C_v Δt Δx : ℝ}
    (hΔt : 0 < Δt) (hΔx : 0 < Δx)
    {σ_a_node σ_s_node σ_t_node σ_a_cell σ_s_cell σ_a1 σ_a2 : ℝ → Fin G → ℕ → ℝ}
    {B_next ρ_prev ρ_next R_prev R_next : ℝ → Fin G → ℕ → ℝ}
    {E_Q_prev E_Q_next O_Q_prev O_Q_next : ℝ → Fin G → ℕ → ℝ → ℝ} {T_prev T_next : ℝ → ℕ → ℝ}
    (hmac : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesFullyDiscreteMacro N_x (1 / ε) 1 C_v (1 / ε) (1 / ε)
      Δt Δx (σ_t_node ε) (σ_a1 ε) (σ_a2 ε) (B_next ε) (ρ_prev ε) (ρ_next ε)
      (R_prev ε) (R_next ε) (E_Q_prev ε) (T_prev ε) (T_next ε))
    (hmicro : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesFullyDiscreteMicro N_x (1 / ε) (1 / ε) (1 / ε) Δt Δx
      (σ_a_node ε) (σ_s_node ε) (σ_t_node ε) (σ_a_cell ε) (σ_s_cell ε)
      (σ_a1 ε) (σ_a2 ε) (B_next ε) (ρ_prev ε) (ρ_next ε) (R_prev ε) (R_next ε)
      (E_Q_prev ε) (E_Q_next ε) (O_Q_prev ε) (O_Q_next ε))
    {g : Fin G} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N_x)
    (hσ_pos : ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≤ σ_a_cell ε g i + σ_s_cell ε g i)
    (hR_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |R_next ε g (i + 1) - R_next ε g i| ≤ M)
    (hE_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω ∈ Icc (0 : ℝ) 1,
      |E_Q_next ε g i Ω - E_Q_prev ε g i Ω| ≤ M)
    (hO_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω ∈ Icc (0 : ℝ) 1,
      |O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω| ≤ M)
    (hE_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun Ω ↦ Ω ^ 2 * E_Q_next ε g i Ω) volume 0 1) :
    (∀ Ω ∈ Icc (0 : ℝ) 1, Tendsto (fun ε ↦ E_Q_next ε g i Ω) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_next ε g i Ω) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc, hσ_ev⟩ := hσ_pos; obtain ⟨MR, hMR⟩ := hR_bdd
  obtain ⟨ME, hME⟩ := hE_bdd; obtain ⟨MO, hMO⟩ := hO_bdd
  let K : ℝ := (|ME| / Δt + |MR| / Δx + |MO| / Δx) / c
  refine tendsto_abs_zero_and_sq_integral_zero K ?_ hE_int
  filter_upwards [hmac, hmicro, hσ_ev, hMR, hME, hMO, nhdsWithin_pos_le_one] with
      ε ⟨_, h2, _⟩ ⟨_, hmic2⟩ hσ hR hE hO ⟨hε_pos, hε_le⟩ Ω hΩ
  have hmac_i := h2 g i hi1 hi2; have hmic_i := hmic2 g i hi1 hi2 Ω
  rw [one_div_one_div] at hmac_i hmic_i
  have hσ_ne : σ_a_cell ε g i + σ_s_cell ε g i ≠ 0 := (lt_of_lt_of_le hc hσ).ne'
  have hsub : ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt +
        (Ω ^ 2 - 1 / 3) * (R_next ε g (i + 1) - R_next ε g i) / Δx +
        Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx =
      -(1 / ε) * (σ_a_cell ε g i + σ_s_cell ε g i) * E_Q_next ε g i Ω := by
    have hsplit : ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt +
          (Ω ^ 2 - 1 / 3) * (R_next ε g (i + 1) - R_next ε g i) / Δx +
          Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx =
        (ε * (ρ_next ε g i - ρ_prev ε g i) / Δt + ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt +
          Ω ^ 2 * (R_next ε g (i + 1) - R_next ε g i) / Δx +
          Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx) -
        (ε * (ρ_next ε g i - ρ_prev ε g i) / Δt + (R_next ε g (i + 1) - R_next ε g i) / (3 * Δx)) :=
      by ring
    rw [hsplit, hmic_i, hmac_i]; ring
  have hE_eq : E_Q_next ε g i Ω = -(ε / (σ_a_cell ε g i + σ_s_cell ε g i)) *
      (ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt +
        (Ω ^ 2 - 1 / 3) * (R_next ε g (i + 1) - R_next ε g i) / Δx +
        Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx) := by
    rw [hsub]; field_simp [hε_pos.ne', hσ_ne]
  have hΩ_sq : |Ω ^ 2 - 1 / 3| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg Ω, hΩ.1, hΩ.2]
  have h_inner : |ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt +
        (Ω ^ 2 - 1 / 3) * (R_next ε g (i + 1) - R_next ε g i) / Δx +
        Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx| ≤
      |ME| / Δt + |MR| / Δx + |MO| / Δx := by
    have h1 := abs_mul_div_le hΔt (by rw [abs_of_pos hε_pos]; exact hε_le) (hE Ω hΩ)
    have h2 := abs_mul_div_le hΔx hΩ_sq hR
    have h3 := abs_mul_div_le hΔx (abs_le.mpr ⟨by linarith [hΩ.1], hΩ.2⟩) (hO Ω hΩ)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h3)).trans (by linarith [h1, h2])
  rw [hE_eq, abs_mul, abs_neg, abs_div, abs_of_pos hε_pos, abs_of_pos (lt_of_lt_of_le hc hσ)]
  exact (mul_le_mul (div_le_div_of_nonneg_left hε_pos.le hc hσ) h_inner
    (abs_nonneg _) (div_nonneg hε_pos.le hc.le)).trans_eq (by dsimp only [K]; ring)

private lemma tendsto_neg_inv_mul_R_of_decomposedTotalOpacity
    {G N_x : ℕ} (grid : FreqGrid G) {P_0 C_v Δt Δx : ℝ} (hΔx : Δx ≠ 0)
    {L_a L_s : ℝ → ℝ} {σ_a_node σ_s_node : Fin G → ℕ → ℝ → ℝ}
    {σ_a1 σ_a2 : ℝ → Fin G → ℕ → ℝ} {B_next ρ_prev ρ_next R_prev R_next : ℝ → Fin G → ℕ → ℝ}
    {E_Q_prev : ℝ → Fin G → ℕ → ℝ → ℝ} {T_prev T_next T_arg : ℝ → ℕ → ℝ}
    {g : Fin G} {i : ℕ} (hi2 : 2 ≤ i) (hiNx : i ≤ N_x)
    {W : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {T_lim ρ_lim_right ρ_lim_left : ℝ} (hT_pos : 0 < T_lim)
    (hT_lim : Tendsto (fun ε ↦ T_arg ε i) (𝓝[>] 0) (𝓝 T_lim))
    (hLaLs_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L_a ε + L_s ε)
    (hW_scale : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ Icc (grid.lo g) (grid.hi g),
      1 / (L_a ε * σ_a_node g i ν + L_s ε * σ_s_node g i ν) = ε * W ε ν)
    (hW_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (W ε) (Icc (grid.lo g) (grid.hi g)))
    (hW_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < W ε ν)
    (hW_bound : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), ‖W ε ν‖ ≤ M)
    (hW_lim : ∀ ν ∈ Ioc (grid.lo g) (grid.hi g), Tendsto (fun ε ↦ W ε ν) (𝓝[>] 0) (𝓝 (w ν)))
    (hmac : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SolvesFullyDiscreteMacro N_x (1 / ε) P_0 C_v (L_a ε) (L_s ε) Δt Δx
        (fun g' i' ↦ decomposedTotalOpacity grid g' (L_a ε) (L_s ε)
          (σ_a_node g' i') (σ_s_node g' i') (T_arg ε i'))
        (σ_a1 ε) (σ_a2 ε) (B_next ε)
        (ρ_prev ε) (ρ_next ε) (R_prev ε) (R_next ε) (E_Q_prev ε) (T_prev ε) (T_next ε))
    (hρ_r : Tendsto (fun ε ↦ ρ_next ε g i) (𝓝[>] 0) (𝓝 ρ_lim_right))
    (hρ_l : Tendsto (fun ε ↦ ρ_next ε g (i - 1)) (𝓝[>] 0) (𝓝 ρ_lim_left))
    (hR_diff : Tendsto (fun ε ↦ ε * (R_next ε g i - R_prev ε g i) / Δt) (𝓝[>] 0) (𝓝 0))
    (hEQ_r : Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g i Ω) (𝓝[>] 0) (𝓝 0))
    (hEQ_l : Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g (i - 1) Ω)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ -(1 / ε) * R_next ε g i) (𝓝[>] 0)
      (𝓝 ((grid.groupInt g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T_lim) /
        grid.groupPlanckDerivT g T_lim) * (ρ_lim_right - ρ_lim_left) / Δx)) := by
  let D : ℝ → ℝ := fun ε ↦
    grid.groupInt g (fun ν ↦ W ε ν * dimensionlessPlanckDerivT ν (T_arg ε i)) /
      grid.groupPlanckDerivT g (T_arg ε i)
  have hnum_tend := tendsto_groupInt_mul_dimensionlessPlanckDerivT grid g hT_pos hT_lim
    (hW_cont.mono fun _ hc ↦ (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    hW_bound hW_lim
  have hD_tend : Tendsto D (𝓝[>] 0)
      (𝓝 (grid.groupInt g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T_lim) /
        grid.groupPlanckDerivT g T_lim)) :=
    hnum_tend.div (tendsto_groupPlanckDerivT grid g hT_pos hT_lim)
      (groupPlanckDerivT_pos grid g hT_pos).ne'
  have hT_ev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < T_arg ε i :=
    hT_lim.eventually (eventually_gt_nhds hT_pos)
  have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -(1 / ε) * R_next ε g i = D ε *
      (ε * (R_next ε g i - R_prev ε g i) / Δt + (ρ_next ε g i - ρ_next ε g (i - 1)) / Δx +
        (3 / Δx) * ((∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g i Ω) -
          (∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g (i - 1) Ω))) := by
    filter_upwards [hmac, hT_ev_pos, hLaLs_pos, hW_scale, hW_cont, hW_pos,
      self_mem_nhdsWithin] with ε ⟨h1, _⟩ hTε hLaLs hsc hWc hWp hε_pos
    have hnum_pos := groupInt_mul_derivT_pos grid g hWc hWp hTε
    have hden_pos := groupPlanckDerivT_pos grid g hTε
    have hgi : grid.groupInt g (fun ν ↦ (1 / (L_a ε * σ_a_node g i ν + L_s ε * σ_s_node g i ν)) *
          dimensionlessPlanckDerivT ν (T_arg ε i)) =
        ε * grid.groupInt g (fun ν ↦ W ε ν * dimensionlessPlanckDerivT ν (T_arg ε i)) := by
      rw [FreqGrid.groupInt_def, FreqGrid.groupInt_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ν hν ↦ ?_
      rw [uIcc_of_le (by rw [FreqGrid.lo_def, FreqGrid.hi_def]
                         exact (grid.strictMono g.castSucc_lt_succ).le)] at hν
      rw [hsc ν hν]; ring
    have hline := h1 g i hi2 hiNx; dsimp only at hline
    rw [decomposedTotalOpacity_def, hgi] at hline
    have hD_pos : 0 < D ε := div_pos hnum_pos hden_pos
    have hscale : (L_a ε + L_s ε) * ((L_a ε + L_s ε)⁻¹ / (ε *
        grid.groupInt g (fun ν ↦ W ε ν * dimensionlessPlanckDerivT ν (T_arg ε i)) /
        grid.groupPlanckDerivT g (T_arg ε i))) = 1 / (ε * D ε) := by
      dsimp only [D]; field_simp [hLaLs.ne', hε_pos.ne', hnum_pos.ne', hden_pos.ne']
    rw [hscale] at hline
    have hmul3 := congr_arg (fun z ↦ 3 * D ε * z) hline
    have hrhs : 3 * D ε * (-(1 / (ε * D ε) * R_next ε g i) / 3) = -(1 / ε) * R_next ε g i := by
      field_simp [hε_pos.ne', hD_pos.ne']
    have hlhs : 3 * D ε * (1 / (3 * (1 / ε)) * (R_next ε g i - R_prev ε g i) / Δt +
          1 / (3 * Δx) * (ρ_next ε g i - ρ_next ε g (i - 1)) +
          1 / Δx * ((∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g i Ω) -
            (∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g (i - 1) Ω))) =
        D ε * (ε * (R_next ε g i - R_prev ε g i) / Δt +
          (ρ_next ε g i - ρ_next ε g (i - 1)) / Δx +
          (3 / Δx) * ((∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g i Ω) -
            (∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g (i - 1) Ω))) := by
      field_simp [hε_pos.ne', hΔx]
    linarith
  have hflux_tend : Tendsto (fun ε ↦ ε * (R_next ε g i - R_prev ε g i) / Δt +
        (ρ_next ε g i - ρ_next ε g (i - 1)) / Δx +
        (3 / Δx) * ((∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g i Ω) -
          (∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g (i - 1) Ω)))
      (𝓝[>] 0) (𝓝 ((ρ_lim_right - ρ_lim_left) / Δx)) := by
    simpa using
      (hR_diff.add ((hρ_r.sub hρ_l).div_const Δx)).add ((hEQ_r.sub hEQ_l).const_mul (3 / Δx))
  have hprod := hD_tend.mul hflux_tend
  rw [show (grid.groupInt g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T_lim) /
        grid.groupPlanckDerivT g T_lim) * ((ρ_lim_right - ρ_lim_left) / Δx) =
      (grid.groupInt g (fun ν ↦ w ν * dimensionlessPlanckDerivT ν T_lim) /
        grid.groupPlanckDerivT g T_lim) * (ρ_lim_right - ρ_lim_left) / Δx by ring] at hprod
  exact hprod.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Fully discrete gray-regime flux relation (eq. 6.17):
`-(1/ε) R_{g,i}^{n+1}` converges to the Rosseland-weighted discrete density gradient. -/
theorem fullyDiscrete_gray_eq6_17 {G : ℕ} {N_x : ℕ} (grid : FreqGrid G)
    {C_v Δt Δx : ℝ} (hΔx : Δx ≠ 0) {σ_a_node σ_s_node : Fin G → ℕ → ℝ → ℝ}
    {σ_a1 σ_a2 : ℝ → Fin G → ℕ → ℝ} {B_next ρ_prev ρ_next R_prev R_next : ℝ → Fin G → ℕ → ℝ}
    {E_Q_prev : ℝ → Fin G → ℕ → ℝ → ℝ} {T_prev T_next T_node_next : ℝ → ℕ → ℝ}
    {g : Fin G} {i : ℕ} (hi2 : 2 ≤ i) (hiNx : i ≤ N_x)
    (hσa_cont : ContinuousOn (σ_a_node g i) (Icc (grid.lo g) (grid.hi g)))
    (hσs_cont : ContinuousOn (σ_s_node g i) (Icc (grid.lo g) (grid.hi g)))
    (hσ_pos : ∀ ν ∈ Icc (grid.lo g) (grid.hi g), 0 < σ_a_node g i ν + σ_s_node g i ν)
    (hmac : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesFullyDiscreteMacro N_x (1 / ε) 1 C_v (1 / ε) (1 / ε)
      Δt Δx (fun g' i' ↦ decomposedTotalOpacity grid g' (1 / ε) (1 / ε)
        (σ_a_node g' i') (σ_s_node g' i') (T_node_next ε i'))
      (σ_a1 ε) (σ_a2 ε) (B_next ε) (ρ_prev ε) (ρ_next ε) (R_prev ε) (R_next ε)
      (E_Q_prev ε) (T_prev ε) (T_next ε))
    {T_lim_i ρ_lim_right ρ_lim_left : ℝ} (hT_pos : 0 < T_lim_i)
    (hT_lim : Tendsto (fun ε ↦ T_node_next ε i) (𝓝[>] 0) (𝓝 T_lim_i))
    (hρ_r : Tendsto (fun ε ↦ ρ_next ε g i) (𝓝[>] 0) (𝓝 ρ_lim_right))
    (hρ_l : Tendsto (fun ε ↦ ρ_next ε g (i - 1)) (𝓝[>] 0) (𝓝 ρ_lim_left))
    (hR_diff : Tendsto (fun ε ↦ ε * (R_next ε g i - R_prev ε g i) / Δt) (𝓝[>] 0) (𝓝 0))
    (hEQ_r : Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g i Ω) (𝓝[>] 0) (𝓝 0))
    (hEQ_l : Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g (i - 1) Ω)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ -(1 / ε) * R_next ε g i) (𝓝[>] 0)
      (𝓝 ((grid.groupInt g (fun ν ↦
          (1 / (σ_a_node g i ν + σ_s_node g i ν)) * dimensionlessPlanckDerivT ν T_lim_i) /
        grid.groupPlanckDerivT g T_lim_i) * (ρ_lim_right - ρ_lim_left) / Δx)) := by
  have hw_cont : ContinuousOn (fun ν ↦ 1 / (σ_a_node g i ν + σ_s_node g i ν))
      (Icc (grid.lo g) (grid.hi g)) :=
    continuousOn_const.div (hσa_cont.add hσs_cont) fun ν hν ↦ (hσ_pos ν hν).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  refine tendsto_neg_inv_mul_R_of_decomposedTotalOpacity grid hΔx hi2 hiNx hT_pos hT_lim
    (W := fun _ ν ↦ 1 / (σ_a_node g i ν + σ_s_node g i ν))
    (w := fun ν ↦ 1 / (σ_a_node g i ν + σ_s_node g i ν))
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact
      add_pos (one_div_pos.mpr hε) (one_div_pos.mpr hε))
    (by filter_upwards [self_mem_nhdsWithin] with ε hε ν _; field_simp [hε.ne'])
    (Eventually.of_forall fun _ ↦ hw_cont)
    (Eventually.of_forall fun _ ν hν ↦ one_div_pos.mpr (hσ_pos ν (Ioo_subset_Icc_self hν)))
    ⟨M, Eventually.of_forall fun _ ν hν ↦ hM ν (Ioc_subset_Icc_self hν)⟩
    (fun _ _ ↦ tendsto_const_nhds) hmac hρ_r hρ_l hR_diff hEQ_r hEQ_l

/-- **Main Fully Discrete Gray AP Theorem (eq. 6.18)**:
in the gray radiation diffusion scaling `L_a = L_s = 1/ε`, `C = 1/ε`, `P_0 = 1`, passing
`ε → 0⁺` in the staggered-grid decomposed multi-group scheme recovers the exact staggered-grid
backward-Euler discretization of the gray radiation diffusion equation at every interior cell
`2 ≤ i ≤ N_x - 1`. -/
theorem fullyDiscrete_gray_ap {G : ℕ} {N_x : ℕ} (grid : FreqGrid G)
    {C_v Δt Δx : ℝ} (hΔx : Δx ≠ 0) {σ_a_node σ_s_node : Fin G → ℕ → ℝ → ℝ}
    {σ_a1 σ_a2 : ℝ → Fin G → ℕ → ℝ} {B_next ρ_prev ρ_next R_prev R_next : ℝ → Fin G → ℕ → ℝ}
    {E_Q_prev : ℝ → Fin G → ℕ → ℝ → ℝ} {T_prev T_next T_node_next : ℝ → ℕ → ℝ}
    {i : ℕ} (hi2 : 2 ≤ i) (hiNx : i + 1 ≤ N_x)
    (hσa_cont : ∀ g j, j = i ∨ j = i + 1 →
      ContinuousOn (σ_a_node g j) (Icc (grid.lo g) (grid.hi g)))
    (hσs_cont : ∀ g j, j = i ∨ j = i + 1 →
      ContinuousOn (σ_s_node g j) (Icc (grid.lo g) (grid.hi g)))
    (hσ_pos : ∀ g j, j = i ∨ j = i + 1 →
      ∀ ν ∈ Icc (grid.lo g) (grid.hi g), 0 < σ_a_node g j ν + σ_s_node g j ν)
    (hmac : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesFullyDiscreteMacro N_x (1 / ε) 1 C_v (1 / ε) (1 / ε)
      Δt Δx (fun g' i' ↦ decomposedTotalOpacity grid g' (1 / ε) (1 / ε)
        (σ_a_node g' i') (σ_s_node g' i') (T_node_next ε i'))
      (σ_a1 ε) (σ_a2 ε) (B_next ε) (ρ_prev ε) (ρ_next ε) (R_prev ε) (R_next ε)
      (E_Q_prev ε) (T_prev ε) (T_next ε))
    {T_node_lim : ℕ → ℝ} {T_lim_prev T_lim_next : ℝ} {B_lim_prev B_lim_next : Fin G → ℕ → ℝ}
    (hT_node_pos : ∀ j, j = i ∨ j = i + 1 → 0 < T_node_lim j)
    (hT_node_lim : ∀ j, j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ T_node_next ε j) (𝓝[>] 0) (𝓝 (T_node_lim j)))
    (hT_prev : Tendsto (fun ε ↦ T_prev ε i) (𝓝[>] 0) (𝓝 T_lim_prev))
    (hT_next : Tendsto (fun ε ↦ T_next ε i) (𝓝[>] 0) (𝓝 T_lim_next))
    (hρ_prev : ∀ g, Tendsto (fun ε ↦ ρ_prev ε g i) (𝓝[>] 0) (𝓝 (B_lim_prev g i)))
    (hρ_next : ∀ g j, j = i - 1 ∨ j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ ρ_next ε g j) (𝓝[>] 0) (𝓝 (B_lim_next g j)))
    (hR_diff : ∀ g j, j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ ε * (R_next ε g j - R_prev ε g j) / Δt) (𝓝[>] 0) (𝓝 0))
    (hEQ_zero : ∀ g j, j = i - 1 ∨ j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g j Ω) (𝓝[>] 0) (𝓝 0)) :
    4 * Real.pi * (∑ g : Fin G, B_lim_next g i - ∑ g : Fin G, B_lim_prev g i) / Δt +
      C_v * (T_lim_next - T_lim_prev) / Δt =
    ∑ g : Fin G, (1 / (3 * Δx)) *
      ((grid.groupInt g (fun ν ↦ (4 * Real.pi / (σ_a_node g (i + 1) ν + σ_s_node g (i + 1) ν)) *
          dimensionlessPlanckDerivT ν (T_node_lim (i + 1))) /
        grid.groupPlanckDerivT g (T_node_lim (i + 1))) *
          (B_lim_next g (i + 1) - B_lim_next g i) / Δx -
      (grid.groupInt g (fun ν ↦ (4 * Real.pi / (σ_a_node g i ν + σ_s_node g i ν)) *
          dimensionlessPlanckDerivT ν (T_node_lim i)) /
        grid.groupPlanckDerivT g (T_node_lim i)) *
          (B_lim_next g i - B_lim_next g (i - 1)) / Δx) := by
  have hi_le_Nx : i ≤ N_x := by omega
  have hlhs_tend :=
    (((((tendsto_finsetSum Finset.univ fun g _ ↦ hρ_next g i (Or.inr (Or.inl rfl))).sub
        (tendsto_finsetSum Finset.univ fun g _ ↦ hρ_prev g)).const_mul
      (4 * Real.pi)).div_const Δt).add (((hT_next.sub hT_prev).const_mul C_v).div_const Δt))
  have hrhs_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      4 * Real.pi * (∑ g : Fin G, ρ_next ε g i - ∑ g : Fin G, ρ_prev ε g i) / Δt +
        C_v * (T_next ε i - T_prev ε i) / Δt =
      ∑ g : Fin G, (1 / (3 * Δx)) * (4 * Real.pi) *
        (-(1 / ε) * R_next ε g (i + 1) - -(1 / ε) * R_next ε g i) := by
    filter_upwards [hmac, self_mem_nhdsWithin] with ε hε_mac hε_pos
    rw [fullyDiscrete_energy_conservation hε_pos.ne' hε_mac (by omega) hi_le_Nx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpi_int : ∀ (j : ℕ) (g : Fin G), grid.groupInt g (fun ν ↦
        (4 * Real.pi / (σ_a_node g j ν + σ_s_node g j ν)) *
          dimensionlessPlanckDerivT ν (T_node_lim j)) = (4 * Real.pi) *
      grid.groupInt g (fun ν ↦ (1 / (σ_a_node g j ν + σ_s_node g j ν)) *
        dimensionlessPlanckDerivT ν (T_node_lim j)) := fun j g ↦ by
    rw [FreqGrid.groupInt_def, FreqGrid.groupInt_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hrhs_tend : Tendsto (fun ε ↦ ∑ g : Fin G, (1 / (3 * Δx)) * (4 * Real.pi) *
        (-(1 / ε) * R_next ε g (i + 1) - -(1 / ε) * R_next ε g i)) (𝓝[>] 0)
      (𝓝 (∑ g : Fin G, (1 / (3 * Δx)) * ((grid.groupInt g (fun ν ↦
            (4 * Real.pi / (σ_a_node g (i + 1) ν + σ_s_node g (i + 1) ν)) *
              dimensionlessPlanckDerivT ν (T_node_lim (i + 1))) /
          grid.groupPlanckDerivT g (T_node_lim (i + 1))) *
            (B_lim_next g (i + 1) - B_lim_next g i) / Δx -
        (grid.groupInt g (fun ν ↦ (4 * Real.pi / (σ_a_node g i ν + σ_s_node g i ν)) *
            dimensionlessPlanckDerivT ν (T_node_lim i)) /
          grid.groupPlanckDerivT g (T_node_lim i)) *
            (B_lim_next g i - B_lim_next g (i - 1)) / Δx))) := by
    refine tendsto_finsetSum Finset.univ fun g _ ↦ ?_
    have hflux_i := fullyDiscrete_gray_eq6_17 grid hΔx hi2 hi_le_Nx
      (hσa_cont g i (Or.inl rfl)) (hσs_cont g i (Or.inl rfl)) (hσ_pos g i (Or.inl rfl))
      hmac (hT_node_pos i (Or.inl rfl)) (hT_node_lim i (Or.inl rfl))
      (hρ_next g i (Or.inr (Or.inl rfl))) (hρ_next g (i - 1) (Or.inl rfl))
      (hR_diff g i (Or.inl rfl)) (hEQ_zero g i (Or.inr (Or.inl rfl)))
      (hEQ_zero g (i - 1) (Or.inl rfl))
    have hflux_ip1 := fullyDiscrete_gray_eq6_17 grid hΔx (by omega : 2 ≤ i + 1) hiNx
      (hσa_cont g (i + 1) (Or.inr rfl)) (hσs_cont g (i + 1) (Or.inr rfl))
      (hσ_pos g (i + 1) (Or.inr rfl)) hmac
      (hT_node_pos (i + 1) (Or.inr rfl)) (hT_node_lim (i + 1) (Or.inr rfl))
      (hρ_next g (i + 1) (Or.inr (Or.inr rfl))) (hρ_next g i (Or.inr (Or.inl rfl)))
      (hR_diff g (i + 1) (Or.inr rfl)) (hEQ_zero g (i + 1) (Or.inr (Or.inr rfl)))
      (hEQ_zero g i (Or.inr (Or.inl rfl)))
    have h := (hflux_ip1.sub hflux_i).const_mul ((1 / (3 * Δx)) * (4 * Real.pi))
    rw [hpi_int (i + 1) g, hpi_int i g]; convert h using 2; ring
  exact tendsto_nhds_unique (hlhs_tend.congr' hrhs_eq) hrhs_tend

/-! ### 4. FDDL AP property of the fully discrete scheme (Sec. 6.3, eqs. 6.19–6.23) -/

private lemma abs_sub5_le (a b c d e : ℝ) : |a - b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_sub_le (a - b - c - d) 0 e
  have h2 := abs_sub_le (a - b - c) 0 d
  have h3 := abs_sub_le (a - b) 0 c
  have h4 := abs_sub_le a 0 b
  simp only [sub_zero, zero_sub, abs_neg] at h1 h2 h3 h4; linarith

/-- Fully discrete FDDL microscopic residual asymptotics (eqs. 6.19–6.20):
from `(6.9b)` with `L_a = ε`, `L_s = 1/ε`, `C = 1/ε`, `E_{Q_g,i+1/2}^{n+1} → 0`
and `∫_0^1 Ω^2 E_{Q_g,i+1/2}^{n+1} dΩ → 0` as `ε → 0⁺`. -/
theorem fullyDiscrete_fddl_eq6_19_eq6_20 {G : ℕ} {N_x : ℕ} {Δt Δx : ℝ}
    (hΔt : 0 < Δt) (hΔx : 0 < Δx)
    {σ_a_node σ_s_node σ_t_node σ_a_cell σ_s_cell σ_a1 σ_a2 : ℝ → Fin G → ℕ → ℝ}
    {B_next ρ_prev ρ_next R_prev R_next : ℝ → Fin G → ℕ → ℝ}
    {E_Q_prev E_Q_next O_Q_prev O_Q_next : ℝ → Fin G → ℕ → ℝ → ℝ}
    (hmicro : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesFullyDiscreteMicro N_x (1 / ε) ε (1 / ε) Δt Δx
      (σ_a_node ε) (σ_s_node ε) (σ_t_node ε) (σ_a_cell ε) (σ_s_cell ε)
      (σ_a1 ε) (σ_a2 ε) (B_next ε) (ρ_prev ε) (ρ_next ε) (R_prev ε) (R_next ε)
      (E_Q_prev ε) (E_Q_next ε) (O_Q_prev ε) (O_Q_next ε))
    {g : Fin G} {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N_x)
    (hσa_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ σ_a_cell ε g i)
    (hσs_pos : ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≤ σ_s_cell ε g i)
    (hsrc_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i| ≤ M)
    (hρ_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ρ_next ε g i - ρ_prev ε g i| ≤ M)
    (hR_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |R_next ε g (i + 1) - R_next ε g i| ≤ M)
    (hE_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω ∈ Icc (0 : ℝ) 1,
      |E_Q_next ε g i Ω - E_Q_prev ε g i Ω| ≤ M)
    (hO_bdd : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Ω ∈ Icc (0 : ℝ) 1,
      |O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω| ≤ M)
    (hE_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun Ω ↦ Ω ^ 2 * E_Q_next ε g i Ω) volume 0 1) :
    (∀ Ω ∈ Icc (0 : ℝ) 1, Tendsto (fun ε ↦ E_Q_next ε g i Ω) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_next ε g i Ω) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc, hσs_ev⟩ := hσs_pos; obtain ⟨MS, hMS⟩ := hsrc_bdd
  obtain ⟨Mρ, hMρ⟩ := hρ_bdd; obtain ⟨MR, hMR⟩ := hR_bdd
  obtain ⟨ME, hME⟩ := hE_bdd; obtain ⟨MO, hMO⟩ := hO_bdd
  let K : ℝ := (|MS| + |Mρ| / Δt + |ME| / Δt + |MR| / Δx + |MO| / Δx) / c
  refine tendsto_abs_zero_and_sq_integral_zero K ?_ hE_int
  filter_upwards [hmicro, hσa_nonneg, hσs_ev, hMS, hMρ, hMR, hME, hMO, nhdsWithin_pos_le_one] with
      ε ⟨_, hmic2⟩ hσa hσs hS hρ hR hE hO ⟨hε_pos, hε_le⟩ Ω hΩ
  have hmic_i := hmic2 g i hi1 hi2 Ω; rw [one_div_one_div] at hmic_i
  have hden_ge : c ≤ ε ^ 2 * σ_a_cell ε g i + σ_s_cell ε g i := by
    linarith [mul_nonneg (sq_nonneg ε) hσa]
  have hden_pos : 0 < ε ^ 2 * σ_a_cell ε g i + σ_s_cell ε g i := lt_of_lt_of_le hc hden_ge
  have hE_eq : E_Q_next ε g i Ω = (ε / (ε ^ 2 * σ_a_cell ε g i + σ_s_cell ε g i)) *
      (ε * (σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i) -
        ε * (ρ_next ε g i - ρ_prev ε g i) / Δt - ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt -
        Ω ^ 2 * (R_next ε g (i + 1) - R_next ε g i) / Δx -
        Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx) := by
    have heq : ε * (σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i) -
          ε * (ρ_next ε g i - ρ_prev ε g i) / Δt - ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt -
          Ω ^ 2 * (R_next ε g (i + 1) - R_next ε g i) / Δx -
          Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx =
        (ε * σ_a_cell ε g i + 1 / ε * σ_s_cell ε g i) * E_Q_next ε g i Ω := by linarith
    rw [heq]; field_simp [hε_pos.ne', hden_pos.ne']
  have hS_abs : |ε * (σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i)| ≤ |MS| := by
    rw [abs_mul, abs_of_pos hε_pos]
    exact (mul_le_mul hε_le (hS.trans (le_abs_self _)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hρ_abs := abs_mul_div_le hΔt (by rw [abs_of_pos hε_pos]; exact hε_le) hρ
  have hE_abs := abs_mul_div_le hΔt (by rw [abs_of_pos hε_pos]; exact hε_le) (hE Ω hΩ)
  have hR_abs := abs_mul_div_le hΔx (by rw [abs_of_nonneg (sq_nonneg Ω)]; nlinarith [hΩ.1, hΩ.2]) hR
  have hO_abs := abs_mul_div_le hΔx (abs_le.mpr ⟨by linarith [hΩ.1], hΩ.2⟩) (hO Ω hΩ)
  have h_inner : |ε * (σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i) -
        ε * (ρ_next ε g i - ρ_prev ε g i) / Δt - ε * (E_Q_next ε g i Ω - E_Q_prev ε g i Ω) / Δt -
        Ω ^ 2 * (R_next ε g (i + 1) - R_next ε g i) / Δx -
        Ω * (O_Q_next ε g (i + 1) Ω - O_Q_next ε g i Ω) / Δx| ≤
      |MS| + |Mρ| / Δt + |ME| / Δt + |MR| / Δx + |MO| / Δx :=
    (abs_sub5_le _ _ _ _ _).trans (by linarith [hS_abs, hρ_abs, hE_abs, hR_abs, hO_abs])
  rw [hE_eq, abs_mul, abs_div, abs_of_pos hε_pos, abs_of_pos hden_pos]
  exact (mul_le_mul (div_le_div_of_nonneg_left hε_pos.le hc hden_ge) h_inner
    (abs_nonneg _) (div_nonneg hε_pos.le hc.le)).trans_eq (by dsimp only [K]; ring)

/-- Fully discrete FDDL flux relation (eq. 6.21):
`-(1/ε) R_{g,i}^{n+1}` converges to the `1/σ_s`-weighted discrete density gradient. -/
theorem fullyDiscrete_fddl_eq6_21 {G : ℕ} {N_x : ℕ} (grid : FreqGrid G)
    {C_v Δt Δx : ℝ} (hΔx : Δx ≠ 0) {σ_a_node σ_s_node : Fin G → ℕ → ℝ → ℝ}
    {σ_a1 σ_a2 : ℝ → Fin G → ℕ → ℝ} {B_next ρ_prev ρ_next R_prev R_next : ℝ → Fin G → ℕ → ℝ}
    {E_Q_prev : ℝ → Fin G → ℕ → ℝ → ℝ} {T_prev T_next T_r_node_next : ℝ → ℕ → ℝ}
    {g : Fin G} {i : ℕ} (hi2 : 2 ≤ i) (hiNx : i ≤ N_x)
    (hσa_cont : ContinuousOn (σ_a_node g i) (Icc (grid.lo g) (grid.hi g)))
    (hσs_cont : ContinuousOn (σ_s_node g i) (Icc (grid.lo g) (grid.hi g)))
    (hσa_nonneg : ∀ ν ∈ Icc (grid.lo g) (grid.hi g), 0 ≤ σ_a_node g i ν)
    (hσs_pos : ∀ ν ∈ Icc (grid.lo g) (grid.hi g), 0 < σ_s_node g i ν)
    (hmac : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesFullyDiscreteMacro N_x (1 / ε) 1 C_v ε (1 / ε) Δt Δx
      (fun g' i' ↦ decomposedTotalOpacity grid g' ε (1 / ε)
        (σ_a_node g' i') (σ_s_node g' i') (T_r_node_next ε i'))
      (σ_a1 ε) (σ_a2 ε) (B_next ε) (ρ_prev ε) (ρ_next ε) (R_prev ε) (R_next ε)
      (E_Q_prev ε) (T_prev ε) (T_next ε))
    {T_r_lim_i ρ_lim_right ρ_lim_left : ℝ} (hTr_pos : 0 < T_r_lim_i)
    (hTr_lim : Tendsto (fun ε ↦ T_r_node_next ε i) (𝓝[>] 0) (𝓝 T_r_lim_i))
    (hρ_r : Tendsto (fun ε ↦ ρ_next ε g i) (𝓝[>] 0) (𝓝 ρ_lim_right))
    (hρ_l : Tendsto (fun ε ↦ ρ_next ε g (i - 1)) (𝓝[>] 0) (𝓝 ρ_lim_left))
    (hR_diff : Tendsto (fun ε ↦ ε * (R_next ε g i - R_prev ε g i) / Δt) (𝓝[>] 0) (𝓝 0))
    (hEQ_r : Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g i Ω) (𝓝[>] 0) (𝓝 0))
    (hEQ_l : Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g (i - 1) Ω)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ -(1 / ε) * R_next ε g i) (𝓝[>] 0)
      (𝓝 (fddlScatterOpacityInv grid g (σ_s_node g i) T_r_lim_i *
        (ρ_lim_right - ρ_lim_left) / Δx)) := by
  have hw_cont : ContinuousOn (fun ν ↦ 1 / σ_s_node g i ν) (Icc (grid.lo g) (grid.hi g)) :=
    continuousOn_const.div hσs_cont fun ν hν ↦ (hσs_pos ν hν).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hden_pos : ∀ (ε : ℝ) {ν : ℝ}, ν ∈ Icc (grid.lo g) (grid.hi g) →
      0 < ε ^ 2 * σ_a_node g i ν + σ_s_node g i ν := fun ε ν hν ↦ by
    linarith [mul_nonneg (sq_nonneg ε) (hσa_nonneg ν hν), hσs_pos ν hν]
  rw [fddlScatterOpacityInv_def]
  refine tendsto_neg_inv_mul_R_of_decomposedTotalOpacity grid hΔx hi2 hiNx hTr_pos hTr_lim
    (W := fun ε ν ↦ 1 / (ε ^ 2 * σ_a_node g i ν + σ_s_node g i ν))
    (w := fun ν ↦ 1 / σ_s_node g i ν)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact add_pos hε (one_div_pos.mpr hε))
    (by filter_upwards [self_mem_nhdsWithin] with ε hε_pos ν hν
        have hp := hden_pos ε hν; field_simp [hε_pos.ne', hp.ne'])
    (Eventually.of_forall fun ε ↦ continuousOn_const.div
      ((continuousOn_const.mul hσa_cont).add hσs_cont) fun ν hν ↦ (hden_pos ε hν).ne')
    (Eventually.of_forall fun ε ν hν ↦ one_div_pos.mpr (hden_pos ε (Ioo_subset_Icc_self hν)))
    ⟨max M 0, Eventually.of_forall fun ε ν hν ↦ ?_⟩ (fun ν hν ↦ ?_)
    hmac hρ_r hρ_l hR_diff hEQ_r hEQ_l
  · have hνcc := Ioc_subset_Icc_self hν
    have hden_ge : σ_s_node g i ν ≤ ε ^ 2 * σ_a_node g i ν + σ_s_node g i ν := by
      linarith [mul_nonneg (sq_nonneg ε) (hσa_nonneg ν hνcc)]
    rw [Real.norm_of_nonneg (one_div_pos.mpr (hden_pos ε hνcc)).le]
    have hle2 : 1 / σ_s_node g i ν ≤ M := by
      have := hM ν hνcc; rwa [Real.norm_of_nonneg (one_div_pos.mpr (hσs_pos ν hνcc)).le] at this
    exact ((one_div_le_one_div_of_le (hσs_pos ν hνcc) hden_ge).trans hle2).trans (le_max_left _ _)
  · have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * σ_a_node g i ν + σ_s_node g i ν) (𝓝 (0 : ℝ))
        (𝓝 (0 ^ 2 * σ_a_node g i ν + σ_s_node g i ν)) :=
      ((continuous_id.pow 2).mul continuous_const |>.add continuous_const).continuousAt.tendsto
    exact tendsto_const_nhds.div (by simpa using h0.mono_left nhdsWithin_le_nhds)
      (hσs_pos ν (Ioc_subset_Icc_self hν)).ne'

/-- **Main Fully Discrete FDDL AP Theorem (eqs. 6.22–6.23)**:
in the frequency-dependent diffusion scaling `L_a = ε`, `L_s = 1/ε`, `C = 1/ε`, `P_0 = 1`,
passing `ε → 0⁺` in the staggered-grid decomposed multi-group scheme recovers the exact
staggered-grid backward-Euler discretization of the FDDL system at every interior cell
`2 ≤ i ≤ N_x - 1`. -/
theorem fullyDiscrete_fddl_ap {G : ℕ} {N_x : ℕ} (grid : FreqGrid G)
    {C_v Δt Δx : ℝ} (hΔx : Δx ≠ 0) {σ_a_node σ_s_node : Fin G → ℕ → ℝ → ℝ}
    {σ_a1 σ_a2 : ℝ → Fin G → ℕ → ℝ} {B_next ρ_prev ρ_next R_prev R_next : ℝ → Fin G → ℕ → ℝ}
    {E_Q_prev : ℝ → Fin G → ℕ → ℝ → ℝ} {T_prev T_next T_r_node_next : ℝ → ℕ → ℝ}
    {i : ℕ} (hi2 : 2 ≤ i) (hiNx : i + 1 ≤ N_x)
    (hσa_cont : ∀ g j, j = i ∨ j = i + 1 →
      ContinuousOn (σ_a_node g j) (Icc (grid.lo g) (grid.hi g)))
    (hσs_cont : ∀ g j, j = i ∨ j = i + 1 →
      ContinuousOn (σ_s_node g j) (Icc (grid.lo g) (grid.hi g)))
    (hσa_nonneg : ∀ g j, j = i ∨ j = i + 1 →
      ∀ ν ∈ Icc (grid.lo g) (grid.hi g), 0 ≤ σ_a_node g j ν)
    (hσs_pos : ∀ g j, j = i ∨ j = i + 1 →
      ∀ ν ∈ Icc (grid.lo g) (grid.hi g), 0 < σ_s_node g j ν)
    (hmac : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SolvesFullyDiscreteMacro N_x (1 / ε) 1 C_v ε (1 / ε) Δt Δx
      (fun g' i' ↦ decomposedTotalOpacity grid g' ε (1 / ε)
        (σ_a_node g' i') (σ_s_node g' i') (T_r_node_next ε i'))
      (σ_a1 ε) (σ_a2 ε) (B_next ε) (ρ_prev ε) (ρ_next ε) (R_prev ε) (R_next ε)
      (E_Q_prev ε) (T_prev ε) (T_next ε))
    {T_r_node_lim : ℕ → ℝ} {T_lim_prev T_lim_next : ℝ} {σ_a1_lim σ_a2_lim : Fin G → ℝ}
    {B_lim_next ρ_lim_prev : Fin G → ℝ} {ρ_lim_next : Fin G → ℕ → ℝ}
    (hTr_pos : ∀ j, j = i ∨ j = i + 1 → 0 < T_r_node_lim j)
    (hTr_lim : ∀ j, j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ T_r_node_next ε j) (𝓝[>] 0) (𝓝 (T_r_node_lim j)))
    (hσ1_lim : ∀ g, Tendsto (fun ε ↦ σ_a1 ε g i) (𝓝[>] 0) (𝓝 (σ_a1_lim g)))
    (hσ2_lim : ∀ g, Tendsto (fun ε ↦ σ_a2 ε g i) (𝓝[>] 0) (𝓝 (σ_a2_lim g)))
    (hB_lim : ∀ g, Tendsto (fun ε ↦ B_next ε g i) (𝓝[>] 0) (𝓝 (B_lim_next g)))
    (hT_prev : Tendsto (fun ε ↦ T_prev ε i) (𝓝[>] 0) (𝓝 T_lim_prev))
    (hT_next : Tendsto (fun ε ↦ T_next ε i) (𝓝[>] 0) (𝓝 T_lim_next))
    (hρ_prev : ∀ g, Tendsto (fun ε ↦ ρ_prev ε g i) (𝓝[>] 0) (𝓝 (ρ_lim_prev g)))
    (hρ_next : ∀ g j, j = i - 1 ∨ j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ ρ_next ε g j) (𝓝[>] 0) (𝓝 (ρ_lim_next g j)))
    (hR_diff : ∀ g j, j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ ε * (R_next ε g j - R_prev ε g j) / Δt) (𝓝[>] 0) (𝓝 0))
    (hEQ_zero : ∀ g j, j = i - 1 ∨ j = i ∨ j = i + 1 →
      Tendsto (fun ε ↦ ∫ Ω in (0 : ℝ)..1, Ω ^ 2 * E_Q_prev ε g j Ω) (𝓝[>] 0) (𝓝 0)) :
    (∀ g : Fin G,
      (ρ_lim_next g i - ρ_lim_prev g) / Δt - (1 / (3 * Δx)) *
        (fddlScatterOpacityInv grid g (σ_s_node g (i + 1)) (T_r_node_lim (i + 1)) *
            (ρ_lim_next g (i + 1) - ρ_lim_next g i) / Δx -
          fddlScatterOpacityInv grid g (σ_s_node g i) (T_r_node_lim i) *
            (ρ_lim_next g i - ρ_lim_next g (i - 1)) / Δx) =
      σ_a2_lim g * B_lim_next g - σ_a1_lim g * ρ_lim_next g i) ∧
    C_v * (T_lim_next - T_lim_prev) / Δt =
      ∑ g : Fin G, 4 * Real.pi * (σ_a1_lim g * ρ_lim_next g i - σ_a2_lim g * B_lim_next g) := by
  have hi_le_Nx : i ≤ N_x := by omega
  constructor
  · intro g
    have hflux_i := fullyDiscrete_fddl_eq6_21 grid hΔx hi2 hi_le_Nx
      (hσa_cont g i (Or.inl rfl)) (hσs_cont g i (Or.inl rfl))
      (hσa_nonneg g i (Or.inl rfl)) (hσs_pos g i (Or.inl rfl)) hmac
      (hTr_pos i (Or.inl rfl)) (hTr_lim i (Or.inl rfl))
      (hρ_next g i (Or.inr (Or.inl rfl))) (hρ_next g (i - 1) (Or.inl rfl))
      (hR_diff g i (Or.inl rfl)) (hEQ_zero g i (Or.inr (Or.inl rfl)))
      (hEQ_zero g (i - 1) (Or.inl rfl))
    have hflux_ip1 := fullyDiscrete_fddl_eq6_21 grid hΔx (by omega : 2 ≤ i + 1) hiNx
      (hσa_cont g (i + 1) (Or.inr rfl)) (hσs_cont g (i + 1) (Or.inr rfl))
      (hσa_nonneg g (i + 1) (Or.inr rfl)) (hσs_pos g (i + 1) (Or.inr rfl)) hmac
      (hTr_pos (i + 1) (Or.inr rfl)) (hTr_lim (i + 1) (Or.inr rfl))
      (hρ_next g (i + 1) (Or.inr (Or.inr rfl))) (hρ_next g i (Or.inr (Or.inl rfl)))
      (hR_diff g (i + 1) (Or.inr rfl)) (hEQ_zero g (i + 1) (Or.inr (Or.inr rfl)))
      (hEQ_zero g i (Or.inr (Or.inl rfl)))
    have hlhs_tend := (((hρ_next g i (Or.inr (Or.inl rfl))).sub (hρ_prev g)).div_const Δt).sub
      ((hflux_ip1.sub hflux_i).const_mul (1 / (3 * Δx)))
    have hrhs_tend := ((hσ2_lim g).mul (hB_lim g)).sub
      ((hσ1_lim g).mul (hρ_next g i (Or.inr (Or.inl rfl))))
    have heq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ρ_next ε g i - ρ_prev ε g i) / Δt -
          (1 / (3 * Δx)) * (-(1 / ε) * R_next ε g (i + 1) - -(1 / ε) * R_next ε g i) =
        σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i := by
      filter_upwards [hmac, self_mem_nhdsWithin] with ε ⟨_, h2, _⟩ hε_pos
      have hg := h2 g i (by omega) hi_le_Nx; rw [one_div_one_div] at hg
      have hmul := congr_arg (fun z ↦ (1 / ε) * z) hg
      have hl : (1 / ε) * (ε * (ρ_next ε g i - ρ_prev ε g i) / Δt +
            (R_next ε g (i + 1) - R_next ε g i) / (3 * Δx)) =
          (ρ_next ε g i - ρ_prev ε g i) / Δt - (1 / (3 * Δx)) *
            (-(1 / ε) * R_next ε g (i + 1) - -(1 / ε) * R_next ε g i) := by
        field_simp [hε_pos.ne']; ring
      have hr : (1 / ε) * (ε * (σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i)) =
          σ_a2 ε g i * B_next ε g i - σ_a1 ε g i * ρ_next ε g i := by field_simp [hε_pos.ne']
      linarith
    exact tendsto_nhds_unique (hlhs_tend.congr' heq_ev) hrhs_tend
  · have hlhs_tend := ((hT_next.sub hT_prev).const_mul C_v).div_const Δt
    have hrhs_tend := tendsto_finsetSum Finset.univ fun g _ ↦
      (((hσ1_lim g).mul (hρ_next g i (Or.inr (Or.inl rfl)))).sub
        ((hσ2_lim g).mul (hB_lim g))).const_mul (4 * Real.pi)
    have heq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C_v * (T_next ε i - T_prev ε i) / Δt =
          ∑ g : Fin G, 4 * Real.pi * (σ_a1 ε g i * ρ_next ε g i - σ_a2 ε g i * B_next ε g i) := by
      filter_upwards [hmac, self_mem_nhdsWithin] with ε ⟨_, _, h3⟩ hε_pos
      have hT := h3 i (by omega) hi_le_Nx; rw [mul_one, div_div_eq_mul_div, div_one] at hT
      have hmul := congr_arg (fun z ↦ (1 / ε) * z) hT
      have hl : (1 / ε) * (C_v * ε * (T_next ε i - T_prev ε i) / Δt) =
          C_v * (T_next ε i - T_prev ε i) / Δt := by field_simp [hε_pos.ne']
      rw [hl, Finset.mul_sum] at hmul; rw [hmul]
      exact Finset.sum_congr rfl fun g _ ↦ by field_simp [hε_pos.ne']
    exact tendsto_nhds_unique (hlhs_tend.congr' heq_ev) hrhs_tend

end Papers.arxiv_2211_16695

end

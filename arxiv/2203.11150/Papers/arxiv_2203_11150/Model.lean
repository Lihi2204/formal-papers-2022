module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu I. Pasa, "On the growth rates for a
   three-layer flow in porous media", arXiv:2203.11150, https://arxiv.org/abs/2203.11150. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Basic

/-!
# Three-Layer Hele-Shaw Linear Stability Model and Boundary Compatibility

Basic definitions, ordinary differential equation characterization, far-field exponential decay,
interfacial boundary conditions, and compatibility equivalences for the three-layer Hele-Shaw
linear stability problem studied by Gelu I. Pașa, *On the growth rates for a three-layer flow in
porous media* (`arXiv:2203.11150`).

## Main declarations

- Physical admissibility and coefficients (Eqs. (3), (9)):
  `AdmissibleLayerParams`, `admissibleLayerParams_iff`, `Ea`, `Ea_def`, `Eb`, `Eb_def`,
  `qCoeff`, `qCoeff_def`, `sCoeff`, `sCoeff_def`.
- Far-field exponential extension (Eq. (4)):
  `outerAmplitude`, `outerAmplitude_of_le_left`, `outerAmplitude_of_ge_right`,
  `outerAmplitude_of_mem_Ioo`, `continuous_outerAmplitude`, `tendsto_outerAmplitude_atBot`,
  `tendsto_outerAmplitude_atTop`.
- Intermediate-layer eigenfunctions and ODE classification (Eqs. (5), (6), (11)):
  `expAmplitude`, `expAmplitude_def`, `hasDerivAt_expAmplitude`,
  `hasDerivAt_deriv_expAmplitude`, `expAmplitude_solves_ode`,
  `existsUnique_expAmplitude_of_ode`, `isBounded_expAmplitude_Icc`.
- Boundary conditions and compatibility equivalences (Eqs. (7), (8), (10), (12), (13)):
  `ratioF`, `ratioF_def`, `DirectBoundaryCompatibility`, `CompatibilityCond`,
  `RatioCompatibility`, `directBoundaryCompatibility_iff_boundaryEqs`,
  `compatibilityCond_expAmplitude_iff_ratioCompatibility`.

## Source correspondence

- `main.tex` Section 2 (Eqs. (1)–(3), lines 122–170): `AdmissibleLayerParams`.
- `main.tex` Section 3 (Eqs. (4), (5), (6)–(9), (10), (11), (12), (13), lines 181–305):
  `outerAmplitude`, `Ea`, `Eb`, `qCoeff`, `sCoeff`, `expAmplitude`,
  `existsUnique_expAmplitude_of_ode`, `ratioF`, `DirectBoundaryCompatibility`,
  `CompatibilityCond`, `RatioCompatibility`, and
  `compatibilityCond_expAmplitude_iff_ratioCompatibility`.

## Formalization Notes

None in the definitions and equivalences below; see `README.md#formalization-notes` and
`Papers/arxiv_2203_11150/Counterexamples.lean` for the normalization factor between
Eqs. (7)–(8) and Eq. (10).
-/

public section

namespace Papers.arxiv_2203_11150

open Filter Topology

/-- Physical admissibility conditions for a three-layer Hele-Shaw flow with constant viscosities
`0 < μL < μ < μR`, positive surface tensions `Ta, Tb > 0`, and planar interfaces `a < b ≤ 0`
(Eq. (3), lines 155–169, 227). -/
@[nolint defsWithUnderscore]
def AdmissibleLayerParams (μL μ μR Ta Tb a b : ℝ) : Prop :=
  0 < μL ∧ μL < μ ∧ μ < μR ∧ 0 < Ta ∧ 0 < Tb ∧ a < b ∧ b ≤ 0

@[simp]
theorem admissibleLayerParams_iff (μL μ μR Ta Tb a b : ℝ) :
    AdmissibleLayerParams μL μ μR Ta Tb a b ↔
      0 < μL ∧ μL < μ ∧ μ < μR ∧ 0 < Ta ∧ 0 < Tb ∧ a < b ∧ b ≤ 0 :=
  Iff.rfl

theorem AdmissibleLayerParams.muL_pos {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : 0 < μL :=
  h.1

theorem AdmissibleLayerParams.mu_pos {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : 0 < μ :=
  lt_trans h.1 h.2.1

theorem AdmissibleLayerParams.muR_pos {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : 0 < μR :=
  lt_trans h.mu_pos h.2.2.1

theorem AdmissibleLayerParams.mu_ne_zero {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : μ ≠ 0 :=
  ne_of_gt h.mu_pos

theorem AdmissibleLayerParams.Ta_pos {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : 0 < Ta :=
  h.2.2.2.1

theorem AdmissibleLayerParams.Tb_pos {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : 0 < Tb :=
  h.2.2.2.2.1

theorem AdmissibleLayerParams.a_lt_b {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : a < b :=
  h.2.2.2.2.2.1

theorem AdmissibleLayerParams.b_nonpos {μL μ μR Ta Tb a b : ℝ}
    (h : AdmissibleLayerParams μL μ μR Ta Tb a b) : b ≤ 0 :=
  h.2.2.2.2.2.2

/-- Interfacial stability coefficient `E_a(k) = ((μ - μ_L) U k^2 - T(a) k^4) / μ` at `x = a`
(Eq. (9)). -/
@[nolint defsWithUnderscore]
noncomputable def Ea (μL μ Ta U k : ℝ) : ℝ :=
  ((μ - μL) * U * k ^ 2 - Ta * k ^ 4) / μ

theorem Ea_def (μL μ Ta U k : ℝ) :
    Ea μL μ Ta U k = ((μ - μL) * U * k ^ 2 - Ta * k ^ 4) / μ := by
  rfl

/-- Interfacial stability coefficient `E_b(k) = ((μ_R - μ) U k^2 - T(b) k^4) / μ` at `x = b`
(Eq. (9)). -/
@[nolint defsWithUnderscore]
noncomputable def Eb (μ μR Tb U k : ℝ) : ℝ :=
  ((μR - μ) * U * k ^ 2 - Tb * k ^ 4) / μ

theorem Eb_def (μ μR Tb U k : ℝ) :
    Eb μ μR Tb U k = ((μR - μ) * U * k ^ 2 - Tb * k ^ 4) / μ := by
  rfl

/-- Right-interface viscosity ratio coefficient `q(k) = -μ_R k / μ` (Eq. (9)). -/
@[nolint defsWithUnderscore]
noncomputable def qCoeff (μ μR k : ℝ) : ℝ :=
  -(μR * k / μ)

theorem qCoeff_def (μ μR k : ℝ) :
    qCoeff μ μR k = -(μR * k / μ) := by
  rfl

/-- Left-interface viscosity ratio coefficient `s(k) = μ_L k / μ` (Eq. (9)). -/
@[nolint defsWithUnderscore]
noncomputable def sCoeff (μL μ k : ℝ) : ℝ :=
  μL * k / μ

theorem sCoeff_def (μL μ k : ℝ) :
    sCoeff μL μ k = μL * k / μ := by
  rfl

/-- Piecewise-defined velocity perturbation amplitude extending `f` from `[a, b]` to `ℝ` by
exponential decay in the outer regions `x ≤ a` and `x ≥ b` (Eq. (4)). -/
@[nolint defsWithUnderscore]
noncomputable def outerAmplitude (f : ℝ → ℝ) (a b k x : ℝ) : ℝ :=
  if x ≤ a then f a * Real.exp (k * (x - a))
  else if b ≤ x then f b * Real.exp (-k * (x - b))
  else f x

theorem outerAmplitude_def (f : ℝ → ℝ) (a b k x : ℝ) :
    outerAmplitude f a b k x =
      if x ≤ a then f a * Real.exp (k * (x - a))
      else if b ≤ x then f b * Real.exp (-k * (x - b))
      else f x := by
  rfl

@[simp]
theorem outerAmplitude_of_le_left (f : ℝ → ℝ) {a b k x : ℝ} (hx : x ≤ a) :
    outerAmplitude f a b k x = f a * Real.exp (k * (x - a)) := by
  simp [outerAmplitude, hx]

theorem outerAmplitude_of_ge_right (f : ℝ → ℝ) {a b k x : ℝ} (hab : a < b) (hx : b ≤ x) :
    outerAmplitude f a b k x = f b * Real.exp (-k * (x - b)) := by
  have hxa : ¬ x ≤ a := not_le.mpr (lt_of_lt_of_le hab hx)
  simp [outerAmplitude, hxa, hx]

theorem outerAmplitude_of_mem_Ioo (f : ℝ → ℝ) {a b k x : ℝ} (hx : x ∈ Set.Ioo a b) :
    outerAmplitude f a b k x = f x := by
  have hxa : ¬ x ≤ a := not_le.mpr hx.1
  have hbx : ¬ b ≤ x := not_le.mpr hx.2
  simp [outerAmplitude, hxa, hbx]

theorem outerAmplitude_at_left (f : ℝ → ℝ) (a b k : ℝ) :
    outerAmplitude f a b k a = f a := by
  simp

theorem outerAmplitude_at_right (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (k : ℝ) :
    outerAmplitude f a b k b = f b := by
  simp [outerAmplitude_of_ge_right f hab le_rfl]

/-- Continuity of the piecewise exponential amplitude extension across `x = a` and `x = b`
(Eq. (4)). -/
theorem continuous_outerAmplitude {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (k : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Continuous (outerAmplitude f a b k) := by
  have hleft : ContinuousOn (outerAmplitude f a b k) (Set.Iic a) := by
    have h1 : ContinuousOn (fun x ↦ f a * Real.exp (k * (x - a))) (Set.Iic a) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    exact h1.congr fun x hx ↦ outerAmplitude_of_le_left f hx
  have hmid : ContinuousOn (outerAmplitude f a b k) (Set.Icc a b) := by
    refine hf.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact outerAmplitude_at_left f a b k
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact outerAmplitude_at_right f hab k
      · exact outerAmplitude_of_mem_Ioo f ⟨hax, hxb⟩
  have hright : ContinuousOn (outerAmplitude f a b k) (Set.Ici b) := by
    have h2 : ContinuousOn (fun x ↦ f b * Real.exp (-k * (x - b))) (Set.Ici b) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    exact h2.congr fun x hx ↦ outerAmplitude_of_ge_right f hab hx
  have hunion1 : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact le_trans h (le_of_lt hab)
      · exact h
    · intro h
      by_cases hxa : x ≤ a
      · exact Or.inl hxa
      · exact Or.inr ⟨le_of_not_ge hxa, h⟩
  have h12 : ContinuousOn (outerAmplitude f a b k) (Set.Iic b) := by
    rw [← hunion1]
    exact hleft.union_of_isClosed hmid isClosed_Iic isClosed_Icc
  have hunion2 : Set.Iic b ∪ Set.Ici b = Set.univ := by
    ext x
    simp
  rw [← continuousOn_univ, ← hunion2]
  exact h12.union_of_isClosed hright isClosed_Iic isClosed_Ici

/-- Far-field decay as `x → -∞` for `k > 0` (Eq. (4)). -/
theorem tendsto_outerAmplitude_atBot (f : ℝ → ℝ) (a b : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (outerAmplitude f a b k) atBot (nhds 0) := by
  have hev : outerAmplitude f a b k =ᶠ[atBot] fun x ↦ f a * Real.exp (k * (x - a)) := by
    filter_upwards [eventually_le_atBot a] with x hx
    exact outerAmplitude_of_le_left f hx
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun x ↦ k * (x - a)) atBot atBot :=
    Tendsto.const_mul_atBot hk (tendsto_id.atBot_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)

/-- Far-field decay as `x → +∞` for `k > 0` (Eq. (4)). -/
theorem tendsto_outerAmplitude_atTop (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) {k : ℝ} (hk : 0 < k) :
    Tendsto (outerAmplitude f a b k) atTop (nhds 0) := by
  have hev : outerAmplitude f a b k =ᶠ[atTop] fun x ↦ f b * Real.exp (-k * (x - b)) := by
    filter_upwards [eventually_ge_atTop b] with x hx
    exact outerAmplitude_of_ge_right f hab hx
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun x ↦ -k * (x - b)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)

/-- Intermediate-layer exponential eigenfunction ansatz `f(x) = A e^{k x} + B e^{-k x}`
(Eq. (11)). -/
@[nolint defsWithUnderscore]
noncomputable def expAmplitude (A B k x : ℝ) : ℝ :=
  A * Real.exp (k * x) + B * Real.exp (-k * x)

theorem expAmplitude_def (A B k x : ℝ) :
    expAmplitude A B k x = A * Real.exp (k * x) + B * Real.exp (-k * x) := by
  rfl

/-- First derivative of `expAmplitude A B k` (Eq. (11)). -/
theorem hasDerivAt_expAmplitude (A B k x : ℝ) :
    HasDerivAt (expAmplitude A B k)
      (k * (A * Real.exp (k * x) - B * Real.exp (-k * x))) x := by
  have h1 : HasDerivAt (fun t ↦ A * Real.exp (k * t)) (A * (Real.exp (k * x) * k)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).exp.const_mul A
  have h2 : HasDerivAt (fun t ↦ B * Real.exp (-k * t)) (B * (Real.exp (-k * x) * (-k))) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-k)).exp.const_mul B
  have hsum : HasDerivAt (fun t ↦ A * Real.exp (k * t) + B * Real.exp (-k * t))
      (A * (Real.exp (k * x) * k) + B * (Real.exp (-k * x) * (-k))) x := h1.add h2
  have heq : (fun t ↦ A * Real.exp (k * t) + B * Real.exp (-k * t)) = expAmplitude A B k := by
    ext t; rfl
  rw [heq] at hsum
  convert hsum using 1
  ring

theorem deriv_expAmplitude (A B k x : ℝ) :
    deriv (expAmplitude A B k) x = k * (A * Real.exp (k * x) - B * Real.exp (-k * x)) :=
  (hasDerivAt_expAmplitude A B k x).deriv

/-- Second derivative of `expAmplitude A B k` (Eq. (6)). -/
theorem hasDerivAt_deriv_expAmplitude (A B k x : ℝ) :
    HasDerivAt (deriv (expAmplitude A B k)) (k ^ 2 * expAmplitude A B k x) x := by
  have heq : deriv (expAmplitude A B k) =
      fun t ↦ k * A * Real.exp (k * t) - k * B * Real.exp (-k * t) := by
    ext t
    rw [deriv_expAmplitude]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun t ↦ k * A * Real.exp (k * t))
      (k * A * (Real.exp (k * x) * k)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).exp.const_mul (k * A)
  have h2 : HasDerivAt (fun t ↦ k * B * Real.exp (-k * t))
      (k * B * (Real.exp (-k * x) * (-k))) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-k)).exp.const_mul (k * B)
  convert h1.sub h2 using 1
  rw [expAmplitude_def]
  ring

/-- `expAmplitude A B k` solves `f_{xx} - k^2 f = 0` everywhere (Eqs. (6), (11)). -/
theorem expAmplitude_solves_ode (A B k x : ℝ) :
    deriv (deriv (expAmplitude A B k)) x - k ^ 2 * expAmplitude A B k x = 0 := by
  rw [(hasDerivAt_deriv_expAmplitude A B k x).deriv, sub_self]

/-- Complete general-solution classification for `f_{xx} - k^2 f = 0` on `(a, b)` when `k > 0`:
every twice-differentiable solution equals `A e^{k x} + B e^{-k x}` on `(a, b)` for unique
constants `(A, B)` (Eqs. (6), (11)). -/
theorem existsUnique_expAmplitude_of_ode {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f' (k ^ 2 * f x) x) :
    ∃! p : ℝ × ℝ, ∀ x ∈ Set.Ioo a b, f x = expAmplitude p.1 p.2 k x := by
  have hconst_plus : ∃ C₁ : ℝ, ∀ x ∈ Set.Ioo a b,
      (f' x + k * f x) * Real.exp (-k * x) = C₁ := by
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun t ↦ (f' t + k * f t) * Real.exp (-k * t)) 0 x := by
      intro x hx
      have hlin : HasDerivAt (fun t ↦ f' t + k * f t) (k ^ 2 * f x + k * f' x) x :=
        (hf' x hx).add ((hf x hx).const_mul k)
      have hexp : HasDerivAt (fun t ↦ Real.exp (-k * t)) (Real.exp (-k * x) * (-k)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-k)).exp
      convert hlin.mul hexp using 1
      ring
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨(f' ((a + b) / 2) + k * f ((a + b) / 2)) * Real.exp (-k * ((a + b) / 2)), ?_⟩
    intro x hx
    exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hderiv z hz).differentiableAt.fderivWithin (uniqueDiffOn_Ioo a b z hz),
          (hderiv z hz).hasFDerivAt.fderiv]
        ext
        simp)
      hx hmid
  have hconst_minus : ∃ C₂ : ℝ, ∀ x ∈ Set.Ioo a b,
      (f' x - k * f x) * Real.exp (k * x) = C₂ := by
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun t ↦ (f' t - k * f t) * Real.exp (k * t)) 0 x := by
      intro x hx
      have hlin : HasDerivAt (fun t ↦ f' t - k * f t) (k ^ 2 * f x - k * f' x) x :=
        (hf' x hx).sub ((hf x hx).const_mul k)
      have hexp : HasDerivAt (fun t ↦ Real.exp (k * t)) (Real.exp (k * x) * k) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).exp
      convert hlin.mul hexp using 1
      ring
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨(f' ((a + b) / 2) - k * f ((a + b) / 2)) * Real.exp (k * ((a + b) / 2)), ?_⟩
    intro x hx
    exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hderiv z hz).differentiableAt.fderivWithin (uniqueDiffOn_Ioo a b z hz),
          (hderiv z hz).hasFDerivAt.fderiv]
        ext
        simp)
      hx hmid
  rcases hconst_plus with ⟨C₁, hC₁⟩
  rcases hconst_minus with ⟨C₂, hC₂⟩
  have hk2 : 2 * k ≠ 0 := by linarith
  refine ⟨⟨C₁ / (2 * k), -(C₂ / (2 * k))⟩, ?_, ?_⟩
  · intro x hx
    have h1 : f' x + k * f x = C₁ * Real.exp (k * x) := by
      have := congrArg (fun z ↦ z * Real.exp (k * x)) (hC₁ x hx)
      rw [mul_assoc, ← Real.exp_add] at this
      have hzero : -k * x + k * x = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one] at this
      exact this
    have h2 : f' x - k * f x = C₂ * Real.exp (-k * x) := by
      have := congrArg (fun z ↦ z * Real.exp (-k * x)) (hC₂ x hx)
      rw [mul_assoc, ← Real.exp_add] at this
      have hzero : k * x + -k * x = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one] at this
      exact this
    rw [expAmplitude_def]
    have hsub : 2 * k * f x = C₁ * Real.exp (k * x) - C₂ * Real.exp (-k * x) := by linarith
    calc
      f x = (2 * k * f x) / (2 * k) := by field_simp [hk2]
      _ = (C₁ * Real.exp (k * x) - C₂ * Real.exp (-k * x)) / (2 * k) := by rw [hsub]
      _ = C₁ / (2 * k) * Real.exp (k * x) + -(C₂ / (2 * k)) * Real.exp (-k * x) := by ring
  · rintro ⟨A, B⟩ hAB
    let x₁ := (2 * a + b) / 3
    let x₂ := (a + 2 * b) / 3
    have hx₁ : x₁ ∈ Set.Ioo a b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
    have hx₂ : x₂ ∈ Set.Ioo a b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
    have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
    have heq₁ : expAmplitude A B k x₁ = expAmplitude (C₁ / (2 * k)) (-(C₂ / (2 * k))) k x₁ :=
      (hAB x₁ hx₁).symm.trans (by
        have h1 : f' x₁ + k * f x₁ = C₁ * Real.exp (k * x₁) := by
          have := congrArg (fun z ↦ z * Real.exp (k * x₁)) (hC₁ x₁ hx₁)
          rw [mul_assoc, ← Real.exp_add] at this
          have hz : -k * x₁ + k * x₁ = 0 := by ring
          rw [hz, Real.exp_zero, mul_one] at this
          exact this
        have h2 : f' x₁ - k * f x₁ = C₂ * Real.exp (-k * x₁) := by
          have := congrArg (fun z ↦ z * Real.exp (-k * x₁)) (hC₂ x₁ hx₁)
          rw [mul_assoc, ← Real.exp_add] at this
          have hz : k * x₁ + -k * x₁ = 0 := by ring
          rw [hz, Real.exp_zero, mul_one] at this
          exact this
        rw [expAmplitude_def]
        have hsub : 2 * k * f x₁ = C₁ * Real.exp (k * x₁) - C₂ * Real.exp (-k * x₁) := by linarith
        calc
          f x₁ = (2 * k * f x₁) / (2 * k) := by field_simp [hk2]
          _ = (C₁ * Real.exp (k * x₁) - C₂ * Real.exp (-k * x₁)) / (2 * k) := by rw [hsub]
          _ = C₁ / (2 * k) * Real.exp (k * x₁) + -(C₂ / (2 * k)) * Real.exp (-k * x₁) := by ring)
    have heq₂ : expAmplitude A B k x₂ = expAmplitude (C₁ / (2 * k)) (-(C₂ / (2 * k))) k x₂ :=
      (hAB x₂ hx₂).symm.trans (by
        have h1 : f' x₂ + k * f x₂ = C₁ * Real.exp (k * x₂) := by
          have := congrArg (fun z ↦ z * Real.exp (k * x₂)) (hC₁ x₂ hx₂)
          rw [mul_assoc, ← Real.exp_add] at this
          have hz : -k * x₂ + k * x₂ = 0 := by ring
          rw [hz, Real.exp_zero, mul_one] at this
          exact this
        have h2 : f' x₂ - k * f x₂ = C₂ * Real.exp (-k * x₂) := by
          have := congrArg (fun z ↦ z * Real.exp (-k * x₂)) (hC₂ x₂ hx₂)
          rw [mul_assoc, ← Real.exp_add] at this
          have hz : k * x₂ + -k * x₂ = 0 := by ring
          rw [hz, Real.exp_zero, mul_one] at this
          exact this
        rw [expAmplitude_def]
        have hsub : 2 * k * f x₂ = C₁ * Real.exp (k * x₂) - C₂ * Real.exp (-k * x₂) := by linarith
        calc
          f x₂ = (2 * k * f x₂) / (2 * k) := by field_simp [hk2]
          _ = (C₁ * Real.exp (k * x₂) - C₂ * Real.exp (-k * x₂)) / (2 * k) := by rw [hsub]
          _ = C₁ / (2 * k) * Real.exp (k * x₂) + -(C₂ / (2 * k)) * Real.exp (-k * x₂) := by ring)
    have hlin₁ : (A - C₁ / (2 * k)) * Real.exp (2 * k * x₁) + (B - -(C₂ / (2 * k))) = 0 := by
      have := congrArg (fun z ↦ z * Real.exp (k * x₁)) heq₁
      rw [expAmplitude_def, expAmplitude_def] at this
      have hexp1 : Real.exp (k * x₁) * Real.exp (k * x₁) = Real.exp (2 * k * x₁) := by
        rw [← Real.exp_add]; ring_nf
      have hexp2 : Real.exp (-k * x₁) * Real.exp (k * x₁) = 1 := by
        rw [← Real.exp_add]
        have hz : -k * x₁ + k * x₁ = 0 := by ring
        rw [hz, Real.exp_zero]
      linear_combination this - (A - C₁ / (2 * k)) * hexp1 - (B - -(C₂ / (2 * k))) * hexp2
    have hlin₂ : (A - C₁ / (2 * k)) * Real.exp (2 * k * x₂) + (B - -(C₂ / (2 * k))) = 0 := by
      have := congrArg (fun z ↦ z * Real.exp (k * x₂)) heq₂
      rw [expAmplitude_def, expAmplitude_def] at this
      have hexp1 : Real.exp (k * x₂) * Real.exp (k * x₂) = Real.exp (2 * k * x₂) := by
        rw [← Real.exp_add]; ring_nf
      have hexp2 : Real.exp (-k * x₂) * Real.exp (k * x₂) = 1 := by
        rw [← Real.exp_add]
        have hz : -k * x₂ + k * x₂ = 0 := by ring
        rw [hz, Real.exp_zero]
      linear_combination this - (A - C₁ / (2 * k)) * hexp1 - (B - -(C₂ / (2 * k))) * hexp2
    have hdiff : (A - C₁ / (2 * k)) * (Real.exp (2 * k * x₂) - Real.exp (2 * k * x₁)) = 0 := by
      linear_combination hlin₂ - hlin₁
    have hexp_ne : Real.exp (2 * k * x₂) - Real.exp (2 * k * x₁) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by nlinarith)))
    have hA : A = C₁ / (2 * k) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hexp_ne)
    have hB : B = -(C₂ / (2 * k)) := by
      rw [hA, sub_self, zero_mul, zero_add] at hlin₁
      exact sub_eq_zero.mp hlin₁
    exact Prod.ext hA hB

/-- Uniform boundedness of `expAmplitude A B k` on the compact intermediate interval `[a, b]`
(Eq. (5)). -/
theorem isBounded_expAmplitude_Icc (A B k a b : ℝ) :
    ∃ M > 0, ∀ x ∈ Set.Icc a b, |expAmplitude A B k x| ≤ M := by
  refine ⟨|A| * (Real.exp (k * a) + Real.exp (k * b)) +
    |B| * (Real.exp (-k * a) + Real.exp (-k * b)) + 1, by positivity, ?_⟩
  intro x hx
  rw [expAmplitude_def]
  have h1 : Real.exp (k * x) ≤ Real.exp (k * a) + Real.exp (k * b) := by
    rcases le_total 0 k with hk | hk
    · have : Real.exp (k * x) ≤ Real.exp (k * b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hk)
      linarith [Real.exp_pos (k * a)]
    · have : Real.exp (k * x) ≤ Real.exp (k * a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 hk)
      linarith [Real.exp_pos (k * b)]
  have h2 : Real.exp (-k * x) ≤ Real.exp (-k * a) + Real.exp (-k * b) := by
    rcases le_total 0 (-k) with hnk | hnk
    · have : Real.exp (-k * x) ≤ Real.exp (-k * b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hnk)
      linarith [Real.exp_pos (-k * a)]
    · have : Real.exp (-k * x) ≤ Real.exp (-k * a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 hnk)
      linarith [Real.exp_pos (-k * b)]
  calc
    |A * Real.exp (k * x) + B * Real.exp (-k * x)|
      ≤ |A * Real.exp (k * x)| + |B * Real.exp (-k * x)| := abs_add_le _ _
    _ = |A| * Real.exp (k * x) + |B| * Real.exp (-k * x) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    _ ≤ |A| * (Real.exp (k * a) + Real.exp (k * b)) +
        |B| * (Real.exp (-k * a) + Real.exp (-k * b)) := by gcongr
    _ ≤ |A| * (Real.exp (k * a) + Real.exp (k * b)) +
        |B| * (Real.exp (-k * a) + Real.exp (-k * b)) + 1 := by linarith

/-- Boundary logarithmic-derivative ratio
`F(k, x) = (A e^{k x} - B e^{-k x}) / (A e^{k x} + B e^{-k x})` (Eq. (13)). -/
@[nolint defsWithUnderscore]
noncomputable def ratioF (A B k x : ℝ) : ℝ :=
  (A * Real.exp (k * x) - B * Real.exp (-k * x)) /
    (A * Real.exp (k * x) + B * Real.exp (-k * x))

theorem ratioF_def (A B k x : ℝ) :
    ratioF A B k x =
      (A * Real.exp (k * x) - B * Real.exp (-k * x)) /
        (A * Real.exp (k * x) + B * Real.exp (-k * x)) := by
  rfl

/-- Direct growth-rate compatibility implied algebraically by the interfacial boundary conditions
Eqs. (7) and (8) (carrying numerator factor `μ`). -/
@[nolint defsWithUnderscore]
noncomputable def DirectBoundaryCompatibility (μL μ μR Ta Tb U a b k σ : ℝ)
    (f fa' fb' : ℝ → ℝ) : Prop :=
  σ = μ * Eb μ μR Tb U k * f b / (μ * fb' b + μR * k * f b) ∧
    σ = μ * Ea μL μ Ta U k * f a / (μL * k * f a - μ * fa' a)

theorem directBoundaryCompatibility_iff (μL μ μR Ta Tb U a b k σ : ℝ)
    (f fa' fb' : ℝ → ℝ) :
    DirectBoundaryCompatibility μL μ μR Ta Tb U a b k σ f fa' fb' ↔
      σ = μ * Eb μ μR Tb U k * f b / (μ * fb' b + μR * k * f b) ∧
        σ = μ * Ea μL μ Ta U k * f a / (μL * k * f a - μ * fa' a) :=
  Iff.rfl

/-- Growth-rate compatibility condition Eq. (10) as written in the source paper (carrying
numerator factor `k`). -/
@[nolint defsWithUnderscore]
noncomputable def CompatibilityCond (μL μ μR Ta Tb U a b k σ : ℝ) (f fa' fb' : ℝ → ℝ) : Prop :=
  σ = k * Eb μ μR Tb U k * f b / (μ * fb' b + μR * k * f b) ∧
    σ = k * Ea μL μ Ta U k * f a / (μL * k * f a - μ * fa' a)

theorem compatibilityCond_iff (μL μ μR Ta Tb U a b k σ : ℝ) (f fa' fb' : ℝ → ℝ) :
    CompatibilityCond μL μ μR Ta Tb U a b k σ f fa' fb' ↔
      σ = k * Eb μ μR Tb U k * f b / (μ * fb' b + μR * k * f b) ∧
        σ = k * Ea μL μ Ta U k * f a / (μL * k * f a - μ * fa' a) :=
  Iff.rfl

/-- Ratio form Eq. (12) of the compatibility condition
(`E_b / E_a = [μ F(k,b) + μ_R] / [μ_L - μ F(k,a)]`). -/
@[nolint defsWithUnderscore]
noncomputable def RatioCompatibility (μL μ μR Ta Tb U a b A B k : ℝ) : Prop :=
  Eb μ μR Tb U k / Ea μL μ Ta U k =
    (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a)

theorem ratioCompatibility_iff (μL μ μR Ta Tb U a b A B k : ℝ) :
    RatioCompatibility μL μ μR Ta Tb U a b A B k ↔
      Eb μ μR Tb U k / Ea μL μ Ta U k =
        (μ * ratioF A B k b + μR) / (μL - μ * ratioF A B k a) :=
  Iff.rfl

/-- Exact equivalence between the interfacial boundary conditions Eqs. (7)–(8) and
`DirectBoundaryCompatibility` when `μ ≠ 0`, `σ ≠ 0`, and the denominators are nonzero. -/
theorem directBoundaryCompatibility_iff_boundaryEqs
    {μL μ μR Ta Tb U a b k σ : ℝ} {f fa' fb' : ℝ → ℝ}
    (hμ : μ ≠ 0) (hσ : σ ≠ 0)
    (hden_b : μ * fb' b + μR * k * f b ≠ 0)
    (hden_a : μL * k * f a - μ * fa' a ≠ 0) :
    DirectBoundaryCompatibility μL μ μR Ta Tb U a b k σ f fa' fb' ↔
      fa' a = (-Ea μL μ Ta U k / σ + sCoeff μL μ k) * f a ∧
        fb' b = (Eb μ μR Tb U k / σ + qCoeff μ μR k) * f b := by
  rw [DirectBoundaryCompatibility, sCoeff_def, qCoeff_def]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h2' : σ * (μL * k * f a - μ * fa' a) = μ * Ea μL μ Ta U k * f a :=
        (eq_div_iff hden_a).mp h2
      apply mul_left_cancel₀ hμ
      apply mul_left_cancel₀ hσ
      calc
        σ * (μ * fa' a) = μL * k * f a * σ - σ * (μL * k * f a - μ * fa' a) := by ring
        _ = μL * k * f a * σ - μ * Ea μL μ Ta U k * f a := by rw [h2']
        _ = σ * (μ * ((-Ea μL μ Ta U k / σ + μL * k / μ) * f a)) := by
          field_simp [hμ, hσ]; ring
    · have h1' : σ * (μ * fb' b + μR * k * f b) = μ * Eb μ μR Tb U k * f b :=
        (eq_div_iff hden_b).mp h1
      apply mul_left_cancel₀ hμ
      apply mul_left_cancel₀ hσ
      calc
        σ * (μ * fb' b) = σ * (μ * fb' b + μR * k * f b) - μR * k * f b * σ := by ring
        _ = μ * Eb μ μR Tb U k * f b - μR * k * f b * σ := by rw [h1']
        _ = σ * (μ * ((Eb μ μR Tb U k / σ + -(μR * k / μ)) * f b)) := by
          field_simp [hμ, hσ]; ring
  · rintro ⟨ha, hb⟩
    constructor
    · rw [eq_div_iff hden_b, hb]
      field_simp [hμ, hσ]
      ring
    · rw [eq_div_iff hden_a, ha]
      field_simp [hμ, hσ]
      ring

/-- On `f = expAmplitude A B k`, the compatibility condition Eq. (10) holds for some `σ` iff
`RatioCompatibility` (Eq. (12)) holds (for `k ≠ 0`, `E_a ≠ 0`, and non-vanishing amplitude and
denominator factors). -/
theorem compatibilityCond_expAmplitude_iff_ratioCompatibility
    {μL μ μR Ta Tb U a b A B k : ℝ}
    (hk : k ≠ 0) (hEa : Ea μL μ Ta U k ≠ 0)
    (hfa : expAmplitude A B k a ≠ 0) (hfb : expAmplitude A B k b ≠ 0)
    (hden_b : μ * ratioF A B k b + μR ≠ 0) (hden_a : μL - μ * ratioF A B k a ≠ 0) :
    (∃ σ : ℝ, CompatibilityCond μL μ μR Ta Tb U a b k σ
      (expAmplitude A B k) (deriv (expAmplitude A B k)) (deriv (expAmplitude A B k))) ↔
      RatioCompatibility μL μ μR Ta Tb U a b A B k := by
  have hda : deriv (expAmplitude A B k) a = k * expAmplitude A B k a * ratioF A B k a := by
    rw [deriv_expAmplitude, expAmplitude_def, ratioF_def]
    have hfa' : A * Real.exp (k * a) + B * Real.exp (-k * a) ≠ 0 := by
      simpa [expAmplitude_def] using hfa
    rw [mul_assoc k, mul_div_cancel₀ _ hfa']
  have hdb : deriv (expAmplitude A B k) b = k * expAmplitude A B k b * ratioF A B k b := by
    rw [deriv_expAmplitude, expAmplitude_def, ratioF_def]
    have hfb' : A * Real.exp (k * b) + B * Real.exp (-k * b) ≠ 0 := by
      simpa [expAmplitude_def] using hfb
    rw [mul_assoc k, mul_div_cancel₀ _ hfb']
  have hfrac_b :
      k * Eb μ μR Tb U k * expAmplitude A B k b /
        (μ * deriv (expAmplitude A B k) b + μR * k * expAmplitude A B k b) =
      Eb μ μR Tb U k / (μ * ratioF A B k b + μR) := by
    rw [hdb]
    calc
      k * Eb μ μR Tb U k * expAmplitude A B k b /
          (μ * (k * expAmplitude A B k b * ratioF A B k b) + μR * k * expAmplitude A B k b)
        = (k * expAmplitude A B k b * Eb μ μR Tb U k) /
            (k * expAmplitude A B k b * (μ * ratioF A B k b + μR)) := by ring
      _ = Eb μ μR Tb U k / (μ * ratioF A B k b + μR) :=
          mul_div_mul_left _ _ (mul_ne_zero hk hfb)
  have hfrac_a :
      k * Ea μL μ Ta U k * expAmplitude A B k a /
        (μL * k * expAmplitude A B k a - μ * deriv (expAmplitude A B k) a) =
      Ea μL μ Ta U k / (μL - μ * ratioF A B k a) := by
    rw [hda]
    calc
      k * Ea μL μ Ta U k * expAmplitude A B k a /
          (μL * k * expAmplitude A B k a - μ * (k * expAmplitude A B k a * ratioF A B k a))
        = (k * expAmplitude A B k a * Ea μL μ Ta U k) /
            (k * expAmplitude A B k a * (μL - μ * ratioF A B k a)) := by ring
      _ = Ea μL μ Ta U k / (μL - μ * ratioF A B k a) :=
          mul_div_mul_left _ _ (mul_ne_zero hk hfa)
  rw [RatioCompatibility]
  constructor
  · rintro ⟨σ, h1, h2⟩
    rw [hfrac_b] at h1
    rw [hfrac_a] at h2
    have heq : Eb μ μR Tb U k / (μ * ratioF A B k b + μR) =
        Ea μL μ Ta U k / (μL - μ * ratioF A B k a) := h1.symm.trans h2
    rw [div_eq_div_iff hden_b hden_a] at heq
    rw [div_eq_div_iff hEa hden_a]
    linear_combination heq
  · intro hrat
    refine ⟨Eb μ μR Tb U k / (μ * ratioF A B k b + μR), ?_, ?_⟩
    · rw [hfrac_b]
    · rw [hfrac_a]
      rw [div_eq_div_iff hEa hden_a] at hrat
      rw [div_eq_div_iff hden_b hden_a]
      linear_combination hrat

end Papers.arxiv_2203_11150

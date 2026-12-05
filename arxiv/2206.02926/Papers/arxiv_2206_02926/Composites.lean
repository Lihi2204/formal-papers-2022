module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graeme W. Milton, Mihai Putinar, "A theory
   of composites perspective on matrix valued Stieltjes functions", arXiv:2206.02926,
   https://arxiv.org/abs/2206.02926, DOI: https://doi.org/10.1016/j.exmath.2022.12.005. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Two-Phase Composite Effective Conductivities

Formalizes Sections 1 and 2 of Milton and Putinar (`arXiv:2206.02926`), establishing the
properties of two-phase effective conductivity functions `σ*(σ₁, σ₂)` and their classical
microstructural realizations:

* Homogeneity `(0.a)`, the Herglotz property `(0.b)`, normalization `(0.c)`, and their consequence
  `(0.d)` that `σ*(σ₁, σ₂)` is real and positive on `(0, ∞) × (0, ∞)` and preserves the open
  upper half-plane.
* Properties `(0.e)` of the single-variable reduced conductivity `f(z) = σ*(z, 1)`.
* Maxwell Garnett / Hashin–Shtrikman coated sphere and coated disk formulas `(0.1)`, recursive
  coated assemblages `(0.1a)`–`(0.3)`, and multicoated continued fractions `(0.3aa)` (Figure 1).
* Keller's 2D phase-interchange relation `(0.4)`, Mendelson's anisotropic `2 × 2` phase-interchange
  relation `(0.5)`–`(0.6)`, and Tartar's hierarchical laminate formula `(0.7)`.
* Two-step simple laminate microstructures `(0.9a)`–`(0.10)` (Figure 2), proving equivalence of
  parallel and perpendicular effective conductivities under Keller's relation and commutativity of
  real and imaginary parts of `σ*_∥(σ₁, σ₂) I`.

## Main declarations

* `Papers.«arxiv-2206.02926».IsTwoPhaseEffectiveConductivity`: homogeneity, Herglotz, and
  normalization axioms `(0.a)`–`(0.c)`.
* `Papers.«arxiv-2206.02926».IsTwoPhaseEffectiveConductivity.im_pos_of_im_pos` and
  `IsTwoPhaseEffectiveConductivity.im_eq_zero_and_re_pos_of_pos`: consequence `(0.d)`.
* `Papers.«arxiv-2206.02926».coatedAssemblageConductivity` and
  `Papers.«arxiv-2206.02926».doublyCoatedConductivity`: formulas `(0.1)`–`(0.3)`.
* `Papers.«arxiv-2206.02926».multicoatedContinuedFraction`: continued fraction `(0.3aa)`.
* `Papers.«arxiv-2206.02926».SatisfiesKellerRelation` and
  `Papers.«arxiv-2206.02926».SatisfiesMendelsonRelation`: phase-interchange relations
  `(0.4)`–`(0.6)`.
* `Papers.«arxiv-2206.02926».tartarLaminateConductivity`: hierarchical laminate formula `(0.7)`.
* `Papers.«arxiv-2206.02926».laminateParallelConductivity` and
  `Papers.«arxiv-2206.02926».laminatePerpConductivity`: two-step simple laminates `(0.9)`–`(0.10)`.

## Source correspondence

* `RationalFunction11.tex`, Section 1 (equations `(0.a)`–`(0.e)`) and Section 2 (equations
  `(0.1)`–`(0.10)`, Figures 1 and 2).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_02926

open Complex Matrix

/-! ### Section 1: Homogeneity, Herglotz Property, and Normalization -/

/-- A two-phase isotropic effective conductivity function `σ*(σ₁, σ₂)` satisfying homogeneity
`(0.a)`, the Herglotz property `(0.b)` on the open right half-plane, and normalization `(0.c)`. -/
structure IsTwoPhaseEffectiveConductivity (σ : ℂ → ℂ → ℂ) : Prop where
  /-- Homogeneity `(0.a)`: `σ*(α σ₁, α σ₂) = α σ*(σ₁, σ₂)` for all `α ∈ ℂ`. -/
  homog : ∀ (α σ₁ σ₂ : ℂ), σ (α * σ₁) (α * σ₂) = α * σ σ₁ σ₂
  /-- Herglotz property `(0.b)`: `Re σ*(σ₁, σ₂) > 0` whenever `Re σ₁ > 0` and `Re σ₂ > 0`. -/
  herglotz : ∀ {σ₁ σ₂ : ℂ}, 0 < σ₁.re → 0 < σ₂.re → 0 < (σ σ₁ σ₂).re
  /-- Normalization `(0.c)`: `σ*(1, 1) = 1`. -/
  norm_one : σ 1 1 = 1

namespace IsTwoPhaseEffectiveConductivity

variable {σ : ℂ → ℂ → ℂ}

/-- Upper half-plane preservation in `(0.d)`: if `Im σ₁ > 0` and `Im σ₂ > 0`, then
`Im σ*(σ₁, σ₂) > 0`. -/
theorem im_pos_of_im_pos (hσ : IsTwoPhaseEffectiveConductivity σ) {σ₁ σ₂ : ℂ}
    (h₁ : 0 < σ₁.im) (h₂ : 0 < σ₂.im) : 0 < (σ σ₁ σ₂).im := by
  have hre₁ : 0 < (-I * σ₁).re := by simp [h₁]
  have hre₂ : 0 < (-I * σ₂).re := by simp [h₂]
  have h := hσ.herglotz hre₁ hre₂
  rw [hσ.homog (-I) σ₁ σ₂] at h
  simpa using h

/-- Real positivity in `(0.d)`: if `σ₁, σ₂ > 0` are real, then `σ*(σ₁, σ₂)` is real and strictly
positive. -/
theorem im_eq_zero_and_re_pos_of_pos (hσ : IsTwoPhaseEffectiveConductivity σ) {σ₁ σ₂ : ℝ}
    (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) :
    (σ σ₁ σ₂).im = 0 ∧ 0 < (σ σ₁ σ₂).re := by
  set w := σ σ₁ σ₂
  have hre0 : 0 < w.re := by
    have := hσ.herglotz (σ₁ := (σ₁ : ℂ)) (σ₂ := (σ₂ : ℂ)) (by simpa using h₁) (by simpa using h₂)
    simpa [w] using this
  have hrot : ∀ θ : ℝ, -(Real.pi / 2) < θ → θ < Real.pi / 2 →
      0 < Real.cos θ * w.re - Real.sin θ * w.im := by
    intro θ hθ₁ hθ₂
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ₁, hθ₂⟩
    let α : ℂ := ⟨Real.cos θ, Real.sin θ⟩
    have hα₁ : 0 < (α * (σ₁ : ℂ)).re := by simp [α, mul_pos hcos h₁]
    have hα₂ : 0 < (α * (σ₂ : ℂ)).re := by simp [α, mul_pos hcos h₂]
    have h := hσ.herglotz hα₁ hα₂
    rw [hσ.homog α σ₁ σ₂] at h
    simpa [α, w, Complex.mul_re] using h
  refine ⟨?_, hre0⟩
  by_contra him
  set t : ℝ := (w.re + 1) / |w.im|
  have ht : 0 < t := div_pos (by linarith) (abs_pos.mpr him)
  set θ₀ : ℝ := Real.arctan t
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have hθ₀_gt : -(Real.pi / 2) < θ₀ := Real.neg_pi_div_two_lt_arctan t
  have hcos₀ : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨hθ₀_gt, hθ₀_lt⟩
  have htan₀ : Real.sin θ₀ / Real.cos θ₀ = t := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsin : Real.sin θ₀ = t * Real.cos θ₀ := (div_eq_iff hcos₀.ne').mp htan₀
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have h := hrot (-θ₀) (by linarith) (by linarith)
    rw [Real.cos_neg, Real.sin_neg] at h
    have habs : |w.im| = -w.im := abs_of_neg hneg
    have hmul : -w.im * t = w.re + 1 := by
      rw [← habs]
      exact mul_div_cancel₀ _ (abs_pos.mpr him).ne'
    nlinarith
  · have h := hrot θ₀ hθ₀_gt hθ₀_lt
    have habs : |w.im| = w.im := abs_of_pos hpos
    have hmul : w.im * t = w.re + 1 := by
      rw [← habs]
      exact mul_div_cancel₀ _ (abs_pos.mpr him).ne'
    nlinarith

/-- Reduced single-variable function `f(z) = σ*(z, 1)` from `(0.e)`. -/
def reduced (σ : ℂ → ℂ → ℂ) (z : ℂ) : ℂ := σ z 1

/-- Properties `(0.e)` of `f(z) = σ*(z, 1)`: `Im f(z) ≥ 0` for `Im z > 0`, `f(1) = 1`, and
`Im f(x) = 0`, `Re f(x) > 0` for real `x > 0`. -/
theorem reduced_props (hσ : IsTwoPhaseEffectiveConductivity σ) :
    (∀ {z : ℂ}, 0 < z.im → 0 ≤ (reduced σ z).im) ∧
    reduced σ 1 = 1 ∧
    (∀ {x : ℝ}, 0 < x → (reduced σ x).im = 0 ∧ 0 < (reduced σ x).re) := by
  refine ⟨fun {z} hz => ?_, hσ.norm_one, fun {x} hx => hσ.im_eq_zero_and_re_pos_of_pos hx one_pos⟩
  by_contra hneg
  push Not at hneg
  set w : ℂ := reduced σ z
  set ε : ℝ := min (z.im / (2 * (|z.re| + 1))) ((-w.im) / (2 * (|w.re| + 1)))
  have hε_pos : 0 < ε := by
    refine lt_min (div_pos hz (by positivity)) (div_pos (by linarith) (by positivity))
  let α : ℂ := ⟨ε, -1⟩
  have hα1 : 0 < (α * 1).re := by simp [α, hε_pos]
  have hεz : ε * |z.re| < z.im / 2 := by
    have h1 : ε ≤ z.im / (2 * (|z.re| + 1)) := min_le_left _ _
    have h2 : ε * (|z.re| + 1) ≤ z.im / 2 := by
      have hpos : (0 : ℝ) < |z.re| + 1 := by positivity
      calc ε * (|z.re| + 1) ≤ (z.im / (2 * (|z.re| + 1))) * (|z.re| + 1) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = z.im / 2 := by field_simp [hpos.ne']
    linarith
  have hαz : 0 < (α * z).re := by
    have hre : (α * z).re = ε * z.re + z.im := by simp [α, Complex.mul_re]
    have hle : -ε * |z.re| ≤ ε * z.re := by
      have := neg_abs_le z.re
      nlinarith [hε_pos.le]
    linarith
  have hpos := hσ.herglotz hαz hα1
  rw [hσ.homog α z 1] at hpos
  have hεw : ε * |w.re| < (-w.im) / 2 := by
    have h1 : ε ≤ (-w.im) / (2 * (|w.re| + 1)) := min_le_right _ _
    have h2 : ε * (|w.re| + 1) ≤ (-w.im) / 2 := by
      have hpos' : (0 : ℝ) < |w.re| + 1 := by positivity
      calc ε * (|w.re| + 1) ≤ ((-w.im) / (2 * (|w.re| + 1))) * (|w.re| + 1) :=
            mul_le_mul_of_nonneg_right h1 hpos'.le
        _ = (-w.im) / 2 := by field_simp [hpos'.ne']
    linarith
  have hre_w : (α * w).re = ε * w.re + w.im := by simp [α, Complex.mul_re]
  have hle_w : ε * w.re ≤ ε * |w.re| :=
    mul_le_mul_of_nonneg_left (le_abs_self w.re) hε_pos.le
  change 0 < (α * w).re at hpos
  linarith

/-- Real-axis restriction `(0.e)` of `f(z) = σ*(z, 1)` for complex `z` with `Im z = 0` and
`Re z > 0`. -/
theorem reduced_props_complex (hσ : IsTwoPhaseEffectiveConductivity σ) {z : ℂ}
    (hz_im : z.im = 0) (hz_re : 0 < z.re) :
    (reduced σ z).im = 0 ∧ 0 < (reduced σ z).re := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl hz_im
  rw [hz]
  exact hσ.im_eq_zero_and_re_pos_of_pos hz_re one_pos

/-- Composition closure of two-phase effective conductivities `(0.1a)`–`(0.3)`: substituting a
phase-swapped effective conductivity `σ(σ₂, σ₁)` into the first slot of `τ` preserves axioms
`(0.a)`–`(0.c)`. -/
theorem comp_left_swap {τ : ℂ → ℂ → ℂ} (hτ : IsTwoPhaseEffectiveConductivity τ)
    (hσ : IsTwoPhaseEffectiveConductivity σ) :
    IsTwoPhaseEffectiveConductivity (fun σ₁ σ₂ => τ (σ σ₂ σ₁) σ₂) where
  homog α σ₁ σ₂ := by
    rw [hσ.homog α σ₂ σ₁, hτ.homog α (σ σ₂ σ₁) σ₂]
  herglotz {σ₁ σ₂} h₁ h₂ := hτ.herglotz (hσ.herglotz h₂ h₁) h₂
  norm_one := by rw [hσ.norm_one, hτ.norm_one]

end IsTwoPhaseEffectiveConductivity

/-! ### Section 2: Coated Sphere/Disk Assemblages and Phase-Interchange Relations -/

/-- Effective conductivity `(0.1)`–`(0.1a)` of a `D`-dimensional coated sphere/disk assemblage
(`D = 3` for spheres, `D = 2` for disks) with core effective conductivity `σ_core`, matrix
conductivity `σ₂`, and core volume fraction `c₁`:
`σ* = σ₂ + c₁ σ₂ / ((1 - c₁)/D - σ₂ / (σ₂ - σ_core))`. -/
noncomputable def coatedAssemblageConductivity (D : ℂ) (c₁ σ_core σ₂ : ℂ) : ℂ :=
  σ₂ + c₁ * σ₂ / ((1 - c₁) / D - σ₂ / (σ₂ - σ_core))

/-- Algebraic identity for `coatedAssemblageConductivity` showing the Maxwell Garnett /
Hashin–Shtrikman rational form. -/
theorem coatedAssemblageConductivity_eq_div {D c₁ σ_core σ₂ : ℂ}
    (hD : D ≠ 0) (hdiff : σ₂ - σ_core ≠ 0)
    (hden : (1 - c₁) * (σ₂ - σ_core) - D * σ₂ ≠ 0) :
    coatedAssemblageConductivity D c₁ σ_core σ₂ =
      σ₂ * ((1 + (D - 1) * c₁) * σ_core + (D - 1) * (1 - c₁) * σ₂) /
        ((1 - c₁) * σ_core + (D - 1 + c₁) * σ₂) := by
  unfold coatedAssemblageConductivity
  have hsub : (1 - c₁) / D - σ₂ / (σ₂ - σ_core) =
      ((1 - c₁) * (σ₂ - σ_core) - D * σ₂) / (D * (σ₂ - σ_core)) := by
    field_simp [hD, hdiff]
  have hden' : (1 - c₁) * σ_core + (D - 1 + c₁) * σ₂ ≠ 0 := by
    intro h0
    apply hden
    linear_combination -h0
  have hneg : (1 - c₁) * (σ₂ - σ_core) - D * σ₂ =
      -((1 - c₁) * σ_core + (D - 1 + c₁) * σ₂) := by ring
  rw [hsub, hneg, neg_div, div_neg, div_div_eq_mul_div]
  refine (eq_div_iff hden').mpr ?_
  rw [add_mul, neg_mul, div_mul_cancel₀ _ hden']
  ring

/-- The coated sphere/disk assemblage `(0.1)` is homogeneous of degree `1` in `(σ₁, σ₂)`. -/
theorem coatedAssemblageConductivity_homog (D c₁ α σ₁ σ₂ : ℂ) (hα : α ≠ 0) :
    coatedAssemblageConductivity D c₁ (α * σ₁) (α * σ₂) =
      α * coatedAssemblageConductivity D c₁ σ₁ σ₂ := by
  unfold coatedAssemblageConductivity
  have hsub : α * σ₂ - α * σ₁ = α * (σ₂ - σ₁) := by ring
  rw [hsub, mul_div_mul_left _ _ hα]
  by_cases hden : (1 - c₁) / D - σ₂ / (σ₂ - σ₁) = 0
  · simp [hden]
  · field_simp [hden]

/-- Doubly coated sphere/disk effective conductivity `(0.3)` obtained by substituting the
reversed core assemblage `(0.2)` into `(0.1a)` (Figure 1c). -/
noncomputable def doublyCoatedConductivity (D c₁ c₂ σ₁ σ₂ : ℂ) : ℂ :=
  coatedAssemblageConductivity D c₁ (coatedAssemblageConductivity D c₂ σ₂ σ₁) σ₂

/-- Explicit continued-fraction expansion `(0.3)` of the doubly coated sphere/disk assemblage. -/
theorem doublyCoatedConductivity_eq (D c₁ c₂ σ₁ σ₂ : ℂ) :
    doublyCoatedConductivity D c₁ c₂ σ₁ σ₂ =
      σ₂ + c₁ * σ₂ / ((1 - c₁) / D - σ₂ / (σ₂ - σ₁ -
        c₂ * σ₁ / ((1 - c₂) / D - σ₁ / (σ₁ - σ₂)))) := by
  unfold doublyCoatedConductivity coatedAssemblageConductivity
  ring_nf

/-- Multicoated sphere/disk continued fraction `(0.3aa)` for `f(z) = σ*(z, 1)` with volume
fractions `c : List ℂ` and geometric parameters `d_j = (1 - c_j) / D`. -/
noncomputable def multicoatedContinuedFraction (D : ℂ) : List ℂ → ℂ → ℂ
  | [], _ => 1
  | c₁ :: cs, z => 1 + c₁ / ((1 - c₁) / D - 1 / (1 - z - multicoatedTail D cs z))
where
  /-- Alternating inner continued fraction tail in `(0.3aa)`. -/
  multicoatedTail (D : ℂ) : List ℂ → ℂ → ℂ
    | [], _ => 0
    | [c₂], z => c₂ * z / ((1 - c₂) / D - z / (z - 1))
    | c₂ :: c₃ :: cs, z =>
      c₂ * z / ((1 - c₂) / D - z / (z - 1 -
        c₃ / ((1 - c₃) / D - 1 / (1 - z - multicoatedTail D cs z))))

/-- Two-stage specialization of `(0.3aa)` agrees with `doublyCoatedConductivity D c₁ c₂ z 1`. -/
theorem multicoatedContinuedFraction_two (D c₁ c₂ z : ℂ) :
    multicoatedContinuedFraction D [c₁, c₂] z = doublyCoatedConductivity D c₁ c₂ z 1 := by
  simp only [multicoatedContinuedFraction, multicoatedContinuedFraction.multicoatedTail,
    doublyCoatedConductivity, coatedAssemblageConductivity]
  ring_nf

/-- Keller's 2D phase-interchange relation `(0.4)` on the physical Herglotz domain
`Re σ₁ > 0`, `Re σ₂ > 0`: `σ*(σ₁, σ₂) σ*(σ₂, σ₁) = σ₁ σ₂`. -/
def SatisfiesKellerRelation (σ : ℂ → ℂ → ℂ) : Prop :=
  ∀ {σ₁ σ₂ : ℂ}, 0 < σ₁.re → 0 < σ₂.re → σ σ₁ σ₂ * σ σ₂ σ₁ = σ₁ * σ₂

/-- For a homogeneous function `σ`, Keller's relation `(0.4)` yields `f(z) f(1/z) = 1` for
`f(z) = σ(z, 1)` on the right half-plane `Re z > 0`. -/
theorem SatisfiesKellerRelation.reduced_mul_inv {σ : ℂ → ℂ → ℂ}
    (hK : SatisfiesKellerRelation σ) (hhom : ∀ α σ₁ σ₂, σ (α * σ₁) (α * σ₂) = α * σ σ₁ σ₂)
    {z : ℂ} (hz : 0 < z.re) :
    IsTwoPhaseEffectiveConductivity.reduced σ z *
      IsTwoPhaseEffectiveConductivity.reduced σ z⁻¹ = 1 := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  unfold IsTwoPhaseEffectiveConductivity.reduced
  have h1 : σ 1 z = z * σ z⁻¹ 1 := by
    have := hhom z z⁻¹ 1
    rw [mul_inv_cancel₀ hz0, mul_one] at this
    exact this
  have h2 := hK hz (by simp : (0 : ℝ) < (1 : ℂ).re)
  rw [h1, mul_one] at h2
  have h3 : z * (σ z 1 * σ z⁻¹ 1) = z * 1 := by
    calc z * (σ z 1 * σ z⁻¹ 1) = σ z 1 * (z * σ z⁻¹ 1) := by ring
      _ = z := h2
      _ = z * 1 := (mul_one z).symm
  exact mul_left_cancel₀ hz0 h3

/-- The `90°` rotation matrix `R_⊥` in `(0.6)`. -/
def rotPerp : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- `R_⊥ᵀ = -R_⊥` and `R_⊥ * R_⊥ᵀ = I` in `(0.6)`. -/
theorem rotPerp_transpose : rotPerpᵀ = -rotPerp := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPerp]

theorem rotPerp_mul_transpose : rotPerp * rotPerpᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPerp, Matrix.mul_apply]

/-- Mendelson's anisotropic 2D phase-interchange relation `(0.5)` on the physical Herglotz domain
`Re σ₁ > 0`, `Re σ₂ > 0`: `σ*(σ₁, σ₂) R_⊥ σ*(σ₂, σ₁) R_⊥ᵀ = σ₁ σ₂ I`. -/
def SatisfiesMendelsonRelation (σ : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ {σ₁ σ₂ : ℂ}, 0 < σ₁.re → 0 < σ₂.re →
    σ σ₁ σ₂ * rotPerp * σ σ₂ σ₁ * rotPerpᵀ = (σ₁ * σ₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- An isotropic tensor `σ(σ₁, σ₂) • 1` satisfies Mendelson's relation `(0.5)` iff `σ` satisfies
Keller's relation `(0.4)`. -/
theorem satisfiesMendelsonRelation_smul_one_iff (σ : ℂ → ℂ → ℂ) :
    SatisfiesMendelsonRelation (fun σ₁ σ₂ => σ σ₁ σ₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      SatisfiesKellerRelation σ := by
  constructor
  · intro hM σ₁ σ₂ h₁ h₂
    have h := congrFun (congrFun (hM h₁ h₂) 0) 0
    simpa [rotPerp, Matrix.mul_apply, mul_comm] using h
  · intro hK σ₁ σ₂ h₁ h₂
    calc (σ σ₁ σ₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * rotPerp * (σ σ₂ σ₁ • 1) * rotPerpᵀ
        = (σ σ₂ σ₁ * σ σ₁ σ₂) • (rotPerp * rotPerpᵀ) := by
            simp [smul_smul]
      _ = (σ₁ * σ₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [mul_comm (σ σ₂ σ₁) (σ σ₁ σ₂), hK h₁ h₂, rotPerp_mul_transpose]

/-- Tartar's hierarchical laminate formula `(0.7)` for an anisotropic composite with volume
fraction `c₁` of core tensor `σ₁_eff` and `1 - c₁` of isotropic phase `σ₂ I` laminated with
direction matrix `M₁`: `σ* = σ₂ I + c₁ σ₂ [(1 - c₁) M₁ - σ₂ I (σ₂ I - σ₁_eff)⁻¹]⁻¹`. -/
noncomputable def tartarLaminateConductivity {n : Type*} [Fintype n] [DecidableEq n]
    (c₁ σ₂ : ℂ) (M₁ σ₁_eff : Matrix n n ℂ) : Matrix n n ℂ :=
  σ₂ • 1 + (c₁ * σ₂) •
    ((1 - c₁) • M₁ - (σ₂ • (1 : Matrix n n ℂ)) * (σ₂ • 1 - σ₁_eff)⁻¹)⁻¹

/-- Simple laminate effective conductivity `(q_α / σ₁ + (1 - q_α) / σ₂)⁻¹` perpendicular to
the layer interfaces (Figure 2). -/
noncomputable def simpleLaminatePerpConductivity (q σ₁ σ₂ : ℂ) : ℂ :=
  (q / σ₁ + (1 - q) / σ₂)⁻¹

/-- Parallel effective conductivity `(0.9)` of a two-step simple-laminate geometry (Figure 2):
`σ*_∥(σ₁, σ₂) = ∑_α a_α [q_α / σ₁ + (1 - q_α) / σ₂]⁻¹`. -/
noncomputable def laminateParallelConductivity {ι : Type*} (s : Finset ι)
    (a q : ι → ℝ) (σ₁ σ₂ : ℂ) : ℂ :=
  ∑ α ∈ s, (a α : ℂ) * simpleLaminatePerpConductivity (q α) σ₁ σ₂

/-- Perpendicular effective conductivity `(0.10)` of the two-step simple-laminate geometry:
`σ*_⊥(σ₁, σ₂) = σ₁ σ₂ / σ*_∥(σ₂, σ₁)`. -/
noncomputable def laminatePerpConductivity {ι : Type*} (s : Finset ι)
    (a q : ι → ℝ) (σ₁ σ₂ : ℂ) : ℂ :=
  (σ₁ * σ₂) / laminateParallelConductivity s a q σ₂ σ₁

/-- If `σ*_∥` satisfies Keller's phase-interchange relation `(0.4)` and is nonvanishing at
`(σ₂, σ₁)` on the right half-plane, then `σ*_⊥(σ₁, σ₂) = σ*_∥(σ₁, σ₂)` (Section 2,
eqs. `(0.9)`–`(0.10)`). -/
theorem laminatePerpConductivity_eq_parallel_of_keller {ι : Type*} (s : Finset ι)
    (a q : ι → ℝ) (hK : SatisfiesKellerRelation (laminateParallelConductivity s a q))
    {σ₁ σ₂ : ℂ} (h₁ : 0 < σ₁.re) (h₂ : 0 < σ₂.re)
    (hne : laminateParallelConductivity s a q σ₂ σ₁ ≠ 0) :
    laminatePerpConductivity s a q σ₁ σ₂ = laminateParallelConductivity s a q σ₁ σ₂ := by
  unfold laminatePerpConductivity
  rw [← hK h₁ h₂, mul_div_cancel_right₀ _ hne]

/-- For the isotropic tensor `σ*_∥(σ₁, σ₂) I` realized by the two-step simple laminate of
Figure 2, the real and imaginary parts always commute (Section 2, lines 609–610). -/
theorem laminate_re_im_commute {ι : Type*} (s : Finset ι) (a q : ι → ℝ) (σ₁ σ₂ : ℂ) :
    let T : Matrix (Fin 2) (Fin 2) ℂ :=
      laminateParallelConductivity s a q σ₁ σ₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (T.map Complex.re).map Complex.ofReal * (T.map Complex.im).map Complex.ofReal =
      (T.map Complex.im).map Complex.ofReal * (T.map Complex.re).map Complex.ofReal := by
  intro T
  have hre : (T.map Complex.re).map Complex.ofReal =
      ((laminateParallelConductivity s a q σ₁ σ₂).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  have him : (T.map Complex.im).map Complex.ofReal =
      ((laminateParallelConductivity s a q σ₁ σ₂).im : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  rw [hre, him]
  simp [smul_smul, mul_comm]

/-- For the general diagonal tensor `diag(σ*_∥(σ₁, σ₂), σ*_⊥(σ₁, σ₂))` of the Figure 2 two-step
simple-laminate geometry (`RationalFunction11.tex`, lines 609–610 & Figure 2 caption), the real
and imaginary parts always commute. -/
theorem laminate_diag_re_im_commute {ι : Type*} (s : Finset ι) (a q : ι → ℝ) (σ₁ σ₂ : ℂ) :
    let T : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![laminateParallelConductivity s a q σ₁ σ₂,
        laminatePerpConductivity s a q σ₁ σ₂]
    (T.map Complex.re).map Complex.ofReal * (T.map Complex.im).map Complex.ofReal =
      (T.map Complex.im).map Complex.ofReal * (T.map Complex.re).map Complex.ofReal := by
  intro T
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, mul_comm]

/-- Non-degenerate intended-domain witness: the arithmetic-mean laminate
`σ(σ₁, σ₂) = (1/2) σ₁ + (1/2) σ₂` satisfies all three two-phase effective conductivity axioms
`(0.a)`–`(0.c)`. -/
theorem arithmeticMean_isTwoPhaseEffectiveConductivity :
    IsTwoPhaseEffectiveConductivity
      (fun σ₁ σ₂ => ((1 / 2 : ℝ) : ℂ) * σ₁ + ((1 / 2 : ℝ) : ℂ) * σ₂) where
  homog α σ₁ σ₂ := by ring
  herglotz {σ₁ σ₂} h₁ h₂ := by
    simp only [add_re, re_ofReal_mul]
    linarith
  norm_one := by norm_num

/-- **Keller's Phase-Interchange Relation for 2D Coated Disk Assemblages (`RationalFunction11.tex`,
lines 502–508 & Figure 1)**: in dimension `D = 2`, the coated disk effective conductivity `(0.1)`
satisfies Keller's relation `(0.4)` (`σ*(σ₁, σ₂) σ*(σ₂, σ₁) = σ₁ σ₂`) whenever the denominators
are nonzero and `σ₂ ≠ σ₁`. -/
theorem coatedAssemblageConductivity_two_keller (c₁ σ₁ σ₂ : ℂ)
    (hden₁ : (1 - c₁) * σ₁ + (1 + c₁) * σ₂ ≠ 0)
    (hden₂ : (1 + c₁) * σ₁ + (1 - c₁) * σ₂ ≠ 0)
    (hdiff : σ₂ - σ₁ ≠ 0) :
    coatedAssemblageConductivity 2 c₁ σ₁ σ₂ * coatedAssemblageConductivity 2 c₁ σ₂ σ₁ =
      σ₁ * σ₂ := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hdiff' : σ₁ - σ₂ ≠ 0 := by
    intro h
    apply hdiff
    linear_combination -h
  have hden₁' : (1 - c₁) * (σ₂ - σ₁) - 2 * σ₂ ≠ 0 := by
    intro h
    apply hden₁
    linear_combination -h
  have hden₂' : (1 - c₁) * (σ₁ - σ₂) - 2 * σ₁ ≠ 0 := by
    intro h
    apply hden₂
    linear_combination -h
  rw [coatedAssemblageConductivity_eq_div h2 hdiff hden₁',
    coatedAssemblageConductivity_eq_div h2 hdiff' hden₂']
  have hnum₁ : (1 + (2 - 1) * c₁) * σ₁ + (2 - 1) * (1 - c₁) * σ₂ =
      (1 + c₁) * σ₁ + (1 - c₁) * σ₂ := by ring
  have hd₁ : (1 - c₁) * σ₁ + (2 - 1 + c₁) * σ₂ = (1 - c₁) * σ₁ + (1 + c₁) * σ₂ := by ring
  have hnum₂ : (1 + (2 - 1) * c₁) * σ₂ + (2 - 1) * (1 - c₁) * σ₁ =
      (1 - c₁) * σ₁ + (1 + c₁) * σ₂ := by ring
  have hd₂ : (1 - c₁) * σ₂ + (2 - 1 + c₁) * σ₁ = (1 + c₁) * σ₁ + (1 - c₁) * σ₂ := by ring
  rw [hnum₁, hd₁, hnum₂, hd₂, div_mul_div_comm]
  have hnum_eq : (σ₂ * ((1 + c₁) * σ₁ + (1 - c₁) * σ₂)) *
      (σ₁ * ((1 - c₁) * σ₁ + (1 + c₁) * σ₂)) =
      (σ₁ * σ₂) * (((1 + c₁) * σ₁ + (1 - c₁) * σ₂) *
        ((1 - c₁) * σ₁ + (1 + c₁) * σ₂)) := by ring
  have hden_eq : ((1 - c₁) * σ₁ + (1 + c₁) * σ₂) * ((1 + c₁) * σ₁ + (1 - c₁) * σ₂) =
      ((1 + c₁) * σ₁ + (1 - c₁) * σ₂) * ((1 - c₁) * σ₁ + (1 + c₁) * σ₂) := by ring
  rw [hnum_eq, hden_eq]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hden₂ hden₁)

/-- Helper: for real `a > 0`, `b ≥ 0`, `c > 0`, `d > 0` with `a * d - b * c > 0`, the rational
transformation `σ₂ * (a σ₁ + b σ₂) / (c σ₁ + d σ₂)` preserves the open right half-plane. -/
private lemma rational_composite_herglotz {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (hdet : 0 < a * d - b * c)
    {σ₁ σ₂ : ℂ} (h₁ : 0 < σ₁.re) (h₂ : 0 < σ₂.re) :
    0 < (σ₂ * ((a : ℂ) * σ₁ + (b : ℂ) * σ₂) / ((c : ℂ) * σ₁ + (d : ℂ) * σ₂)).re := by
  let num : ℂ := σ₂ * ((a : ℂ) * σ₁ + (b : ℂ) * σ₂)
  let den : ℂ := (c : ℂ) * σ₁ + (d : ℂ) * σ₂
  have hden_re : 0 < den.re := by
    simp only [den, add_re, re_ofReal_mul]
    nlinarith
  have hden_ne : den ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hden_re
    exact lt_irrefl 0 hden_re
  have hden_mul : den * star den = ((Complex.normSq den : ℝ) : ℂ) :=
    Complex.ext (by simp [Complex.normSq_apply]) (by simp; ring)
  have hdiv_eq : num / den = (num * star den) * (((Complex.normSq den)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_iff hden_ne]
    calc num
        = num * (((Complex.normSq den : ℝ) : ℂ) * (((Complex.normSq den)⁻¹ : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Complex.normSq_pos.mpr hden_ne).ne',
            Complex.ofReal_one, mul_one]
      _ = num * (den * star den) * (((Complex.normSq den)⁻¹ : ℝ) : ℂ) := by
          rw [hden_mul]; ring
      _ = (num * star den) * (((Complex.normSq den)⁻¹ : ℝ) : ℂ) * den := by ring
  change 0 < (num / den).re
  rw [hdiv_eq, mul_comm, re_ofReal_mul]
  refine mul_pos (inv_pos.mpr (Complex.normSq_pos.mpr hden_ne)) ?_
  have hnum_star_re : (num * star den).re =
      σ₁.re * (a * d - b * c) * (σ₂.re ^ 2 + σ₂.im ^ 2) +
        σ₂.re * (a * c * (σ₁.re ^ 2 + σ₁.im ^ 2) + b * d * (σ₂.re ^ 2 + σ₂.im ^ 2) +
          2 * b * c * (σ₁.re * σ₂.re + σ₁.im * σ₂.im)) := by
    simp only [num, den, star_def, conj_re, conj_im, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im]
    ring
  have hquad_nonneg : 0 ≤ a * c * (σ₁.re ^ 2 + σ₁.im ^ 2) +
      b * d * (σ₂.re ^ 2 + σ₂.im ^ 2) +
      2 * b * c * (σ₁.re * σ₂.re + σ₁.im * σ₂.im) := by
    have hac : 0 < a * c := mul_pos ha hc
    have hmul : (a * c) * (a * c * (σ₁.re ^ 2 + σ₁.im ^ 2) +
        b * d * (σ₂.re ^ 2 + σ₂.im ^ 2) +
        2 * b * c * (σ₁.re * σ₂.re + σ₁.im * σ₂.im)) =
        (a * c * σ₁.re + b * c * σ₂.re) ^ 2 + (a * c * σ₁.im + b * c * σ₂.im) ^ 2 +
          (a * d - b * c) * (b * c) * (σ₂.re ^ 2 + σ₂.im ^ 2) := by ring
    have hrhs : 0 ≤ (a * c * σ₁.re + b * c * σ₂.re) ^ 2 +
        (a * c * σ₁.im + b * c * σ₂.im) ^ 2 +
        (a * d - b * c) * (b * c) * (σ₂.re ^ 2 + σ₂.im ^ 2) := by positivity
    nlinarith
  have hpos1 : 0 < σ₁.re * (a * d - b * c) * (σ₂.re ^ 2 + σ₂.im ^ 2) := by
    have hsq2 : 0 < σ₂.re ^ 2 + σ₂.im ^ 2 := by nlinarith [sq_nonneg σ₂.im]
    positivity
  nlinarith

/-- Cleared-fraction Maxwell Garnett / Hashin–Shtrikman rational effective conductivity `(0.1)`
with dimension `D`, core volume fraction `c₁`, core conductivity `σ₁`, and matrix `σ₂`. -/
noncomputable def coatedRationalConductivity (D c₁ σ₁ σ₂ : ℂ) : ℂ :=
  σ₂ * ((1 + (D - 1) * c₁) * σ₁ + (D - 1) * (1 - c₁) * σ₂) /
    ((1 - c₁) * σ₁ + (D - 1 + c₁) * σ₂)

/-- Off the removable diagonal singularity `σ₁ = σ₂`, `coatedAssemblageConductivity` agrees on
the open right half-plane with its cleared-fraction Maxwell Garnett / Hashin–Shtrikman rational
form `(0.1)`. -/
theorem coatedAssemblageConductivity_eq_rational_of_ne {D c₁ : ℝ}
    (hD : 1 ≤ D) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1)
    {σ₁ σ₂ : ℂ} (h₁ : 0 < σ₁.re) (h₂ : 0 < σ₂.re) (hne : σ₁ ≠ σ₂) :
    coatedAssemblageConductivity (D : ℂ) (c₁ : ℂ) σ₁ σ₂ =
      σ₂ * ((1 + ((D : ℂ) - 1) * (c₁ : ℂ)) * σ₁ +
        ((D : ℂ) - 1) * (1 - (c₁ : ℂ)) * σ₂) /
        ((1 - (c₁ : ℂ)) * σ₁ + ((D : ℂ) - 1 + (c₁ : ℂ)) * σ₂) := by
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hdiff : σ₂ - σ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hden_re : 0 < ((1 - (c₁ : ℂ)) * σ₁ + ((D : ℂ) - 1 + (c₁ : ℂ)) * σ₂).re := by
    have hsub1 : (1 - (c₁ : ℂ)) = ((1 - c₁ : ℝ) : ℂ) := by simp
    have hsub2 : ((D : ℂ) - 1 + (c₁ : ℂ)) = ((D - 1 + c₁ : ℝ) : ℂ) := by simp
    rw [hsub1, hsub2, add_re, re_ofReal_mul, re_ofReal_mul]
    nlinarith
  have hden : (1 - (c₁ : ℂ)) * (σ₂ - σ₁) - (D : ℂ) * σ₂ ≠ 0 := by
    intro h0
    have h0' : ((1 - (c₁ : ℂ)) * σ₁ + ((D : ℂ) - 1 + (c₁ : ℂ)) * σ₂).re = 0 := by
      have heq : (1 - (c₁ : ℂ)) * σ₁ + ((D : ℂ) - 1 + (c₁ : ℂ)) * σ₂ = 0 := by
        linear_combination -h0
      rw [heq, zero_re]
    linarith
  exact coatedAssemblageConductivity_eq_div hD_ne hdiff hden

/-- Herglotz property `(0.b)` for the `D`-dimensional coated sphere/disk assemblage `(0.1a)` off
the removable diagonal singularity `σ₁ = σ₂`: whenever `1 ≤ D`, `0 < c₁ < 1`, `Re σ₁ > 0`,
`Re σ₂ > 0`, and `σ₁ ≠ σ₂`, we have `Re σ*(σ₁, σ₂) > 0`. (Note that
`coatedAssemblageConductivity_isTwoPhaseEffectiveConductivity` covers the cleared-fraction
rational form `(0.1)` everywhere, including the removable diagonal singularity `σ₁ = σ₂`.) -/
theorem coatedAssemblageConductivity_herglotz {D c₁ : ℝ}
    (hD : 1 ≤ D) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1)
    {σ₁ σ₂ : ℂ} (h₁ : 0 < σ₁.re) (h₂ : 0 < σ₂.re) (hne : σ₁ ≠ σ₂) :
    0 < (coatedAssemblageConductivity (D : ℂ) (c₁ : ℂ) σ₁ σ₂).re := by
  rw [coatedAssemblageConductivity_eq_rational_of_ne hD hc₁_pos hc₁_lt h₁ h₂ hne]
  let a : ℝ := 1 + (D - 1) * c₁
  let b : ℝ := (D - 1) * (1 - c₁)
  let c : ℝ := 1 - c₁
  let d : ℝ := D - 1 + c₁
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hb : 0 ≤ b := by dsimp [b]; nlinarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hdet : 0 < a * d - b * c := by
    have hdet_eq : a * d - b * c = D ^ 2 * c₁ := by dsimp [a, b, c, d]; ring
    rw [hdet_eq]
    positivity
  simpa [a, b, c, d] using rational_composite_herglotz ha hb hc hd hdet h₁ h₂

/-- **Two-Phase Effective Conductivity Axioms `(0.a)`–`(0.c)` for Coated Sphere/Disk Assemblages
(`RationalFunction11.tex`, Section 2, eq. `(0.1)`)**: the cleared-fraction Maxwell Garnett /
Hashin–Shtrikman effective conductivity (which agrees with `coatedAssemblageConductivity` off
the diagonal `σ₁ = σ₂` and resolves its removable singularity at `σ₁ = σ₂ = 1`) satisfies
homogeneity `(0.a)`, the Herglotz property `(0.b)`, and normalization `(0.c)` whenever `1 ≤ D`
and `0 < c₁ < 1`. -/
theorem coatedAssemblageConductivity_isTwoPhaseEffectiveConductivity {D c₁ : ℝ}
    (hD : 1 ≤ D) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1) :
    IsTwoPhaseEffectiveConductivity fun σ₁ σ₂ =>
      σ₂ * ((1 + ((D : ℂ) - 1) * (c₁ : ℂ)) * σ₁ +
        ((D : ℂ) - 1) * (1 - (c₁ : ℂ)) * σ₂) /
        ((1 - (c₁ : ℂ)) * σ₁ + ((D : ℂ) - 1 + (c₁ : ℂ)) * σ₂) where
  homog α σ₁ σ₂ := by
    by_cases hα : α = 0
    · simp [hα]
    · field_simp [hα]
  herglotz {σ₁ σ₂} h₁ h₂ := by
    let a : ℝ := 1 + (D - 1) * c₁
    let b : ℝ := (D - 1) * (1 - c₁)
    let c : ℝ := 1 - c₁
    let d : ℝ := D - 1 + c₁
    have ha : 0 < a := by dsimp [a]; nlinarith
    have hb : 0 ≤ b := by dsimp [b]; nlinarith
    have hc : 0 < c := by dsimp [c]; linarith
    have hd : 0 < d := by dsimp [d]; linarith
    have hdet : 0 < a * d - b * c := by
      have hdet_eq : a * d - b * c = D ^ 2 * c₁ := by dsimp [a, b, c, d]; ring
      rw [hdet_eq]
      positivity
    simpa [a, b, c, d] using rational_composite_herglotz ha hb hc hd hdet h₁ h₂
  norm_one := by
    have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hD_ne]
    ring

/-- The cleared-fraction rational coated assemblage conductivity `coatedRationalConductivity D c₁`
satisfies `(0.a)`–`(0.c)` whenever `1 ≤ D` and `0 < c₁ < 1`. -/
theorem coatedRationalConductivity_isTwoPhaseEffectiveConductivity {D c₁ : ℝ}
    (hD : 1 ≤ D) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1) :
    IsTwoPhaseEffectiveConductivity (coatedRationalConductivity (D : ℂ) (c₁ : ℂ)) :=
  coatedAssemblageConductivity_isTwoPhaseEffectiveConductivity hD hc₁_pos hc₁_lt

/-- Helper: the reciprocal of a complex number with strictly positive real part has strictly
positive real part. -/
private lemma inv_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  have hzne : z ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hz
    exact lt_irrefl 0 hz
  have hmul : z * star z = ((Complex.normSq z : ℝ) : ℂ) :=
    Complex.ext (by simp [Complex.normSq_apply]) (by simp; ring)
  have hinv : z⁻¹ = star z * (((Complex.normSq z)⁻¹ : ℝ) : ℂ) := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    calc z * (star z * (((Complex.normSq z)⁻¹ : ℝ) : ℂ))
        = (z * star z) * (((Complex.normSq z)⁻¹ : ℝ) : ℂ) := by ring
      _ = ((Complex.normSq z : ℝ) : ℂ) * (((Complex.normSq z)⁻¹ : ℝ) : ℂ) := by rw [hmul]
      _ = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Complex.normSq_pos.mpr hzne).ne',
            Complex.ofReal_one]
  rw [hinv, mul_comm, re_ofReal_mul]
  simp only [star_def, conj_re]
  exact mul_pos (inv_pos.mpr (Complex.normSq_pos.mpr hzne)) hz

/-- **Two-Step Simple Laminate Effective Conductivity (`RationalFunction11.tex`, Section 2,
eq. `(0.9)` & Figure 2)**: for non-negative volume fractions `a_α ≥ 0` summing to `1` and layer
proportions `q_α ∈ [0, 1]`, the parallel effective conductivity `σ*_∥(σ₁, σ₂)` satisfies all three
two-phase effective conductivity axioms `(0.a)`–`(0.c)`. -/
theorem laminateParallelConductivity_isTwoPhaseEffectiveConductivity {ι : Type*} (s : Finset ι)
    (a q : ι → ℝ) (ha_nonneg : ∀ α ∈ s, 0 ≤ a α) (ha_sum : ∑ α ∈ s, a α = 1)
    (hq : ∀ α ∈ s, 0 ≤ q α ∧ q α ≤ 1) :
    IsTwoPhaseEffectiveConductivity (laminateParallelConductivity s a q) where
  homog α σ₁ σ₂ := by
    unfold laminateParallelConductivity simpleLaminatePerpConductivity
    by_cases hα : α = 0
    · simp [hα]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfrac : (q i : ℂ) / (α * σ₁) + (1 - (q i : ℂ)) / (α * σ₂) =
          α⁻¹ * ((q i : ℂ) / σ₁ + (1 - (q i : ℂ)) / σ₂) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [hfrac, mul_inv, inv_inv]
      ring
  herglotz {σ₁ σ₂} h₁ h₂ := by
    classical
    have h1 : 0 < (σ₁⁻¹).re := inv_re_pos_of_re_pos h₁
    have h2 : 0 < (σ₂⁻¹).re := inv_re_pos_of_re_pos h₂
    have hterm_pos : ∀ i ∈ s, 0 < (simpleLaminatePerpConductivity (q i) σ₁ σ₂).re := by
      intro i hi
      unfold simpleLaminatePerpConductivity
      refine inv_re_pos_of_re_pos ?_
      have hq_i := hq i hi
      have hsub : (1 - (q i : ℂ)) = ((1 - q i : ℝ) : ℂ) := by simp
      rw [hsub, add_re, div_eq_mul_inv, div_eq_mul_inv, re_ofReal_mul, re_ofReal_mul]
      rcases eq_or_lt_of_le hq_i.1 with hq0 | hqpos
      · rw [← hq0]
        simpa using h2
      · have hterm1 : 0 < q i * (σ₁⁻¹).re := mul_pos hqpos h1
        have hterm2 : 0 ≤ (1 - q i) * (σ₂⁻¹).re := mul_nonneg (by linarith [hq_i.2]) h2.le
        linarith
    have hexists : ∃ i₀ ∈ s, 0 < a i₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i ∈ s, a i = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (ha_nonneg i hi)
      linarith
    obtain ⟨i₀, hi₀, ha₀⟩ := hexists
    unfold laminateParallelConductivity
    rw [Complex.re_sum]
    simp only [re_ofReal_mul]
    rw [← Finset.add_sum_erase s
      (fun i => a i * (simpleLaminatePerpConductivity (q i) σ₁ σ₂).re) hi₀]
    have hpos₀ : 0 < a i₀ * (simpleLaminatePerpConductivity (q i₀) σ₁ σ₂).re :=
      mul_pos ha₀ (hterm_pos i₀ hi₀)
    have hrest : 0 ≤ ∑ i ∈ s.erase i₀, a i * (simpleLaminatePerpConductivity (q i) σ₁ σ₂).re :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (ha_nonneg i (Finset.mem_of_mem_erase hi))
          (hterm_pos i (Finset.mem_of_mem_erase hi)).le
    linarith
  norm_one := by
    unfold laminateParallelConductivity simpleLaminatePerpConductivity
    have hterm : ∀ i ∈ s, (a i : ℂ) * ((q i : ℂ) / 1 + (1 - (q i : ℂ)) / 1)⁻¹ = (a i : ℂ) := by
      intro i _
      have h1 : (q i : ℂ) / 1 + (1 - (q i : ℂ)) / 1 = 1 := by ring
      rw [h1, inv_one, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ha_sum, Complex.ofReal_one]

/-- Helper: the matrix inverse of a scalar multiple `z • 1` is `z⁻¹ • 1` for all `z : ℂ`. -/
private lemma matrix_smul_one_inv {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ) :
    (z • (1 : Matrix n n ℂ))⁻¹ = z⁻¹ • (1 : Matrix n n ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hz, one_smul]

/-- **Isotropic Specialization of Tartar's Hierarchical Laminate Formula (`RationalFunction11.tex`,
Section 2, lines 557–566)**: setting the direction matrix `M₁ = D⁻¹ I` and core tensor
`σ₁_eff = σ_core I` in Tartar's laminate formula `(0.7)` recovers the `D`-dimensional coated
sphere/disk effective conductivity `(0.1a)` (`coatedAssemblageConductivity D c₁ σ_core σ₂ • I`). -/
theorem tartarLaminateConductivity_isotropic_eq_coatedAssemblage
    {n : Type*} [Fintype n] [DecidableEq n] (D c₁ σ_core σ₂ : ℂ) (hD : D ≠ 0) :
    tartarLaminateConductivity c₁ σ₂ ((D⁻¹) • (1 : Matrix n n ℂ))
        (σ_core • (1 : Matrix n n ℂ)) =
      coatedAssemblageConductivity D c₁ σ_core σ₂ • (1 : Matrix n n ℂ) := by
  unfold tartarLaminateConductivity coatedAssemblageConductivity
  have hsub₁ : σ₂ • (1 : Matrix n n ℂ) - σ_core • 1 = (σ₂ - σ_core) • 1 :=
    (sub_smul σ₂ σ_core (1 : Matrix n n ℂ)).symm
  have hfrac : (1 - c₁) * D⁻¹ = (1 - c₁) / D := by field_simp [hD]
  have hM₁ : (1 - c₁) • (D⁻¹ • (1 : Matrix n n ℂ)) = ((1 - c₁) / D) • 1 := by
    rw [smul_smul, hfrac]
  have hmul₁ : (σ₂ • (1 : Matrix n n ℂ)) * ((σ₂ - σ_core)⁻¹ • 1) =
      (σ₂ / (σ₂ - σ_core)) • 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← div_eq_mul_inv]
  rw [hsub₁, matrix_smul_one_inv, hM₁, hmul₁, ← sub_smul, matrix_smul_one_inv, smul_smul,
    ← add_smul, ← div_eq_mul_inv]

/-- Recursive cleared-fraction multicoated sphere/disk effective conductivity `(0.3aa)` with
dimension `D` and volume fractions `cs : List ℝ`. -/
noncomputable def multicoatedRationalConductivity (D : ℝ) : List ℝ → ℂ → ℂ → ℂ
  | [], _, σ₂ => σ₂
  | c :: cs, σ₁, σ₂ =>
      coatedRationalConductivity (D : ℂ) (c : ℂ)
        (multicoatedRationalConductivity D cs σ₂ σ₁) σ₂

/-- **Multicoated Assemblage Axioms `(0.a)`–`(0.c)` (`RationalFunction11.tex`, Section 2,
eqs. `(0.1a)`–`(0.3aa)`)**: for `1 ≤ D` and volume fractions `c ∈ (0, 1)`, the recursive
cleared-fraction multicoated conductivity `multicoatedRationalConductivity D cs` satisfies
homogeneity `(0.a)`, the Herglotz property `(0.b)`, and normalization `(0.c)`. -/
theorem multicoatedRationalConductivity_isTwoPhaseEffectiveConductivity {D : ℝ} (hD : 1 ≤ D) :
    ∀ cs : List ℝ, (∀ c ∈ cs, 0 < c ∧ c < 1) →
      IsTwoPhaseEffectiveConductivity (multicoatedRationalConductivity D cs)
  | [], _ => ⟨fun _ _ _ => rfl, fun _ h₂ => h₂, rfl⟩
  | c :: cs, hcs =>
      let hc := hcs c List.mem_cons_self
      let htail := multicoatedRationalConductivity_isTwoPhaseEffectiveConductivity hD cs
        fun x hx => hcs x (List.mem_cons_of_mem c hx)
      (coatedRationalConductivity_isTwoPhaseEffectiveConductivity hD hc.1 hc.2).comp_left_swap
        htail

/-- **Doubly Coated Sphere/Disk Axioms `(0.a)`–`(0.c)` (`RationalFunction11.tex`, Section 2,
eq. `(0.3)`)**: two-stage specialization `cs = [c₁, c₂]` of `multicoatedRationalConductivity`. -/
theorem doublyCoatedRationalConductivity_isTwoPhaseEffectiveConductivity {D c₁ c₂ : ℝ}
    (hD : 1 ≤ D) (hc₁ : 0 < c₁ ∧ c₁ < 1) (hc₂ : 0 < c₂ ∧ c₂ < 1) :
    IsTwoPhaseEffectiveConductivity (multicoatedRationalConductivity D [c₁, c₂]) :=
  multicoatedRationalConductivity_isTwoPhaseEffectiveConductivity hD [c₁, c₂] fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

/-- Reduced single-variable properties `(0.e)` for
`f(z) = multicoatedRationalConductivity D cs z 1`. -/
theorem multicoatedRationalConductivity_reduced_props {D : ℝ} (hD : 1 ≤ D) (cs : List ℝ)
    (hcs : ∀ c ∈ cs, 0 < c ∧ c < 1) :
    (∀ {z : ℂ}, 0 < z.im → 0 ≤ (IsTwoPhaseEffectiveConductivity.reduced
        (multicoatedRationalConductivity D cs) z).im) ∧
      IsTwoPhaseEffectiveConductivity.reduced (multicoatedRationalConductivity D cs) 1 = 1 ∧
      (∀ {z : ℂ}, z.im = 0 → 0 < z.re →
        (IsTwoPhaseEffectiveConductivity.reduced
          (multicoatedRationalConductivity D cs) z).im = 0 ∧
        0 < (IsTwoPhaseEffectiveConductivity.reduced
          (multicoatedRationalConductivity D cs) z).re) :=
  let h := multicoatedRationalConductivity_isTwoPhaseEffectiveConductivity hD cs hcs
  ⟨fun hz => h.reduced_props.1 hz, h.reduced_props.2.1,
    fun hz₁ hz₂ => h.reduced_props_complex hz₁ hz₂⟩

private lemma coatedRational_im_pos_left {D c : ℝ} (hD : 1 ≤ D) (hc₀ : 0 < c)
    (hc₁ : c < 1) {u : ℂ} (hu : 0 < u.im) :
    0 < (coatedRationalConductivity (D : ℂ) (c : ℂ) u 1).im := by
  let num : ℂ := ((1 + (D - 1) * c : ℝ) : ℂ) * u + (((D - 1) * (1 - c) : ℝ) : ℂ)
  let den : ℂ := ((1 - c : ℝ) : ℂ) * u + ((D - 1 + c : ℝ) : ℂ)
  have hden : 0 < den.im := by simp only [den, add_im, im_ofReal_mul, ofReal_im]; nlinarith
  have heq : coatedRationalConductivity (D : ℂ) (c : ℂ) u 1 = num / den := by
    simp only [coatedRationalConductivity, num, den]; push_cast; ring
  rw [heq, Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr fun h => lt_irrefl 0 (h ▸ hden))
  have hnum : num.im * den.re - num.re * den.im = D ^ 2 * c * u.im := by
    simp only [num, den, add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im]; ring
  rw [hnum]; positivity

private lemma coatedRational_im_pos_right {D c : ℝ} (hD : 1 ≤ D) (hc₀ : 0 < c)
    (hc₁ : c < 1) {v : ℂ} (hv : 0 < v.im) :
    0 < (coatedRationalConductivity (D : ℂ) (c : ℂ) 1 v).im := by
  let num : ℂ := v * (((1 + (D - 1) * c : ℝ) : ℂ) + (((D - 1) * (1 - c) : ℝ) : ℂ) * v)
  let den : ℂ := ((1 - c : ℝ) : ℂ) + ((D - 1 + c : ℝ) : ℂ) * v
  have hden : 0 < den.im := by simp only [den, add_im, im_ofReal_mul, ofReal_im]; nlinarith
  have heq : coatedRationalConductivity (D : ℂ) (c : ℂ) 1 v = num / den := by
    simp only [coatedRationalConductivity, num, den]; push_cast; ring
  rw [heq, Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr fun h => lt_irrefl 0 (h ▸ hden))
  have hmul : (D - 1 + c) * (num.im * den.re - num.re * den.im) =
      v.im * ((D - 1) * (1 - c) * ((D - 1 + c) * v.re + (1 - c)) ^ 2 +
        (D - 1) * (1 - c) * ((D - 1 + c) * v.im) ^ 2 + D ^ 2 * c * (1 - c)) := by
    simp only [num, den, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]; ring
  have hD1 : 0 ≤ D - 1 := by linarith
  have hc' : 0 < 1 - c := by linarith
  have hpos : 0 < (D - 1) * (1 - c) * ((D - 1 + c) * v.re + (1 - c)) ^ 2 +
      (D - 1) * (1 - c) * ((D - 1 + c) * v.im) ^ 2 + D ^ 2 * c * (1 - c) := by positivity
  exact (mul_pos_iff_of_pos_left (by linarith : 0 < D - 1 + c)).mp (hmul ▸ mul_pos hv hpos)

private lemma multicoatedRational_im_pos {D : ℝ} (hD : 1 ≤ D) :
    ∀ (cs : List ℝ), (∀ c ∈ cs, 0 < c ∧ c < 1) → ∀ {z : ℂ}, 0 < z.im →
      0 < (multicoatedRationalConductivity D cs 1 z).im ∧
        (cs ≠ [] → 0 < (multicoatedRationalConductivity D cs z 1).im)
  | [], _, _, hz => ⟨hz, fun h => False.elim (h rfl)⟩
  | c :: cs, hcs, z, hz => by
      have hc := hcs c List.mem_cons_self
      have ih := multicoatedRational_im_pos hD cs (fun x hx => hcs x (List.mem_cons_of_mem c hx)) hz
      refine ⟨?_, fun _ => coatedRational_im_pos_left hD hc.1 hc.2 ih.1⟩
      cases cs with
      | nil => exact coatedRational_im_pos_right hD hc.1 hc.2 hz
      | cons c₂ cs₂ => exact (coatedRationalConductivity_isTwoPhaseEffectiveConductivity
          hD hc.1 hc.2).im_pos_of_im_pos (ih.2 (List.cons_ne_nil c₂ cs₂)) hz

private lemma multicoatedRational_star (D : ℝ) :
    ∀ (cs : List ℝ) (σ₁ σ₂ : ℂ),
      star (multicoatedRationalConductivity D cs σ₁ σ₂) =
        multicoatedRationalConductivity D cs (star σ₁) (star σ₂)
  | [], _, _ => rfl
  | c :: cs, σ₁, σ₂ => by
      simp only [multicoatedRationalConductivity, coatedRationalConductivity, map_div₀, map_mul,
        map_add, map_sub, map_one, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, multicoatedRational_star D cs σ₂ σ₁]

private lemma multicoatedRational_ne_self {D : ℝ} (hD : 1 ≤ D) (cs : List ℝ)
    (hcs : ∀ c ∈ cs, 0 < c ∧ c < 1) {z : ℂ} (hz : 0 < z.im) :
    multicoatedRationalConductivity D cs z 1 ≠ z := by
  intro heq
  have hz0 : z ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hz)
  have hst_inv : 0 < (star z⁻¹).im := by
    rw [Complex.star_def, Complex.conj_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have him_pos := (multicoatedRational_im_pos hD cs hcs hst_inv).1
  have hhom := (multicoatedRationalConductivity_isTwoPhaseEffectiveConductivity hD cs hcs).homog
    z 1 z⁻¹
  rw [mul_one, mul_inv_cancel₀ hz0, heq] at hhom
  have h1 := mul_left_cancel₀ hz0 (hhom.symm.trans (mul_one z).symm)
  have hst : multicoatedRationalConductivity D cs 1 (star z⁻¹) = 1 := by
    have h := multicoatedRational_star D cs 1 z⁻¹
    rw [star_one, h1, star_one] at h; exact h.symm
  rw [hst, one_im] at him_pos; exact lt_irrefl 0 him_pos

private lemma coatedAssemblage_eq_rational_im {D c : ℝ} (hD : 1 ≤ D)
    (hc₀ : 0 < c) (hc₁ : c < 1) {u v : ℂ} (hu : 0 ≤ u.im) (hv : 0 ≤ v.im)
    (huv : 0 < u.im ∨ 0 < v.im) (hne : u ≠ v) :
    coatedAssemblageConductivity (D : ℂ) (c : ℂ) u v =
      coatedRationalConductivity (D : ℂ) (c : ℂ) u v := by
  have hden_im : 0 < (((1 - c : ℝ) : ℂ) * u + ((D - 1 + c : ℝ) : ℂ) * v).im := by
    rw [add_im, im_ofReal_mul, im_ofReal_mul]; rcases huv with h | h <;> nlinarith
  refine coatedAssemblageConductivity_eq_div (Complex.ofReal_ne_zero.mpr (by linarith))
    (sub_ne_zero.mpr hne.symm) fun h0 => ?_
  have hzero : (((1 - c : ℝ) : ℂ) * u + ((D - 1 + c : ℝ) : ℂ) * v).im = 0 := by
    have heq : ((1 - c : ℝ) : ℂ) * u + ((D - 1 + c : ℝ) : ℂ) * v = 0 := by
      push_cast; linear_combination -h0
    rw [heq, zero_im]
  linarith

private lemma multicoatedCF_and_tail_eq {D : ℝ} (hD : 1 ≤ D) :
    ∀ (cs : List ℝ), (∀ c ∈ cs, 0 < c ∧ c < 1) → ∀ {z : ℂ}, 0 < z.im →
      multicoatedContinuedFraction (D : ℂ) (cs.map Complex.ofReal) z =
          multicoatedRationalConductivity D cs z 1 ∧
        z + multicoatedContinuedFraction.multicoatedTail (D : ℂ) (cs.map Complex.ofReal) z =
          multicoatedRationalConductivity D cs 1 z
  | [], _, z, _ => ⟨rfl, by simp [multicoatedContinuedFraction.multicoatedTail,
      multicoatedRationalConductivity]⟩
  | [c], hcs, z, hz => by
      have hc := hcs c List.mem_cons_self
      have hne : (1 : ℂ) ≠ z := fun h => lt_irrefl 0 (h ▸ hz)
      have h1 : 1 + (c : ℂ) / ((1 - (c : ℂ)) / (D : ℂ) - 1 / (1 - z)) =
          coatedRationalConductivity (D : ℂ) (c : ℂ) z 1 := by
        simpa only [coatedAssemblageConductivity, mul_one] using
          coatedAssemblage_eq_rational_im hD hc.1 hc.2 hz.le (by simp) (Or.inl hz) hne.symm
      exact ⟨by simpa [multicoatedContinuedFraction, multicoatedContinuedFraction.multicoatedTail,
        multicoatedRationalConductivity] using h1,
        coatedAssemblage_eq_rational_im hD hc.1 hc.2 (by simp) hz.le (Or.inr hz) hne⟩
  | c₂ :: c₃ :: cs', hcs, z, hz => by
      have hc₂ := hcs c₂ List.mem_cons_self
      have hcs₃ : ∀ x ∈ c₃ :: cs', 0 < x ∧ x < 1 := fun x hx => hcs x (List.mem_cons_of_mem c₂ hx)
      have ih₃ := multicoatedCF_and_tail_eq hD (c₃ :: cs') hcs₃ hz
      have hu_im := (multicoatedRational_im_pos hD (c₃ :: cs') hcs₃ hz).1
      have hw_im := (multicoatedRational_im_pos hD (c₃ :: cs') hcs₃ hz).2 (List.cons_ne_nil _ _)
      have hu_ne : multicoatedRationalConductivity D (c₃ :: cs') 1 z ≠ 1 :=
        fun h => lt_irrefl 0 (h ▸ hu_im)
      refine ⟨?_, ?_⟩
      · have hsub : 1 - z - multicoatedContinuedFraction.multicoatedTail (D : ℂ)
            ((c₃ :: cs').map Complex.ofReal) z =
            1 - multicoatedRationalConductivity D (c₃ :: cs') 1 z := by rw [← ih₃.2]; ring
        change 1 + (c₂ : ℂ) / ((1 - (c₂ : ℂ)) / (D : ℂ) - 1 / (1 - z -
            multicoatedContinuedFraction.multicoatedTail (D : ℂ)
              ((c₃ :: cs').map Complex.ofReal) z)) =
          coatedRationalConductivity (D : ℂ) (c₂ : ℂ)
            (multicoatedRationalConductivity D (c₃ :: cs') 1 z) 1
        rw [hsub]
        have hcoated := coatedAssemblage_eq_rational_im hD hc₂.1 hc₂.2 hu_im.le
          (le_of_eq one_im) (Or.inl hu_im) hu_ne
        simpa only [coatedAssemblageConductivity, mul_one] using hcoated
      · have hsub : z - 1 - (c₃ : ℂ) / ((1 - (c₃ : ℂ)) / (D : ℂ) - 1 / (1 - z -
            multicoatedContinuedFraction.multicoatedTail (D : ℂ) (cs'.map Complex.ofReal) z)) =
            z - multicoatedRationalConductivity D (c₃ :: cs') z 1 := by
          rw [← ih₃.1]; simp only [List.map_cons, multicoatedContinuedFraction]; ring
        change z + (c₂ : ℂ) * z / ((1 - (c₂ : ℂ)) / (D : ℂ) - z / (z - 1 - (c₃ : ℂ) /
            ((1 - (c₃ : ℂ)) / (D : ℂ) - 1 / (1 - z -
              multicoatedContinuedFraction.multicoatedTail (D : ℂ) (cs'.map Complex.ofReal) z)))) =
          coatedRationalConductivity (D : ℂ) (c₂ : ℂ)
            (multicoatedRationalConductivity D (c₃ :: cs') z 1) z
        rw [hsub]
        exact coatedAssemblage_eq_rational_im hD hc₂.1 hc₂.2 hw_im.le hz.le (Or.inl hw_im)
          (multicoatedRational_ne_self hD (c₃ :: cs') hcs₃ hz)

/-- **Multicoated Continued Fraction Equivalence (`RationalFunction11.tex`, Section 2,
eq. `(0.3aa)`)**: on `Im z > 0`, for `1 ≤ D` and `c ∈ (0, 1)`, the multicoated continued
fraction `(0.3aa)` coincides with `multicoatedRationalConductivity D cs z 1`. -/
theorem multicoatedContinuedFraction_eq_multicoatedRationalConductivity {D : ℝ} (hD : 1 ≤ D)
    (cs : List ℝ) (hcs : ∀ c ∈ cs, 0 < c ∧ c < 1) {z : ℂ} (hz : 0 < z.im) :
    multicoatedContinuedFraction (D : ℂ) (cs.map Complex.ofReal) z =
      multicoatedRationalConductivity D cs z 1 :=
  (multicoatedCF_and_tail_eq hD cs hcs hz).1

/-- **Keller's Phase-Interchange Witness (`RationalFunction11.tex`, eq. `(0.4)`)**: for any
`0 < c₁ < 1`, the 2D coated disk rational effective conductivity `coatedRationalConductivity 2 c₁`
satisfies `SatisfiesKellerRelation` on the entire open right half-plane `Re σ₁ > 0, Re σ₂ > 0`. -/
theorem coatedRationalConductivity_two_satisfiesKeller {c₁ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁_lt : c₁ < 1) :
    SatisfiesKellerRelation (coatedRationalConductivity 2 (c₁ : ℂ)) := by
  intro σ₁ σ₂ h₁ h₂
  have hden₁_re : 0 < ((1 - (c₁ : ℂ)) * σ₁ + (1 + (c₁ : ℂ)) * σ₂).re := by
    rw [show (1 : ℂ) - (c₁ : ℂ) = ((1 - c₁ : ℝ) : ℂ) by simp,
      show (1 : ℂ) + (c₁ : ℂ) = ((1 + c₁ : ℝ) : ℂ) by simp,
      add_re, re_ofReal_mul, re_ofReal_mul]
    nlinarith
  have hden₂_re : 0 < ((1 - (c₁ : ℂ)) * σ₂ + (1 + (c₁ : ℂ)) * σ₁).re := by
    rw [show (1 : ℂ) - (c₁ : ℂ) = ((1 - c₁ : ℝ) : ℂ) by simp,
      show (1 : ℂ) + (c₁ : ℂ) = ((1 + c₁ : ℝ) : ℂ) by simp,
      add_re, re_ofReal_mul, re_ofReal_mul]
    nlinarith
  have hden₁ : (1 - (c₁ : ℂ)) * σ₁ + ((2 : ℂ) - 1 + (c₁ : ℂ)) * σ₂ ≠ 0 := by
    intro h0
    have h0' : ((1 - (c₁ : ℂ)) * σ₁ + (1 + (c₁ : ℂ)) * σ₂).re = 0 := by
      rw [show (1 - (c₁ : ℂ)) * σ₁ + (1 + (c₁ : ℂ)) * σ₂ =
        (1 - (c₁ : ℂ)) * σ₁ + ((2 : ℂ) - 1 + (c₁ : ℂ)) * σ₂ by ring, h0, zero_re]
    linarith
  have hden₂ : (1 - (c₁ : ℂ)) * σ₂ + ((2 : ℂ) - 1 + (c₁ : ℂ)) * σ₁ ≠ 0 := by
    intro h0
    have h0' : ((1 - (c₁ : ℂ)) * σ₂ + (1 + (c₁ : ℂ)) * σ₁).re = 0 := by
      rw [show (1 - (c₁ : ℂ)) * σ₂ + (1 + (c₁ : ℂ)) * σ₁ =
        (1 - (c₁ : ℂ)) * σ₂ + ((2 : ℂ) - 1 + (c₁ : ℂ)) * σ₁ by ring, h0, zero_re]
    linarith
  unfold coatedRationalConductivity
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hden₁ hden₂)]
  ring

/-- **Mendelson's Phase-Interchange Witness (`RationalFunction11.tex`, eq. `(0.5)`)**: for any
`0 < c₁ < 1`, the isotropic 2D coated disk tensor `coatedRationalConductivity 2 c₁ σ₁ σ₂ • I`
satisfies `SatisfiesMendelsonRelation`. -/
theorem coatedRationalConductivity_two_satisfiesMendelson {c₁ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁_lt : c₁ < 1) :
    SatisfiesMendelsonRelation
      (fun σ₁ σ₂ => coatedRationalConductivity 2 (c₁ : ℂ) σ₁ σ₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  (satisfiesMendelsonRelation_smul_one_iff _).mpr
    (coatedRationalConductivity_two_satisfiesKeller hc₁_pos hc₁_lt)

/-- **Non-Trivial Two-Step Simple-Laminate Keller Witness (`RationalFunction11.tex`, eqs.
`(0.9)`–`(0.10)`, Figure 2)**: the two-step simple laminate with weights `a = ![1/3, 2/3]` and
proportions `q = ![0, 3/4]` realizes `coatedRationalConductivity 2 (1/2)`, satisfies
`SatisfiesKellerRelation`, and satisfies `σ*_⊥(σ₁, σ₂) = σ*_∥(σ₁, σ₂)` on `Re σ₁ > 0, Re σ₂ > 0`. -/
theorem laminate_twoStep_satisfiesKeller_witness :
    let a : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let q : Fin 2 → ℝ := ![0, 3 / 4]
    (∀ α, 0 ≤ a α) ∧ (∑ α, a α = 1) ∧ (∀ α, 0 ≤ q α ∧ q α ≤ 1) ∧
    SatisfiesKellerRelation (laminateParallelConductivity Finset.univ a q) ∧
    (∀ {σ₁ σ₂ : ℂ}, 0 < σ₁.re → 0 < σ₂.re →
      laminatePerpConductivity Finset.univ a q σ₁ σ₂ =
        laminateParallelConductivity Finset.univ a q σ₁ σ₂) := by
  intro a q
  have ha_nn : ∀ α, 0 ≤ a α := fun α => by fin_cases α <;> norm_num [a]
  have ha_sum : ∑ α, a α = 1 := by simp [a, Fin.sum_univ_two]; norm_num
  have hq_mem : ∀ α, 0 ≤ q α ∧ q α ≤ 1 := fun α => by fin_cases α <;> norm_num [q]
  have heq_coated : ∀ {σ₁ σ₂ : ℂ}, 0 < σ₁.re → 0 < σ₂.re →
      laminateParallelConductivity Finset.univ a q σ₁ σ₂ =
        coatedRationalConductivity 2 ((1 / 2 : ℝ) : ℂ) σ₁ σ₂ := by
    intro σ₁ σ₂ h₁ h₂
    have hσ₁ : σ₁ ≠ 0 := fun h0 => by simp [h0] at h₁
    have hσ₂ : σ₂ ≠ 0 := fun h0 => by simp [h0] at h₂
    have hden_re : 0 < (3 * σ₂ + σ₁).re := by simp; linarith
    have hden : 3 * σ₂ + σ₁ ≠ 0 := fun h0 => by rw [h0, zero_re] at hden_re; linarith
    have hden_c : (1 - (1 / 2 : ℂ)) * σ₁ + ((2 : ℂ) - 1 + (1 / 2 : ℂ)) * σ₂ ≠ 0 := by
      intro h0
      apply hden
      linear_combination 2 * h0
    have hinv_sum : ((3 / 4 : ℂ) / σ₁ + (1 - (3 / 4 : ℂ)) / σ₂) =
        (3 * σ₂ + σ₁) / (4 * σ₁ * σ₂) := by
      field_simp [hσ₁, hσ₂]; ring
    unfold laminateParallelConductivity simpleLaminatePerpConductivity coatedRationalConductivity
    rw [Fin.sum_univ_two]
    simp only [a, q, Matrix.cons_val_zero, Matrix.cons_val_one,
      ofReal_zero, zero_div, sub_zero, zero_add, ofReal_div, ofReal_ofNat, ofReal_one]
    rw [hinv_sum, inv_div, inv_div, div_one]
    refine (eq_div_iff hden_c).mpr ?_
    refine mul_right_cancel₀ hden ?_
    have h4 : 4 * σ₁ * σ₂ / (3 * σ₂ + σ₁) * (3 * σ₂ + σ₁) = 4 * σ₁ * σ₂ := div_mul_cancel₀ _ hden
    linear_combination (2 / 3 : ℂ) * ((1 - 1 / 2 : ℂ) * σ₁ + (2 - 1 + 1 / 2 : ℂ) * σ₂) * h4
  have hK : SatisfiesKellerRelation (laminateParallelConductivity Finset.univ a q) := by
    intro σ₁ σ₂ h₁ h₂
    rw [heq_coated h₁ h₂, heq_coated h₂ h₁]
    exact coatedRationalConductivity_two_satisfiesKeller (by norm_num) (by norm_num) h₁ h₂
  have hperp : ∀ {σ₁ σ₂ : ℂ}, 0 < σ₁.re → 0 < σ₂.re →
      laminatePerpConductivity Finset.univ a q σ₁ σ₂ =
        laminateParallelConductivity Finset.univ a q σ₁ σ₂ := by
    intro σ₁ σ₂ h₁ h₂
    have h_eff := laminateParallelConductivity_isTwoPhaseEffectiveConductivity Finset.univ a q
      (fun α _ => ha_nn α) ha_sum (fun α _ => hq_mem α)
    have hne : laminateParallelConductivity Finset.univ a q σ₂ σ₁ ≠ 0 := by
      intro h0
      have hpos := h_eff.herglotz h₂ h₁
      rw [h0, zero_re] at hpos
      exact lt_irrefl 0 hpos
    exact laminatePerpConductivity_eq_parallel_of_keller Finset.univ a q hK h₁ h₂ hne
  exact ⟨ha_nn, ha_sum, hq_mem, hK, hperp⟩

end Papers.arxiv_2206_02926

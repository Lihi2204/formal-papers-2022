module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimComplex.Interpolation
public import Papers.arxiv_2212_07110.Spectrum

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Sobolev Tools and Imaginary-Axis Resolvent System (`arXiv:2212.07110v1`, §2.3 & §5)

Under standard Lean axioms, this module formalizes the one-dimensional Sobolev interpolation and
Gagliardo–Nirenberg tools from §2.3 (Lemmas 2.1 and 2.2) together with the unique solution
`z = (i λ - 𝒜)⁻¹ ẑ ∈ 𝒟(𝒜)` of the imaginary-axis resolvent equation `i λ z - 𝒜 z = ẑ`, its
dissipation estimate `\eqref{DISS}`, and its componentwise PDE system `\eqref{R1s}`–`\eqref{R4s}`
from the opening of §5.

## Main declarations

* `Papers.arxiv_2212_07110.interpolation_hkOpen1D`,
  `Papers.arxiv_2212_07110.interpolation_hkOpen1D_interval`: Lemma 2.1.
* `Papers.arxiv_2212_07110.gagliardo_nirenberg_hkOpen1D`,
  `Papers.arxiv_2212_07110.gagliardo_nirenberg_hkRepL`: Lemma 2.2.
* `Papers.arxiv_2212_07110.beamResolventSol`,
  `Papers.arxiv_2212_07110.beamResolventSol_eq`,
  `Papers.arxiv_2212_07110.beamResolventSol_unique`: unique solution of `i λ z - 𝒜 z = ẑ`.
* `Papers.arxiv_2212_07110.norm_sq_wVel_deriv_beamResolventSol_eq_re_inner`,
  `Papers.arxiv_2212_07110.norm_sq_wVel_deriv_beamResolventSol_le`: dissipation identity and
  bound `\eqref{DISS}`.
* `Papers.arxiv_2212_07110.beamResolventSol_R1s`,
  `Papers.arxiv_2212_07110.beamResolventSol_R2s`,
  `Papers.arxiv_2212_07110.beamResolventSol_R3s`,
  `Papers.arxiv_2212_07110.beamResolventSol_R4s`: componentwise resolvent equations
  `\eqref{R1s}`–`\eqref{R4s}`.

## Source correspondence

* `main.tex` (`arXiv:2212.07110v1`):
  * §2.3 Lemma 2.1 (`\label{interpol}`, L304–312): `interpolation_hkOpen1D`,
    `interpolation_hkOpen1D_interval`.
  * §2.3 Lemma 2.2 (`\label{gagl}`, L314–321): `gagliardo_nirenberg_hkOpen1D`,
    `gagliardo_nirenberg_hkRepL`.
  * §5 opening (`i\lambda \z - \A \z = \hat\z`, `\eqref{DISS}`, `\eqref{R1s}`–`\eqref{R4s}`,
    L655–683): `beamResolventSol`, `norm_sq_wVel_deriv_beamResolventSol_eq_re_inner`,
    `norm_sq_wVel_deriv_beamResolventSol_le`, `beamResolventSol_R1s`..`beamResolventSol_R4s`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Section 2.3 Functional Inequalities (Lemmas 2.1 & 2.2) -/

/-- **Lemma 2.1 (Sobolev interpolation on arbitrary intervals)**:
for every interval `I ⊆ ℝ` (`I.OrdConnected`) and integers `0 ≤ j < k < m`, there exists a constant
`c > 0` such that `‖f‖_{H^k(I)} ≤ c * ‖f‖_{H^j(I)}^{1 - θ} * ‖f‖_{H^m(I)}^θ` for all
`f ∈ H^m(interior I; ℂ)`, where `θ = (k - j) / (m - j)`. -/
theorem interpolation_hkOpen1D {I : Set ℝ} (hI : I.OrdConnected) {j k m : ℕ}
    (hjk : j < k) (hkm : k < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (interiorOpens I) m,
      ‖hkLowerOrderLeL (interiorOpens I) k m hkm.le f‖ ≤
        c * ‖hkLowerOrderLeL (interiorOpens I) j m (hjk.trans hkm).le f‖ ^
            (1 - ((k - j : ℝ) / (m - j : ℝ))) *
          ‖f‖ ^ ((k - j : ℝ) / (m - j : ℝ)) :=
  exists_norm_hkLowerOrderLeL_le_interpolation hI hjk hkm

/-- Bounded open-interval specialization `(a, b)` of Lemma 2.1. -/
theorem interpolation_hkOpen1D_interval {a b : ℝ} (hab : a < b) {j k m : ℕ}
    (hjk : j < k) (hkm : k < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (intervalOpens a b) m,
      ‖hkLowerOrderLeL (intervalOpens a b) k m hkm.le f‖ ≤
        c * ‖hkLowerOrderLeL (intervalOpens a b) j m (hjk.trans hkm).le f‖ ^
            (1 - ((k - j : ℝ) / (m - j : ℝ))) *
          ‖f‖ ^ ((k - j : ℝ) / (m - j : ℝ)) :=
  exists_norm_hkLowerOrderLeL_le_interpolation_interval hab hjk hkm

/-- **Lemma 2.2 (1D Gagliardo–Nirenberg inequality on bounded intervals)**:
for every bounded interval `I ⊆ ℝ` (`I.OrdConnected` and `Bornology.IsBounded I`), there exists a
constant `c > 0` such that every `f ∈ H¹(interior I; ℂ)` belongs to `L^∞(interior I; ℂ)` and
satisfies `‖f‖_{L^∞(I)} ≤ c * ‖f‖_{L²(I)}^{1/2} * ‖f‖_{H¹(I)}^{1/2}`. -/
theorem gagliardo_nirenberg_hkOpen1D {I : Set ℝ} (hI : I.OrdConnected)
    (hbdd : Bornology.IsBounded I) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (interiorOpens I) 1,
      MemLp (hkValueL (interiorOpens I) 1 f) ⊤
          ((volume : Measure ℝ).restrict (interiorOpens I)) ∧
        (eLpNorm (hkValueL (interiorOpens I) 1 f) ⊤
            ((volume : Measure ℝ).restrict (interiorOpens I))).toReal ≤
          c * ‖hkValueL (interiorOpens I) 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) :=
  exists_eLpNorm_top_le_gagliardo hI hbdd

/-- Continuous-representative form of Lemma 2.2 on `(a, b)` (`a < b`). -/
theorem gagliardo_nirenberg_hkRepL {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : HkOpen1D (intervalOpens a b) 1,
      ‖hkRepL hab le_rfl f‖ ≤
        c * ‖hkValueL (intervalOpens a b) 1 f‖ ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) :=
  ⟨hkGagliardoConst a b, hkGagliardoConst_pos hab, norm_hkRepL_le_gagliardo hab⟩

/-! ### 2. Imaginary-Axis Resolvent Solution and Component System -/

section ResolventSystem

variable {ℓ₀ ℓ : ℝ}

/-- Unique solution `z = (i λ - 𝒜)⁻¹ ẑ ∈ 𝒟(𝒜)` of the imaginary-axis resolvent equation
`i λ z - 𝒜 z = ẑ` for `λ ∈ ℝ` and `ẑ ∈ ℋ`. -/
def beamResolventSol (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain :=
  ⟨(beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent (Complex.I * (lam : ℂ)) zHat,
    LinearPMap.resolvent_mem_domain (imag_mul_mem_resolventSet_beamOperator hℓ₀ hℓ lam) zHat⟩

@[simp, grind =]
theorem beamResolventSol_coe (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) =
      (beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent (Complex.I * (lam : ℂ)) zHat := by
  rfl

/-- Right-inverse identity `i λ z - 𝒜 z = ẑ` for `z = beamResolventSol hℓ₀ hℓ lam zHat`. -/
theorem beamResolventSol_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (Complex.I * (lam : ℂ)) • (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) -
        beamOperator ℓ₀ ℓ hℓ₀ hℓ (beamResolventSol hℓ₀ hℓ lam zHat) = zHat :=
  LinearPMap.smul_sub_apply_resolvent (imag_mul_mem_resolventSet_beamOperator hℓ₀ hℓ lam) zHat

/-- Uniqueness of the solution `z ∈ 𝒟(𝒜)` to `i λ z - 𝒜 z = ẑ`. -/
theorem beamResolventSol_unique (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (z : (beamOperator ℓ₀ ℓ hℓ₀ hℓ).domain)
    (hz : (Complex.I * (lam : ℂ)) • (z : BeamState ℓ₀ ℓ hℓ₀ hℓ) -
        beamOperator ℓ₀ ℓ hℓ₀ hℓ z = zHat) :
    z = beamResolventSol hℓ₀ hℓ lam zHat := by
  apply Subtype.ext
  rw [beamResolventSol_coe, ← hz]
  exact (LinearPMap.resolvent_smul_sub_apply
    (imag_mul_mem_resolventSet_beamOperator hℓ₀ hℓ lam) z).symm

/-- Exact dissipation identity along the imaginary axis (L664–666):
`‖W_x‖²_{L²(ℓ₀, ℓ)} = Re ⟪ẑ, z⟫_ℋ = Re ⟪z, ẑ⟫_ℋ`. -/
theorem norm_sq_wVel_deriv_beamResolventSol_eq_re_inner (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega)
        (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)).val‖ ^ 2 =
      (⟪zHat, (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ).re := by
  set z := beamResolventSol hℓ₀ hℓ lam zHat
  have hres := beamResolventSol_eq hℓ₀ hℓ lam zHat
  have hinner : ⟪zHat, (z : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ =
      ⟪(Complex.I * (lam : ℂ)) • (z : BeamState ℓ₀ ℓ hℓ₀ hℓ), (z : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ -
        ⟪beamOperator ℓ₀ ℓ hℓ₀ hℓ z, (z : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ := by
    rw [← hres, inner_sub_left]
  have himag :
      (⟪(Complex.I * (lam : ℂ)) • (z : BeamState ℓ₀ ℓ hℓ₀ hℓ),
        (z : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ).re = 0 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp [sq]
  have hdiss := re_inner_beamOperator_self z
  have hre := congrArg Complex.re hinner
  rw [Complex.sub_re, himag, hdiss, zero_sub, neg_neg] at hre
  exact hre.symm

/-- **Dissipation inequality `\eqref{DISS}`** (L670–672):
`‖W_x‖²_{L²(ℓ₀, ℓ)} ≤ ‖z‖_ℋ * ‖ẑ‖_ℋ` for `z = (i λ - 𝒜)⁻¹ ẑ`. -/
theorem norm_sq_wVel_deriv_beamResolventSol_le (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ‖hkIterDerivL (intervalOpens ℓ₀ ℓ) 1 2 (by omega)
        (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)).val‖ ^ 2 ≤
      ‖(beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ * ‖zHat‖ := by
  rw [norm_sq_wVel_deriv_beamResolventSol_eq_re_inner]
  calc
    (⟪zHat, (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ).re
      ≤ ‖⟪zHat, (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)⟫_ℂ‖ :=
        Complex.re_le_norm _
    _ ≤ ‖zHat‖ * ‖(beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ :=
        norm_inner_le_norm _ _
    _ = ‖(beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ * ‖zHat‖ :=
        mul_comm _ _

/-- **Component equation `\eqref{R1s}`** in `H²_l(0, ℓ₀)`: `i λ v - V = v̂`. -/
theorem beamResolventSol_R1s (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (Complex.I * (lam : ℂ)) • (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).v -
        domainV2 (beamResolventSol hℓ₀ hℓ lam zHat) = zHat.v := by
  have h := congrArg BeamState.v (beamResolventSol_eq hℓ₀ hℓ lam zHat)
  simpa only [BeamState.sub_v, BeamState.smul_v, beamOperator_v] using h

/-- **Component equation `\eqref{R2s}`** in `L²(0, ℓ₀)`: `i λ V + v_{xxxx} = V̂`. -/
theorem beamResolventSol_R2s (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (Complex.I * (lam : ℂ)) • (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel +
        hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) = zHat.vVel := by
  have h := congrArg BeamState.vVel (beamResolventSol_eq hℓ₀ hℓ lam zHat)
  rw [BeamState.sub_vVel, BeamState.smul_vVel, beamOperator_vVel, sub_neg_eq_add] at h
  exact h

/-- **Component equation `\eqref{R3s}`** in `H²_r(ℓ₀, ℓ)`: `i λ w - W = ŵ`. -/
theorem beamResolventSol_R3s (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (Complex.I * (lam : ℂ)) • (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).w -
        domainW2 (beamResolventSol hℓ₀ hℓ lam zHat) = zHat.w := by
  have h := congrArg BeamState.w (beamResolventSol_eq hℓ₀ hℓ lam zHat)
  simpa only [BeamState.sub_w, BeamState.smul_w, beamOperator_w] using h

/-- **Component equation `\eqref{R4s}`** in `L²(ℓ₀, ℓ)`: `i λ W + w_{xxxx} - W_{xx} = Ŵ`. -/
theorem beamResolventSol_R4s (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (Complex.I * (lam : ℂ)) • (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel +
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl
          (domainW4 (beamResolventSol hℓ₀ hℓ lam zHat)) -
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl
          (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)).val = zHat.wVel := by
  have h := congrArg BeamState.wVel (beamResolventSol_eq hℓ₀ hℓ lam zHat)
  rw [BeamState.sub_wVel, BeamState.smul_wVel, beamOperator_wVel] at h
  calc
    (Complex.I * (lam : ℂ)) • (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel +
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl
          (domainW4 (beamResolventSol hℓ₀ hℓ lam zHat)) -
        hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl
          (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)).val
      = (Complex.I * (lam : ℂ)) • (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).wVel -
          (-hkIterDerivL (intervalOpens ℓ₀ ℓ) 4 4 le_rfl
              (domainW4 (beamResolventSol hℓ₀ hℓ lam zHat)) +
            hkIterDerivL (intervalOpens ℓ₀ ℓ) 2 2 le_rfl
              (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)).val) := by abel
    _ = zHat.wVel := h

/-- Derivative-order `r ≤ 2` consequence of `\eqref{R1s}` in `L²(0, ℓ₀)`. -/
theorem beamResolventSol_R1s_deriv (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (r : ℕ) (hr : r ≤ 2) :
    (Complex.I * (lam : ℂ)) •
        hkIterDerivL (intervalOpens 0 ℓ₀) r 2 hr
          (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val -
      hkIterDerivL (intervalOpens 0 ℓ₀) r 2 hr
        (domainV2 (beamResolventSol hℓ₀ hℓ lam zHat)).val =
      hkIterDerivL (intervalOpens 0 ℓ₀) r 2 hr zHat.v.val := by
  have h := congrArg (fun u : H2Left ℓ₀ hℓ₀ ↦
    hkIterDerivL (intervalOpens 0 ℓ₀) r 2 hr u.val) (beamResolventSol_R1s hℓ₀ hℓ lam zHat)
  simpa only [H2Left.sub_val, H2Left.smul_val, map_sub, map_smul] using h

/-- Derivative-order `r ≤ 2` consequence of `\eqref{R3s}` in `L²(ℓ₀, ℓ)`. -/
theorem beamResolventSol_R3s_deriv (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (r : ℕ) (hr : r ≤ 2) :
    (Complex.I * (lam : ℂ)) •
        hkIterDerivL (intervalOpens ℓ₀ ℓ) r 2 hr
          (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).w.val -
      hkIterDerivL (intervalOpens ℓ₀ ℓ) r 2 hr
        (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)).val =
      hkIterDerivL (intervalOpens ℓ₀ ℓ) r 2 hr zHat.w.val := by
  have h := congrArg (fun u : H2Right ℓ₀ ℓ hℓ ↦
    hkIterDerivL (intervalOpens ℓ₀ ℓ) r 2 hr u.val) (beamResolventSol_R3s hℓ₀ hℓ lam zHat)
  simpa only [H2Right.sub_val, H2Right.smul_val, map_sub, map_smul] using h

end ResolventSystem

end Papers.arxiv_2212_07110

end

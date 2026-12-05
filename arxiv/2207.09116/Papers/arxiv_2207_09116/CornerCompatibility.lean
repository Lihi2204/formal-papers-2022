module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2207_09116.ClassicalSystems

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Corner Compatibility, Interval $H^2$ Bridge, and Counterexample

Necessary first-order corner compatibility conditions at $(0, 0)$ for classical $C^1$ solutions of
the nonhomogeneous Euler IBVP `(1.1)` and the perturbation IBVP `(4.24)`, the interval $H^2(a, b)$
bridge on `TauCeti.Wkp`, and the smooth periodic counterexample violating Theorem 1.1 under `(1.4)`
and `(1.8)` alone (`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.firstOrderCompat_of_satisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.deriv_eq_of_satisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.periodic_twoSidedCompat_of_satisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.firstOrderCompat_of_satisfiesPerturbationPDEOn_rect`: necessary zero-
  and first-order compatibility conditions at $(0, 0)$ (and two-sided compatibility at $t = 0$ for
  $P$-periodic data via interior smoothness at $t = P$).
- `Papers.arxiv_2207_09116.intervalOpens`, `Papers.arxiv_2207_09116.intervalOpens_def`,
  `Papers.arxiv_2207_09116.exists_wkp_two_of_contDiffOn_Icc`,
  `Papers.arxiv_2207_09116.contDiffOn_one_of_wkp_two_and_continuousOn_Icc`,
  `Papers.arxiv_2207_09116.contDiff_one_of_periodic_wkp_two`,
  `Papers.arxiv_2207_09116.norm_sq_wkp_two_eq_setIntegral_Ioo`,
  `Papers.arxiv_2207_09116.norm_sq_wkp_two_eq_intervalIntegral`: interval $H^2(a, b)$ Sobolev
  bridge and 1D $H^2 \hookrightarrow C^1$ regularity via `TauCeti.Wkp`.
- `Papers.arxiv_2207_09116.counterexample_eulerIBVP_without_firstOrderCompat`: explicit smooth
  $2\pi$-periodic family with arbitrarily small $H^2$ norm satisfying `(1.3)`, `(1.4)`, and
  `(1.8)` for which `(1.1)` admits no $C^1([0, \infty) \times [0, 1])$ solution.

## Formalization notes

In Section 1 of `arXiv:2207.09116v1`, equation `(1.4)` lists only the zero-order
corner compatibility conditions $\rho_l(0) = \underline{\rho}$ and $u_l(0) = \underline{u}$, while
Theorem 1.1 asserts existence of a classical $C^1([0, +\infty) \times [0, L])$
solution to `(1.1)` under smallness of `(1.8)` alone. Any $C^1$ solution of `(1.1)`
on $[0, +\infty) \times [0, L]$ with $\underline{\rho} > 0$ necessarily satisfies the first-order
corner compatibility conditions $\rho_l'(0^+) = 0$ and $u_l'(0^+) = \alpha(0)\underline{u}$
(`firstOrderCompat_of_satisfiesNonhomogEulerIBVP`), and for $P$-periodic boundary data ($P > 0$)
interior boundary smoothness at $(P, 0)$ upgrades this to global continuity and two-sided
derivatives $\rho_l'(0) = 0$ and $u_l'(0) = \alpha(0)\underline{u}$
(`periodic_twoSidedCompat_of_satisfiesNonhomogEulerIBVP`). Symmetrically, any $C^1$ solution of
the perturbation IBVP `(4.24)` satisfies $m_0(0) = 0$ and $m_0'(0^+) = 0$
(`firstOrderCompat_of_satisfiesPerturbationPDEOn_rect`). Consequently, for every $\varepsilon > 0$
there exist smooth $2\pi$-periodic strictly positive supersonic boundary data $(\rho_l, u_l)$
satisfying `(1.3)`, `(1.4)`, and `(1.8)` around a supersonic constant state
$(\underline{\rho}, \underline{u}) = (1, 4)$ for which `(1.1)` admits no $C^1$ solution
(`counterexample_eulerIBVP_without_firstOrderCompat`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Necessary First-Order Compatibility at $(0, 0)$ -/

section CornerCompatibility

/-- **Necessary first-order corner compatibility** at $(0, 0)$ for any $C^1$ solution of
`SatisfiesNonhomogEulerIBVP` with $L > 0$ and $\underline{\rho} > 0$: in addition to
$\rho_l(0) = \underline{\rho}$ and $u_l(0) = \underline{u}$, the boundary data necessarily satisfy
$\rho_l'(0^+) = 0$ and $u_l'(0^+) = \alpha(0)\underline{u}$. -/
theorem firstOrderCompat_of_satisfiesNonhomogEulerIBVP {a γ L ρBar uBar : ℝ}
    {α ρL uL : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hρBar : 0 < ρBar)
    (hsol : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u) :
    ρL 0 = ρBar ∧ uL 0 = uBar ∧
      HasDerivWithinAt ρL 0 (Set.Ici 0) 0 ∧
      HasDerivWithinAt uL (α 0 * uBar) (Set.Ici 0) 0 := by
  let Ω := halfStripDomain L
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  obtain ⟨hρ_cd, hu_cd, -, hmass, hmom, hinit, hbd⟩ := hsol
  have h00 : (0, 0) ∈ Ω := ⟨le_rfl, le_rfl, hL.le⟩
  have hρ00 : ρ (0, 0) = ρBar := (hinit 0 ⟨le_rfl, hL.le⟩).1
  have hu00 : u (0, 0) = uBar := (hinit 0 ⟨le_rfl, hL.le⟩).2
  have hρL0 : ρL 0 = ρBar := by rw [← (hbd 0 le_rfl).1, hρ00]
  have huL0 : uL 0 = uBar := by rw [← (hbd 0 le_rfl).2, hu00]
  have hρd := hρ_cd.differentiableOn one_ne_zero (0, 0) h00
  have hud := hu_cd.differentiableOn one_ne_zero (0, 0) h00
  have hIcc_ud : UniqueDiffWithinAt ℝ (Set.Icc 0 L) 0 := uniqueDiffOn_Icc hL 0 ⟨le_rfl, hL.le⟩
  have hρX0 : partialX Ω ρ (0, 0) = 0 := by
    have h1 := hasDerivWithinAt_slice_x_halfStrip le_rfl hρd
    have h2 : HasDerivWithinAt (fun x ↦ ρ (0, x)) 0 (Set.Icc 0 L) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 L) ρBar).congr
        (fun x hx ↦ (hinit x hx).1) hρ00
    exact hIcc_ud.eq_deriv _ h1 h2
  have huX0 : partialX Ω u (0, 0) = 0 := by
    have h1 := hasDerivWithinAt_slice_x_halfStrip le_rfl hud
    have h2 : HasDerivWithinAt (fun x ↦ u (0, x)) 0 (Set.Icc 0 L) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 L) uBar).congr
        (fun x hx ↦ (hinit x hx).2) hu00
    exact hIcc_ud.eq_deriv _ h1 h2
  have hρT0 : partialT Ω ρ (0, 0) = 0 := by
    have hm1 := hmass (0, 0) h00
    rw [partialX_mul hΩ h00 hρd hud, hρX0, huX0] at hm1; linarith
  have huT0 : partialT Ω u (0, 0) = α 0 * uBar := by
    have hm2 := hmom (0, 0) h00
    have hρ00_pos : 0 < ρ (0, 0) := by rw [hρ00]; exact hρBar
    have hpd : DifferentiableWithinAt ℝ (fun q ↦ isenPressure a γ (ρ q)) Ω (0, 0) :=
      (hasDerivAt_isenPressure hρ00_pos).differentiableAt.comp_differentiableWithinAt (0, 0) hρd
    have hu2 : (fun q ↦ u q ^ 2) = fun q ↦ u q * u q := funext fun q ↦ sq (u q)
    have hu2d : DifferentiableWithinAt ℝ (fun q ↦ ρ q * u q ^ 2) Ω (0, 0) :=
      hρd.mul (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) Ω (0, 0) from hud.pow 2)
    rw [partialT_mul hΩ h00 hρd hud, partialX_add hΩ h00 hu2d hpd,
      partialX_mul hΩ h00 hρd (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) Ω (0, 0) from
        hud.pow 2),
      hu2, partialX_mul hΩ h00 hud hud,
      partialX_comp_scalar hΩ h00 (hasDerivAt_isenPressure hρ00_pos) hρd,
      hρ00, hu00, hρX0, huX0, hρT0] at hm2
    have heq : ρBar * partialT Ω u (0, 0) = ρBar * (α 0 * uBar) := by linarith
    exact mul_left_cancel₀ hρBar.ne' heq
  have hdρL : HasDerivWithinAt ρL 0 (Set.Ici 0) 0 := by
    have h1 := (hasDerivWithinAt_slice_t_halfStrip ⟨le_rfl, hL.le⟩ hρd).congr
      (fun t ht ↦ (hbd t ht).1.symm) (hbd 0 le_rfl).1.symm
    rwa [hρT0] at h1
  have hduL : HasDerivWithinAt uL (α 0 * uBar) (Set.Ici 0) 0 := by
    have h1 := (hasDerivWithinAt_slice_t_halfStrip ⟨le_rfl, hL.le⟩ hud).congr
      (fun t ht ↦ (hbd t ht).2.symm) (hbd 0 le_rfl).2.symm
    rwa [huT0] at h1
  exact ⟨hρL0, huL0, hdρL, hduL⟩

/-- Classical derivative form of `firstOrderCompat_of_satisfiesNonhomogEulerIBVP`. -/
theorem deriv_eq_of_satisfiesNonhomogEulerIBVP {a γ L ρBar uBar : ℝ}
    {α ρL uL : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hρBar : 0 < ρBar)
    (hρLd : DifferentiableAt ℝ ρL 0) (huLd : DifferentiableAt ℝ uL 0)
    (hsol : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u) :
    deriv ρL 0 = 0 ∧ deriv uL 0 = α 0 * uBar := by
  obtain ⟨-, -, hdρ, hdu⟩ := firstOrderCompat_of_satisfiesNonhomogEulerIBVP hL hρBar hsol
  exact ⟨(uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hρLd.hasDerivAt.hasDerivWithinAt hdρ,
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ huLd.hasDerivAt.hasDerivWithinAt hdu⟩

/-- **Periodic two-sided corner compatibility**: for $P$-periodic boundary data $(\rho_l, u_l)$
($P > 0$), any classical $C^1([0, \infty) \times [0, L])$ solution of `SatisfiesNonhomogEulerIBVP`
($L > 0$, $\underline{\rho} > 0$) forces global continuity of $\rho_l$ and $u_l$ together with the
two-sided derivative conditions $\rho_l'(0) = 0$ and $u_l'(0) = \alpha(0)\underline{u}$ (via
interior boundary differentiability at $t = P > 0$). -/
theorem periodic_twoSidedCompat_of_satisfiesNonhomogEulerIBVP {a γ L P ρBar uBar : ℝ}
    {α ρL uL : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hP : 0 < P) (hρBar : 0 < ρBar)
    (hρL_per : Function.Periodic ρL P) (huL_per : Function.Periodic uL P)
    (hsol : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u) :
    Continuous ρL ∧ Continuous uL ∧ ρL 0 = ρBar ∧ uL 0 = uBar ∧
      HasDerivAt ρL 0 0 ∧ HasDerivAt uL (α 0 * uBar) 0 := by
  obtain ⟨hρ0, hu0, hdρ_r, hdu_r⟩ := firstOrderCompat_of_satisfiesNonhomogEulerIBVP hL hρBar hsol
  obtain ⟨hρ_cd, hu_cd, -, -, -, -, hbd⟩ := hsol
  have hP0 : (P, (0 : ℝ)) ∈ halfStripDomain L := ⟨hP.le, le_rfl, hL.le⟩
  have hcont_per : ∀ {g : ℝ → ℝ}, Function.Periodic g P → ContinuousOn g (Set.Ici 0) →
      Continuous g := fun {g} hper hcg ↦ by
    rw [continuous_iff_continuousAt]
    intro t
    let k : ℕ := Nat.ceil ((-t + 1) / P)
    have hpos : 0 < t + (k : ℝ) * P := by
      have hk := (div_le_iff₀ hP).mp (Nat.le_ceil ((-t + 1) / P))
      linarith
    have hc_at : ContinuousAt g (t + (k : ℝ) * P) :=
      (hcg (t + (k : ℝ) * P) hpos.le).continuousAt (Ici_mem_nhds hpos)
    have hc_shift : ContinuousAt (fun s ↦ g (s + (k : ℝ) * P)) t :=
      ContinuousAt.comp (g := g) (f := fun s : ℝ ↦ s + (k : ℝ) * P) hc_at
        (continuous_id.add continuous_const).continuousAt
    exact hc_shift.congr (Eventually.of_forall fun s ↦ by
      simpa [nsmul_eq_mul] using hper.nsmul k s)
  have hρL_cIci : ContinuousOn ρL (Set.Ici 0) :=
    (hρ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, le_rfl, hL.le⟩).congr fun t ht ↦ (hbd t ht).1.symm
  have huL_cIci : ContinuousOn uL (Set.Ici 0) :=
    (hu_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, le_rfl, hL.le⟩).congr fun t ht ↦ (hbd t ht).2.symm
  have hd_at_P : ∀ {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {d : ℝ},
      Function.Periodic g P → DifferentiableWithinAt ℝ f (halfStripDomain L) (P, 0) →
      (∀ t : ℝ, 0 ≤ t → f (t, 0) = g t) → HasDerivWithinAt g d (Set.Ici 0) 0 →
      HasDerivAt g d 0 := fun {g f d} hper hfd hfg hd0 ↦ by
    have hdP_within : HasDerivWithinAt g (partialT (halfStripDomain L) f (P, 0)) (Set.Ici 0) P :=
      (hasDerivWithinAt_slice_t_halfStrip ⟨le_rfl, hL.le⟩ hfd).congr
        (fun t ht ↦ (hfg t ht).symm) (hfg P hP.le).symm
    have hdP : HasDerivAt g (partialT (halfStripDomain L) f (P, 0)) ((0 : ℝ) + P) := by
      rw [zero_add]; exact hdP_within.hasDerivAt (Ici_mem_nhds hP)
    have hd_inner : HasDerivAt (fun s : ℝ ↦ s + P) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const P
    have hd0_shift : HasDerivAt (fun t ↦ g (t + P)) (partialT (halfStripDomain L) f (P, 0)) 0 := by
      simpa only [Function.comp_def, mul_one] using hdP.comp (0 : ℝ) hd_inner
    have hd0_full : HasDerivAt g (partialT (halfStripDomain L) f (P, 0)) 0 :=
      hd0_shift.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hper t).symm)
    have heq : partialT (halfStripDomain L) f (P, 0) = d :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd0_full.hasDerivWithinAt hd0
    rwa [heq] at hd0_full
  exact ⟨hcont_per hρL_per hρL_cIci, hcont_per huL_per huL_cIci, hρ0, hu0,
    hd_at_P hρL_per (hρ_cd.differentiableOn one_ne_zero (P, 0) hP0) (fun t ht ↦ (hbd t ht).1)
      hdρ_r,
    hd_at_P huL_per (hu_cd.differentiableOn one_ne_zero (P, 0) hP0) (fun t ht ↦ (hbd t ht).2)
      hdu_r⟩

/-- **Necessary first-order corner compatibility for the perturbation initial-boundary value
problem**: any $C^1([0, T_1] \times [0, L])$ solution satisfying $m(0, x) = 0$ and
$m(t, 0) = m_0(t)$ necessarily satisfies $m_0(0) = 0$ and $m_0'(0^+) = 0$. -/
theorem firstOrderCompat_of_satisfiesPerturbationPDEOn_rect {a γ T₁ L ρBar uBar : ℝ}
    (hT₁ : 0 < T₁) (hL : 0 < L) {α : ℝ → ℝ} {m₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m)
    (hinit : ∀ x ∈ Set.Icc 0 L, m (0, x) = 0)
    (hbd : ∀ t ∈ Set.Icc 0 T₁, m (t, 0) = m₀ t) :
    m₀ 0 = 0 ∧ HasDerivWithinAt m₀ 0 (Set.Icc 0 T₁) 0 := by
  let Ω := rectStripDomain 0 T₁ L
  have h00 : (0, 0) ∈ Ω := ⟨⟨le_rfl, hT₁.le⟩, le_rfl, hL.le⟩
  have hm00 : m (0, 0) = 0 := hinit 0 ⟨le_rfl, hL.le⟩
  have hm₀0 : m₀ 0 = 0 := by rw [← hbd 0 ⟨le_rfl, hT₁.le⟩, hm00]
  have hmd := hm.1.differentiableOn one_ne_zero (0, 0) h00
  have hX0 : partialX Ω m (0, 0) = 0 := by
    have hinj : Set.MapsTo (fun x : ℝ ↦ ((0 : ℝ), x)) (Set.Icc 0 L) Ω :=
      fun x hx ↦ ⟨⟨le_rfl, hT₁.le⟩, hx⟩
    have hγ1 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ) (Set.Icc 0 L) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
    have hγ2 : HasDerivWithinAt (fun x : ℝ ↦ x) (1 : ℝ) (Set.Icc 0 L) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    have hγ : HasDerivWithinAt (fun x : ℝ ↦ ((0 : ℝ), x)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 L) 0 :=
      hγ1.prodMk hγ2
    have h1 : HasDerivWithinAt (fun x : ℝ ↦ m ((0 : ℝ), x)) (partialX Ω m (0, 0))
        (Set.Icc 0 L) 0 :=
      hmd.hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) hγ hinj
    have h2 : HasDerivWithinAt (fun x : ℝ ↦ m ((0 : ℝ), x)) 0 (Set.Icc 0 L) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 L) (0 : EuclideanSpace ℝ (Fin 2))).congr
        (fun x hx ↦ hinit x hx) hm00
    exact (uniqueDiffOn_Icc hL 0 ⟨le_rfl, hL.le⟩).eq_deriv _ h1 h2
  have hpde00 := hm.2.2 (0, 0) h00
  have hsup00 := hm.2.1 (0, 0) h00
  have hmT0 : partialT Ω m (0, 0) = 0 := by
    ext i
    fin_cases i
    · have h0 := hpde00.1
      have hX_i : partialX Ω m (0, 0) 0 = 0 := congrArg (fun v ↦ v 0) hX0
      have hm_i : m (0, 0) 0 = 0 := congrArg (fun v ↦ v 0) hm00
      have hm_j : m (0, 0) 1 = 0 := congrArg (fun v ↦ v 1) hm00
      change partialX Ω m (0, 0) 0 + (1 / _) * partialT Ω m (0, 0) 0 = _ at h0
      rw [hX_i, hm_i, hm_j] at h0
      simp only [add_zero, mul_zero, zero_add] at h0
      have hne : (1 / lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α 0)
          (bgRiemannS a γ ρBar uBar α 0)) ≠ 0 :=
        one_div_ne_zero (by simpa [hm00] using hsup00.1.ne')
      simpa using (mul_eq_zero.mp h0).resolve_left hne
    · have h1 := hpde00.2
      have hX_i : partialX Ω m (0, 0) 1 = 0 := congrArg (fun v ↦ v 1) hX0
      have hm_i : m (0, 0) 0 = 0 := congrArg (fun v ↦ v 0) hm00
      have hm_j : m (0, 0) 1 = 0 := congrArg (fun v ↦ v 1) hm00
      change partialX Ω m (0, 0) 1 + (1 / _) * partialT Ω m (0, 0) 1 = _ at h1
      rw [hX_i, hm_i, hm_j] at h1
      simp only [add_zero, mul_zero, zero_add] at h1
      have hne : (1 / lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α 0)
          (bgRiemannS a γ ρBar uBar α 0)) ≠ 0 :=
        one_div_ne_zero (by simpa [hm00] using hsup00.2.ne')
      simpa using (mul_eq_zero.mp h1).resolve_left hne
  have htm₀ : HasDerivWithinAt m₀ 0 (Set.Icc 0 T₁) 0 := by
    have hinj : Set.MapsTo (fun t : ℝ ↦ (t, (0 : ℝ))) (Set.Icc 0 T₁) Ω :=
      fun t ht ↦ ⟨ht, le_rfl, hL.le⟩
    have hγ1 : HasDerivWithinAt (fun t : ℝ ↦ t) (1 : ℝ) (Set.Icc 0 T₁) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    have hγ2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ) (Set.Icc 0 T₁) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
    have hγ : HasDerivWithinAt (fun t : ℝ ↦ (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (Set.Icc 0 T₁) 0 :=
      hγ1.prodMk hγ2
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ m (t, (0 : ℝ))) (partialT Ω m (0, 0))
        (Set.Icc 0 T₁) 0 :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, (0 : ℝ))) (0 : ℝ)
        hmd.hasFDerivWithinAt hγ hinj
    rw [hmT0] at h1
    exact h1.congr (fun t ht ↦ (hbd t ht).symm) (hbd 0 ⟨le_rfl, hT₁.le⟩).symm
  exact ⟨hm₀0, htm₀⟩

end CornerCompatibility

/-! ### 2. Interval $H^2(a, b)$ Bridge and Counterexample without First-Order Compatibility -/

section IntervalH2BridgeAndCounterexample

/-- Open interval `(a, b)` bundled as `TopologicalSpace.Opens ℝ` for `TauCeti.Wkp`. -/
def intervalOpens (a b : ℝ) : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

theorem intervalOpens_def (a b : ℝ) :
    (intervalOpens a b : Set ℝ) = Set.Ioo a b := rfl

/-- Bridge from classical `ContDiffOn ℝ 2 f (Icc a b)` ($a < b$) to `TauCeti.Wkp` $H^2(a, b)$. -/
theorem exists_wkp_two_of_contDiffOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) :
    ∃ w : TauCeti.Wkp volume (intervalOpens a b) 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Set.Ioo a b)] f ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
        deriv f ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Set.Ioo a b)]
        iteratedDeriv 2 f := by
  have hf_oo : ContDiffOn ℝ 2 f (Set.Ioo a b) := hf.mono Ioo_subset_Icc_self
  have hIcc : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have h0 : MemLp f 2 (volume.restrict (Set.Ioo a b)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have h1_dw : MemLp (derivWithin f (Set.Icc a b)) 2 (volume.restrict (Set.Ioo a b)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (hf.continuousOn_derivWithin hIcc one_le_two)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have h1 : MemLp (deriv f) 2 (volume.restrict (Set.Ioo a b)) := by
    refine h1_dw.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hnhds : Set.Icc a b ∈ 𝓝 x := mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    have hdiff : DifferentiableAt ℝ f x :=
      ((hf.differentiableOn (by norm_num) x (Ioo_subset_Icc_self hx)).differentiableAt hnhds)
    exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
      (hIcc x (Ioo_subset_Icc_self hx))).trans hdiff.hasDerivAt.deriv.symm
  have h2_dw : MemLp (iteratedDerivWithin 2 f (Set.Icc a b)) 2 (volume.restrict (Set.Ioo a b)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (hf.continuousOn_iteratedDerivWithin (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2) hIcc)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have h2 : MemLp (iteratedDeriv 2 f) 2 (volume.restrict (Set.Ioo a b)) := by
    refine h2_dw.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hcdAt : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) f x :=
      (hf x (Ioo_subset_Icc_self hx)).contDiffAt
        (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
    exact iteratedDerivWithin_eq_iteratedDeriv hIcc hcdAt (Ioo_subset_Icc_self hx)
  exact TauCeti.Wkp.exists_two_of_contDiffOn hf_oo h0 h1 h2

/-- **1D Sobolev $H^2(a, b) \hookrightarrow C^1([a, b])$ regularity**: any function $f$ continuous
on $[a, b]$ ($a < b$) agreeing almost everywhere on $(a, b)$ with `w : TauCeti.Wkp ... 2 2` is
automatically `ContDiffOn ℝ 1` on `[a, b]`, with `HasDerivWithinAt` on `[a, b]` given at every
`t ∈ [a, b]` by `TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨t, ht⟩`. -/
theorem contDiffOn_one_of_wkp_two_and_continuousOn_Icc {a b : ℝ} (hab : a < b)
    (w : TauCeti.Wkp volume (intervalOpens a b) 2 2) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hw : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Set.Ioo a b)] f) :
    ContDiffOn ℝ 1 f (Set.Icc a b) ∧
      ∀ t (ht : t ∈ Set.Icc a b),
        HasDerivWithinAt f
          (TauCeti.Wkp.derivIntervalRepresentativeL hab
            (w : TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 2) ⟨t, ht⟩)
          (Set.Icc a b) t := by
  let w' : TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 2 := w
  let u1 : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrder 1 w'
  have hrep : TauCeti.W1p.intervalRepresentativeL hab u1 =
      ⟨(Set.Icc a b).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff,
      show TauCeti.W1p.value u1 = TauCeti.Wkp.value 2 w' from TauCeti.Wkp.value_lowerOrder_one w']
    filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t ht htI
    change TauCeti.Wkp.value 2 w t = f (projIcc a b hab.le t)
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
  let G : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab w' (projIcc a b hab.le t)
  have hGcont : Continuous G :=
    (TauCeti.Wkp.derivIntervalRepresentativeL hab w').continuous.comp continuous_projIcc
  have hGae := TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab w'
  let P_fn : ℝ → ℝ := fun t ↦ f a + ∫ s in a..t, G s
  have hdP : ∀ t : ℝ, HasDerivAt P_fn (G t) t := fun t ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable a t)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 t)) hGcont.continuousAt
    simpa [P_fn] using h1.const_add (f a)
  have hP_cd : ContDiff ℝ 1 P_fn := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hdP t).differentiableAt, ?_⟩
    rw [show deriv P_fn = G from funext fun t ↦ (hdP t).deriv]
    exact hGcont
  have hf_eq_P : ∀ t ∈ Set.Icc a b, f t = P_fn t := fun t ht ↦ by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u1
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    have hint : ∫ s in a..t, (TauCeti.W1p.gradient u1 : ℝ → ℝ) s = ∫ s in a..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hGae
      have hnot_b : ∀ᵐ s : ℝ, s ≠ b := ae_iff.mpr (by simp)
      filter_upwards [hae, hnot_b] with s hs hsb hsI
      rw [Set.uIoc_of_le ht.1] at hsI
      exact hs ⟨(Set.mem_Ioc.mp hsI).1, lt_of_le_of_ne ((Set.mem_Ioc.mp hsI).2.trans ht.2) hsb⟩
    have hfa : TauCeti.W1p.intervalRepresentativeL hab u1 ⟨a, left_mem_Icc.2 hab.le⟩ = f a := by
      rw [hrep]; rfl
    have hft : TauCeti.W1p.intervalRepresentativeL hab u1 ⟨t, ht⟩ = f t := by
      rw [hrep]; rfl
    dsimp only [P_fn]
    linarith [hftc, hint, hfa, hft]
  refine ⟨hP_cd.contDiffOn.congr hf_eq_P, fun t ht ↦ ?_⟩
  have hGt : G t = TauCeti.Wkp.derivIntervalRepresentativeL hab w' ⟨t, ht⟩ := by
    simp only [G, projIcc_of_mem hab.le ht]
  rw [← hGt]
  exact (hdP t).hasDerivWithinAt.congr hf_eq_P (hf_eq_P t ht)

/-- **Periodic $H^2(0, P) \hookrightarrow C^1(\mathbb{R})$ regularity**: if $f : \mathbb{R} \to
\mathbb{R}$ is continuous, $P$-periodic ($P > 0$), differentiable at $0$, and agrees almost
everywhere on $(0, P)$ with `w : TauCeti.Wkp ... 2 2`, then `ContDiff ℝ 1 f` holds globally. -/
theorem contDiff_one_of_periodic_wkp_two {P : ℝ} (hP : 0 < P)
    (w : TauCeti.Wkp volume (intervalOpens 0 P) 2 2) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P)
    (hf_d0 : DifferentiableAt ℝ f 0)
    (hw : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Set.Ioo 0 P)] f) :
    ContDiff ℝ 1 f := by
  obtain ⟨_, hdf_Icc⟩ :=
    contDiffOn_one_of_wkp_two_and_continuousOn_Icc hP w hf_cont.continuousOn hw
  let w' : TauCeti.Wkp volume ⟨Set.Ioo 0 P, isOpen_Ioo⟩ 2 2 := w
  let dRep := TauCeti.Wkp.derivIntervalRepresentativeL hP w'
  have hd0_eq : dRep ⟨0, left_mem_Icc.2 hP.le⟩ = deriv f 0 :=
    (uniqueDiffOn_Icc hP 0 ⟨le_rfl, hP.le⟩).eq_deriv _
      (hdf_Icc 0 ⟨le_rfl, hP.le⟩) hf_d0.hasDerivAt.hasDerivWithinAt
  have hdfP : HasDerivAt f (deriv f 0) P := by
    have hd_0 : HasDerivAt f (deriv f 0) (P - P) := by rw [sub_self]; exact hf_d0.hasDerivAt
    have hd_in : HasDerivAt (fun t : ℝ ↦ t - P) 1 P := (hasDerivAt_id P).sub_const P
    have hshift : HasDerivAt (fun t ↦ f (t - P)) (deriv f 0) P := by
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp (h := fun t : ℝ ↦ t - P) P hd_0 hd_in
    exact hshift.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simpa using hf_per (t - P))
  have hdP_eq : dRep ⟨P, right_mem_Icc.2 hP.le⟩ = deriv f 0 :=
    (uniqueDiffOn_Icc hP P ⟨hP.le, le_rfl⟩).eq_deriv _
      (hdf_Icc P ⟨hP.le, le_rfl⟩) hdfP.hasDerivWithinAt
  have hderiv_Ioo : ∀ t (ht : t ∈ Set.Ioo 0 P),
      HasDerivAt f (dRep ⟨t, Ioo_subset_Icc_self ht⟩) t :=
    fun t ht ↦ (hdf_Icc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hall : ∀ x : ℝ, HasDerivAt f
      (dRep (projIcc 0 P hP.le (x - (Int.floor (x / P) : ℝ) * P))) x := fun x ↦ by
    let k : ℤ := Int.floor (x / P)
    let r : ℝ := x - (k : ℝ) * P
    have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hP).mp (Int.floor_le (x / P))]
    have hrP : r < P := by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P))]
    have hr_mem : r ∈ Set.Icc 0 P := ⟨hr0, hrP.le⟩
    have hproj : projIcc 0 P hP.le r = ⟨r, hr_mem⟩ := projIcc_of_mem hP.le hr_mem
    have hshift_eq : ∀ y : ℝ, f y = f (y - (k : ℝ) * P) := fun y ↦ by
      have hy : y = (y - (k : ℝ) * P) + k • P := by simp [zsmul_eq_mul]
      conv_lhs => rw [hy, hf_per.zsmul k]
    have hd_in : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ) * P) 1 x :=
      (hasDerivAt_id x).sub_const ((k : ℝ) * P)
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · have hxr : r = 0 := hr_eq.symm
      have hd_r : HasDerivAt f (deriv f 0) (x - (k : ℝ) * P) := by
        change HasDerivAt f (deriv f 0) r; rw [hxr]; exact hf_d0.hasDerivAt
      have hd_x : HasDerivAt (fun y ↦ f (y - (k : ℝ) * P)) (deriv f 0) x := by
        simpa only [Function.comp_def, mul_one] using
          HasDerivAt.comp (h := fun y : ℝ ↦ y - (k : ℝ) * P) x hd_r hd_in
      have hd_f : HasDerivAt f (deriv f 0) x :=
        hd_x.congr_of_eventuallyEq (Eventually.of_forall hshift_eq)
      have hrep_r : dRep (projIcc 0 P hP.le r) = deriv f 0 := by
        rw [hproj]
        have hsub : (⟨r, hr_mem⟩ : Set.Icc 0 P) = ⟨0, left_mem_Icc.2 hP.le⟩ := Subtype.ext hxr
        rw [hsub, hd0_eq]
      rwa [← hrep_r] at hd_f
    · have hd_r : HasDerivAt f (dRep (projIcc 0 P hP.le r)) (x - (k : ℝ) * P) := by
        change HasDerivAt f (dRep (projIcc 0 P hP.le r)) r
        rw [hproj]; exact hderiv_Ioo r ⟨hr_pos, hrP⟩
      have hd_x : HasDerivAt (fun y ↦ f (y - (k : ℝ) * P))
          (dRep (projIcc 0 P hP.le r)) x := by
        simpa only [Function.comp_def, mul_one] using
          HasDerivAt.comp (h := fun y : ℝ ↦ y - (k : ℝ) * P) x hd_r hd_in
      exact hd_x.congr_of_eventuallyEq (Eventually.of_forall hshift_eq)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hall x).differentiableAt, ?_⟩
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := Int.floor (x / P)
  let r : ℝ := x - (k : ℝ) * P
  have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hP).mp (Int.floor_le (x / P))]
  have hrP : r < P := by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P))]
  rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
  · have hxr : x = (k : ℝ) * P := by dsimp only [r] at hr_eq; linarith
    have hderiv_at : deriv f x = deriv f 0 := by
      rw [(hall x).deriv]
      have hr_mem : r ∈ Set.Icc 0 P := ⟨hr0, hrP.le⟩
      change dRep (projIcc 0 P hP.le r) = deriv f 0
      rw [projIcc_of_mem hP.le hr_mem,
        show (⟨r, hr_mem⟩ : Set.Icc 0 P) = ⟨0, left_mem_Icc.2 hP.le⟩ from Subtype.ext hr_eq.symm,
        hd0_eq]
    rw [ContinuousAt, hderiv_at, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h0_near⟩ := Metric.continuousAt_iff.mp
      (dRep.continuous.continuousAt (x := ⟨0, left_mem_Icc.2 hP.le⟩)) ε hε
    obtain ⟨δ₂, hδ₂, hP_near⟩ := Metric.continuousAt_iff.mp
      (dRep.continuous.continuousAt (x := ⟨P, right_mem_Icc.2 hP.le⟩)) ε hε
    let δ : ℝ := min (P / 2) (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min (half_pos hP) (lt_min hδ₁ hδ₂)
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy
    rw [(hall y).deriv]
    rcases le_or_gt x y with hxy | hyx
    · have hy_lt : y < (k : ℝ) * P + P := by
        have : y - x < P / 2 := (abs_lt.mp hy).2.trans_le (min_le_left _ _)
        linarith
      have hfl : Int.floor (y / P) = k :=
        Int.floor_eq_iff.mpr ⟨by rw [le_div_iff₀ hP]; linarith,
          by rw [div_lt_iff₀ hP]; linarith⟩
      have hym : y - (k : ℝ) * P ∈ Set.Icc 0 P := ⟨by linarith, by linarith⟩
      rw [hfl, projIcc_of_mem hP.le hym]
      have hd_sub : dist (⟨y - (k : ℝ) * P, hym⟩ : Set.Icc 0 P) ⟨0, left_mem_Icc.2 hP.le⟩ < δ₁ := by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hym.1]
        have : y - x < δ₁ := (abs_lt.mp hy).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      simpa [hd0_eq] using h0_near hd_sub
    · have hy_gt : (k - 1 : ℝ) * P < y := by
        have : -(P / 2) < y - x := (neg_le_neg (min_le_left _ _)).trans_lt (abs_lt.mp hy).1
        linarith
      have hfl : Int.floor (y / P) = k - 1 :=
        Int.floor_eq_iff.mpr ⟨by rw [le_div_iff₀ hP]; push_cast; linarith,
          by rw [div_lt_iff₀ hP]; push_cast; linarith⟩
      have hym : y - ((k - 1 : ℤ) : ℝ) * P ∈ Set.Icc 0 P :=
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl, projIcc_of_mem hP.le hym]
      have hd_sub : dist (⟨y - ((k - 1 : ℤ) : ℝ) * P, hym⟩ : Set.Icc 0 P)
          ⟨P, right_mem_Icc.2 hP.le⟩ < δ₂ := by
        rw [Subtype.dist_eq, Real.dist_eq]; push_cast
        rw [show y - (k - 1) * P - P = y - x by rw [hxr]; ring]
        exact hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      simpa [hdP_eq] using hP_near hd_sub
  · have hnhds : Set.Ioo ((k : ℝ) * P) (((k : ℝ) + 1) * P) ∈ 𝓝 x :=
      Ioo_mem_nhds (by dsimp only [r] at hr_pos; linarith) (by dsimp only [r] at hrP; linarith)
    have hc_loc : ContinuousAt
        (fun y ↦ dRep (projIcc 0 P hP.le (y - (k : ℝ) * P))) x :=
      (dRep.continuous.comp (continuous_projIcc.comp
        (continuous_id.sub continuous_const))).continuousAt
    refine hc_loc.congr ?_
    filter_upwards [hnhds] with y hy
    rw [(hall y).deriv]
    have hfl : Int.floor (y / P) = k :=
      Int.floor_eq_iff.mpr ⟨by rw [le_div_iff₀ hP]; linarith [hy.1],
        by rw [div_lt_iff₀ hP]; linarith [hy.2]⟩
    simp only [hfl]

/-- Exact set-integral identity for the squared $H^2(a, b)$ norm on `TauCeti.Wkp`. -/
theorem norm_sq_wkp_two_eq_setIntegral_Ioo {a b : ℝ}
    (w : TauCeti.Wkp volume (intervalOpens a b) 2 2) :
    ‖w‖ ^ 2 = ∫ x in Set.Ioo a b,
      (TauCeti.Wkp.value 2 w x ^ 2 +
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2 +
        TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2) := by
  have hsplit := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w
  have hval := TauCeti.W1p.integral_value_sq_eq_norm_value_sq (TauCeti.Wkp.lowerOrder 1 w)
  have hgrad :=
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (TauCeti.Wkp.lowerOrder 1 w)
  have hhess := Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 1 w)
  rw [TauCeti.Wkp.value_lowerOrder_one w] at hval
  have hnorm_clm : ∀ A : ℝ →L[ℝ] ℝ, ‖A‖ ^ 2 = (A 1) ^ 2 := fun A ↦ by
    have hA : ‖A‖ = |A 1| := by
      refine le_antisymm ?_ (by simpa using A.le_opNorm (1 : ℝ))
      rw [ContinuousLinearMap.opNorm_le_iff (abs_nonneg _)]
      intro x
      have hx : A x = x * A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A x (1 : ℝ)
      rw [hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    rw [hA, sq_abs]
  have hv_int : Integrable (fun x ↦ TauCeti.Wkp.value 2 w x ^ 2)
      (volume.restrict (Set.Ioo a b)) := by
    change Integrable (fun x ↦ TauCeti.Wkp.value 2 w x ^ 2)
      (volume.restrict (intervalOpens a b : Set ℝ))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (TauCeti.Wkp.value 2 w)).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.Wkp.value 2 w))
  have hg_int : Integrable (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2)
      (volume.restrict (Set.Ioo a b)) := by
    change Integrable (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2)
      (volume.restrict (intervalOpens a b : Set ℝ))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w))).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)))
  have hh_int : Integrable (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2)
      (volume.restrict (Set.Ioo a b)) := by
    have h0 := (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 w)).aestronglyMeasurable).mp
      (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 w))
    exact h0.congr (Eventually.of_forall fun x ↦ hnorm_clm _)
  have hlow_eq : ‖TauCeti.Wkp.lowerOrder 1 w‖ ^ 2 =
      ∫ x in Set.Ioo a b,
        (TauCeti.Wkp.value 2 w x ^ 2 +
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2) := by
    have hlow' := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (TauCeti.Wkp.lowerOrder 1 w)
    rw [TauCeti.Wkp.value_lowerOrder_one w] at hlow'
    have h1 : ‖TauCeti.Wkp.value 2 w‖ ^ 2 = ∫ x in Set.Ioo a b, TauCeti.Wkp.value 2 w x ^ 2 := by
      rw [← hval]; rfl
    have h2 : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)‖ ^ 2 =
        ∫ x in Set.Ioo a b, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2 := by
      rw [← hgrad]
      simp only [intervalOpens_def, Real.norm_eq_abs, sq_abs]
    calc ‖TauCeti.Wkp.lowerOrder 1 w‖ ^ 2
        = ‖(TauCeti.Wkp.lowerOrder 1 w : TauCeti.W1p volume (intervalOpens a b) 2)‖ ^ 2 := rfl
      _ = ‖TauCeti.Wkp.value 2 w‖ ^ 2 +
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)‖ ^ 2 := hlow'
      _ = (∫ x in Set.Ioo a b, TauCeti.Wkp.value 2 w x ^ 2) +
          ∫ x in Set.Ioo a b, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2 := by
        rw [h1, h2]
      _ = ∫ x in Set.Ioo a b,
          (TauCeti.Wkp.value 2 w x ^ 2 +
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2) :=
        (integral_add hv_int hg_int).symm
  have hhess_eq : ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 =
      ∫ x in Set.Ioo a b, TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2 := by
    rw [← hhess]
    simp only [intervalOpens_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ hnorm_clm _)
  have hadd_int : (∫ x in Set.Ioo a b,
      (TauCeti.Wkp.value 2 w x ^ 2 + TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2)) +
      ∫ x in Set.Ioo a b, TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2 =
      ∫ x in Set.Ioo a b,
        (TauCeti.Wkp.value 2 w x ^ 2 +
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2 +
          TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2) :=
    (integral_add (hv_int.add hg_int) hh_int).symm
  rw [hsplit, hlow_eq, hhess_eq, hadd_int]

/-- Interval-integral formula for the squared $H^2(a, b)$ norm on `TauCeti.Wkp` ($a \le b$). -/
theorem norm_sq_wkp_two_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (w : TauCeti.Wkp volume (intervalOpens a b) 2 2) :
    ‖w‖ ^ 2 = ∫ x in a..b,
      (TauCeti.Wkp.value 2 w x ^ 2 +
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x ^ 2 +
        TauCeti.Wkp.iteratedGradient 1 w x 1 ^ 2) := by
  rw [norm_sq_wkp_two_eq_setIntegral_Ioo w, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]

/-- **Counterexample showing necessity of first-order compatibility**: for $a = 1, \gamma = 2,
L = 1, P = 2\pi, \underline{\rho} = 1, \underline{u} = 4 > \sqrt{2}$, $\alpha \equiv 0$, and
every $\varepsilon > 0$, there exist smooth $2\pi$-periodic strictly positive supersonic boundary
data $(\rho_l, u_l)$ satisfying zero-order compatibility $\rho_l(0) = 1$, $u_l(0) = 4$ and
$H^2(0, 2\pi)$-smallness $\|\rho_l - 1\|_{H^2} + \|u_l - u_\alpha\|_{H^2} \le \varepsilon$, for
which the nonhomogeneous Euler IBVP admits no $C^1([0, \infty) \times [0, 1])$ solution. -/
theorem counterexample_eulerIBVP_without_firstOrderCompat {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρL uL : ℝ → ℝ) (wRho wU : TauCeti.Wkp volume (intervalOpens 0 (2 * Real.pi)) 2 2),
      ContDiff ℝ ⊤ ρL ∧ ContDiff ℝ ⊤ uL ∧
      Function.Periodic ρL (2 * Real.pi) ∧ Function.Periodic uL (2 * Real.pi) ∧
      (∀ t : ℝ, 0 < ρL t ∧ CompressibleEuler.isenSoundSpeed 1 2 (ρL t) < uL t) ∧
      ρL 0 = 1 ∧ uL 0 = 4 ∧
      TauCeti.Wkp.value 2 wRho =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))] (fun t ↦ ρL t - 1) ∧
      TauCeti.Wkp.value 2 wU =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))]
        (fun t ↦ uL t - bgVelocity 4 0 t) ∧
      ‖wRho‖ + ‖wU‖ ≤ ε ∧
      ¬ ∃ ρ u : ℝ × ℝ → ℝ, SatisfiesNonhomogEulerIBVP 1 2 1 1 4 0 ρL uL ρ u := by
  let δ : ℝ := min (ε / (Real.sqrt (4 * Real.pi) + 1)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / (Real.sqrt (4 * Real.pi) + 1) := min_le_left _ _
  let ρL : ℝ → ℝ := fun t ↦ 1 + δ * Real.sin t
  let uL : ℝ → ℝ := fun _ ↦ 4
  have hρL_cd : ContDiff ℝ ⊤ ρL := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  have huL_cd : ContDiff ℝ ⊤ uL := contDiff_const
  have hρL_per : Function.Periodic ρL (2 * Real.pi) := fun t ↦ by
    simp [ρL, Real.sin_add_two_pi]
  have huL_per : Function.Periodic uL (2 * Real.pi) := fun _ ↦ rfl
  have hρL_supersonic :
      ∀ t : ℝ, 0 < ρL t ∧ CompressibleEuler.isenSoundSpeed 1 2 (ρL t) < uL t := by
    intro t
    have hsin_lb : -1 ≤ Real.sin t := Real.neg_one_le_sin t
    have hsin_ub : Real.sin t ≤ 1 := Real.sin_le_one t
    have hρL_lb : (1 / 2 : ℝ) ≤ ρL t := by dsimp [ρL]; nlinarith
    have hρL_ub : ρL t ≤ 3 / 2 := by dsimp [ρL]; nlinarith
    have hρL_pos : 0 < ρL t := by linarith
    refine ⟨hρL_pos, ?_⟩
    rw [isenSoundSpeed_def]
    have hexp : (((2 : ℝ) - 1) / 2) = (1 / 2 : ℝ) := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    have hc_sq : (Real.sqrt (1 * 2) * Real.sqrt (ρL t)) ^ 2 = 2 * ρL t := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hρL_pos.le]
      ring
    change Real.sqrt (1 * 2) * Real.sqrt (ρL t) < 4
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hc_sq]; linarith)
  have hf_cd : ContDiffOn ℝ 2 (fun t ↦ ρL t - 1) (Set.Icc 0 (2 * Real.pi)) :=
    ((hρL_cd.sub contDiff_const).of_le le_top).contDiffOn
  have hg_cd : ContDiffOn ℝ 2 (fun t ↦ uL t - bgVelocity 4 0 t) (Set.Icc 0 (2 * Real.pi)) := by
    have heq : (fun t ↦ uL t - bgVelocity 4 0 t) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by simp [uL]
    rw [heq]; exact contDiffOn_const
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  obtain ⟨wRho, hwR0, hwR1, hwR2⟩ := exists_wkp_two_of_contDiffOn_Icc h2pi hf_cd
  obtain ⟨wU, hwU0, -, -⟩ := exists_wkp_two_of_contDiffOn_Icc h2pi hg_cd
  have hderiv_f : deriv (fun t ↦ ρL t - 1) = fun t ↦ δ * Real.cos t := by
    ext t
    have hd : HasDerivAt (fun τ ↦ 1 + δ * Real.sin τ - 1) (δ * Real.cos t) t := by
      have h1 := ((Real.hasDerivAt_sin t).const_mul δ).const_add 1 |>.sub_const 1
      simpa using h1
    exact hd.deriv
  have hderiv2_f : iteratedDeriv 2 (fun t ↦ ρL t - 1) = fun t ↦ -(δ * Real.sin t) := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_f]
    have hd : HasDerivAt (fun τ ↦ δ * Real.cos τ) (-(δ * Real.sin t)) t := by
      have h1 := (Real.hasDerivAt_cos t).const_mul δ
      refine h1.congr_deriv ?_; ring
    exact hd.deriv
  have hwU_zero : wU = 0 := by
    apply TauCeti.Wkp.ext 2
    apply Lp.ext
    refine hwU0.trans ?_
    have heq : (fun t ↦ uL t - bgVelocity 4 0 t) = (0 : ℝ → ℝ) := funext fun t ↦ by simp [uL]
    rw [heq, ← TauCeti.Wkp.valueL_apply, map_zero]
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 (2 * Real.pi)))).symm
  have hwU_norm : ‖wU‖ = 0 := by rw [hwU_zero, norm_zero]
  have hwRho_sq : ‖wRho‖ ^ 2 ≤ 4 * Real.pi * δ ^ 2 := by
    rw [norm_sq_wkp_two_eq_setIntegral_Ioo wRho]
    have hcongr :
        (fun x ↦ TauCeti.Wkp.value 2 wRho x ^ 2 +
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 wRho) x ^ 2 +
          TauCeti.Wkp.iteratedGradient 1 wRho x 1 ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 (2 * Real.pi))]
        (fun x ↦ (δ * Real.sin x) ^ 2 + (δ * Real.cos x) ^ 2 + (-(δ * Real.sin x)) ^ 2) := by
      filter_upwards [hwR0, hwR1, hwR2] with x hx0 hx1 hx2
      rw [hx0, hx1, hx2, hderiv_f, hderiv2_f]
      simp [ρL]
    rw [integral_congr_ae hcongr]
    have hcont_rhs : Continuous
        (fun x ↦ (δ * Real.sin x) ^ 2 + (δ * Real.cos x) ^ 2 + (-(δ * Real.sin x)) ^ 2) :=
      (((continuous_const.mul Real.continuous_sin).pow 2).add
        ((continuous_const.mul Real.continuous_cos).pow 2)).add
        ((continuous_const.mul Real.continuous_sin).neg.pow 2)
    have hint_lhs : IntegrableOn
        (fun x ↦ (δ * Real.sin x) ^ 2 + (δ * Real.cos x) ^ 2 + (-(δ * Real.sin x)) ^ 2)
        (Set.Ioo 0 (2 * Real.pi)) volume :=
      hcont_rhs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hfin : volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hmono := setIntegral_mono_on hint_lhs (integrableOn_const hfin) measurableSet_Ioo
      (fun x _ ↦ show (δ * Real.sin x) ^ 2 + (δ * Real.cos x) ^ 2 + (-(δ * Real.sin x)) ^ 2 ≤
          2 * δ ^ 2 by
        have hsc := Real.sin_sq_add_cos_sq x
        have hsin := sq_nonneg (Real.sin x)
        nlinarith [sq_nonneg δ])
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)] at hmono
    linarith
  have hwRho_norm : ‖wRho‖ ≤ Real.sqrt (4 * Real.pi) * δ := by
    have hsq : ‖wRho‖ ^ 2 ≤ (Real.sqrt (4 * Real.pi) * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hwRho_sq
    exact le_of_sq_le_sq hsq (by positivity)
  have hnorm_sum : ‖wRho‖ + ‖wU‖ ≤ ε := by
    rw [hwU_norm, add_zero]
    calc ‖wRho‖ ≤ Real.sqrt (4 * Real.pi) * δ := hwRho_norm
      _ ≤ (Real.sqrt (4 * Real.pi) + 1) * δ := by nlinarith
      _ ≤ (Real.sqrt (4 * Real.pi) + 1) * (ε / (Real.sqrt (4 * Real.pi) + 1)) :=
        mul_le_mul_of_nonneg_left hδ_le_eps (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine ⟨ρL, uL, wRho, wU, hρL_cd, huL_cd, hρL_per, huL_per, hρL_supersonic,
    by simp [ρL], rfl, hwR0, hwU0, hnorm_sum, ?_⟩
  rintro ⟨ρ, u, hsol⟩
  have hderiv_rhoL : deriv ρL 0 = δ := by
    have hd : HasDerivAt (fun t ↦ 1 + δ * Real.sin t) (δ * Real.cos 0) 0 := by
      have h1 := ((Real.hasDerivAt_sin 0).const_mul δ).const_add 1
      simpa using h1
    rw [show ρL = fun t ↦ 1 + δ * Real.sin t from rfl, hd.deriv, Real.cos_zero, mul_one]
  have hcompat := deriv_eq_of_satisfiesNonhomogEulerIBVP one_pos one_pos
    ((hρL_cd.differentiable (by simp)) 0) ((huL_cd.differentiable (by simp)) 0) hsol
  linarith [hcompat.1, hderiv_rhoL]

end IntervalH2BridgeAndCounterexample

end Papers.arxiv_2207_09116

end

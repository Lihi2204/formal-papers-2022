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

public import Papers.arxiv_2207_09116.ClassicalSystems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bidirectional $C^1$ Equivalences Among Euler, Riemann, and Perturbation Systems

Classical $C^1$ equivalences between the primitive Euler IBVP `(1.1)`, the Riemann invariant
IBVP `(2.3)`, the swapped spatial-evolution Cauchy problem `(2.5)`, and the perturbation system
`(3.2)` / `(4.3)` for `arXiv:2207.09116v1`.

## Main declarations

- `Papers.arxiv_2207_09116.satisfiesRiemannIBVP_of_satisfiesNonhomogEulerIBVP`,
  `Papers.arxiv_2207_09116.satisfiesNonhomogEulerIBVP_of_satisfiesRiemannIBVP`,
  `Papers.arxiv_2207_09116.satisfiesPerturbationPDEOn_of_satisfiesRiemannIBVP`,
  `Papers.arxiv_2207_09116.satisfiesRiemannIBVP_of_satisfiesPerturbationPDEOn`,
  `Papers.arxiv_2207_09116.satisfiesPerturbationPDEOn_iff_satisfiesSwappedRiemannCauchy`.

## Source correspondence

Corresponds to Section 2 and the reformulation of `(1.1)` into
`(2.3)`, `(2.5)`, `(3.2)`, and `(4.3)` in `Manuscript1.tex` (`arXiv:2207.09116v1`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter Set TopologicalSpace
open scoped ContDiff

/-! ### Bidirectional $C^1$ Equivalences Among Euler, Riemann, and Perturbation Systems -/

section C1Equivalences

private lemma partialT_const_mul {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (c : ℝ) (hf : DifferentiableWithinAt ℝ f Ω p) :
    partialT Ω (fun q ↦ c * f q) p = c * partialT Ω f p :=
  partialT_const_smul hΩ hp c hf

private lemma partialX_const_mul {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΩ : UniqueDiffOn ℝ Ω) (hp : p ∈ Ω) (c : ℝ) (hf : DifferentiableWithinAt ℝ f Ω p) :
    partialX Ω (fun q ↦ c * f q) p = c * partialX Ω f p :=
  partialX_const_smul hΩ hp c hf

/-- Forward $C^1$ equivalence: a positive-density $C^1$ solution $(\rho, u)$ of
`SatisfiesNonhomogEulerIBVP` induces a $C^1$ solution $(r, s)$ of `SatisfiesRiemannIBVP` with
$r < s$ on `halfStripDomain L`. -/
theorem satisfiesRiemannIBVP_of_satisfiesNonhomogEulerIBVP {a γ L ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) {α ρL uL : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u)
    (hρ_pos : ∀ p ∈ halfStripDomain L, 0 < ρ p) :
    SatisfiesRiemannIBVP a γ L ρBar uBar α ρL uL
      (fun q ↦ riemannInvariantR a γ (ρ q) (u q))
      (fun q ↦ riemannInvariantS a γ (ρ q) (u q)) ∧
      ∀ p ∈ halfStripDomain L,
        riemannInvariantR a γ (ρ p) (u p) < riemannInvariantS a γ (ρ p) (u p) := by
  let Ω := halfStripDomain L
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  obtain ⟨hρ_cd, hu_cd, -, hmass, hmom, hinit, hbd⟩ := hsol
  have hc_cd : ContDiffOn ℝ 1 (fun q ↦ isenSoundSpeed a γ (ρ q)) Ω := by
    have heq : (fun q ↦ isenSoundSpeed a γ (ρ q)) =
        fun q ↦ Real.sqrt (a * γ) * (ρ q) ^ ((γ - 1) / 2) :=
      funext fun q ↦ isenSoundSpeed_def a γ (ρ q)
    rw [heq]
    exact contDiffOn_const.mul (hρ_cd.rpow_const_of_ne fun p hp ↦ (hρ_pos p hp).ne')
  have hr_eq : (fun q ↦ riemannInvariantR a γ (ρ q) (u q)) =
      fun q ↦ (1 / 2) * u q - (1 / (γ - 1)) * isenSoundSpeed a γ (ρ q) :=
    funext fun q ↦ riemannInvariantR_eq_half_sub a γ (ρ q) (u q)
  have hs_eq : (fun q ↦ riemannInvariantS a γ (ρ q) (u q)) =
      fun q ↦ (1 / 2) * u q + (1 / (γ - 1)) * isenSoundSpeed a γ (ρ q) :=
    funext fun q ↦ riemannInvariantS_eq_half_add a γ (ρ q) (u q)
  have hr_cd : ContDiffOn ℝ 1 (fun q ↦ riemannInvariantR a γ (ρ q) (u q)) Ω := by
    rw [hr_eq]; exact (contDiffOn_const.mul hu_cd).sub (contDiffOn_const.mul hc_cd)
  have hs_cd : ContDiffOn ℝ 1 (fun q ↦ riemannInvariantS a γ (ρ q) (u q)) Ω := by
    rw [hs_eq]; exact (contDiffOn_const.mul hu_cd).add (contDiffOn_const.mul hc_cd)
  have hpde : ∀ p ∈ Ω,
      let r := fun q ↦ riemannInvariantR a γ (ρ q) (u q)
      let s := fun q ↦ riemannInvariantS a γ (ρ q) (u q)
      (partialT Ω r p + lambda1OfRiemann γ (r p) (s p) * partialX Ω r p =
        α p.1 * (r p + s p) / 2) ∧
      (partialT Ω s p + lambda2OfRiemann γ (r p) (s p) * partialX Ω s p =
        α p.1 * (r p + s p) / 2) := by
    intro p hp
    have hρd := hρ_cd.differentiableOn one_ne_zero p hp
    have hud := hu_cd.differentiableOn one_ne_zero p hp
    have hcd := hc_cd.differentiableOn one_ne_zero p hp
    have hcT : partialT Ω (fun q ↦ isenSoundSpeed a γ (ρ q)) p =
        (((γ - 1) / 2) * isenSoundSpeed a γ (ρ p) / ρ p) * partialT Ω ρ p :=
      partialT_comp_scalar hΩ hp (hasDerivAt_isenSoundSpeed (hρ_pos p hp)) hρd
    have hcX : partialX Ω (fun q ↦ isenSoundSpeed a γ (ρ q)) p =
        (((γ - 1) / 2) * isenSoundSpeed a γ (ρ p) / ρ p) * partialX Ω ρ p :=
      partialX_comp_scalar hΩ hp (hasDerivAt_isenSoundSpeed (hρ_pos p hp)) hρd
    have hrT : partialT Ω (fun q ↦ riemannInvariantR a γ (ρ q) (u q)) p =
        (1 / 2) * partialT Ω u p -
          (1 / (γ - 1)) * partialT Ω (fun q ↦ isenSoundSpeed a γ (ρ q)) p := by
      rw [hr_eq, partialT_sub hΩ hp (hud.const_mul (1 / 2)) (hcd.const_mul (1 / (γ - 1))),
        partialT_const_mul hΩ hp (1 / 2) hud, partialT_const_mul hΩ hp (1 / (γ - 1)) hcd]
    have hrX : partialX Ω (fun q ↦ riemannInvariantR a γ (ρ q) (u q)) p =
        (1 / 2) * partialX Ω u p -
          (1 / (γ - 1)) * partialX Ω (fun q ↦ isenSoundSpeed a γ (ρ q)) p := by
      rw [hr_eq, partialX_sub hΩ hp (hud.const_mul (1 / 2)) (hcd.const_mul (1 / (γ - 1))),
        partialX_const_mul hΩ hp (1 / 2) hud, partialX_const_mul hΩ hp (1 / (γ - 1)) hcd]
    have hsT : partialT Ω (fun q ↦ riemannInvariantS a γ (ρ q) (u q)) p =
        (1 / 2) * partialT Ω u p +
          (1 / (γ - 1)) * partialT Ω (fun q ↦ isenSoundSpeed a γ (ρ q)) p := by
      rw [hs_eq, partialT_add hΩ hp (hud.const_mul (1 / 2)) (hcd.const_mul (1 / (γ - 1))),
        partialT_const_mul hΩ hp (1 / 2) hud, partialT_const_mul hΩ hp (1 / (γ - 1)) hcd]
    have hsX : partialX Ω (fun q ↦ riemannInvariantS a γ (ρ q) (u q)) p =
        (1 / 2) * partialX Ω u p +
          (1 / (γ - 1)) * partialX Ω (fun q ↦ isenSoundSpeed a γ (ρ q)) p := by
      rw [hs_eq, partialX_add hΩ hp (hud.const_mul (1 / 2)) (hcd.const_mul (1 / (γ - 1))),
        partialX_const_mul hΩ hp (1 / 2) hud, partialX_const_mul hΩ hp (1 / (γ - 1)) hcd]
    have hm1 := hmass p hp
    rw [partialX_mul hΩ hp hρd hud] at hm1
    have hm2 := hmom p hp
    have hu2 : (fun q ↦ u q ^ 2) = fun q ↦ u q * u q := funext fun q ↦ sq (u q)
    have hpd : DifferentiableWithinAt ℝ (fun q ↦ isenPressure a γ (ρ q)) Ω p :=
      (hasDerivAt_isenPressure (hρ_pos p hp)).differentiableAt.comp_differentiableWithinAt p hρd
    have hu2d : DifferentiableWithinAt ℝ (fun q ↦ ρ q * u q ^ 2) Ω p :=
      hρd.mul (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) Ω p from hud.pow 2)
    rw [partialT_mul hΩ hp hρd hud, partialX_add hΩ hp hu2d hpd,
      partialX_mul hΩ hp hρd (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) Ω p from hud.pow 2),
      hu2, partialX_mul hΩ hp hud hud,
      partialX_comp_scalar hΩ hp (hasDerivAt_isenPressure (hρ_pos p hp)) hρd] at hm2
    have hcsq : isenSoundSpeedSq a γ (ρ p) = isenSoundSpeed a γ (ρ p) ^ 2 :=
      (isenSoundSpeed_sq (mul_pos ha (by linarith)).le (hρ_pos p hp).le).symm
    rw [hcsq] at hm2
    have hρne : ρ p ≠ 0 := (hρ_pos p hp).ne'
    have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
    have hr_sum : riemannInvariantR a γ (ρ p) (u p) + riemannInvariantS a γ (ρ p) (u p) = u p :=
      riemannInvariantR_add_riemannInvariantS a γ (ρ p) (u p)
    have hlam1_eq : lambda1OfRiemann γ (riemannInvariantR a γ (ρ p) (u p))
        (riemannInvariantS a γ (ρ p) (u p)) = u p - isenSoundSpeed a γ (ρ p) := by
      rw [lambda1OfRiemann_riemannInvariant hγ.ne', eulerLambda1_def]
    have hlam2_eq : lambda2OfRiemann γ (riemannInvariantR a γ (ρ p) (u p))
        (riemannInvariantS a γ (ρ p) (u p)) = u p + isenSoundSpeed a γ (ρ p) := by
      rw [lambda2OfRiemann_riemannInvariant hγ.ne', eulerLambda2_def]
    dsimp only
    rw [hlam1_eq, hlam2_eq, hr_sum]
    refine ⟨?_, ?_⟩
    · rw [hrT, hrX, hcT, hcX]
      field_simp [hρne, hγne]
      linear_combination hm2 - (u p + isenSoundSpeed a γ (ρ p)) * hm1
    · rw [hsT, hsX, hcT, hcX]
      field_simp [hρne, hγne]
      linear_combination hm2 - (u p - isenSoundSpeed a γ (ρ p)) * hm1
  refine ⟨⟨hr_cd, hs_cd, fun p hp ↦ (hpde p hp).1, fun p hp ↦ (hpde p hp).2, ?_, ?_⟩,
    fun p hp ↦ riemannInvariantR_lt_riemannInvariantS ha hγ (hρ_pos p hp) (u p)⟩
  · intro x hx
    exact ⟨by dsimp only; rw [(hinit x hx).1, (hinit x hx).2],
      by dsimp only; rw [(hinit x hx).1, (hinit x hx).2]⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · dsimp only; rw [riemannBoundaryR_def, (hbd t ht).1, (hbd t ht).2]
    · dsimp only; rw [riemannBoundaryS_def, (hbd t ht).1, (hbd t ht).2]

/-- Reverse $C^1$ equivalence: a $C^1$ solution $(r, s)$ of `SatisfiesRiemannIBVP` with $r < s$
on `halfStripDomain L` induces a positive-density $C^1$ solution $(\rho, u)$ of
`SatisfiesNonhomogEulerIBVP` when $\underline{\rho} \ge 0$ and $\rho_l \ge 0$. -/
theorem satisfiesNonhomogEulerIBVP_of_satisfiesRiemannIBVP {a γ L ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 ≤ ρBar)
    {α ρL uL : ℝ → ℝ} (hρL : ∀ t : ℝ, 0 ≤ t → 0 ≤ ρL t) {r s : ℝ × ℝ → ℝ}
    (hsol : SatisfiesRiemannIBVP a γ L ρBar uBar α ρL uL r s)
    (hrs : ∀ p ∈ halfStripDomain L, r p < s p) :
    SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL
      (fun q ↦ densityOfRiemann a γ (r q) (s q))
      (fun q ↦ velocityOfRiemann (r q) (s q)) ∧
      ∀ p ∈ halfStripDomain L, 0 < densityOfRiemann a γ (r p) (s p) := by
  let Ω := halfStripDomain L
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  obtain ⟨hr_cd, hs_cd, hpde1, hpde2, hinit, hbd⟩ := hsol
  let cFn : ℝ × ℝ → ℝ := fun q ↦ soundSpeedOfRiemann γ (r q) (s q)
  have hc_pos : ∀ p ∈ Ω, 0 < cFn p := fun p hp ↦ soundSpeedOfRiemann_pos hγ (hrs p hp)
  have hc_cd : ContDiffOn ℝ 1 cFn Ω := contDiffOn_const.mul (hs_cd.sub hr_cd)
  let ρ : ℝ × ℝ → ℝ := fun q ↦ densityOfRiemann a γ (r q) (s q)
  let u : ℝ × ℝ → ℝ := fun q ↦ velocityOfRiemann (r q) (s q)
  have hk_pos : 0 < Real.sqrt (a * γ) := Real.sqrt_pos.mpr (mul_pos ha (by linarith))
  have hρ_cd : ContDiffOn ℝ 1 ρ Ω := by
    have heq : ρ = fun q ↦ (cFn q / Real.sqrt (a * γ)) ^ (2 / (γ - 1)) :=
      funext fun q ↦ densityOfRiemann_def a γ (r q) (s q)
    rw [heq]
    exact (hc_cd.div_const _).rpow_const_of_ne fun p hp ↦ (div_pos (hc_pos p hp) hk_pos).ne'
  have hu_cd : ContDiffOn ℝ 1 u Ω := hr_cd.add hs_cd
  have hρ_pos : ∀ p ∈ Ω, 0 < ρ p := fun p hp ↦ densityOfRiemann_pos ha hγ (hrs p hp)
  have hderiv_pow : ∀ p ∈ Ω,
      HasDerivAt (fun z : ℝ ↦ (z / Real.sqrt (a * γ)) ^ (2 / (γ - 1)))
        (((2 / (γ - 1)) * ρ p) / cFn p) (cFn p) := by
    intro p hp
    have hdiv : HasDerivAt (fun z : ℝ ↦ z / Real.sqrt (a * γ))
        (1 / Real.sqrt (a * γ)) (cFn p) :=
      (hasDerivAt_id (cFn p)).div_const _
    have hpow := hdiv.rpow_const (p := 2 / (γ - 1))
      (Or.inl (div_pos (hc_pos p hp) hk_pos).ne')
    refine hpow.congr_deriv ?_
    have hbase_pos : 0 < cFn p / Real.sqrt (a * γ) := div_pos (hc_pos p hp) hk_pos
    have hrpow : (cFn p / Real.sqrt (a * γ)) ^ (2 / (γ - 1) - 1) =
        ρ p / (cFn p / Real.sqrt (a * γ)) := by
      rw [Real.rpow_sub hbase_pos, Real.rpow_one]; rfl
    rw [hrpow]; field_simp [hk_pos.ne', (hc_pos p hp).ne']
  have hpde : ∀ p ∈ Ω,
      (partialT Ω ρ p + partialX Ω (fun q ↦ ρ q * u q) p = 0) ∧
      (partialT Ω (fun q ↦ ρ q * u q) p +
        partialX Ω (fun q ↦ ρ q * u q ^ 2 + isenPressure a γ (ρ q)) p = α p.1 * ρ p * u p) := by
    intro p hp
    have hrd := hr_cd.differentiableOn one_ne_zero p hp
    have hsd := hs_cd.differentiableOn one_ne_zero p hp
    have hcd := hc_cd.differentiableOn one_ne_zero p hp
    have hρd := hρ_cd.differentiableOn one_ne_zero p hp
    have hud := hu_cd.differentiableOn one_ne_zero p hp
    have hρT : partialT Ω ρ p =
        (((2 / (γ - 1)) * ρ p) / cFn p) *
          (((γ - 1) / 2) * (partialT Ω s p - partialT Ω r p)) := by
      have h1 := partialT_comp_scalar hΩ hp (hderiv_pow p hp) hcd
      have h2 : partialT Ω cFn p = ((γ - 1) / 2) * (partialT Ω s p - partialT Ω r p) := by
        have hc_smul := partialT_const_mul hΩ hp ((γ - 1) / 2) (hsd.sub hrd)
        have hc_sub := partialT_sub hΩ hp hsd hrd
        change partialT Ω cFn p = ((γ - 1) / 2) * partialT Ω (fun q ↦ s q - r q) p at hc_smul
        rw [hc_smul, hc_sub]
      change partialT Ω (fun q ↦ (cFn q / Real.sqrt (a * γ)) ^ (2 / (γ - 1))) p = _
      rw [h1, h2]
    have hρX : partialX Ω ρ p =
        (((2 / (γ - 1)) * ρ p) / cFn p) *
          (((γ - 1) / 2) * (partialX Ω s p - partialX Ω r p)) := by
      have h1 := partialX_comp_scalar hΩ hp (hderiv_pow p hp) hcd
      have h2 : partialX Ω cFn p = ((γ - 1) / 2) * (partialX Ω s p - partialX Ω r p) := by
        have hc_smul := partialX_const_mul hΩ hp ((γ - 1) / 2) (hsd.sub hrd)
        have hc_sub := partialX_sub hΩ hp hsd hrd
        change partialX Ω cFn p = ((γ - 1) / 2) * partialX Ω (fun q ↦ s q - r q) p at hc_smul
        rw [hc_smul, hc_sub]
      change partialX Ω (fun q ↦ (cFn q / Real.sqrt (a * γ)) ^ (2 / (γ - 1))) p = _
      rw [h1, h2]
    have huT : partialT Ω u p = partialT Ω r p + partialT Ω s p := partialT_add hΩ hp hrd hsd
    have huX : partialX Ω u p = partialX Ω r p + partialX Ω s p := partialX_add hΩ hp hrd hsd
    have hpd : DifferentiableWithinAt ℝ (fun q ↦ isenPressure a γ (ρ q)) Ω p :=
      (hasDerivAt_isenPressure (hρ_pos p hp)).differentiableAt.comp_differentiableWithinAt p hρd
    have he1 := hpde1 p hp
    have he2 := hpde2 p hp
    rw [lambda1OfRiemann_eq_velocity_sub_soundSpeed] at he1
    rw [lambda2OfRiemann_eq_velocity_add_soundSpeed] at he2
    have hc_eq : isenSoundSpeed a γ (ρ p) = cFn p :=
      isenSoundSpeed_densityOfRiemann ha hγ (hrs p hp)
    have hcsq : isenSoundSpeedSq a γ (ρ p) = cFn p ^ 2 := by
      rw [← hc_eq, isenSoundSpeed_sq (mul_pos ha (by linarith)).le (hρ_pos p hp).le]
    have hcne : cFn p ≠ 0 := (hc_pos p hp).ne'
    have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
    have hu2 : (fun q ↦ u q ^ 2) = fun q ↦ u q * u q := funext fun q ↦ sq (u q)
    have hu2d : DifferentiableWithinAt ℝ (fun q ↦ ρ q * u q ^ 2) Ω p :=
      hρd.mul (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) Ω p from hud.pow 2)
    have hvel : velocityOfRiemann (r p) (s p) = r p + s p := rfl
    have hc_def : soundSpeedOfRiemann γ (r p) (s p) = cFn p := rfl
    rw [hvel, hc_def] at he1 he2
    refine ⟨?_, ?_⟩
    · rw [partialX_mul hΩ hp hρd hud, hρT, hρX, huX]
      change (((2 / (γ - 1)) * ρ p) / cFn p) *
          (((γ - 1) / 2) * (partialT Ω s p - partialT Ω r p)) +
        ((((2 / (γ - 1)) * ρ p) / cFn p) *
          (((γ - 1) / 2) * (partialX Ω s p - partialX Ω r p)) * (r p + s p) +
          ρ p * (partialX Ω r p + partialX Ω s p)) = 0
      field_simp [hcne, hγne]
      linear_combination (ρ p) * (he2 - he1)
    · rw [partialT_mul hΩ hp hρd hud, partialX_add hΩ hp hu2d hpd,
        partialX_mul hΩ hp hρd
          (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) Ω p from hud.pow 2),
        hu2, partialX_mul hΩ hp hud hud,
        partialX_comp_scalar hΩ hp (hasDerivAt_isenPressure (hρ_pos p hp)) hρd, hcsq,
        hρT, hρX, huT, huX]
      have hu_eq : u p = r p + s p := rfl
      rw [hu_eq]
      field_simp [hcne, hγne]
      linear_combination (ρ p * (r p + s p + cFn p)) * he2 +
        (ρ p * (cFn p - (r p + s p))) * he1
  refine ⟨⟨hρ_cd, hu_cd, fun p hp ↦ (hρ_pos p hp).le, fun p hp ↦ (hpde p hp).1,
    fun p hp ↦ (hpde p hp).2, ?_, ?_⟩, hρ_pos⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · dsimp [ρ]; rw [(hinit x hx).1, (hinit x hx).2]
      exact densityOfRiemann_riemannInvariant ha hγ hρBar uBar
    · dsimp [u]; rw [(hinit x hx).1, (hinit x hx).2]
      exact velocityOfRiemann_riemannInvariant a γ ρBar uBar
  · intro t ht
    refine ⟨?_, ?_⟩
    · dsimp [ρ]; rw [(hbd t ht).1, (hbd t ht).2]
      exact densityOfRiemann_riemannInvariant ha hγ (hρL t ht) (uL t)
    · dsimp [u]; rw [(hbd t ht).1, (hbd t ht).2]
      exact velocityOfRiemann_riemannInvariant a γ (ρL t) (uL t)

private lemma pde_perturb_iff_riemann_at {a γ ρBar uBar : ℝ} {α : ℝ → ℝ}
    (hα : Continuous α) {Ω : Set (ℝ × ℝ)} (hΩ : UniqueDiffOn ℝ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    {m0 m1 r s : ℝ × ℝ → ℝ}
    (hr : r = fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m0 q)
    (hs : s = fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m1 q)
    (hm0d : DifferentiableWithinAt ℝ m0 Ω p) (hm1d : DifferentiableWithinAt ℝ m1 Ω p)
    (hlam1 : 0 < lambda1OfRiemann γ (r p) (s p)) (hlam2 : 0 < lambda2OfRiemann γ (r p) (s p)) :
    (partialT Ω r p + lambda1OfRiemann γ (r p) (s p) * partialX Ω r p = α p.1 * (r p + s p) / 2 ∧
     partialT Ω s p + lambda2OfRiemann γ (r p) (s p) * partialX Ω s p = α p.1 * (r p + s p) / 2) ↔
    (partialX Ω m0 p + (1 / lambda1OfRiemann γ (r p) (s p)) * partialT Ω m0 p =
      (α p.1 / (2 * lambda1OfRiemann γ (r p) (s p))) * (m0 p + m1 p) ∧
     partialX Ω m1 p + (1 / lambda2OfRiemann γ (r p) (s p)) * partialT Ω m1 p =
      (α p.1 / (2 * lambda2OfRiemann γ (r p) (s p))) * (m0 p + m1 p)) := by
  have hbgRd : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ ↦ bgRiemannR a γ ρBar uBar α q.1) Ω p :=
    ((contDiff_one_bgRiemannR hα a γ ρBar uBar).comp contDiff_fst).differentiable
      one_ne_zero p |>.differentiableWithinAt
  have hbgSd : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ ↦ bgRiemannS a γ ρBar uBar α q.1) Ω p :=
    ((contDiff_one_bgRiemannS hα a γ ρBar uBar).comp contDiff_fst).differentiable
      one_ne_zero p |>.differentiableWithinAt
  have hrT : partialT Ω r p =
      (α p.1 / 2) * (bgRiemannR a γ ρBar uBar α p.1 + bgRiemannS a γ ρBar uBar α p.1) +
        partialT Ω m0 p := by
    rw [hr, partialT_add hΩ hp hbgRd hm0d,
      partialT_comp_fst hΩ hp (hasDerivAt_bgRiemannR hα a γ ρBar uBar p.1)]
  have hsT : partialT Ω s p =
      (α p.1 / 2) * (bgRiemannR a γ ρBar uBar α p.1 + bgRiemannS a γ ρBar uBar α p.1) +
        partialT Ω m1 p := by
    rw [hs, partialT_add hΩ hp hbgSd hm1d,
      partialT_comp_fst hΩ hp (hasDerivAt_bgRiemannS hα a γ ρBar uBar p.1)]
  have hrX : partialX Ω r p = partialX Ω m0 p := by
    rw [hr, partialX_add hΩ hp hbgRd hm0d,
      partialX_comp_fst hΩ hp (hasDerivAt_bgRiemannR hα a γ ρBar uBar p.1), zero_add]
  have hsX : partialX Ω s p = partialX Ω m1 p := by
    rw [hs, partialX_add hΩ hp hbgSd hm1d,
      partialX_comp_fst hΩ hp (hasDerivAt_bgRiemannS hα a γ ρBar uBar p.1), zero_add]
  have hrp : r p = bgRiemannR a γ ρBar uBar α p.1 + m0 p := by rw [hr]
  have hsp : s p = bgRiemannS a γ ρBar uBar α p.1 + m1 p := by rw [hs]
  rw [hrT, hsT, hrX, hsX, hrp, hsp]
  have h1ne : lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m0 p)
      (bgRiemannS a γ ρBar uBar α p.1 + m1 p) ≠ 0 := by rw [← hrp, ← hsp]; exact hlam1.ne'
  have h2ne : lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m0 p)
      (bgRiemannS a γ ρBar uBar α p.1 + m1 p) ≠ 0 := by rw [← hrp, ← hsp]; exact hlam2.ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hdiv := congr_arg (fun z ↦ z / lambda1OfRiemann γ
        (bgRiemannR a γ ρBar uBar α p.1 + m0 p) (bgRiemannS a γ ρBar uBar α p.1 + m1 p)) h1
      field_simp [h1ne] at hdiv ⊢
      linear_combination hdiv
    · have hdiv := congr_arg (fun z ↦ z / lambda2OfRiemann γ
        (bgRiemannR a γ ρBar uBar α p.1 + m0 p) (bgRiemannS a γ ρBar uBar α p.1 + m1 p)) h2
      field_simp [h2ne] at hdiv ⊢
      linear_combination hdiv
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hmul := congr_arg (fun z ↦ lambda1OfRiemann γ
        (bgRiemannR a γ ρBar uBar α p.1 + m0 p) (bgRiemannS a γ ρBar uBar α p.1 + m1 p) * z) h1
      field_simp [h1ne] at hmul ⊢
      linear_combination hmul
    · have hmul := congr_arg (fun z ↦ lambda2OfRiemann γ
        (bgRiemannR a γ ρBar uBar α p.1 + m0 p) (bgRiemannS a γ ρBar uBar α p.1 + m1 p) * z) h2
      field_simp [h2ne] at hmul ⊢
      linear_combination hmul

private lemma pde_perturb_iff_swapped_at {a γ ρBar uBar : ℝ} {α : ℝ → ℝ}
    (hα : Continuous α) {Ω : Set (ℝ × ℝ)} (hΩ : UniqueDiffOn ℝ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    {m0 m1 r s : ℝ × ℝ → ℝ}
    (hr : r = fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m0 q)
    (hs : s = fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m1 q)
    (hm0d : DifferentiableWithinAt ℝ m0 Ω p) (hm1d : DifferentiableWithinAt ℝ m1 Ω p)
    (hlam1 : 0 < lambda1OfRiemann γ (r p) (s p)) (hlam2 : 0 < lambda2OfRiemann γ (r p) (s p)) :
    (partialX Ω m0 p + (1 / lambda1OfRiemann γ (r p) (s p)) * partialT Ω m0 p =
      (α p.1 / (2 * lambda1OfRiemann γ (r p) (s p))) * (m0 p + m1 p) ∧
     partialX Ω m1 p + (1 / lambda2OfRiemann γ (r p) (s p)) * partialT Ω m1 p =
      (α p.1 / (2 * lambda2OfRiemann γ (r p) (s p))) * (m0 p + m1 p)) ↔
    (partialX Ω r p + (1 / lambda1OfRiemann γ (r p) (s p)) * partialT Ω r p =
      α p.1 * (r p + s p) / (2 * lambda1OfRiemann γ (r p) (s p)) ∧
     partialX Ω s p + (1 / lambda2OfRiemann γ (r p) (s p)) * partialT Ω s p =
      α p.1 * (r p + s p) / (2 * lambda2OfRiemann γ (r p) (s p))) := by
  have hiff := pde_perturb_iff_riemann_at hα hΩ hp hr hs hm0d hm1d hlam1 hlam2
  rw [← hiff]
  have h1ne : lambda1OfRiemann γ (r p) (s p) ≠ 0 := hlam1.ne'
  have h2ne : lambda2OfRiemann γ (r p) (s p) ≠ 0 := hlam2.ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hdiv := congr_arg (fun z ↦ z / lambda1OfRiemann γ (r p) (s p)) h1
      field_simp [h1ne] at hdiv ⊢
      linear_combination hdiv
    · have hdiv := congr_arg (fun z ↦ z / lambda2OfRiemann γ (r p) (s p)) h2
      field_simp [h2ne] at hdiv ⊢
      linear_combination hdiv
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hmul := congr_arg (fun z ↦ lambda1OfRiemann γ (r p) (s p) * z) h1
      field_simp [h1ne] at hmul ⊢
      linear_combination hmul
    · have hmul := congr_arg (fun z ↦ lambda2OfRiemann γ (r p) (s p) * z) h2
      field_simp [h2ne] at hmul ⊢
      linear_combination hmul

/-- Forward equivalence: a supersonic $C^1$ solution $(r, s)$ of `SatisfiesRiemannIBVP` gives a
solution $m = (r - r_\alpha, s - s_\alpha)^T$ of `SatisfiesPerturbationPDEOn` on
`halfStripDomain L`. -/
theorem satisfiesPerturbationPDEOn_of_satisfiesRiemannIBVP {a γ L ρBar uBar : ℝ}
    (hL : 0 < L) {α ρL uL : ℝ → ℝ} (hα : Continuous α) {r s : ℝ × ℝ → ℝ}
    (hsol : SatisfiesRiemannIBVP a γ L ρBar uBar α ρL uL r s)
    (hsup : ∀ p ∈ halfStripDomain L,
      0 < lambda1OfRiemann γ (r p) (s p) ∧ 0 < lambda2OfRiemann γ (r p) (s p)) :
    let m := fun q ↦ vec2OfComponents (r q - bgRiemannR a γ ρBar uBar α q.1)
      (s q - bgRiemannS a γ ρBar uBar α q.1)
    SatisfiesPerturbationPDEOn a γ ρBar uBar α (halfStripDomain L) m ∧
    (∀ x ∈ Set.Icc 0 L, m (0, x) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → m (t, 0) =
      vec2OfComponents (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
        (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t)) := by
  let Ω := halfStripDomain L
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  obtain ⟨hr_cd, hs_cd, hpde1, hpde2, hinit, hbd⟩ := hsol
  let m0 : ℝ × ℝ → ℝ := fun q ↦ r q - bgRiemannR a γ ρBar uBar α q.1
  let m1 : ℝ × ℝ → ℝ := fun q ↦ s q - bgRiemannS a γ ρBar uBar α q.1
  let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ vec2OfComponents (m0 q) (m1 q)
  have hm0_cd : ContDiffOn ℝ 1 m0 Ω :=
    hr_cd.sub ((contDiff_one_bgRiemannR hα a γ ρBar uBar).comp_contDiffOn contDiff_fst.contDiffOn)
  have hm1_cd : ContDiffOn ℝ 1 m1 Ω :=
    hs_cd.sub ((contDiff_one_bgRiemannS hα a γ ρBar uBar).comp_contDiffOn contDiff_fst.contDiffOn)
  have hm_cd : ContDiffOn ℝ 1 m Ω := contDiffOn_vec2OfComponents hm0_cd hm1_cd
  have hr_eq : r = fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m0 q := funext fun q ↦ by simp [m0]
  have hs_eq : s = fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m1 q := funext fun q ↦ by simp [m1]
  refine ⟨⟨hm_cd, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun x hx ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [m, m0, m1] using hsup p hp
  · have hmd := hm_cd.differentiableOn one_ne_zero p hp
    have hm0d := hm0_cd.differentiableOn one_ne_zero p hp
    have hm1d := hm1_cd.differentiableOn one_ne_zero p hp
    have hiff := pde_perturb_iff_riemann_at hα hΩ hp hr_eq hs_eq hm0d hm1d
      (hsup p hp).1 (hsup p hp).2
    have hpde := hiff.mp ⟨hpde1 p hp, hpde2 p hp⟩
    rw [partialT_euclidean2_apply hΩ hp hmd 0, partialT_euclidean2_apply hΩ hp hmd 1,
      partialX_euclidean2_apply hΩ hp hmd 0, partialX_euclidean2_apply hΩ hp hmd 1]
    simpa [m, m0, m1] using hpde
  · dsimp [m, m0, m1]; rw [(hinit x hx).1, (hinit x hx).2]; simp
  · dsimp [m, m0, m1]; rw [(hbd t ht).1, (hbd t ht).2]

/-- Reverse equivalence: a $C^1$ solution $m$ of `SatisfiesPerturbationPDEOn` on
`halfStripDomain L` with matching initial and boundary data induces a supersonic $C^1$ solution
$(r, s)$ of `SatisfiesRiemannIBVP`. -/
theorem satisfiesRiemannIBVP_of_satisfiesPerturbationPDEOn {a γ L ρBar uBar : ℝ}
    (hL : 0 < L) {α ρL uL : ℝ → ℝ} (hα : Continuous α)
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α (halfStripDomain L) m)
    (hinit : ∀ x ∈ Set.Icc 0 L, m (0, x) = 0)
    (hbd : ∀ t : ℝ, 0 ≤ t → m (t, 0) =
      vec2OfComponents (riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t)
        (riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t)) :
    let r := fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m q 0
    let s := fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m q 1
    SatisfiesRiemannIBVP a γ L ρBar uBar α ρL uL r s ∧
      ∀ p ∈ halfStripDomain L, 0 < lambda1OfRiemann γ (r p) (s p) ∧
        0 < lambda2OfRiemann γ (r p) (s p) := by
  let Ω := halfStripDomain L
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_halfStripDomain hL
  obtain ⟨hm_cd, hsup, hpde⟩ := hm
  let m0 : ℝ × ℝ → ℝ := fun q ↦ m q 0
  let m1 : ℝ × ℝ → ℝ := fun q ↦ m q 1
  let r : ℝ × ℝ → ℝ := fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m0 q
  let s : ℝ × ℝ → ℝ := fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m1 q
  have hm0_cd : ContDiffOn ℝ 1 m0 Ω := contDiffOn_coord_of_euclidean2 hm_cd 0
  have hm1_cd : ContDiffOn ℝ 1 m1 Ω := contDiffOn_coord_of_euclidean2 hm_cd 1
  have hr_cd : ContDiffOn ℝ 1 r Ω :=
    ((contDiff_one_bgRiemannR hα a γ ρBar uBar).comp_contDiffOn contDiff_fst.contDiffOn).add hm0_cd
  have hs_cd : ContDiffOn ℝ 1 s Ω :=
    ((contDiff_one_bgRiemannS hα a γ ρBar uBar).comp_contDiffOn contDiff_fst.contDiffOn).add hm1_cd
  have hr_eq : r = fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m0 q := rfl
  have hs_eq : s = fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m1 q := rfl
  have hpdeR : ∀ p ∈ Ω,
      (partialT Ω r p + lambda1OfRiemann γ (r p) (s p) * partialX Ω r p = α p.1 * (r p + s p) / 2) ∧
      (partialT Ω s p + lambda2OfRiemann γ (r p) (s p) * partialX Ω s p =
        α p.1 * (r p + s p) / 2) := by
    intro p hp
    have hmd := hm_cd.differentiableOn one_ne_zero p hp
    have hm0d := hm0_cd.differentiableOn one_ne_zero p hp
    have hm1d := hm1_cd.differentiableOn one_ne_zero p hp
    have hiff := pde_perturb_iff_riemann_at hα hΩ hp hr_eq hs_eq hm0d hm1d
      (hsup p hp).1 (hsup p hp).2
    refine hiff.mpr ?_
    have hpm := hpde p hp
    rw [partialT_euclidean2_apply hΩ hp hmd 0, partialT_euclidean2_apply hΩ hp hmd 1,
      partialX_euclidean2_apply hΩ hp hmd 0, partialX_euclidean2_apply hΩ hp hmd 1] at hpm
    exact hpm
  refine ⟨⟨hr_cd, hs_cd, fun p hp ↦ (hpdeR p hp).1, fun p hp ↦ (hpdeR p hp).2, ?_, ?_⟩, hsup⟩
  · intro x hx; dsimp [r, s, m0, m1]; rw [hinit x hx]; simp
  · intro t ht; dsimp [r, s, m0, m1]; rw [hbd t ht]; simp

/-- Equivalence between `SatisfiesPerturbationPDEOn` on `fullStripDomain L` and
`SatisfiesSwappedRiemannCauchy` on $\mathbb{R} \times [0, L]$. -/
theorem satisfiesPerturbationPDEOn_iff_satisfiesSwappedRiemannCauchy {a γ L ρBar uBar : ℝ}
    (hL : 0 < L) {α ρL uL : ℝ → ℝ} (hα : Continuous α)
    (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :
    (SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m ∧
      ∀ t : ℝ, m (t, 0) = perturbationStarBoundary a γ ρBar uBar α ρL uL t) ↔
    SatisfiesSwappedRiemannCauchy a γ L ρBar uBar α ρL uL
      (fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m q 0)
      (fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m q 1) := by
  let Ω := fullStripDomain L
  have hΩ : UniqueDiffOn ℝ Ω := uniqueDiffOn_fullStripDomain hL
  let m0 : ℝ × ℝ → ℝ := fun q ↦ m q 0
  let m1 : ℝ × ℝ → ℝ := fun q ↦ m q 1
  let r : ℝ × ℝ → ℝ := fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m0 q
  let s : ℝ × ℝ → ℝ := fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m1 q
  have hr_eq : r = fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m0 q := rfl
  have hs_eq : s = fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m1 q := rfl
  have hbgR_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ bgRiemannR a γ ρBar uBar α q.1) Ω :=
    (contDiff_one_bgRiemannR hα a γ ρBar uBar).comp_contDiffOn contDiff_fst.contDiffOn
  have hbgS_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ bgRiemannS a γ ρBar uBar α q.1) Ω :=
    (contDiff_one_bgRiemannS hα a γ ρBar uBar).comp_contDiffOn contDiff_fst.contDiffOn
  constructor
  · rintro ⟨⟨hm_cd, hsup, hpde⟩, hbd⟩
    have hm0_cd := contDiffOn_coord_of_euclidean2 hm_cd 0
    have hm1_cd := contDiffOn_coord_of_euclidean2 hm_cd 1
    refine ⟨hbgR_cd.add hm0_cd, hbgS_cd.add hm1_cd, hsup, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_⟩
    · have hmd := hm_cd.differentiableOn one_ne_zero p hp
      have hm0d := hm0_cd.differentiableOn one_ne_zero p hp
      have hm1d := hm1_cd.differentiableOn one_ne_zero p hp
      have hiff := pde_perturb_iff_swapped_at hα hΩ hp hr_eq hs_eq hm0d hm1d
        (hsup p hp).1 (hsup p hp).2
      have hpm := hpde p hp
      rw [partialT_euclidean2_apply hΩ hp hmd 0, partialT_euclidean2_apply hΩ hp hmd 1,
        partialX_euclidean2_apply hΩ hp hmd 0, partialX_euclidean2_apply hΩ hp hmd 1] at hpm
      exact (hiff.mp hpm).1
    · have hmd := hm_cd.differentiableOn one_ne_zero p hp
      have hm0d := hm0_cd.differentiableOn one_ne_zero p hp
      have hm1d := hm1_cd.differentiableOn one_ne_zero p hp
      have hiff := pde_perturb_iff_swapped_at hα hΩ hp hr_eq hs_eq hm0d hm1d
        (hsup p hp).1 (hsup p hp).2
      have hpm := hpde p hp
      rw [partialT_euclidean2_apply hΩ hp hmd 0, partialT_euclidean2_apply hΩ hp hmd 1,
        partialX_euclidean2_apply hΩ hp hmd 0, partialX_euclidean2_apply hΩ hp hmd 1] at hpm
      exact (hiff.mp hpm).2
    · intro t
      dsimp only [r, s, m0, m1]
      rw [hbd t, perturbationStarBoundary_def, riemannStarR_def, riemannStarS_def]
      split_ifs <;> simp
  · rintro ⟨hr_cd, hs_cd, hsup, hpde1, hpde2, hbd⟩
    have hm0_cd : ContDiffOn ℝ 1 m0 Ω := by
      have heq : m0 = fun q ↦ r q - bgRiemannR a γ ρBar uBar α q.1 :=
        funext fun q ↦ by simp [r, m0]
      rw [heq]; exact hr_cd.sub hbgR_cd
    have hm1_cd : ContDiffOn ℝ 1 m1 Ω := by
      have heq : m1 = fun q ↦ s q - bgRiemannS a γ ρBar uBar α q.1 :=
        funext fun q ↦ by simp [s, m1]
      rw [heq]; exact hs_cd.sub hbgS_cd
    have hm_cd : ContDiffOn ℝ 1 m Ω := by
      have heq : m = fun q ↦ vec2OfComponents (m0 q) (m1 q) :=
        funext fun q ↦ (vec2OfComponents_eta (m q)).symm
      rw [heq]; exact contDiffOn_vec2OfComponents hm0_cd hm1_cd
    refine ⟨⟨hm_cd, hsup, fun p hp ↦ ?_⟩, fun t ↦ ?_⟩
    · have hmd := hm_cd.differentiableOn one_ne_zero p hp
      have hm0d := hm0_cd.differentiableOn one_ne_zero p hp
      have hm1d := hm1_cd.differentiableOn one_ne_zero p hp
      have hiff := pde_perturb_iff_swapped_at hα hΩ hp hr_eq hs_eq hm0d hm1d
        (hsup p hp).1 (hsup p hp).2
      rw [partialT_euclidean2_apply hΩ hp hmd 0, partialT_euclidean2_apply hΩ hp hmd 1,
        partialX_euclidean2_apply hΩ hp hmd 0, partialX_euclidean2_apply hΩ hp hmd 1]
      exact hiff.mpr ⟨hpde1 p hp, hpde2 p hp⟩
    · rw [← vec2OfComponents_eta (m (t, 0)), perturbationStarBoundary_def]
      have hbt := hbd t
      rw [riemannStarR_def, riemannStarS_def] at hbt
      have hbt1 : bgRiemannR a γ ρBar uBar α t + m (t, 0) 0 =
          if 0 < t then riemannBoundaryR a γ ρL uL t else bgRiemannR a γ ρBar uBar α t := hbt.1
      have hbt2 : bgRiemannS a γ ρBar uBar α t + m (t, 0) 1 =
          if 0 < t then riemannBoundaryS a γ ρL uL t else bgRiemannS a γ ρBar uBar α t := hbt.2
      split_ifs with ht
      · simp only [ht, ↓reduceIte] at hbt1 hbt2
        have h0 : m (t, 0) 0 = riemannBoundaryR a γ ρL uL t - bgRiemannR a γ ρBar uBar α t := by
          linarith
        have h1 : m (t, 0) 1 = riemannBoundaryS a γ ρL uL t - bgRiemannS a γ ρBar uBar α t := by
          linarith
        rw [h0, h1]
      · simp only [ht, ↓reduceIte] at hbt1 hbt2
        have h0 : m (t, 0) 0 = 0 := by linarith
        have h1 : m (t, 0) 1 = 0 := by linarith
        rw [h0, h1, vec2OfComponents_zero_zero]

end C1Equivalences

end Papers.arxiv_2207_09116

end

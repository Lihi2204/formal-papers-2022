module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1), https://arxiv.org/abs/2212.08828,
   DOI: https://doi.org/10.1007/s40818-025-00228-w. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2212_08828.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Balance Laws, Section 5 Determinant Null Forms, and Eq. (6.2)

This module formalizes the sound Section 3 balance laws ("law of equilibrium"), the Section 5
null-form determinant identities, and the Hessian determinant identity `(6.2)` under standard Lean
axioms.

## Main declarations

- `balanceLaw_ph1`, `balanceLaw_ph2`: first-order energy and momentum balance laws `(3.2)` and
  `(3.4)`.
- `firstTimeDeriv_flux_eq`, `firstTimeDeriv_pde_eq`: differentiated flux formulas and equations
  `(3.5)`--`(3.6)`.
- `firstSpaceDeriv_flux_eq`, `firstSpaceDeriv_pde_eq`: differentiated flux formulas and equations
  `(3.7)`--`(3.8)`.
- `balanceW1`, `balanceLaw_ph3`, `balanceW1_eq_simplified`: second-order balance law `(3.10)`
  and the corrected simplified `W¹` identity (with the factor `1 / 2` restored).
- `matA`, `matALeading`, `detA_leading_eq`, `detA_leading_nonneg`, `detA_decomp`: matrix `A`
  leading null-form identity and nonnegativity.
- `matB`, `matBLeading`, `matBSub`, `detB_leading_eq`, `detB_leading_nonneg`, `detB_sub_eq`,
  `detB_decomp`: matrix `B` leading null-form square identity (with `1 / Δ³` restored) and
  subleading factorization.
- `matDLeading`, `detD_leading_eq`, `detD_leading_nonneg`: matrix `D` leading null-form
  sum-of-squares identity (with the missing square restored).
- `hessian_det_identity`: Hessian determinant identities `(6.2)` (with the corrected `+` sign in
  the second equality).
-/

public section

namespace Papers.arxiv_2212_08828

open Set Filter Topology

/-! ### Private Derivative and Regularity Helpers -/

private lemma hasDerivWithinAt_radialDelta_t {T : ℝ} {u : ℝ → ℝ → ℝ}
    {t r pt pr ptt ptr : ℝ}
    (hpt : HasDerivWithinAt (fun s ↦ dtW T u s r) ptt (Icc 0 T) t)
    (hpr : HasDerivWithinAt (fun s ↦ dr u s r) ptr (Icc 0 T) t)
    (hpt0 : dtW T u t r = pt) (hpr0 : dr u t r = pr) :
    HasDerivWithinAt (fun s ↦ radialDelta T u s r) (2 * pr * ptr - 2 * pt * ptt) (Icc 0 T) t := by
  have heq : (fun s ↦ radialDelta T u s r) =
      fun s ↦ 1 + (dr u s r) ^ 2 - (dtW T u s r) ^ 2 := by
    ext s; exact radialDelta_def T u s r
  rw [heq]
  have h1 : HasDerivWithinAt (fun s ↦ (dr u s r) ^ 2) (2 * pr * ptr) (Icc 0 T) t := by
    convert hpr.pow 2 using 1; rw [hpr0]; ring
  have h2 : HasDerivWithinAt (fun s ↦ (dtW T u s r) ^ 2) (2 * pt * ptt) (Icc 0 T) t := by
    convert hpt.pow 2 using 1; rw [hpt0]; ring
  convert ((hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).add h1).sub h2 using 1
  ring

private lemma hasDerivAt_radialDelta_r {T : ℝ} {u : ℝ → ℝ → ℝ}
    {t r pt pr ptr prr : ℝ}
    (hpt : HasDerivAt (fun ρ ↦ dtW T u t ρ) ptr r)
    (hpr : HasDerivAt (fun ρ ↦ dr u t ρ) prr r)
    (hpt0 : dtW T u t r = pt) (hpr0 : dr u t r = pr) :
    HasDerivAt (fun ρ ↦ radialDelta T u t ρ) (2 * pr * prr - 2 * pt * ptr) r := by
  have heq : (fun ρ ↦ radialDelta T u t ρ) =
      fun ρ ↦ 1 + (dr u t ρ) ^ 2 - (dtW T u t ρ) ^ 2 := by
    ext ρ; exact radialDelta_def T u t ρ
  rw [heq]
  have h1 : HasDerivAt (fun ρ ↦ (dr u t ρ) ^ 2) (2 * pr * prr) r := by
    convert hpr.pow 2 using 1; rw [hpr0]; ring
  have h2 : HasDerivAt (fun ρ ↦ (dtW T u t ρ) ^ 2) (2 * pt * ptr) r := by
    convert hpt.pow 2 using 1; rw [hpt0]; ring
  convert ((hasDerivAt_const r (1 : ℝ)).add h1).sub h2 using 1
  ring

private lemma hasDerivWithinAt_inv_r_sqrt_t {T : ℝ} {u : ℝ → ℝ → ℝ} {t r : ℝ}
    (hΔ : 0 < radialDelta T u t r) (hr : r ≠ 0)
    (hpt : HasDerivWithinAt (fun s ↦ dtW T u s r) (dttW T u t r) (Icc 0 T) t)
    (hpr : HasDerivWithinAt (fun s ↦ dr u s r) (dtrW T u t r) (Icc 0 T) t) :
    HasDerivWithinAt (fun s ↦ 1 / (r * Real.sqrt (radialDelta T u s r)))
      (derivWithin (fun s ↦ 1 / (r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t)
      (Icc 0 T) t := by
  have hΔt := hasDerivWithinAt_radialDelta_t hpt hpr rfl rfl
  have hsq : HasDerivWithinAt (fun s ↦ r * Real.sqrt (radialDelta T u s r)) _ (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T) r).mul (hΔt.sqrt hΔ.ne')
  have hden : r * Real.sqrt (radialDelta T u t r) ≠ 0 :=
    mul_ne_zero hr (Real.sqrt_pos.mpr hΔ).ne'
  exact ((hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).div hsq hden).differentiableWithinAt
    |>.hasDerivWithinAt

private lemma hasDerivAt_inv_r_sqrt_r {T : ℝ} {u : ℝ → ℝ → ℝ} {t r : ℝ}
    (hΔ : 0 < radialDelta T u t r) (hr : r ≠ 0)
    (hpt : HasDerivAt (fun ρ ↦ dtW T u t ρ) (dtrW T u t r) r)
    (hpr : HasDerivAt (fun ρ ↦ dr u t ρ) (drr u t r) r) :
    HasDerivAt (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ)))
      (deriv (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ))) r) r := by
  have hΔr := hasDerivAt_radialDelta_r hpt hpr rfl rfl
  have hsq : HasDerivAt (fun ρ ↦ ρ * Real.sqrt (radialDelta T u t ρ)) _ r :=
    (hasDerivAt_id r).mul (hΔr.sqrt hΔ.ne')
  have hden : r * Real.sqrt (radialDelta T u t r) ≠ 0 :=
    mul_ne_zero hr (Real.sqrt_pos.mpr hΔ).ne'
  exact ((hasDerivAt_const r (1 : ℝ)).div hsq hden).differentiableAt.hasDerivAt

private lemma pde14_flux_derivs {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t =
      r ^ 2 * (dttW T u t r * (1 / (r * Real.sqrt (radialDelta T u t r))) +
        dtW T u t r *
          derivWithin (fun s ↦ 1 / (r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t) ∧
    deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
      (2 * r * dr u t r + r ^ 2 * drr u t r) * (1 / (r * Real.sqrt (radialDelta T u t r))) +
        r ^ 2 * dr u t r * deriv (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ))) r := by
  obtain ⟨_, _, hdtt, hdr_t, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have huniq_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr.le
  have hwt := hasDerivWithinAt_inv_r_sqrt_t hΔ hr.ne' (hdtt t ht r) (hdr_t t ht r)
  have hwr := hasDerivAt_inv_r_sqrt_r hΔ hr.ne' (hdtr t ht r) (hdrr t ht r)
  constructor
  · have heq : (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) =
        fun s ↦ r ^ 2 * (dtW T u s r * (1 / (r * Real.sqrt (radialDelta T u s r)))) := by
      ext s; field_simp [hr.ne']
    rw [heq]
    exact (((hdtt t ht r).mul hwt).const_mul (r ^ 2)).derivWithin huniq_t
  · have heq : (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) =
        fun ρ ↦ ρ ^ 2 * dr u t ρ * (1 / (ρ * Real.sqrt (radialDelta T u t ρ))) := by
      ext ρ
      by_cases hρ : ρ = 0
      · simp [hρ]
      · field_simp [hρ]
    rw [heq]
    have hpow : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hprod : HasDerivAt
        (fun ρ ↦ ρ ^ 2 * dr u t ρ * (1 / (ρ * Real.sqrt (radialDelta T u t ρ))))
        ((2 * r * dr u t r + r ^ 2 * drr u t r) * (1 / (r * Real.sqrt (radialDelta T u t r))) +
          r ^ 2 * dr u t r * deriv (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ))) r) r := by
      convert (hpow.mul (hdrr t ht r)).mul hwr using 1
    exact hprod.deriv

private lemma derivWithin_t_contDiffOn {T : ℝ} {g gt : ℝ → ℝ → ℝ} {m : ℕ} (hT : 0 < T)
    (hg : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry g) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hgt : ∀ t r, gt t r = derivWithin (fun s ↦ g s r) (Icc 0 T) t) :
    ContDiffOn ℝ m (Function.uncurry gt) (Icc 0 T ×ˢ (univ : Set ℝ)) := by
  have huniq_t : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have huniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) := huniq_t.prod uniqueDiffOn_univ
  have hfd := hg.fderivWithin huniq (m := m) (by norm_cast)
  refine (hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
  intro p hp
  have hdf := (hg.differentiableOn (by norm_cast) p hp).hasFDerivWithinAt
  have hm : HasDerivWithinAt (fun s ↦ (s, p.2)) (1, 0) (Icc 0 T) p.1 :=
    (hasDerivWithinAt_id p.1 (Icc 0 T)).prodMk (hasDerivWithinAt_const p.1 (Icc 0 T) p.2)
  rw [Function.uncurry_apply_pair, hgt]
  exact (hdf.comp_hasDerivWithinAt p.1 hm
    (fun s (hs : s ∈ Icc 0 T) ↦
      (⟨hs, mem_univ p.2⟩ : (s, p.2) ∈ Icc 0 T ×ˢ (univ : Set ℝ)))).derivWithin
    (huniq_t p.1 hp.1)

private lemma deriv_r_contDiffOn {T : ℝ} {g gr : ℝ → ℝ → ℝ} {m : ℕ} (hT : 0 < T)
    (hg : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry g) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hgr : ∀ t r, gr t r = deriv (fun ρ ↦ g t ρ) r) :
    ContDiffOn ℝ m (Function.uncurry gr) (Icc 0 T ×ˢ (univ : Set ℝ)) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hfd := hg.fderivWithin huniq (m := m) (by norm_cast)
  refine (hfd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
  intro p hp
  have hdf := (hg.differentiableOn (by norm_cast) p hp).hasFDerivWithinAt
  have hm : HasDerivAt (fun ρ ↦ (p.1, ρ)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  rw [Function.uncurry_apply_pair, hgr]
  exact (hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt p.2
    (hm.hasDerivWithinAt (s := univ))
    (fun ρ _ ↦ (⟨hp.1, mem_univ ρ⟩ : (p.1, ρ) ∈ Icc 0 T ×ˢ (univ : Set ℝ))))).deriv

private lemma contDiffOn_c3_bundle {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) :
    ContDiffOn ℝ 2 (Function.uncurry (dtW T u)) (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ 2 (Function.uncurry (dr u)) (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ 1 (Function.uncurry (dttW T u)) (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ 1 (Function.uncurry (dtrW T u)) (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ 1 (Function.uncurry (drr u)) (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ 2 (Function.uncurry (radialDelta T u)) (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ 2 (fun p ↦ Real.sqrt (Function.uncurry (radialDelta T u) p))
      (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ 1
      (fun p ↦ Function.uncurry (radialDelta T u) p *
        Real.sqrt (Function.uncurry (radialDelta T u) p)) (Icc 0 T ×ˢ Ioi (0 : ℝ)) ∧
    (∀ p ∈ Icc 0 T ×ˢ Ioi (0 : ℝ),
      Function.uncurry (radialDelta T u) p *
        Real.sqrt (Function.uncurry (radialDelta T u) p) ≠ 0) := by
  have hdt_c2 := derivWithin_t_contDiffOn (m := 2) hT hu (dtW_def T u)
  have hdr_c2 := deriv_r_contDiffOn (m := 2) hT hu (dr_def u)
  have hdtt_c1 := derivWithin_t_contDiffOn (m := 1) hT hdt_c2 (dttW_def T u)
  have hdtr_c1 := deriv_r_contDiffOn (m := 1) hT hdt_c2 (dtrW_def T u)
  have hdrr_c1 := deriv_r_contDiffOn (m := 1) hT hdr_c2 (drr_def u)
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Ioi (0 : ℝ)
  have hsub : S ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := prod_mono Subset.rfl (subset_univ _)
  have hdtS := hdt_c2.mono hsub
  have hdrS := hdr_c2.mono hsub
  have hΔ_c2 : ContDiffOn ℝ 2 (Function.uncurry (radialDelta T u)) S := by
    have heq : Function.uncurry (radialDelta T u) =
        fun p ↦ 1 + (Function.uncurry (dr u) p) ^ 2 - (Function.uncurry (dtW T u) p) ^ 2 := by
      ext p; exact radialDelta_def T u p.1 p.2
    rw [heq]; exact (contDiffOn_const.add (hdrS.pow 2)).sub (hdtS.pow 2)
  have hΔ_ne : ∀ p ∈ S, radialDelta T u p.1 p.2 ≠ 0 := fun p hp ↦
    ((isTimelike_iff T u).mp htl p.1 hp.1 p.2 hp.2.le).ne'
  have hsq_c2 : ContDiffOn ℝ 2 (fun p ↦ Real.sqrt (Function.uncurry (radialDelta T u) p)) S :=
    hΔ_c2.sqrt hΔ_ne
  have hden_c1 : ContDiffOn ℝ 1
      (fun p ↦ Function.uncurry (radialDelta T u) p *
        Real.sqrt (Function.uncurry (radialDelta T u) p)) S :=
    (hΔ_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).mul
      (hsq_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide))
  have hden_ne : ∀ p ∈ S,
      Function.uncurry (radialDelta T u) p *
        Real.sqrt (Function.uncurry (radialDelta T u) p) ≠ 0 := fun p hp ↦
    mul_ne_zero (hΔ_ne p hp)
      (Real.sqrt_pos.mpr ((isTimelike_iff T u).mp htl p.1 hp.1 p.2 hp.2.le)).ne'
  exact ⟨hdtS, hdrS, hdtt_c1.mono hsub, hdtr_c1.mono hsub, hdrr_c1.mono hsub,
    hΔ_c2, hsq_c2, hden_c1, hden_ne⟩

private lemma diffWithinAt_t_of_contDiffOn1 {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ Ioi (0 : ℝ)))
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    DifferentiableWithinAt ℝ (fun s ↦ f (s, r)) (Icc 0 T) t := by
  have hdf := (hf.differentiableOn (by decide) (t, r) ⟨ht, hr⟩).hasFDerivWithinAt
  have hm : HasDerivWithinAt (fun s ↦ (s, r)) (1, 0) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk (hasDerivWithinAt_const t (Icc 0 T) r)
  exact (hdf.comp_hasDerivWithinAt t hm
    (fun s (hs : s ∈ Icc 0 T) ↦
      (⟨hs, hr⟩ : (s, r) ∈ Icc 0 T ×ˢ Ioi (0 : ℝ)))).differentiableWithinAt

private lemma diffAt_r_of_contDiffOn1 {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ Ioi (0 : ℝ)))
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    DifferentiableAt ℝ (fun ρ ↦ f (t, ρ)) r := by
  have hdf := (hf.differentiableOn (by decide) (t, r) ⟨ht, hr⟩).hasFDerivWithinAt
  have hm : HasDerivWithinAt (fun ρ ↦ (t, ρ)) (0, 1) (Ioi 0) r :=
    (hasDerivWithinAt_const r (Ioi 0) t).prodMk (hasDerivWithinAt_id r (Ioi 0))
  exact ((hdf.comp_hasDerivWithinAt r hm
    (fun ρ (hρ : ρ ∈ Ioi 0) ↦ (⟨ht, hρ⟩ : (t, ρ) ∈ Icc 0 T ×ˢ Ioi (0 : ℝ)))).hasDerivAt
    (Ioi_mem_nhds hr)).differentiableAt

private lemma mixed_partials_eq_Icc_Ioi {T : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Icc 0 T ×ˢ Ioi (0 : ℝ)))
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    derivWithin (fun s ↦ deriv (fun ρ ↦ f s ρ) r) (Icc 0 T) t =
      deriv (fun ρ ↦ derivWithin (fun s ↦ f s ρ) (Icc 0 T) t) r := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Ioi (0 : ℝ)
  have huniq_t : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have huniq : UniqueDiffOn ℝ S := huniq_t.prod (uniqueDiffOn_Ioi 0)
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry f) S) S :=
    hf.fderivWithin huniq (m := 1) (by decide)
  let ft : ℝ × ℝ → ℝ := fun p ↦ derivWithin (fun s' ↦ f s' p.2) (Icc 0 T) p.1
  let fr : ℝ × ℝ → ℝ := fun p ↦ deriv (fun ρ' ↦ f p.1 ρ') p.2
  have hft_eq : ∀ p ∈ S, ft p = fderivWithin ℝ (Function.uncurry f) S p (1, 0) := by
    intro p hp
    have hdf := (hf.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivWithinAt (fun s ↦ (s, p.2)) (1, 0) (Icc 0 T) p.1 :=
      (hasDerivWithinAt_id p.1 (Icc 0 T)).prodMk (hasDerivWithinAt_const p.1 (Icc 0 T) p.2)
    exact (hdf.comp_hasDerivWithinAt p.1 hm
      (fun s (hs : s ∈ Icc 0 T) ↦ (⟨hs, hp.2⟩ : (s, p.2) ∈ S))).derivWithin (huniq_t p.1 hp.1)
  have hfr_eq : ∀ p ∈ S, fr p = fderivWithin ℝ (Function.uncurry f) S p (0, 1) := by
    intro p hp
    have hdf := (hf.differentiableOn (by decide) p hp).hasFDerivWithinAt
    have hm : HasDerivWithinAt (fun ρ ↦ (p.1, ρ)) (0, 1) (Ioi 0) p.2 :=
      (hasDerivWithinAt_const p.2 (Ioi 0) p.1).prodMk (hasDerivWithinAt_id p.2 (Ioi 0))
    exact ((hdf.comp_hasDerivWithinAt p.2 hm
      (fun ρ (hρ : ρ ∈ Ioi 0) ↦ (⟨hp.1, hρ⟩ : (p.1, ρ) ∈ S))).hasDerivAt
      (Ioi_mem_nhds hp.2)).deriv
  have hft_c1 : ContDiffOn ℝ 1 ft S :=
    (hfderiv_c1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr hft_eq
  have hfr_c1 : ContDiffOn ℝ 1 fr S :=
    (hfderiv_c1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr hfr_eq
  have hcont_lhs : ContinuousOn (fun s ↦ derivWithin (fun s' ↦ fr (s', r)) (Icc 0 T) s)
      (Icc 0 T) := by
    have hfd := (hfr_c1.fderivWithin huniq (m := 0) (by decide)).continuousOn
    have hm : ContinuousOn (fun s ↦ (s, r)) (Icc 0 T) := continuousOn_id.prodMk continuousOn_const
    refine ((hfd.comp hm (fun s hs ↦ ⟨hs, hr⟩)).clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
    intro s hs
    have hdf := (hfr_c1.differentiableOn (by decide) (s, r) ⟨hs, hr⟩).hasFDerivWithinAt
    have hms : HasDerivWithinAt (fun s' ↦ (s', r)) (1, 0) (Icc 0 T) s :=
      (hasDerivWithinAt_id s (Icc 0 T)).prodMk (hasDerivWithinAt_const s (Icc 0 T) r)
    exact (hdf.comp_hasDerivWithinAt s hms
      (fun s' (hs' : s' ∈ Icc 0 T) ↦ (⟨hs', hr⟩ : (s', r) ∈ S))).derivWithin (huniq_t s hs)
  have hcont_rhs : ContinuousOn (fun s ↦ deriv (fun ρ ↦ ft (s, ρ)) r) (Icc 0 T) := by
    have hfd := (hft_c1.fderivWithin huniq (m := 0) (by decide)).continuousOn
    have hm : ContinuousOn (fun s ↦ (s, r)) (Icc 0 T) := continuousOn_id.prodMk continuousOn_const
    refine ((hfd.comp hm (fun s hs ↦ ⟨hs, hr⟩)).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr ?_
    intro s hs
    have hdf := (hft_c1.differentiableOn (by decide) (s, r) ⟨hs, hr⟩).hasFDerivWithinAt
    have hmr : HasDerivWithinAt (fun ρ ↦ (s, ρ)) (0, 1) (Ioi 0) r :=
      (hasDerivWithinAt_const r (Ioi 0) s).prodMk (hasDerivWithinAt_id r (Ioi 0))
    exact ((hdf.comp_hasDerivWithinAt r hmr
      (fun ρ (hρ : ρ ∈ Ioi 0) ↦ (⟨hs, hρ⟩ : (s, ρ) ∈ S))).hasDerivAt
      (Ioi_mem_nhds hr)).deriv
  have heq_open : EqOn (fun s ↦ derivWithin (fun s' ↦ fr (s', r)) (Icc 0 T) s)
      (fun s ↦ deriv (fun ρ ↦ ft (s, ρ)) r) (Ioo 0 T) := by
    intro s hs
    have hc2 : ContDiffAt ℝ 2 (Function.uncurry f) (s, r) :=
      hf.contDiffAt (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Ioi_mem_nhds hr))
    have hsym := (hc2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (s, r) :=
      (hc2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have h_lhs : derivWithin (fun s' ↦ fr (s', r)) (Icc 0 T) s =
        fderiv ℝ (fderiv ℝ (Function.uncurry f)) (s, r) (1, 0) (0, 1) := by
      have hloc : fr =ᶠ[𝓝 (s, r)] (fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) := by
        filter_upwards [prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (Ioi_mem_nhds hr)] with p hp
        rw [hfr_eq p ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩,
          fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)
            (Ioi_mem_nhds hp.2))]
      have hfd1 : HasFDerivAt fr
          ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (s, r)).flip (0, 1)) (s, r) := by
        simpa using (hdiff_fd.hasFDerivAt.clm_apply
          (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (s, r))).congr_of_eventuallyEq hloc
      have hm : HasDerivAt (fun s' ↦ (s', r)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s r)
      have hc := hfd1.comp_hasDerivAt s hm
      have hc' : HasDerivAt (fun s' ↦ fr (s', r))
          (((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (s, r)).flip (0, 1)) (1, 0)) s := hc
      rw [hc'.hasDerivWithinAt.derivWithin (huniq_t s ⟨hs.1.le, hs.2.le⟩)]
      rfl
    have h_rhs : deriv (fun ρ ↦ ft (s, ρ)) r =
        fderiv ℝ (fderiv ℝ (Function.uncurry f)) (s, r) (0, 1) (1, 0) := by
      have hloc : ft =ᶠ[𝓝 (s, r)] (fun p ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) := by
        filter_upwards [prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (Ioi_mem_nhds hr)] with p hp
        rw [hft_eq p ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩,
          fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)
            (Ioi_mem_nhds hp.2))]
      have hfd1 : HasFDerivAt ft
          ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (s, r)).flip (1, 0)) (s, r) := by
        simpa using (hdiff_fd.hasFDerivAt.clm_apply
          (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (s, r))).congr_of_eventuallyEq hloc
      have hm : HasDerivAt (fun ρ ↦ (s, ρ)) (0, 1) r :=
        (hasDerivAt_const r s).prodMk (hasDerivAt_id r)
      exact (hfd1.comp_hasDerivAt r hm).deriv
    dsimp only; rw [h_lhs, h_rhs, hsym]
  have hcl : Icc 0 T ⊆ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]
  exact heq_open.of_subset_closure hcont_lhs hcont_rhs Ioo_subset_Icc_self hcl ht

/-! ### Part 1: Section 3 Balance Laws (`main.tex:333-441`) -/

/-- First-order energy balance law `(3.2)` (`main.tex:345-350`), obtained by multiplying `(1.4)`
by `φ_t / r²`. -/
theorem balanceLaw_ph1 {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r)
    (hpde :
      derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
        deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r = 0) :
    (1 / 2 : ℝ) *
      derivWithin
        (fun s ↦ ((dr u s r) ^ 2 + (dtW T u s r) ^ 2) / (r * Real.sqrt (radialDelta T u s r)))
        (Icc 0 T) t -
      deriv (fun ρ ↦ (dtW T u t ρ * dr u t ρ) / (ρ * Real.sqrt (radialDelta T u t ρ))) r =
    -(1 / 2 : ℝ) * (dtW T u t r) ^ 2 *
        derivWithin (fun s ↦ 1 / (r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t +
      (1 / 2 : ℝ) * (dr u t r) ^ 2 *
        derivWithin (fun s ↦ 1 / (r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t +
      2 * dtW T u t r * dr u t r / (r ^ 2 * Real.sqrt (radialDelta T u t r)) := by
  obtain ⟨_, _, hdtt, hdr_t, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have huniq_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr.le
  have hsq_pos : 0 < Real.sqrt (radialDelta T u t r) := Real.sqrt_pos.mpr hΔ
  have hwt := hasDerivWithinAt_inv_r_sqrt_t hΔ hr.ne' (hdtt t ht r) (hdr_t t ht r)
  have hwr := hasDerivAt_inv_r_sqrt_r hΔ hr.ne' (hdtr t ht r) (hdrr t ht r)
  obtain ⟨hpde_t, hpde_r⟩ := pde14_flux_derivs hT hu htl ht hr
  set wt := derivWithin (fun s ↦ 1 / (r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t
  set wr := deriv (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ))) r
  set s0 := 1 / (r * Real.sqrt (radialDelta T u t r))
  have hlhs_t : derivWithin
      (fun s ↦ ((dr u s r) ^ 2 + (dtW T u s r) ^ 2) / (r * Real.sqrt (radialDelta T u s r)))
      (Icc 0 T) t =
      (2 * dr u t r * dtrW T u t r + 2 * dtW T u t r * dttW T u t r) * s0 +
        ((dr u t r) ^ 2 + (dtW T u t r) ^ 2) * wt := by
    have heq : (fun s ↦ ((dr u s r) ^ 2 + (dtW T u s r) ^ 2) /
          (r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ ((dr u s r) ^ 2 + (dtW T u s r) ^ 2) *
          (1 / (r * Real.sqrt (radialDelta T u s r))) := by ext s; ring
    rw [heq]
    have hnum : HasDerivWithinAt (fun s ↦ (dr u s r) ^ 2 + (dtW T u s r) ^ 2)
        (2 * dr u t r * dtrW T u t r + 2 * dtW T u t r * dttW T u t r) (Icc 0 T) t := by
      have h1 : HasDerivWithinAt (fun s ↦ (dr u s r) ^ 2) (2 * dr u t r * dtrW T u t r)
          (Icc 0 T) t := by convert (hdr_t t ht r).pow 2 using 1; ring
      have h2 : HasDerivWithinAt (fun s ↦ (dtW T u s r) ^ 2) (2 * dtW T u t r * dttW T u t r)
          (Icc 0 T) t := by convert (hdtt t ht r).pow 2 using 1; ring
      exact h1.add h2
    exact (hnum.mul hwt).derivWithin huniq_t
  have hlhs_r :
      deriv (fun ρ ↦ (dtW T u t ρ * dr u t ρ) / (ρ * Real.sqrt (radialDelta T u t ρ))) r =
      (dtrW T u t r * dr u t r + dtW T u t r * drr u t r) * s0 +
        (dtW T u t r * dr u t r) * wr := by
    have heq : (fun ρ ↦ (dtW T u t ρ * dr u t ρ) / (ρ * Real.sqrt (radialDelta T u t ρ))) =
        fun ρ ↦ (dtW T u t ρ * dr u t ρ) * (1 / (ρ * Real.sqrt (radialDelta T u t ρ))) := by
      ext ρ; ring
    rw [heq]; exact (((hdtr t ht r).mul (hdrr t ht r)).mul hwr).deriv
  rw [hpde_t, hpde_r] at hpde
  rw [hlhs_t, hlhs_r]
  have hrne : r ≠ 0 := hr.ne'
  have hsqne : Real.sqrt (radialDelta T u t r) ≠ 0 := hsq_pos.ne'
  have hpde' : dtW T u t r / r ^ 2 *
      (r ^ 2 * (dttW T u t r * s0 + dtW T u t r * wt) -
        ((2 * r * dr u t r + r ^ 2 * drr u t r) * s0 + r ^ 2 * dr u t r * wr)) = 0 := by
    rw [hpde]; ring
  apply sub_eq_zero.mp
  rw [← hpde']
  dsimp only [s0]
  field_simp [hrne, hsqne]
  ring

/-- First-order momentum balance law `(3.4)` (`main.tex:359-364`), obtained by multiplying `(1.4)`
by `φ_r / r²`. -/
theorem balanceLaw_ph2 {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r)
    (hpde :
      derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
        deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r = 0) :
    derivWithin (fun s ↦ (dr u s r * dtW T u s r) / (r * Real.sqrt (radialDelta T u s r)))
        (Icc 0 T) t -
      (1 / 2 : ℝ) *
        deriv
          (fun ρ ↦ ((dtW T u t ρ) ^ 2 + (dr u t ρ) ^ 2) / (ρ * Real.sqrt (radialDelta T u t ρ)))
          r =
    -(1 / 2 : ℝ) * (dtW T u t r) ^ 2 *
        deriv (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ))) r +
      (1 / 2 : ℝ) * (dr u t r) ^ 2 *
        deriv (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ))) r +
      2 * (dr u t r) ^ 2 / (r ^ 2 * Real.sqrt (radialDelta T u t r)) := by
  obtain ⟨_, _, hdtt, hdr_t, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have huniq_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr.le
  have hsq_pos : 0 < Real.sqrt (radialDelta T u t r) := Real.sqrt_pos.mpr hΔ
  have hwt := hasDerivWithinAt_inv_r_sqrt_t hΔ hr.ne' (hdtt t ht r) (hdr_t t ht r)
  have hwr := hasDerivAt_inv_r_sqrt_r hΔ hr.ne' (hdtr t ht r) (hdrr t ht r)
  obtain ⟨hpde_t, hpde_r⟩ := pde14_flux_derivs hT hu htl ht hr
  set wt := derivWithin (fun s ↦ 1 / (r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t
  set wr := deriv (fun ρ ↦ 1 / (ρ * Real.sqrt (radialDelta T u t ρ))) r
  set s0 := 1 / (r * Real.sqrt (radialDelta T u t r))
  have hlhs_t : derivWithin
      (fun s ↦ (dr u s r * dtW T u s r) / (r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      (dtrW T u t r * dtW T u t r + dr u t r * dttW T u t r) * s0 +
        (dr u t r * dtW T u t r) * wt := by
    have heq : (fun s ↦ (dr u s r * dtW T u s r) / (r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ (dr u s r * dtW T u s r) * (1 / (r * Real.sqrt (radialDelta T u s r))) := by
      ext s; ring
    rw [heq]; exact (((hdr_t t ht r).mul (hdtt t ht r)).mul hwt).derivWithin huniq_t
  have hlhs_r : deriv
      (fun ρ ↦ ((dtW T u t ρ) ^ 2 + (dr u t ρ) ^ 2) / (ρ * Real.sqrt (radialDelta T u t ρ))) r =
      (2 * dtW T u t r * dtrW T u t r + 2 * dr u t r * drr u t r) * s0 +
        ((dtW T u t r) ^ 2 + (dr u t r) ^ 2) * wr := by
    have heq : (fun ρ ↦ ((dtW T u t ρ) ^ 2 + (dr u t ρ) ^ 2) /
          (ρ * Real.sqrt (radialDelta T u t ρ))) =
        fun ρ ↦ ((dtW T u t ρ) ^ 2 + (dr u t ρ) ^ 2) *
          (1 / (ρ * Real.sqrt (radialDelta T u t ρ))) := by ext ρ; ring
    rw [heq]
    have hnum : HasDerivAt (fun ρ ↦ (dtW T u t ρ) ^ 2 + (dr u t ρ) ^ 2)
        (2 * dtW T u t r * dtrW T u t r + 2 * dr u t r * drr u t r) r := by
      have h1 : HasDerivAt (fun ρ ↦ (dtW T u t ρ) ^ 2) (2 * dtW T u t r * dtrW T u t r) r := by
        convert (hdtr t ht r).pow 2 using 1; ring
      have h2 : HasDerivAt (fun ρ ↦ (dr u t ρ) ^ 2) (2 * dr u t r * drr u t r) r := by
        convert (hdrr t ht r).pow 2 using 1; ring
      exact h1.add h2
    exact (hnum.mul hwr).deriv
  rw [hpde_t, hpde_r] at hpde
  rw [hlhs_t, hlhs_r]
  have hrne : r ≠ 0 := hr.ne'
  have hsqne : Real.sqrt (radialDelta T u t r) ≠ 0 := hsq_pos.ne'
  have hpde' : dr u t r / r ^ 2 *
      (r ^ 2 * (dttW T u t r * s0 + dtW T u t r * wt) -
        ((2 * r * dr u t r + r ^ 2 * drr u t r) * s0 + r ^ 2 * dr u t r * wr)) = 0 := by
    rw [hpde]; ring
  apply sub_eq_zero.mp
  rw [← hpde']
  dsimp only [s0]
  field_simp [hrne, hsqne]
  ring

/-- Time-derivative flux formulas used to pass from `(1.4)` to `(3.5)` and `(3.6)`
(`main.tex:368-374`). -/
theorem firstTimeDeriv_flux_eq {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 ≤ r) :
    derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t =
      (r * dttW T u t r * (1 + (dr u t r) ^ 2) -
        r * dtW T u t r * dr u t r * dtrW T u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) ∧
    derivWithin (fun s ↦ r * dr u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t =
      (r * dtrW T u t r * (1 - (dtW T u t r) ^ 2) +
        r * dr u t r * dtW T u t r * dttW T u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) ∧
    derivWithin (fun s ↦ dr u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t =
      (dtrW T u t r * (1 - (dtW T u t r) ^ 2) +
        dr u t r * dtW T u t r * dttW T u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) := by
  obtain ⟨_, _, hdtt, hdr_t, _, _⟩ := radialProfile_partials hT hu
  have huniq_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr
  have hsq : Real.sqrt (radialDelta T u t r) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsqt := (hasDerivWithinAt_radialDelta_t (hdtt t ht r) (hdr_t t ht r) rfl rfl).sqrt hΔ.ne'
  have hsq2 : Real.sqrt (radialDelta T u t r) ^ 2 = radialDelta T u t r := Real.sq_sqrt hΔ.le
  have hΔne : radialDelta T u t r ≠ 0 := hΔ.ne'
  have hΔdef : radialDelta T u t r = 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 :=
    radialDelta_def T u t r
  refine ⟨?_, ?_, ?_⟩
  · have hd :
        derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t = _ :=
      (((hdtt t ht r).const_mul r).div hsqt hsq).derivWithin huniq_t
    rw [hd]; field_simp [hsq, hΔne]; rw [hsq2, hΔdef]; ring
  · have hd :
        derivWithin (fun s ↦ r * dr u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t = _ :=
      (((hdr_t t ht r).const_mul r).div hsqt hsq).derivWithin huniq_t
    rw [hd]; field_simp [hsq, hΔne]; rw [hsq2, hΔdef]; ring
  · have hd : derivWithin (fun s ↦ dr u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t = _ :=
      ((hdr_t t ht r).div hsqt hsq).derivWithin huniq_t
    rw [hd]; field_simp [hsq, hΔne]; rw [hsq2, hΔdef]; ring

/-- Differentiated extremal hypersurface equations `(3.5)` and `(3.6)` (`main.tex:368-374`) for
`C³` time-like solutions of `(1.4)`. -/
theorem firstTimeDeriv_pde_eq {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u)
    (hpde : ∀ s ∈ Icc 0 T, ∀ ρ > 0,
      derivWithin (fun τ ↦ ρ * dtW T u τ ρ / Real.sqrt (radialDelta T u τ ρ)) (Icc 0 T) s -
        deriv (fun ξ ↦ ξ * dr u s ξ / Real.sqrt (radialDelta T u s ξ)) ρ = 0)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    (derivWithin
        (fun s ↦
          (r * dttW T u s r * (1 + (dr u s r) ^ 2) -
            r * dtW T u s r * dr u s r * dtrW T u s r) /
            (radialDelta T u s r * Real.sqrt (radialDelta T u s r)))
        (Icc 0 T) t -
      deriv
        (fun ρ ↦
          (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ)))
        r = 0) ∧
    (r * derivWithin
        (fun s ↦
          (dttW T u s r * (1 + (dr u s r) ^ 2) -
            dtW T u s r * dr u s r * dtrW T u s r) /
            (radialDelta T u s r * Real.sqrt (radialDelta T u s r)))
        (Icc 0 T) t -
      r * deriv
        (fun ρ ↦
          (dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ)))
        r -
      derivWithin (fun s ↦ dr u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t = 0) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Ioi (0 : ℝ)
  have hu2 : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    hu.of_le (by decide)
  obtain ⟨hdt_c2, hdr_c2, hdtt_c1, hdtr_c1, _, _, hsq_c2, hden_c1, hden_ne⟩ :=
    contDiffOn_c3_bundle hT hu htl
  have hF_c2 : ContDiffOn ℝ 2
      (Function.uncurry (fun s ρ ↦ ρ * dr u s ρ / Real.sqrt (radialDelta T u s ρ))) S :=
    (contDiffOn_snd.mul hdr_c2).div hsq_c2 fun p hp ↦
      (Real.sqrt_pos.mpr ((isTimelike_iff T u).mp htl p.1 hp.1 p.2 hp.2.le)).ne'
  have h35_lhs : derivWithin
      (fun s ↦
        (r * dttW T u s r * (1 + (dr u s r) ^ 2) - r * dtW T u s r * dr u s r * dtrW T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      derivWithin
        (fun s ↦ derivWithin (fun τ ↦ r * dtW T u τ r / Real.sqrt (radialDelta T u τ r))
          (Icc 0 T) s) (Icc 0 T) t :=
    derivWithin_congr (fun s hs ↦ (firstTimeDeriv_flux_eq hT hu2 htl hs hr.le).1.symm)
      (firstTimeDeriv_flux_eq hT hu2 htl ht hr.le).1.symm
  have h35_mid : derivWithin
      (fun s ↦ derivWithin (fun τ ↦ r * dtW T u τ r / Real.sqrt (radialDelta T u τ r))
        (Icc 0 T) s) (Icc 0 T) t =
      derivWithin (fun s ↦ deriv (fun ρ ↦ ρ * dr u s ρ / Real.sqrt (radialDelta T u s ρ)) r)
        (Icc 0 T) t :=
    derivWithin_congr (fun s hs ↦ sub_eq_zero.mp (hpde s hs r hr))
      (sub_eq_zero.mp (hpde t ht r hr))
  have h35_rhs : deriv
      (fun ρ ↦ derivWithin (fun s ↦ ρ * dr u s ρ / Real.sqrt (radialDelta T u s ρ)) (Icc 0 T) t)
      r =
      deriv
        (fun ρ ↦
          (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact (firstTimeDeriv_flux_eq hT hu2 htl ht hρ.le).2.1
  have h35 : derivWithin
      (fun s ↦
        (r * dttW T u s r * (1 + (dr u s r) ^ 2) - r * dtW T u s r * dr u s r * dtrW T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t -
      deriv
        (fun ρ ↦
          (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r = 0 := by
    rw [h35_lhs, h35_mid, mixed_partials_eq_Icc_Ioi hT hF_c2 ht hr, h35_rhs, sub_self]
  refine ⟨h35, ?_⟩
  let G0 : ℝ × ℝ → ℝ := fun p ↦
    (dttW T u p.1 p.2 * (1 + (dr u p.1 p.2) ^ 2) -
      dtW T u p.1 p.2 * dr u p.1 p.2 * dtrW T u p.1 p.2) /
      (radialDelta T u p.1 p.2 * Real.sqrt (radialDelta T u p.1 p.2))
  let F0 : ℝ × ℝ → ℝ := fun p ↦
    (dtrW T u p.1 p.2 * (1 - (dtW T u p.1 p.2) ^ 2) +
      dr u p.1 p.2 * dtW T u p.1 p.2 * dttW T u p.1 p.2) /
      (radialDelta T u p.1 p.2 * Real.sqrt (radialDelta T u p.1 p.2))
  have hdt1 := hdt_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have hdr1 := hdr_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have hG0_diff : DifferentiableWithinAt ℝ (fun s ↦ G0 (s, r)) (Icc 0 T) t :=
    diffWithinAt_t_of_contDiffOn1
      (((hdtt_c1.mul (contDiffOn_const.add (hdr1.pow 2))).sub
        ((hdt1.mul hdr1).mul hdtr_c1)).div hden_c1 hden_ne : ContDiffOn ℝ 1 G0 S) ht hr
  have hF0_diff : DifferentiableAt ℝ (fun ρ ↦ F0 (t, ρ)) r :=
    diffAt_r_of_contDiffOn1
      (((hdtr_c1.mul (contDiffOn_const.sub (hdt1.pow 2))).add
        ((hdr1.mul hdt1).mul hdtt_c1)).div hden_c1 hden_ne : ContDiffOn ℝ 1 F0 S) ht hr
  have hpull_t : derivWithin
      (fun s ↦
        (r * dttW T u s r * (1 + (dr u s r) ^ 2) - r * dtW T u s r * dr u s r * dtrW T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      r * derivWithin (fun s ↦ G0 (s, r)) (Icc 0 T) t := by
    have heq : (fun s ↦
        (r * dttW T u s r * (1 + (dr u s r) ^ 2) - r * dtW T u s r * dr u s r * dtrW T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) = fun s ↦ r * G0 (s, r) := by
      ext s; dsimp [G0]; ring
    rw [heq]; exact (hG0_diff.hasDerivWithinAt.const_mul r).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hpull_r : deriv
      (fun ρ ↦
        (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r =
      F0 (t, r) + r * deriv (fun ρ ↦ F0 (t, ρ)) r := by
    have heq : (fun ρ ↦
        (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) = fun ρ ↦ ρ * F0 (t, ρ) := by
      ext ρ; dsimp [F0]; ring
    rw [heq]
    have hd : HasDerivAt (fun ρ ↦ ρ * F0 (t, ρ))
        (1 * F0 (t, r) + r * deriv (fun ρ ↦ F0 (t, ρ)) r) r :=
      (hasDerivAt_id r).mul hF0_diff.hasDerivAt
    rw [hd.deriv]; ring
  rw [hpull_t, hpull_r] at h35
  change r * derivWithin (fun s ↦ G0 (s, r)) (Icc 0 T) t - r * deriv (fun ρ ↦ F0 (t, ρ)) r -
    derivWithin (fun s ↦ dr u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t = 0
  rw [(firstTimeDeriv_flux_eq hT hu2 htl ht hr.le).2.2]
  change r * derivWithin (fun s ↦ G0 (s, r)) (Icc 0 T) t -
    r * deriv (fun ρ ↦ F0 (t, ρ)) r - F0 (t, r) = 0
  linarith

/-- Radial-derivative flux formulas used to pass from `(1.4)` to `(3.7)` and `(3.8)`
(`main.tex:378-384`). -/
theorem firstSpaceDeriv_flux_eq {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u) {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 ≤ r) :
    deriv (fun ρ ↦ ρ * dtW T u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
      (r * dtrW T u t r * (1 + (dr u t r) ^ 2) -
        r * dtW T u t r * dr u t r * drr u t r + dtW T u t r * radialDelta T u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) ∧
    deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
      (r * drr u t r * (1 - (dtW T u t r) ^ 2) +
        r * dr u t r * dtW T u t r * dtrW T u t r + dr u t r * radialDelta T u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) ∧
    deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
      (drr u t r * (1 - (dtW T u t r) ^ 2) +
        dr u t r * dtW T u t r * dtrW T u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) ∧
    derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t =
      (dttW T u t r * (1 + (dr u t r) ^ 2) -
        dtW T u t r * dr u t r * dtrW T u t r) /
        (radialDelta T u t r * Real.sqrt (radialDelta T u t r)) := by
  obtain ⟨_, _, hdtt, hdr_t, hdtr, hdrr⟩ := radialProfile_partials hT hu
  have huniq_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hΔ : 0 < radialDelta T u t r := (isTimelike_iff T u).mp htl t ht r hr
  have hsq : Real.sqrt (radialDelta T u t r) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsqr := (hasDerivAt_radialDelta_r (hdtr t ht r) (hdrr t ht r) rfl rfl).sqrt hΔ.ne'
  have hsqt := (hasDerivWithinAt_radialDelta_t (hdtt t ht r) (hdr_t t ht r) rfl rfl).sqrt hΔ.ne'
  have hsq2 : Real.sqrt (radialDelta T u t r) ^ 2 = radialDelta T u t r := Real.sq_sqrt hΔ.le
  have hΔne : radialDelta T u t r ≠ 0 := hΔ.ne'
  have hΔdef : radialDelta T u t r = 1 + (dr u t r) ^ 2 - (dtW T u t r) ^ 2 :=
    radialDelta_def T u t r
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnum : HasDerivAt (fun ρ ↦ ρ * dtW T u t ρ) (dtW T u t r + r * dtrW T u t r) r := by
      convert (hasDerivAt_id r).mul (hdtr t ht r) using 1
      · ext ρ; rfl
      · simp
    have hd : deriv (fun ρ ↦ ρ * dtW T u t ρ / Real.sqrt (radialDelta T u t ρ)) r = _ :=
      (hnum.div hsqr hsq).deriv
    rw [hd]; field_simp [hsq, hΔne]; rw [hsq2, hΔdef]; ring
  · have hnum : HasDerivAt (fun ρ ↦ ρ * dr u t ρ) (dr u t r + r * drr u t r) r := by
      convert (hasDerivAt_id r).mul (hdrr t ht r) using 1
      · ext ρ; rfl
      · simp
    have hd : deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r = _ :=
      (hnum.div hsqr hsq).deriv
    rw [hd]; field_simp [hsq, hΔne]; rw [hsq2, hΔdef]; ring
  · have hd : deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r = _ :=
      ((hdrr t ht r).div hsqr hsq).deriv
    rw [hd]; field_simp [hsq, hΔne]; rw [hsq2, hΔdef]; ring
  · have hd : derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t =
        _ := ((hdtt t ht r).div hsqt hsq).derivWithin huniq_t
    rw [hd]; field_simp [hsq, hΔne]; rw [hsq2, hΔdef]; ring

/-- Differentiated extremal hypersurface equations `(3.7)` and `(3.8)` (`main.tex:378-384`) for
`C³` time-like solutions of `(1.4)`. -/
theorem firstSpaceDeriv_pde_eq {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (htl : IsTimelike T u)
    (hpde : ∀ s ∈ Icc 0 T, ∀ ρ > 0,
      derivWithin (fun τ ↦ ρ * dtW T u τ ρ / Real.sqrt (radialDelta T u τ ρ)) (Icc 0 T) s -
        deriv (fun ξ ↦ ξ * dr u s ξ / Real.sqrt (radialDelta T u s ξ)) ρ = 0)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : 0 < r) :
    (derivWithin
        (fun s ↦
          (r * dtrW T u s r * (1 + (dr u s r) ^ 2) -
            r * dtW T u s r * dr u s r * drr u s r + dtW T u s r * radialDelta T u s r) /
            (radialDelta T u s r * Real.sqrt (radialDelta T u s r)))
        (Icc 0 T) t -
      deriv
        (fun ρ ↦
          (ρ * drr u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * dtrW T u t ρ + dr u t ρ * radialDelta T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ)))
        r = 0) ∧
    (r * derivWithin
        (fun s ↦
          (dtrW T u s r * (1 + (dr u s r) ^ 2) -
            dtW T u s r * dr u s r * drr u s r) /
            (radialDelta T u s r * Real.sqrt (radialDelta T u s r)))
        (Icc 0 T) t -
      r * deriv
        (fun ρ ↦
          (drr u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            dr u t ρ * dtW T u t ρ * dtrW T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ)))
        r -
      deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r +
      dr u t r / (r * Real.sqrt (radialDelta T u t r)) = 0) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Ioi (0 : ℝ)
  have hu2 : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    hu.of_le (by decide)
  obtain ⟨hdt_c2, hdr_c2, _, hdtr_c1, hdrr_c1, _, hsq_c2, hden_c1, hden_ne⟩ :=
    contDiffOn_c3_bundle hT hu htl
  have hsq_ne : ∀ p ∈ S, Real.sqrt (Function.uncurry (radialDelta T u) p) ≠ 0 := fun p hp ↦
    (Real.sqrt_pos.mpr ((isTimelike_iff T u).mp htl p.1 hp.1 p.2 hp.2.le)).ne'
  have hG_c2 : ContDiffOn ℝ 2
      (Function.uncurry (fun s ρ ↦ ρ * dtW T u s ρ / Real.sqrt (radialDelta T u s ρ))) S :=
    (contDiffOn_snd.mul hdt_c2).div hsq_c2 hsq_ne
  have h37_lhs : derivWithin
      (fun s ↦
        (r * dtrW T u s r * (1 + (dr u s r) ^ 2) -
          r * dtW T u s r * dr u s r * drr u s r + dtW T u s r * radialDelta T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      derivWithin
        (fun s ↦ deriv (fun ρ ↦ ρ * dtW T u s ρ / Real.sqrt (radialDelta T u s ρ)) r)
        (Icc 0 T) t :=
    derivWithin_congr (fun s hs ↦ (firstSpaceDeriv_flux_eq hT hu2 htl hs hr.le).1.symm)
      (firstSpaceDeriv_flux_eq hT hu2 htl ht hr.le).1.symm
  have h37_mid : deriv
      (fun ρ ↦
        derivWithin (fun s ↦ ρ * dtW T u s ρ / Real.sqrt (radialDelta T u s ρ)) (Icc 0 T) t)
      r =
      deriv (fun ρ ↦ deriv (fun ξ ↦ ξ * dr u t ξ / Real.sqrt (radialDelta T u t ξ)) ρ) r := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact sub_eq_zero.mp (hpde t ht ρ hρ)
  have h37_rhs : deriv
      (fun ρ ↦ deriv (fun ξ ↦ ξ * dr u t ξ / Real.sqrt (radialDelta T u t ξ)) ρ) r =
      deriv
        (fun ρ ↦
          (ρ * drr u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * dtrW T u t ρ + dr u t ρ * radialDelta T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact (firstSpaceDeriv_flux_eq hT hu2 htl ht hρ.le).2.1
  have h37 : derivWithin
      (fun s ↦
        (r * dtrW T u s r * (1 + (dr u s r) ^ 2) -
          r * dtW T u s r * dr u s r * drr u s r + dtW T u s r * radialDelta T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t -
      deriv
        (fun ρ ↦
          (ρ * drr u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * dtrW T u t ρ + dr u t ρ * radialDelta T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r = 0 := by
    rw [h37_lhs, mixed_partials_eq_Icc_Ioi hT hG_c2 ht hr, h37_mid, h37_rhs, sub_self]
  refine ⟨h37, ?_⟩
  let A0 : ℝ × ℝ → ℝ := fun p ↦
    (dtrW T u p.1 p.2 * (1 + (dr u p.1 p.2) ^ 2) -
      dtW T u p.1 p.2 * dr u p.1 p.2 * drr u p.1 p.2) /
      (radialDelta T u p.1 p.2 * Real.sqrt (radialDelta T u p.1 p.2))
  let B0 : ℝ × ℝ → ℝ := fun p ↦
    (drr u p.1 p.2 * (1 - (dtW T u p.1 p.2) ^ 2) +
      dr u p.1 p.2 * dtW T u p.1 p.2 * dtrW T u p.1 p.2) /
      (radialDelta T u p.1 p.2 * Real.sqrt (radialDelta T u p.1 p.2))
  have hdt1 := hdt_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have hdr1 := hdr_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have hsq1 := hsq_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have hdt_c1_s :
      DifferentiableWithinAt ℝ (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r))
        (Icc 0 T) t :=
    diffWithinAt_t_of_contDiffOn1 (hdt1.div hsq1 hsq_ne :
      ContDiffOn ℝ 1 (fun p ↦ dtW T u p.1 p.2 / Real.sqrt (radialDelta T u p.1 p.2)) S) ht hr
  have hdr_c1_r :
      DifferentiableAt ℝ (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r :=
    diffAt_r_of_contDiffOn1 (hdr1.div hsq1 hsq_ne :
      ContDiffOn ℝ 1 (fun p ↦ dr u p.1 p.2 / Real.sqrt (radialDelta T u p.1 p.2)) S) ht hr
  have hA0_diff : DifferentiableWithinAt ℝ (fun s ↦ A0 (s, r)) (Icc 0 T) t :=
    diffWithinAt_t_of_contDiffOn1
      (((hdtr_c1.mul (contDiffOn_const.add (hdr1.pow 2))).sub
        ((hdt1.mul hdr1).mul hdrr_c1)).div hden_c1 hden_ne : ContDiffOn ℝ 1 A0 S) ht hr
  have hB0_diff : DifferentiableAt ℝ (fun ρ ↦ B0 (t, ρ)) r :=
    diffAt_r_of_contDiffOn1
      (((hdrr_c1.mul (contDiffOn_const.sub (hdt1.pow 2))).add
        ((hdr1.mul hdt1).mul hdtr_c1)).div hden_c1 hden_ne : ContDiffOn ℝ 1 B0 S) ht hr
  have hpull_t : derivWithin
      (fun s ↦
        (r * dtrW T u s r * (1 + (dr u s r) ^ 2) -
          r * dtW T u s r * dr u s r * drr u s r + dtW T u s r * radialDelta T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      r * derivWithin (fun s ↦ A0 (s, r)) (Icc 0 T) t +
        derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t := by
    have heq : (fun s ↦
        (r * dtrW T u s r * (1 + (dr u s r) ^ 2) -
          r * dtW T u s r * dr u s r * drr u s r + dtW T u s r * radialDelta T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ r * A0 (s, r) + dtW T u s r / Real.sqrt (radialDelta T u s r) := by
      ext s; dsimp [A0]
      by_cases h0 : radialDelta T u s r = 0
      · simp [h0]
      · field_simp [h0]
    rw [heq]
    exact ((hA0_diff.hasDerivWithinAt.const_mul r).add hdt_c1_s.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hpull_r : deriv
      (fun ρ ↦
        (ρ * drr u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * dtrW T u t ρ + dr u t ρ * radialDelta T u t ρ) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r =
      B0 (t, r) + r * deriv (fun ρ ↦ B0 (t, ρ)) r +
        deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r := by
    have heq : (fun ρ ↦
        (ρ * drr u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * dtrW T u t ρ + dr u t ρ * radialDelta T u t ρ) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) =
        fun ρ ↦ ρ * B0 (t, ρ) + dr u t ρ / Real.sqrt (radialDelta T u t ρ) := by
      ext ρ; dsimp [B0]
      by_cases h0 : radialDelta T u t ρ = 0
      · simp [h0]
      · field_simp [h0]
    rw [heq]
    have hd : HasDerivAt (fun ρ ↦ ρ * B0 (t, ρ) + dr u t ρ / Real.sqrt (radialDelta T u t ρ))
        (1 * B0 (t, r) + r * deriv (fun ρ ↦ B0 (t, ρ)) r +
          deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r) r :=
      ((hasDerivAt_id r).mul hB0_diff.hasDerivAt).add hdr_c1_r.hasDerivAt
    rw [hd.deriv]; ring
  have hpde_tr := hpde t ht r hr
  have hpde_t_pull : derivWithin (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r))
      (Icc 0 T) t =
      r * derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t := by
    have heq : (fun s ↦ r * dtW T u s r / Real.sqrt (radialDelta T u s r)) =
        fun s ↦ r * (dtW T u s r / Real.sqrt (radialDelta T u s r)) := by ext s; ring
    rw [heq]; exact (hdt_c1_s.hasDerivWithinAt.const_mul r).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hpde_r_pull : deriv (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r =
      dr u t r / Real.sqrt (radialDelta T u t r) +
        r * deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r := by
    have heq : (fun ρ ↦ ρ * dr u t ρ / Real.sqrt (radialDelta T u t ρ)) =
        fun ρ ↦ ρ * (dr u t ρ / Real.sqrt (radialDelta T u t ρ)) := by ext ρ; ring
    rw [heq]
    have hd : HasDerivAt (fun ρ ↦ ρ * (dr u t ρ / Real.sqrt (radialDelta T u t ρ)))
        (1 * (dr u t r / Real.sqrt (radialDelta T u t r)) +
          r * deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r) r :=
      (hasDerivAt_id r).mul hdr_c1_r.hasDerivAt
    rw [hd.deriv]; ring
  rw [hpde_t_pull, hpde_r_pull,
    (firstSpaceDeriv_flux_eq hT hu2 htl ht hr.le).2.2.1] at hpde_tr
  have hdiff_dt_B0 :
      derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
        B0 (t, r) = dr u t r / (r * Real.sqrt (radialDelta T u t r)) := by
    have hmul : r * (derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r))
        (Icc 0 T) t - B0 (t, r)) = dr u t r / Real.sqrt (radialDelta T u t r) := by linarith
    have hrne : r ≠ 0 := hr.ne'
    have hsqne : Real.sqrt (radialDelta T u t r) ≠ 0 :=
      (Real.sqrt_pos.mpr ((isTimelike_iff T u).mp htl t ht r hr.le)).ne'
    apply eq_of_sub_eq_zero
    field_simp [hrne, hsqne]
    have hmul' : r * Real.sqrt (radialDelta T u t r) *
        (derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
          B0 (t, r)) = dr u t r := by
      calc
        r * Real.sqrt (radialDelta T u t r) *
            (derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
              B0 (t, r)) =
          Real.sqrt (radialDelta T u t r) *
            (r * (derivWithin (fun s ↦ dtW T u s r / Real.sqrt (radialDelta T u s r)) (Icc 0 T) t -
              B0 (t, r))) := by ring
        _ = Real.sqrt (radialDelta T u t r) *
            (dr u t r / Real.sqrt (radialDelta T u t r)) := by
          rw [hmul]
        _ = dr u t r := mul_div_cancel₀ _ hsqne
    linarith
  rw [hpull_t, hpull_r] at h37
  change r * derivWithin (fun s ↦ A0 (s, r)) (Icc 0 T) t - r * deriv (fun ρ ↦ B0 (t, ρ)) r -
    deriv (fun ρ ↦ dr u t ρ / Real.sqrt (radialDelta T u t ρ)) r +
    dr u t r / (r * Real.sqrt (radialDelta T u t r)) = 0
  linarith [h37, hdiff_dt_B0]

/-- Source term `W¹` in the second-order energy balance law `(3.10)` (`main.tex:430`). -/
noncomputable def balanceW1 (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (dttW T u t r) ^ 2 *
      derivWithin
        (fun s ↦ r * (1 + (dr u s r) ^ 2) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t +
    dttW T u t r * dtrW T u t r *
      derivWithin
        (fun s ↦ r * dtW T u s r * dr u s r /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t +
    (1 / 2 : ℝ) * (dtrW T u t r) ^ 2 *
      derivWithin
        (fun s ↦ r * (1 - (dtW T u s r) ^ 2) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t

lemma balanceW1_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t r : ℝ) :
    balanceW1 T u t r =
      -(1 / 2 : ℝ) * (dttW T u t r) ^ 2 *
          derivWithin
            (fun s ↦ r * (1 + (dr u s r) ^ 2) /
              (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t +
        dttW T u t r * dtrW T u t r *
          derivWithin
            (fun s ↦ r * dtW T u s r * dr u s r /
              (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t +
        (1 / 2 : ℝ) * (dtrW T u t r) ^ 2 *
          derivWithin
            (fun s ↦ r * (1 - (dtW T u s r) ^ 2) /
              (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t := by rfl

private lemma hasDerivWithinAt_r_div_delta32_t {T : ℝ} {u : ℝ → ℝ → ℝ} {t r : ℝ}
    (hΔ : 0 < radialDelta T u t r)
    (hpt : HasDerivWithinAt (fun s ↦ dtW T u s r) (dttW T u t r) (Icc 0 T) t)
    (hpr : HasDerivWithinAt (fun s ↦ dr u s r) (dtrW T u t r) (Icc 0 T) t) :
    HasDerivWithinAt (fun s ↦ r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r)))
      (derivWithin (fun s ↦ r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r)))
        (Icc 0 T) t) (Icc 0 T) t := by
  have hΔt := hasDerivWithinAt_radialDelta_t hpt hpr rfl rfl
  have hden := hΔt.mul (hΔt.sqrt hΔ.ne')
  have hden0 : radialDelta T u t r * Real.sqrt (radialDelta T u t r) ≠ 0 :=
    mul_ne_zero hΔ.ne' (Real.sqrt_pos.mpr hΔ).ne'
  exact ((hasDerivWithinAt_const t (Icc 0 T) r).div hden hden0).differentiableWithinAt
    |>.hasDerivWithinAt

private lemma hasDerivAt_r_div_delta32_r {T : ℝ} {u : ℝ → ℝ → ℝ} {t r : ℝ}
    (hΔ : 0 < radialDelta T u t r)
    (hpt : HasDerivAt (fun ρ ↦ dtW T u t ρ) (dtrW T u t r) r)
    (hpr : HasDerivAt (fun ρ ↦ dr u t ρ) (drr u t r) r) :
    HasDerivAt (fun ρ ↦ ρ / (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ)))
      (deriv (fun ρ ↦ ρ / (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r) r := by
  have hΔr := hasDerivAt_radialDelta_r hpt hpr rfl rfl
  have hden := hΔr.mul (hΔr.sqrt hΔ.ne')
  have hden0 : radialDelta T u t r * Real.sqrt (radialDelta T u t r) ≠ 0 :=
    mul_ne_zero hΔ.ne' (Real.sqrt_pos.mpr hΔ).ne'
  exact ((hasDerivAt_id r).div hden hden0).differentiableAt.hasDerivAt

/-- Simplified algebraic identity for `W¹` (`main.tex:436`, restoring the factor `1 / 2` omitted
in `main.tex:439`). -/
theorem balanceW1_eq_simplified {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T) {t r : ℝ} (ht : t ∈ Icc 0 T)
    (hΔ : 0 < radialDelta T u t r)
    (hpt_t : HasDerivWithinAt (fun s ↦ dtW T u s r) (dttW T u t r) (Icc 0 T) t)
    (hpr_t : HasDerivWithinAt (fun s ↦ dr u s r) (dtrW T u t r) (Icc 0 T) t) :
    balanceW1 T u t r =
      (1 / 2 : ℝ) *
        derivWithin
          (fun s ↦ r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t *
        ((dtrW T u t r) ^ 2 * (1 - (dtW T u t r) ^ 2) +
          2 * dttW T u t r * dtrW T u t r * dtW T u t r * dr u t r -
          (dttW T u t r) ^ 2 * (1 + (dr u t r) ^ 2)) := by
  have huniq_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  set k0 := r / (radialDelta T u t r * Real.sqrt (radialDelta T u t r))
  set kt := derivWithin
    (fun s ↦ r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t
  have hkt := hasDerivWithinAt_r_div_delta32_t hΔ hpt_t hpr_t
  have hd1 : derivWithin
      (fun s ↦ r * (1 + (dr u s r) ^ 2) /
        (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      kt * (1 + (dr u t r) ^ 2) + k0 * (2 * dr u t r * dtrW T u t r) := by
    have heq : (fun s ↦ r * (1 + (dr u s r) ^ 2) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ (r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) *
          (1 + (dr u s r) ^ 2) := by ext s; ring
    rw [heq]
    have hfac : HasDerivWithinAt (fun s ↦ 1 + (dr u s r) ^ 2) (2 * dr u t r * dtrW T u t r)
        (Icc 0 T) t := by
      convert (hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).add (hpr_t.pow 2) using 1; ring
    exact (hkt.mul hfac).derivWithin huniq_t
  have hd2 : derivWithin
      (fun s ↦ r * dtW T u s r * dr u s r /
        (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      kt * (dtW T u t r * dr u t r) +
        k0 * (dttW T u t r * dr u t r + dtW T u t r * dtrW T u t r) := by
    have heq : (fun s ↦ r * dtW T u s r * dr u s r /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ (r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) *
          (dtW T u s r * dr u s r) := by ext s; ring
    rw [heq]
    have hfac : HasDerivWithinAt (fun s ↦ dtW T u s r * dr u s r)
        (dttW T u t r * dr u t r + dtW T u t r * dtrW T u t r) (Icc 0 T) t := by
      convert hpt_t.mul hpr_t using 1
    exact (hkt.mul hfac).derivWithin huniq_t
  have hd3 : derivWithin
      (fun s ↦ r * (1 - (dtW T u s r) ^ 2) /
        (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      kt * (1 - (dtW T u t r) ^ 2) + k0 * (-(2 * dtW T u t r * dttW T u t r)) := by
    have heq : (fun s ↦ r * (1 - (dtW T u s r) ^ 2) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ (r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) *
          (1 - (dtW T u s r) ^ 2) := by ext s; ring
    rw [heq]
    have hfac : HasDerivWithinAt (fun s ↦ 1 - (dtW T u s r) ^ 2)
        (-(2 * dtW T u t r * dttW T u t r)) (Icc 0 T) t := by
      convert (hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).sub (hpt_t.pow 2) using 1; ring
    exact (hkt.mul hfac).derivWithin huniq_t
  rw [balanceW1_def, hd1, hd2, hd3]; ring

/-- Second-order energy balance law `(3.10)` (`main.tex:425-431`) at any point `(t, r)` where the
second-order jet is differentiable with mixed symmetry `∂_r φ_tt = ∂_t φ_tr` and `(3.5)` holds. -/
theorem balanceLaw_ph3 {T : ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 < T) {t r pttt pttr ptrr : ℝ}
    (ht : t ∈ Icc 0 T) (hΔ : 0 < radialDelta T u t r)
    (hpt_t : HasDerivWithinAt (fun s ↦ dtW T u s r) (dttW T u t r) (Icc 0 T) t)
    (hpr_t : HasDerivWithinAt (fun s ↦ dr u s r) (dtrW T u t r) (Icc 0 T) t)
    (hptt_t : HasDerivWithinAt (fun s ↦ dttW T u s r) pttt (Icc 0 T) t)
    (hptr_t : HasDerivWithinAt (fun s ↦ dtrW T u s r) pttr (Icc 0 T) t)
    (hpt_r : HasDerivAt (fun ρ ↦ dtW T u t ρ) (dtrW T u t r) r)
    (hpr_r : HasDerivAt (fun ρ ↦ dr u t ρ) (drr u t r) r)
    (hptt_r : HasDerivAt (fun ρ ↦ dttW T u t ρ) pttr r)
    (hptr_r : HasDerivAt (fun ρ ↦ dtrW T u t ρ) ptrr r)
    (hpde35 :
      derivWithin
        (fun s ↦
          (r * dttW T u s r * (1 + (dr u s r) ^ 2) -
            r * dtW T u s r * dr u s r * dtrW T u s r) /
            (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t -
      deriv
        (fun ρ ↦
          (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r = 0) :
    (1 / 2 : ℝ) *
      derivWithin
        (fun s ↦
          (r * (dttW T u s r) ^ 2 * (1 + (dr u s r) ^ 2) +
            r * (dtrW T u s r) ^ 2 * (1 - (dtW T u s r) ^ 2)) /
            (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t -
      deriv
        (fun ρ ↦
          (ρ * dttW T u t ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            ρ * dr u t ρ * dtW T u t ρ * (dttW T u t ρ) ^ 2) /
            (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r =
    balanceW1 T u t r := by
  have huniq_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  set k0 := r / (radialDelta T u t r * Real.sqrt (radialDelta T u t r))
  set kt := derivWithin
    (fun s ↦ r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t
  set kr := deriv (fun ρ ↦ ρ / (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r
  have hkt := hasDerivWithinAt_r_div_delta32_t hΔ hpt_t hpr_t
  have hkr := hasDerivAt_r_div_delta32_r hΔ hpt_r hpr_r
  set pdt := kt * (dttW T u t r * (1 + (dr u t r) ^ 2) - dtW T u t r * dr u t r * dtrW T u t r) +
    k0 * (pttt * (1 + (dr u t r) ^ 2) + dttW T u t r * (2 * dr u t r * dtrW T u t r) -
      (dttW T u t r * dr u t r * dtrW T u t r + dtW T u t r * dtrW T u t r * dtrW T u t r +
        dtW T u t r * dr u t r * pttr))
  set pdr :=
    kr * (dtrW T u t r * (1 - (dtW T u t r) ^ 2) + dr u t r * dtW T u t r * dttW T u t r) +
    k0 * (ptrr * (1 - (dtW T u t r) ^ 2) + dtrW T u t r * (-(2 * dtW T u t r * dtrW T u t r)) +
      (drr u t r * dtW T u t r * dttW T u t r + dr u t r * dtrW T u t r * dttW T u t r +
        dr u t r * dtW T u t r * pttr))
  have hpde_t : derivWithin
      (fun s ↦
        (r * dttW T u s r * (1 + (dr u s r) ^ 2) - r * dtW T u s r * dr u s r * dtrW T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t = pdt := by
    have heq : (fun s ↦
        (r * dttW T u s r * (1 + (dr u s r) ^ 2) - r * dtW T u s r * dr u s r * dtrW T u s r) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ (r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) *
          (dttW T u s r * (1 + (dr u s r) ^ 2) - dtW T u s r * dr u s r * dtrW T u s r) := by
      ext s; ring
    rw [heq]
    have hfac1 : HasDerivWithinAt (fun s ↦ 1 + (dr u s r) ^ 2) (2 * dr u t r * dtrW T u t r)
        (Icc 0 T) t := by
      convert (hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).add (hpr_t.pow 2) using 1; ring
    have hfac : HasDerivWithinAt
        (fun s ↦ dttW T u s r * (1 + (dr u s r) ^ 2) - dtW T u s r * dr u s r * dtrW T u s r)
        (pttt * (1 + (dr u t r) ^ 2) + dttW T u t r * (2 * dr u t r * dtrW T u t r) -
          (dttW T u t r * dr u t r * dtrW T u t r + dtW T u t r * dtrW T u t r * dtrW T u t r +
            dtW T u t r * dr u t r * pttr)) (Icc 0 T) t := by
      convert (hptt_t.mul hfac1).sub ((hpt_t.mul hpr_t).mul hptr_t) using 1
      dsimp only [Pi.mul_apply]; ring
    exact (hkt.mul hfac).derivWithin huniq_t
  have hpde_r : deriv
      (fun ρ ↦
        (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r = pdr := by
    have heq : (fun ρ ↦
        (ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * dttW T u t ρ) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) =
        fun ρ ↦ (ρ / (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) *
          (dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) + dr u t ρ * dtW T u t ρ * dttW T u t ρ) := by
      ext ρ; ring
    rw [heq]
    have hfac1 : HasDerivAt (fun ρ ↦ 1 - (dtW T u t ρ) ^ 2)
        (-(2 * dtW T u t r * dtrW T u t r)) r := by
      convert (hasDerivAt_const r (1 : ℝ)).sub (hpt_r.pow 2) using 1; ring
    have hfac : HasDerivAt
        (fun ρ ↦ dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) + dr u t ρ * dtW T u t ρ * dttW T u t ρ)
        (ptrr * (1 - (dtW T u t r) ^ 2) + dtrW T u t r * (-(2 * dtW T u t r * dtrW T u t r)) +
          (drr u t r * dtW T u t r * dttW T u t r + dr u t r * dtrW T u t r * dttW T u t r +
            dr u t r * dtW T u t r * pttr)) r := by
      convert (hptr_r.mul hfac1).add ((hpr_r.mul hpt_r).mul hptt_r) using 1
      dsimp only [Pi.mul_apply]; ring
    exact (hkr.mul hfac).deriv
  have hlhs_t : derivWithin
      (fun s ↦
        (r * (dttW T u s r) ^ 2 * (1 + (dr u s r) ^ 2) +
          r * (dtrW T u s r) ^ 2 * (1 - (dtW T u s r) ^ 2)) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) (Icc 0 T) t =
      kt * ((dttW T u t r) ^ 2 * (1 + (dr u t r) ^ 2) +
          (dtrW T u t r) ^ 2 * (1 - (dtW T u t r) ^ 2)) +
        k0 * (2 * dttW T u t r * pttt * (1 + (dr u t r) ^ 2) +
            (dttW T u t r) ^ 2 * (2 * dr u t r * dtrW T u t r) +
          (2 * dtrW T u t r * pttr * (1 - (dtW T u t r) ^ 2) +
            (dtrW T u t r) ^ 2 * (-(2 * dtW T u t r * dttW T u t r)))) := by
    have heq : (fun s ↦
        (r * (dttW T u s r) ^ 2 * (1 + (dr u s r) ^ 2) +
          r * (dtrW T u s r) ^ 2 * (1 - (dtW T u s r) ^ 2)) /
          (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) =
        fun s ↦ (r / (radialDelta T u s r * Real.sqrt (radialDelta T u s r))) *
          ((dttW T u s r) ^ 2 * (1 + (dr u s r) ^ 2) +
            (dtrW T u s r) ^ 2 * (1 - (dtW T u s r) ^ 2)) := by ext s; ring
    rw [heq]
    have h1 : HasDerivWithinAt (fun s ↦ (dttW T u s r) ^ 2) (2 * dttW T u t r * pttt)
        (Icc 0 T) t := by convert hptt_t.pow 2 using 1; ring
    have h2 : HasDerivWithinAt (fun s ↦ 1 + (dr u s r) ^ 2) (2 * dr u t r * dtrW T u t r)
        (Icc 0 T) t := by
      convert (hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).add (hpr_t.pow 2) using 1; ring
    have h3 : HasDerivWithinAt (fun s ↦ (dtrW T u s r) ^ 2) (2 * dtrW T u t r * pttr)
        (Icc 0 T) t := by convert hptr_t.pow 2 using 1; ring
    have h4 : HasDerivWithinAt (fun s ↦ 1 - (dtW T u s r) ^ 2)
        (-(2 * dtW T u t r * dttW T u t r)) (Icc 0 T) t := by
      convert (hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).sub (hpt_t.pow 2) using 1; ring
    exact (hkt.mul ((h1.mul h2).add (h3.mul h4))).derivWithin huniq_t
  have hlhs_r : deriv
      (fun ρ ↦
        (ρ * dttW T u t ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * (dttW T u t ρ) ^ 2) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) r =
      kr * (dttW T u t r * dtrW T u t r * (1 - (dtW T u t r) ^ 2) +
          dr u t r * dtW T u t r * (dttW T u t r) ^ 2) +
        k0 * (pttr * dtrW T u t r * (1 - (dtW T u t r) ^ 2) +
            dttW T u t r * ptrr * (1 - (dtW T u t r) ^ 2) +
            dttW T u t r * dtrW T u t r * (-(2 * dtW T u t r * dtrW T u t r)) +
          (drr u t r * dtW T u t r * (dttW T u t r) ^ 2 +
            dr u t r * dtrW T u t r * (dttW T u t r) ^ 2 +
            dr u t r * dtW T u t r * (2 * dttW T u t r * pttr))) := by
    have heq : (fun ρ ↦
        (ρ * dttW T u t ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          ρ * dr u t ρ * dtW T u t ρ * (dttW T u t ρ) ^ 2) /
          (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) =
        fun ρ ↦ (ρ / (radialDelta T u t ρ * Real.sqrt (radialDelta T u t ρ))) *
          (dttW T u t ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
            dr u t ρ * dtW T u t ρ * (dttW T u t ρ) ^ 2) := by ext ρ; ring
    rw [heq]
    have h1 : HasDerivAt (fun ρ ↦ 1 - (dtW T u t ρ) ^ 2)
        (-(2 * dtW T u t r * dtrW T u t r)) r := by
      convert (hasDerivAt_const r (1 : ℝ)).sub (hpt_r.pow 2) using 1; ring
    have h2 : HasDerivAt (fun ρ ↦ (dttW T u t ρ) ^ 2) (2 * dttW T u t r * pttr) r := by
      convert hptt_r.pow 2 using 1; ring
    have hfac : HasDerivAt
        (fun ρ ↦ dttW T u t ρ * dtrW T u t ρ * (1 - (dtW T u t ρ) ^ 2) +
          dr u t ρ * dtW T u t ρ * (dttW T u t ρ) ^ 2)
        (pttr * dtrW T u t r * (1 - (dtW T u t r) ^ 2) +
            dttW T u t r * ptrr * (1 - (dtW T u t r) ^ 2) +
            dttW T u t r * dtrW T u t r * (-(2 * dtW T u t r * dtrW T u t r)) +
          (drr u t r * dtW T u t r * (dttW T u t r) ^ 2 +
            dr u t r * dtrW T u t r * (dttW T u t r) ^ 2 +
            dr u t r * dtW T u t r * (2 * dttW T u t r * pttr))) r := by
      convert ((hptt_r.mul hptr_r).mul h1).add ((hpr_r.mul hpt_r).mul h2) using 1
      dsimp only [Pi.mul_apply]; ring
    exact (hkr.mul hfac).deriv
  rw [hpde_t, hpde_r] at hpde35
  rw [hlhs_t, hlhs_r, balanceW1_eq_simplified hT ht hΔ hpt_t hpr_t]
  have hpde35' : dttW T u t r * (pdt - pdr) = 0 := by rw [hpde35]; ring
  dsimp only [pdt, pdr] at hpde35'
  change _ = (1 / 2 : ℝ) * kt * _
  linarith [hpde35']

/-! ### Part 2: Section 5 Determinant Null-Form Identities & Eq. `(6.2)` -/

/-- Leading 2×2 submatrix `(a, b; c¹, d¹)` of matrix `A` (`main.tex:670-703`). -/
noncomputable def matALeading (r pt pr ptt ptr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := 1 + pr ^ 2 - pt ^ 2
  !![(1 / 2 : ℝ) * (pt ^ 2 + pr ^ 2) / (r * Real.sqrt Δ), (pt * pr) / (r * Real.sqrt Δ);
     (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ),
     (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) / (Δ * Real.sqrt Δ)]

/-- Full 2×2 matrix `A` (`main.tex:670-703`) induced by `(3.2)` and `(3.13)`. -/
noncomputable def matA (r pt pr ptt ptr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := 1 + pr ^ 2 - pt ^ 2
  !![(1 / 2 : ℝ) * (pt ^ 2 + pr ^ 2) / (r * Real.sqrt Δ), (pt * pr) / (r * Real.sqrt Δ);
     (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ) +
       (1 / 2 : ℝ) * (pt * ptt * (1 + pr ^ 2) - pt ^ 2 * pr * ptr) / (Δ * Real.sqrt Δ),
     (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) / (Δ * Real.sqrt Δ) +
       (1 / 2 : ℝ) * (pt * ptr * (1 - pt ^ 2) + pt ^ 2 * pr * ptt) / (Δ * Real.sqrt Δ) +
       (1 / 4 : ℝ) * pt ^ 2 / (r * Real.sqrt Δ)]

lemma matALeading_def (r pt pr ptt ptr : ℝ) :
    matALeading r pt pr ptt ptr =
      let Δ := 1 + pr ^ 2 - pt ^ 2
      !![(1 / 2 : ℝ) * (pt ^ 2 + pr ^ 2) / (r * Real.sqrt Δ), (pt * pr) / (r * Real.sqrt Δ);
         (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ),
         (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) /
           (Δ * Real.sqrt Δ)] := by rfl

lemma matA_def (r pt pr ptt ptr : ℝ) :
    matA r pt pr ptt ptr =
      let Δ := 1 + pr ^ 2 - pt ^ 2
      !![(1 / 2 : ℝ) * (pt ^ 2 + pr ^ 2) / (r * Real.sqrt Δ), (pt * pr) / (r * Real.sqrt Δ);
         (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ) +
           (1 / 2 : ℝ) * (pt * ptt * (1 + pr ^ 2) - pt ^ 2 * pr * ptr) / (Δ * Real.sqrt Δ),
         (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) /
             (Δ * Real.sqrt Δ) +
           (1 / 2 : ℝ) * (pt * ptr * (1 - pt ^ 2) + pt ^ 2 * pr * ptt) / (Δ * Real.sqrt Δ) +
           (1 / 4 : ℝ) * pt ^ 2 / (r * Real.sqrt Δ)] := by rfl

/-- Exact determinant formula for the leading part `a * d¹ - b * c¹` of matrix `A`. -/
theorem detA_leading_eq {r pt pr ptt ptr : ℝ} (hr : 0 < r) (hΔ : 0 < 1 + pr ^ 2 - pt ^ 2) :
    (matALeading r pt pr ptt ptr).det =
      ((pt ^ 2 + pr ^ 2) * (ptr ^ 2 * (1 - pt ^ 2) + ptt ^ 2 * (1 + pr ^ 2)) -
        4 * pt * pr * (ptt * ptr * (1 + pr ^ 2) - pt * pr * ptr ^ 2)) /
        (4 * (1 + pr ^ 2 - pt ^ 2) ^ 2) := by
  rw [matALeading_def, Matrix.det_fin_two_of]
  have hΔne : 1 + pr ^ 2 - pt ^ 2 ≠ 0 := hΔ.ne'
  have hsq : Real.sqrt (1 + pr ^ 2 - pt ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hsq2 : ∀ a : ℝ, a = 1 + pr ^ 2 - pt ^ 2 → Real.sqrt a ^ 2 = a :=
    fun a ha ↦ Real.sq_sqrt (ha ▸ hΔ.le)
  field_simp [hr.ne', hΔne, hsq]; ring_nf; rw [hsq2 _ (by ring)]; ring

/-- Nonnegativity of the leading determinant term `a * d¹ - b * c¹` of `A` for `|pt| < 1`. -/
theorem detA_leading_nonneg {r pt pr ptt ptr : ℝ} (hr : 0 < r) (hpt : |pt| < 1) :
    0 ≤ (matALeading r pt pr ptt ptr).det := by
  have ⟨_, _⟩ := abs_lt.mp hpt
  have hpt2 : pt ^ 2 < 1 := by nlinarith
  have hΔ : 0 < 1 + pr ^ 2 - pt ^ 2 := by nlinarith [sq_nonneg pr]
  rw [detA_leading_eq hr hΔ]
  set N := (pt ^ 2 + pr ^ 2) * (ptr ^ 2 * (1 - pt ^ 2) + ptt ^ 2 * (1 + pr ^ 2)) -
    4 * pt * pr * (ptt * ptr * (1 + pr ^ 2) - pt * pr * ptr ^ 2)
  have hN : 0 ≤ N := by
    by_cases h0 : pt ^ 2 + pr ^ 2 = 0
    · have hpt0 : pt = 0 := by nlinarith [sq_nonneg pt, sq_nonneg pr]
      have hpr0 : pr = 0 := by nlinarith [sq_nonneg pt, sq_nonneg pr]
      simp [N, hpt0, hpr0]
    · have hpos : 0 < pt ^ 2 + pr ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg pt) (sq_nonneg pr)) (Ne.symm h0)
      have hid : (pt ^ 2 + pr ^ 2) * N =
          (1 + pr ^ 2) * ((pt ^ 2 + pr ^ 2) * ptt - 2 * pt * pr * ptr) ^ 2 +
            (1 - pt ^ 2) * (pt ^ 2 - pr ^ 2) ^ 2 * ptr ^ 2 := by dsimp [N]; ring
      have h1pt : 0 ≤ 1 - pt ^ 2 := by linarith
      have hrhs : 0 ≤ (pt ^ 2 + pr ^ 2) * N := by rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hrhs hpos
  positivity

/-- Decomposition `det A = (a * d¹ - b * c¹) + (a * d² - b * c²) + a * d³` (`main.tex:724`). -/
theorem detA_decomp (r pt pr ptt ptr : ℝ) :
    let Δ := 1 + pr ^ 2 - pt ^ 2
    (matA r pt pr ptt ptr).det =
      (matALeading r pt pr ptt ptr).det +
        ((1 / 2 : ℝ) * (pt ^ 2 + pr ^ 2) / (r * Real.sqrt Δ) *
            ((1 / 2 : ℝ) * (pt * ptr * (1 - pt ^ 2) + pt ^ 2 * pr * ptt) / (Δ * Real.sqrt Δ)) -
          (pt * pr) / (r * Real.sqrt Δ) *
            ((1 / 2 : ℝ) * (pt * ptt * (1 + pr ^ 2) - pt ^ 2 * pr * ptr) / (Δ * Real.sqrt Δ))) +
        (1 / 2 : ℝ) * (pt ^ 2 + pr ^ 2) / (r * Real.sqrt Δ) *
          ((1 / 4 : ℝ) * pt ^ 2 / (r * Real.sqrt Δ)) := by
  rw [matA_def, matALeading_def, Matrix.det_fin_two_of, Matrix.det_fin_two_of]; ring

/-- Leading 2×2 submatrix `(a, b; c¹, d¹)` of matrix `B` (`main.tex:745-773`). -/
noncomputable def matBLeading (r pt pr ptt ptr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := 1 + pr ^ 2 - pt ^ 2
  !![(1 / 2 : ℝ) * (r * ptt ^ 2 * (1 + pr ^ 2) + r * ptr ^ 2 * (1 - pt ^ 2)) / (Δ * Real.sqrt Δ),
     (r * ptr * ptt * (1 - pt ^ 2) + r * pr * pt * ptt ^ 2) / (Δ * Real.sqrt Δ);
     (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ),
     (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) / (Δ * Real.sqrt Δ)]

/-- Subleading 2×2 determinant block `(a, b; c², d²)` of matrix `B` (`main.tex:745-773`). -/
noncomputable def matBSub (r pt pr ptt ptr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := 1 + pr ^ 2 - pt ^ 2
  !![(1 / 2 : ℝ) * (r * ptt ^ 2 * (1 + pr ^ 2) + r * ptr ^ 2 * (1 - pt ^ 2)) / (Δ * Real.sqrt Δ),
     (r * ptr * ptt * (1 - pt ^ 2) + r * pr * pt * ptt ^ 2) / (Δ * Real.sqrt Δ);
     (1 / 2 : ℝ) * (pt * ptt * (1 + pr ^ 2) - pt ^ 2 * pr * ptr) / (Δ * Real.sqrt Δ),
     (1 / 2 : ℝ) * (pt * ptr * (1 - pt ^ 2) + pt ^ 2 * pr * ptt) / (Δ * Real.sqrt Δ)]

/-- Full 2×2 matrix `B` (`main.tex:745-773`) induced by `(3.10)` and `(3.13)`. -/
noncomputable def matB (r pt pr ptt ptr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := 1 + pr ^ 2 - pt ^ 2
  !![(1 / 2 : ℝ) * (r * ptt ^ 2 * (1 + pr ^ 2) + r * ptr ^ 2 * (1 - pt ^ 2)) / (Δ * Real.sqrt Δ),
     (r * ptr * ptt * (1 - pt ^ 2) + r * pr * pt * ptt ^ 2) / (Δ * Real.sqrt Δ);
     (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ) +
       (1 / 2 : ℝ) * (pt * ptt * (1 + pr ^ 2) - pt ^ 2 * pr * ptr) / (Δ * Real.sqrt Δ),
     (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) / (Δ * Real.sqrt Δ) +
       (1 / 2 : ℝ) * (pt * ptr * (1 - pt ^ 2) + pt ^ 2 * pr * ptt) / (Δ * Real.sqrt Δ) +
       (1 / 4 : ℝ) * pt ^ 2 / (r * Real.sqrt Δ)]

lemma matBLeading_def (r pt pr ptt ptr : ℝ) :
    matBLeading r pt pr ptt ptr =
      let Δ := 1 + pr ^ 2 - pt ^ 2
      !![(1 / 2 : ℝ) * (r * ptt ^ 2 * (1 + pr ^ 2) + r * ptr ^ 2 * (1 - pt ^ 2)) /
           (Δ * Real.sqrt Δ),
         (r * ptr * ptt * (1 - pt ^ 2) + r * pr * pt * ptt ^ 2) / (Δ * Real.sqrt Δ);
         (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ),
         (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) /
           (Δ * Real.sqrt Δ)] := by rfl

lemma matBSub_def (r pt pr ptt ptr : ℝ) :
    matBSub r pt pr ptt ptr =
      let Δ := 1 + pr ^ 2 - pt ^ 2
      !![(1 / 2 : ℝ) * (r * ptt ^ 2 * (1 + pr ^ 2) + r * ptr ^ 2 * (1 - pt ^ 2)) /
           (Δ * Real.sqrt Δ),
         (r * ptr * ptt * (1 - pt ^ 2) + r * pr * pt * ptt ^ 2) / (Δ * Real.sqrt Δ);
         (1 / 2 : ℝ) * (pt * ptt * (1 + pr ^ 2) - pt ^ 2 * pr * ptr) / (Δ * Real.sqrt Δ),
         (1 / 2 : ℝ) * (pt * ptr * (1 - pt ^ 2) + pt ^ 2 * pr * ptt) /
           (Δ * Real.sqrt Δ)] := by rfl

lemma matB_def (r pt pr ptt ptr : ℝ) :
    matB r pt pr ptt ptr =
      let Δ := 1 + pr ^ 2 - pt ^ 2
      !![(1 / 2 : ℝ) * (r * ptt ^ 2 * (1 + pr ^ 2) + r * ptr ^ 2 * (1 - pt ^ 2)) /
           (Δ * Real.sqrt Δ),
         (r * ptr * ptt * (1 - pt ^ 2) + r * pr * pt * ptt ^ 2) / (Δ * Real.sqrt Δ);
         (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ) +
           (1 / 2 : ℝ) * (pt * ptt * (1 + pr ^ 2) - pt ^ 2 * pr * ptr) / (Δ * Real.sqrt Δ),
         (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) /
             (Δ * Real.sqrt Δ) +
           (1 / 2 : ℝ) * (pt * ptr * (1 - pt ^ 2) + pt ^ 2 * pr * ptt) / (Δ * Real.sqrt Δ) +
           (1 / 4 : ℝ) * pt ^ 2 / (r * Real.sqrt Δ)] := by rfl

private lemma det_div_delta32_eq {Δ a b c d : ℝ} (hΔ : 0 < Δ) :
    a / (Δ * Real.sqrt Δ) * (d / (Δ * Real.sqrt Δ)) -
      b / (Δ * Real.sqrt Δ) * (c / (Δ * Real.sqrt Δ)) =
    (a * d - b * c) / Δ ^ 3 := by
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hsq_ne : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  field_simp [hΔ.ne', hsq_ne]
  rw [hsq]

/-- Exact square factorization for `a * d¹ - b * c¹` of matrix `B` (`main.tex:806`, restoring
the `1 / Δ³` denominator). -/
theorem detB_leading_eq {r pt pr ptt ptr : ℝ} (hΔ : 0 < 1 + pr ^ 2 - pt ^ 2) :
    (matBLeading r pt pr ptt ptr).det =
      (r ^ 2 / (1 + pr ^ 2 - pt ^ 2) ^ 3) *
        ((ptr ^ 2 * (1 - pt ^ 2) - ptt ^ 2 * (1 + pr ^ 2)) / 2 + pt * pr * ptt * ptr) ^ 2 := by
  rw [matBLeading_def, Matrix.det_fin_two_of, det_div_delta32_eq hΔ]
  field_simp [hΔ.ne']; ring

/-- Nonnegativity of `a * d¹ - b * c¹` of matrix `B`. -/
theorem detB_leading_nonneg {r pt pr ptt ptr : ℝ} (hΔ : 0 < 1 + pr ^ 2 - pt ^ 2) :
    0 ≤ (matBLeading r pt pr ptt ptr).det := by
  rw [detB_leading_eq hΔ]; positivity

/-- Exact null-form factorization of `a * d² - b * c²` of matrix `B` (`main.tex:754-799`). -/
theorem detB_sub_eq {r pt pr ptt ptr : ℝ} (hΔ : 0 < 1 + pr ^ 2 - pt ^ 2) :
    (matBSub r pt pr ptt ptr).det =
      (r / (4 * (1 + pr ^ 2 - pt ^ 2) ^ 3)) * (pt ^ 2 * pr * ptt + pt * ptr * (1 - pt ^ 2)) *
        ((1 - pt ^ 2) * ptr ^ 2 - (1 + pr ^ 2) * ptt ^ 2 + 2 * pt * pr * ptt * ptr) := by
  rw [matBSub_def, Matrix.det_fin_two_of, det_div_delta32_eq hΔ]
  field_simp [hΔ.ne']; ring

/-- Decomposition `det B = (a * d¹ - b * c¹) + (a * d² - b * c²) + a * d³` (`main.tex:796`). -/
theorem detB_decomp (r pt pr ptt ptr : ℝ) :
    let Δ := 1 + pr ^ 2 - pt ^ 2
    (matB r pt pr ptt ptr).det =
      (matBLeading r pt pr ptt ptr).det + (matBSub r pt pr ptt ptr).det +
        (1 / 2 : ℝ) * (r * ptt ^ 2 * (1 + pr ^ 2) + r * ptr ^ 2 * (1 - pt ^ 2)) /
            (Δ * Real.sqrt Δ) *
          ((1 / 4 : ℝ) * pt ^ 2 / (r * Real.sqrt Δ)) := by
  rw [matB_def, matBLeading_def, matBSub_def, Matrix.det_fin_two_of, Matrix.det_fin_two_of,
    Matrix.det_fin_two_of]
  ring

/-- Leading 2×2 submatrix `(a¹, b¹; c¹, d¹)` of matrix `D` (`main.tex:889-938`). -/
noncomputable def matDLeading (r pt pr ptt ptr pttt pttr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := 1 + pr ^ 2 - pt ^ 2
  !![(1 / 2 : ℝ) * (r * pttt ^ 2 * (1 + pr ^ 2) + r * pttr ^ 2 * (1 - pt ^ 2)) /
       (Δ * Real.sqrt Δ),
     (r * pttt * pttr * (1 - pt ^ 2) + r * pttt ^ 2 * pt * pr) / (Δ * Real.sqrt Δ);
     (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ),
     (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) / (Δ * Real.sqrt Δ)]

lemma matDLeading_def (r pt pr ptt ptr pttt pttr : ℝ) :
    matDLeading r pt pr ptt ptr pttt pttr =
      let Δ := 1 + pr ^ 2 - pt ^ 2
      !![(1 / 2 : ℝ) * (r * pttt ^ 2 * (1 + pr ^ 2) + r * pttr ^ 2 * (1 - pt ^ 2)) /
           (Δ * Real.sqrt Δ),
         (r * pttt * pttr * (1 - pt ^ 2) + r * pttt ^ 2 * pt * pr) / (Δ * Real.sqrt Δ);
         (r * ptt * ptr * (1 + pr ^ 2) - r * pt * pr * ptr ^ 2) / (Δ * Real.sqrt Δ),
         (1 / 2 : ℝ) * (r * ptr ^ 2 * (1 - pt ^ 2) + r * ptt ^ 2 * (1 + pr ^ 2)) /
           (Δ * Real.sqrt Δ)] := by rfl

/-- Exact sum-of-squares factorization for `a¹ * d¹ - b¹ * c¹` of matrix `D` (`main.tex:973-974`,
restoring the exponent `^ 2` on the second parenthesis). -/
theorem detD_leading_eq {r pt pr ptt ptr pttt pttr : ℝ} (hΔ : 0 < 1 + pr ^ 2 - pt ^ 2) :
    (matDLeading r pt pr ptt ptr pttt pttr).det =
      (r ^ 2 / (4 * (1 + pr ^ 2 - pt ^ 2) ^ 3)) * (1 + pr ^ 2) * (1 - pt ^ 2) *
          (pttt * ptr - ptt * pttr) ^ 2 +
        (r ^ 2 / (4 * (1 + pr ^ 2 - pt ^ 2) ^ 3)) *
          (pttr * ptr * (1 - pt ^ 2) - pttt * ptt * (1 + pr ^ 2) +
            2 * pttt * ptr * pt * pr) ^ 2 := by
  rw [matDLeading_def, Matrix.det_fin_two_of, det_div_delta32_eq hΔ]
  field_simp [hΔ.ne']; ring

/-- Nonnegativity of `a¹ * d¹ - b¹ * c¹` of matrix `D` when `|pt| ≤ 1` and `Δ > 0`. -/
theorem detD_leading_nonneg {r pt pr ptt ptr pttt pttr : ℝ}
    (hpt : |pt| ≤ 1) (hΔ : 0 < 1 + pr ^ 2 - pt ^ 2) :
    0 ≤ (matDLeading r pt pr ptt ptr pttt pttr).det := by
  rw [detD_leading_eq hΔ]
  have ⟨_, _⟩ := abs_le.mp hpt
  have hpt2 : pt ^ 2 ≤ 1 := by nlinarith
  have h1pt : 0 ≤ 1 - pt ^ 2 := by linarith
  positivity

/-- Hessian determinant identities `(6.2)` (`main.tex:999-1006`), including the corrected `+` sign
on the final term of the second identity (`main.tex:1004`). -/
theorem hessian_det_identity {r pt pr ptt ptr prr : ℝ} (hr : 0 < r) (hpt : 1 - pt ^ 2 ≠ 0)
    (hpde :
      r * (1 - pt ^ 2) * prr =
        r * ptt * (1 + pr ^ 2) - 2 * r * pt * pr * ptr - pr * (1 + pr ^ 2 - pt ^ 2)) :
    (ptt * prr - ptr ^ 2 =
      ((1 + pr ^ 2) * ptt ^ 2 - 2 * pt * pr * ptt * ptr - (1 - pt ^ 2) * ptr ^ 2) /
          (1 - pt ^ 2) -
        (pr * ptt / r) * ((1 + pr ^ 2 - pt ^ 2) / (1 - pt ^ 2))) ∧
    (ptt * prr - ptr ^ 2 =
      ((1 - pt ^ 2) * prr ^ 2 + 2 * pt * pr * ptr * prr - (1 + pr ^ 2) * ptr ^ 2) /
          (1 + pr ^ 2) +
        (pr * prr / r) * ((1 + pr ^ 2 - pt ^ 2) / (1 + pr ^ 2))) := by
  have hpr : 1 + pr ^ 2 ≠ 0 := by positivity
  constructor
  · field_simp [hr.ne', hpt]; linear_combination ptt * hpde
  · field_simp [hr.ne', hpr]; linear_combination -prr * hpde

end Papers.arxiv_2212_08828

end

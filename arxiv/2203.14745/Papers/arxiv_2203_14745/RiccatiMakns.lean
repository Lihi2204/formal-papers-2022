module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Section 2: Riccati Formulation, Reductions, Parity, and Local Conservation

This module formalizes the core Riccati pseudo-potential theory of Section 2 (`sec:riccati`) of
`arXiv:2203.14745v2`:

* Compatibility `[∂ₜ, ∂ₓ] u = 0` of the deformed Riccati system (`ricc1`–`ricc2`) with the
  auxiliary system (`ricc1r`–`ricc2s`), deriving the MAKNS equations (`mnls11`–`mnls22`) from
  two distinct Riccati branches and isospectrality `∂ₜ ζ = 0` on MAKNS solutions (`u ≠ 0`).
* Standard AKNS / NLS limit (`nlspot`, `potder`): `V_NLS(ρ) = -ρ²` forces `X = 0` and admits
  the trivial auxiliary solution `r = s = 0`.
* MNLS reduction (`nlspsi`, `nlsd`): `q = i (-η)^{1/2} ψ`, `q̄ = -i (-η)^{1/2} ψ̄` reduces
  MAKNS to MNLS (`V'_MNLS(I) = +2 η I` for `V_AKNS(ρ) = -ρ²`).
* Shifted parity and delayed time-reversal symmetry of the deformation `X` (`Xtr`).
* Local quasi-conservation law (`qcons`) and first-order auxiliary ODE (`chi0`).

The recursive expansion sequences `uSeq`, `tauSeq`, `chiSeq` and the general proof of the infinite
quasi-conservation tower (`anocons`) live in `Papers.arxiv_2203_14745.RiccatiTower`.

## Main declarations

* `Papers.arxiv_2203_14745.riccati_compatibility_identity`,
  `Papers.arxiv_2203_14745.isMaknsSolution_of_riccati_two_branches`,
  `Papers.arxiv_2203_14745.deriv_zeta_eq_zero_of_makns_riccati`: Riccati compatibility, MAKNS
  derivation from two Riccati branches, and spectral parameter time-invariance.
* `Papers.arxiv_2203_14745.deformationAnomalyX_aknsPotential`,
  `Papers.arxiv_2203_14745.isMnlsSolution_of_isMaknsSolution`,
  `Papers.arxiv_2203_14745.isMnlsSolution_aknsPotential_repaired`,
  `Papers.arxiv_2203_14745.isMnlsSolution_of_isMaknsSolution_nonzero`,
  `Papers.arxiv_2203_14745.isMaknsSolution_of_isMnlsSolution`: standard AKNS limit and
  MNLS reduction/lift for general `η : ℝ` (`c : ℂ` with `c ^ 2 = -η`).
* `Papers.arxiv_2203_14745.IsParityConjugatePair.deformationAnomalyX_odd`,
  `Papers.arxiv_2203_14745.riccati_qcons`, `Papers.arxiv_2203_14745.riccati_chi0`: shifted
  parity of `X`, local quasi-conservation law, and auxiliary `χ` ODE.

## Source correspondence

* Section 2 (`sec:riccati`): `ricc1`–`ricc2s`, `nlspot`, `mnls11`–`mnls22`, `nlspsi`–`potder`,
  `par1`–`Xtr`, `qcons`–`chi0` in `arXiv:2203.14745v2`.

## Formalization Notes

* Under the reduction `q = i (-η)^{1/2} ψ`, `q̄ = -i (-η)^{1/2} ψ̄` (`nlspsi`) and
  `V_NLS(ρ) = -ρ²` (`nlspot`), the reduced MNLS equation (`nlsd`) holds with
  `V'_MNLS(I) = +2 η I` rather than `-2 η I` (`potder`).
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Riccati Compatibility, MAKNS Equations, and Isospectrality -/

private lemma diffAt_line_x {F : ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ F (y, p.2)) p.1 :=
  (hF p).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))

/-- Exact algebraic compatibility identity (`[∂ₜ, ∂ₓ] u = ∂ₜ(∂ₓ u) - ∂ₓ(∂ₜ u) = 0`) for the
deformed Riccati system (`ricc1`–`ricc2`) coupled to the auxiliary system (`ricc1r`–`ricc2s`),
allowing a time-dependent spectral parameter `ζ : ℝ → ℂ`. -/
theorem riccati_compatibility_identity {V' : ℂ → ℂ} {q qb u r s Q : ℝ × ℝ → ℂ}
    {ζ : ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hζ : Differentiable ℝ ζ)
    (hricc : ∀ p : ℝ × ℝ,
      partialX u p = -2 * I * ζ p.2 * u p + q p + qb p * u p ^ 2 ∧
        partialT u p =
          2 * maknsA V' q qb (ζ p.2) p * u p - maknsC qb (ζ p.2) p * u p ^ 2 +
            maknsB q (ζ p.2) p + r p - u p * s p)
    (haux : ∀ p : ℝ × ℝ,
      partialX r p = q p * s p + (-2 * I * ζ p.2 + Q p * u p) * r p ∧
        partialX s p =
          Q p * r p - 2 * qb p * r p + u p * qb p * s p +
            2 * I * deformationAnomalyX V' q qb p)
    (p : ℝ × ℝ) :
    (partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p)) +
      u p ^ 2 * (partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p)) -
      2 * I * deriv ζ p.2 * u p = 0 := by
  have hux_fn : partialX u = fun z ↦ -2 * I * ζ z.2 * u z + q z + qb z * u z ^ 2 :=
    funext fun z ↦ (hricc z).1
  have hut_fn : partialT u = fun z ↦
      2 * maknsA V' q qb (ζ z.2) z * u z - maknsC qb (ζ z.2) z * u z ^ 2 +
        maknsB q (ζ z.2) z + r z - u z * s z :=
    funext fun z ↦ (hricc z).2
  have hschwarz : partialT (partialX u) p = partialX (partialT u) p :=
    partialT_partialX_eq (hu.of_le (by simp)) p
  have hu_t := differentiableAt_t_of_contDiff hu p
  have hq_t := differentiableAt_t_of_contDiff hq p
  have hqb_t := differentiableAt_t_of_contDiff hqb p
  have hu_x := differentiableAt_x_of_contDiff hu p
  have hq_x := differentiableAt_x_of_contDiff hq p
  have hqb_x := differentiableAt_x_of_contDiff hqb p
  have hqx_x := differentiableAt_x_of_contDiff (contDiff_partialX_infty hq) p
  have hqbx_x := differentiableAt_x_of_contDiff (contDiff_partialX_infty hqb) p
  have hr_x := differentiableAt_x_of_contDiff hr p
  have hs_x := differentiableAt_x_of_contDiff hs p
  have hζ_t : DifferentiableAt ℝ (fun s : ℝ ↦ (ζ s : ℂ)) p.2 := hζ p.2
  have hV'_x : DifferentiableAt ℝ (fun y : ℝ ↦ V' (qb (y, p.2) * q (y, p.2))) p.1 :=
    diffAt_line_x hV' p
  have ht_rhs : partialT (partialX u) p =
      (-2 * I * deriv ζ p.2 * u p - 2 * I * ζ p.2 * partialT u p) + partialT q p +
        (partialT qb p * u p ^ 2 + qb p * (2 * u p * partialT u p)) := by
    rw [hux_fn]
    have d1 : DifferentiableAt ℝ (fun s ↦ -2 * I * ζ s * u (p.1, s)) p.2 :=
      (hζ_t.const_mul (-2 * I)).fun_mul hu_t
    have d2 : DifferentiableAt ℝ (fun s ↦ qb (p.1, s) * u (p.1, s) ^ 2) p.2 :=
      hqb_t.fun_mul (hu_t.pow 2)
    rw [partialT_add (d1.fun_add hq_t) d2, partialT_add d1 hq_t]
    have hmul1 : partialT (fun z ↦ -2 * I * ζ z.2 * u z) p =
        (-2 * I * deriv ζ p.2) * u p + (-2 * I * ζ p.2) * partialT u p := by
      have hc : partialT (fun z ↦ (-2 * I) * ζ z.2) p = -2 * I * deriv ζ p.2 := by
        simp [partialT_apply]
      have ha : partialT (fun z ↦ (-2 * I * ζ z.2) * u z) p =
          partialT (fun z ↦ -2 * I * ζ z.2) p * u p + (-2 * I * ζ p.2) * partialT u p :=
        partialT_mul (hζ_t.const_mul (-2 * I)) hu_t
      simpa [hc, mul_assoc] using ha
    have hmul2 : partialT (fun z ↦ qb z * u z ^ 2) p =
        partialT qb p * u p ^ 2 + qb p * (2 * u p * partialT u p) := by
      rw [partialT_mul hqb_t (hu_t.pow 2), partialT_pow hu_t 2]
      norm_num
    rw [hmul1, hmul2]
    ring
  have hx_rhs : partialX (partialT u) p =
      (2 * ((-(1 / 2 : ℂ) * I * partialX (fun z ↦ V' (qb z * q z)) p) * u p +
          maknsA V' q qb (ζ p.2) p * partialX u p)) -
        ((-2 * ζ p.2 * partialX qb p + I * partialX (partialX qb) p) * u p ^ 2 +
          maknsC qb (ζ p.2) p * (2 * u p * partialX u p)) +
        (2 * ζ p.2 * partialX q p + I * partialX (partialX q) p) +
        partialX r p - (partialX u p * s p + u p * partialX s p) := by
    rw [hut_fn]
    have hfix : partialX (fun z ↦ 2 * maknsA V' q qb (ζ z.2) z * u z -
        maknsC qb (ζ z.2) z * u z ^ 2 + maknsB q (ζ z.2) z + r z - u z * s z) p =
        partialX (fun z ↦ 2 * maknsA V' q qb (ζ p.2) z * u z -
          maknsC qb (ζ p.2) z * u z ^ 2 + maknsB q (ζ p.2) z + r z - u z * s z) p := by
      simp only [partialX_apply]
    rw [hfix]
    have dA : DifferentiableAt ℝ (fun y ↦ maknsA V' q qb (ζ p.2) (y, p.2)) p.1 := by
      simp only [maknsA_apply]
      exact (differentiableAt_const _).fun_sub (hV'_x.const_mul _)
    have dC : DifferentiableAt ℝ (fun y ↦ maknsC qb (ζ p.2) (y, p.2)) p.1 := by
      simp only [maknsC_apply]
      exact (hqb_x.const_mul _).fun_add (hqbx_x.const_mul _)
    have dB : DifferentiableAt ℝ (fun y ↦ maknsB q (ζ p.2) (y, p.2)) p.1 := by
      simp only [maknsB_apply]
      exact (hq_x.const_mul _).fun_add (hqx_x.const_mul _)
    have dt1 : DifferentiableAt ℝ
        (fun y ↦ 2 * maknsA V' q qb (ζ p.2) (y, p.2) * u (y, p.2)) p.1 :=
      (dA.const_mul 2).fun_mul hu_x
    have dt2 : DifferentiableAt ℝ
        (fun y ↦ maknsC qb (ζ p.2) (y, p.2) * u (y, p.2) ^ 2) p.1 :=
      dC.fun_mul (hu_x.pow 2)
    have dt3 : DifferentiableAt ℝ (fun y ↦ u (y, p.2) * s (y, p.2)) p.1 := hu_x.fun_mul hs_x
    rw [partialX_sub (((dt1.fun_sub dt2).fun_add dB).fun_add hr_x) dt3,
      partialX_add ((dt1.fun_sub dt2).fun_add dB) hr_x,
      partialX_add (dt1.fun_sub dt2) dB,
      partialX_sub dt1 dt2]
    have hA : partialX (fun z ↦ maknsA V' q qb (ζ p.2) z) p =
        -(1 / 2 : ℂ) * I * partialX (fun z ↦ V' (qb z * q z)) p := by
      rw [partialX_apply]
      simp only [maknsA_apply]
      rw [deriv_const_sub]
      have hdm : deriv (fun y ↦ (1 / 2 : ℂ) * I * V' (qb (y, p.2) * q (y, p.2))) p.1 =
          (1 / 2 : ℂ) * I * deriv (fun y ↦ V' (qb (y, p.2) * q (y, p.2))) p.1 :=
        deriv_const_mul_field ((1 / 2 : ℂ) * I)
      rw [hdm]
      simp only [partialX_apply]
      ring
    have hC : partialX (fun z ↦ maknsC qb (ζ p.2) z) p =
        -2 * ζ p.2 * partialX qb p + I * partialX (partialX qb) p := by
      rw [maknsC_def, partialX_add (hqb_x.const_mul _) (hqbx_x.const_mul _),
        partialX_const_mul, partialX_const_mul]
    have hB : partialX (maknsB q (ζ p.2)) p =
        2 * ζ p.2 * partialX q p + I * partialX (partialX q) p := by
      rw [maknsB_def, partialX_add (hq_x.const_mul _) (hqx_x.const_mul _),
        partialX_const_mul, partialX_const_mul]
    have hm1 : partialX (fun z ↦ 2 * maknsA V' q qb (ζ p.2) z * u z) p =
        2 * ((-(1 / 2 : ℂ) * I * partialX (fun z ↦ V' (qb z * q z)) p) * u p +
          maknsA V' q qb (ζ p.2) p * partialX u p) := by
      have hf1 : partialX (fun z ↦ 2 * maknsA V' q qb (ζ p.2) z) p =
          2 * partialX (fun z ↦ maknsA V' q qb (ζ p.2) z) p :=
        partialX_const_mul 2 _ p
      rw [partialX_mul (dA.const_mul 2) hu_x, hf1, hA]
      ring
    have hm2 : partialX (fun z ↦ maknsC qb (ζ p.2) z * u z ^ 2) p =
        (-2 * ζ p.2 * partialX qb p + I * partialX (partialX qb) p) * u p ^ 2 +
          maknsC qb (ζ p.2) p * (2 * u p * partialX u p) := by
      have hu2x : DifferentiableAt ℝ (fun y ↦ u (y, p.2) ^ 2) p.1 := by
        simpa only [sq] using hu_x.fun_mul hu_x
      rw [partialX_mul dC hu2x, hC, partialX_pow hu_x 2]
      norm_num
    have hm3 : partialX (fun z ↦ u z * s z) p = partialX u p * s p + u p * partialX s p :=
      partialX_mul hu_x hs_x
    rw [hm1, hm2, hB, hm3]
  have h1 := (hricc p).1
  have h2 := (hricc p).2
  have ha1 := (haux p).1
  have ha2 := (haux p).2
  have hX : deformationAnomalyX V' q qb p =
      -(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
        (partialX qb p * q p + qb p * partialX q p) := by
    rw [deformationAnomalyX_apply]
    have hxprod : DifferentiableAt ℝ (fun y ↦ qb (y, p.2) * q (y, p.2)) p.1 := hqb_x.mul hq_x
    rw [partialX_add (hV'_x.const_mul (1 / 2 : ℂ)) hxprod,
      partialX_const_mul (1 / 2 : ℂ) _ p, partialX_mul hqb_x hq_x]
    ring
  rw [ht_rhs, hx_rhs] at hschwarz
  simp only [maknsA_apply, maknsB_apply, maknsC_apply] at h2 hschwarz
  rw [h1, h2, ha1, ha2, hX] at hschwarz
  have hdiff := sub_eq_zero.mpr hschwarz
  have hcomb :
      ((partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p)) +
        u p ^ 2 * (partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p)) -
        2 * I * deriv ζ p.2 * u p) =
      ((-2 * I * deriv ζ p.2 * u p -
          2 * I * ζ p.2 *
            (2 * (-2 * I * ζ p.2 ^ 2 - (1 / 2 : ℂ) * I * V' (qb p * q p)) * u p -
                (-2 * ζ p.2 * qb p + I * partialX qb p) * u p ^ 2 +
                (2 * ζ p.2 * q p + I * partialX q p) + r p - u p * s p)) +
        partialT q p +
        (partialT qb p * u p ^ 2 +
          qb p * (2 * u p *
            (2 * (-2 * I * ζ p.2 ^ 2 - (1 / 2 : ℂ) * I * V' (qb p * q p)) * u p -
                (-2 * ζ p.2 * qb p + I * partialX qb p) * u p ^ 2 +
                (2 * ζ p.2 * q p + I * partialX q p) + r p - u p * s p))) -
      (2 * ((-(1 / 2 : ℂ) * I * partialX (fun z ↦ V' (qb z * q z)) p) * u p +
            (-2 * I * ζ p.2 ^ 2 - (1 / 2 : ℂ) * I * V' (qb p * q p)) *
              (-2 * I * ζ p.2 * u p + q p + qb p * u p ^ 2)) -
          ((-2 * ζ p.2 * partialX qb p + I * partialX (partialX qb) p) * u p ^ 2 +
            (-2 * ζ p.2 * qb p + I * partialX qb p) *
              (2 * u p * (-2 * I * ζ p.2 * u p + q p + qb p * u p ^ 2))) +
          (2 * ζ p.2 * partialX q p + I * partialX (partialX q) p) +
          (q p * s p + (-2 * I * ζ p.2 + Q p * u p) * r p) -
          ((-2 * I * ζ p.2 * u p + q p + qb p * u p ^ 2) * s p +
            u p * (Q p * r p - 2 * qb p * r p + u p * qb p * s p +
              2 * I * (-(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
                (partialX qb p * q p + qb p * partialX q p)))))) := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  exact hcomb ▸ hdiff

/-- Constant-`ζ` specialization of `riccati_compatibility_identity`. -/
theorem riccati_compatibility_const_zeta {V' : ℂ → ℂ} {q qb u r s Q : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hricc : IsRiccatiSystem V' q qb u r s ζ)
    (haux : IsAuxiliaryRS V' q qb u r s Q ζ) (p : ℝ × ℝ) :
    (partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p)) +
      u p ^ 2 * (partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p)) = 0 := by
  have h := riccati_compatibility_identity hq hqb hu hr hs hV' (differentiable_const ζ)
    (fun z ↦ (isRiccatiSystem_iff V' q qb u r s ζ).mp hricc z)
    (fun z ↦ (isAuxiliaryRS_iff V' q qb u r s Q ζ).mp haux z) p
  simpa [deriv_const'] using h

/-- Pointwise MAKNS equations of motion (`mnls11`–`mnls22`) follow whenever two constant-`ζ`
Riccati branches `(u₁, u₂)` satisfy `u₁ p ^ 2 ≠ u₂ p ^ 2`. -/
theorem isMaknsSolution_at_of_riccati_two_branches {V' : ℂ → ℂ}
    {q qb u₁ u₂ r₁ r₂ s₁ s₂ Q₁ Q₂ : ℝ × ℝ → ℂ} {ζ₁ ζ₂ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u₁)
    (hr₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r₁)
    (hs₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s₁)
    (hu₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u₂)
    (hr₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r₂)
    (hs₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s₂)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hricc₁ : IsRiccatiSystem V' q qb u₁ r₁ s₁ ζ₁)
    (haux₁ : IsAuxiliaryRS V' q qb u₁ r₁ s₁ Q₁ ζ₁)
    (hricc₂ : IsRiccatiSystem V' q qb u₂ r₂ s₂ ζ₂)
    (haux₂ : IsAuxiliaryRS V' q qb u₂ r₂ s₂ Q₂ ζ₂)
    {p : ℝ × ℝ} (hne : u₁ p ^ 2 ≠ u₂ p ^ 2) :
    I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p = 0 ∧
      -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p = 0 := by
  have h1 := riccati_compatibility_const_zeta hq hqb hu₁ hr₁ hs₁ hV' hricc₁ haux₁ p
  have h2 := riccati_compatibility_const_zeta hq hqb hu₂ hr₂ hs₂ hV' hricc₂ haux₂ p
  have hdiff : (u₁ p ^ 2 - u₂ p ^ 2) *
      (partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p)) = 0 := by
    linear_combination h1 - h2
  have he2 : partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have he1 : partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p) = 0 := by
    linear_combination h1 - u₁ p ^ 2 * he2
  refine ⟨?_, ?_⟩
  · have hI : I * (partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p)) = 0 := by
      rw [he1, mul_zero]
    have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
    linear_combination hI + hII * (partialX (partialX q) p - V' (qb p * q p) * q p)
  · have hI : (-I) * (partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p)) =
        0 := by
      rw [he2, mul_zero]
    have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
    linear_combination hI + hII * (partialX (partialX qb) p - V' (qb p * q p) * qb p)

/-- Global MAKNS solution (`IsMaknsSolution V' q qb`) from two constant-`ζ` Riccati branches
satisfying `u₁ p ^ 2 ≠ u₂ p ^ 2` everywhere on `ℝ × ℝ`. -/
theorem isMaknsSolution_of_riccati_two_branches {V' : ℂ → ℂ}
    {q qb u₁ u₂ r₁ r₂ s₁ s₂ Q₁ Q₂ : ℝ × ℝ → ℂ} {ζ₁ ζ₂ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u₁)
    (hr₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r₁)
    (hs₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s₁)
    (hu₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u₂)
    (hr₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r₂)
    (hs₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s₂)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hricc₁ : IsRiccatiSystem V' q qb u₁ r₁ s₁ ζ₁)
    (haux₁ : IsAuxiliaryRS V' q qb u₁ r₁ s₁ Q₁ ζ₁)
    (hricc₂ : IsRiccatiSystem V' q qb u₂ r₂ s₂ ζ₂)
    (haux₂ : IsAuxiliaryRS V' q qb u₂ r₂ s₂ Q₂ ζ₂)
    (hne : ∀ p : ℝ × ℝ, u₁ p ^ 2 ≠ u₂ p ^ 2) :
    IsMaknsSolution V' q qb := by
  rw [isMaknsSolution_iff]
  intro p
  exact isMaknsSolution_at_of_riccati_two_branches hq hqb hu₁ hr₁ hs₁ hu₂ hr₂ hs₂ hV'
    hricc₁ haux₁ hricc₂ haux₂ (hne p)

/-- Isospectrality (`∂ₜ ζ = 0`): when `(q, q̄)` solves the MAKNS system (`mnls11`–`mnls22`) and
a nonvanishing Riccati pseudo-potential `u p ≠ 0` satisfies compatibility with `ζ(t)`, then
`deriv ζ p.2 = 0`. -/
theorem deriv_zeta_eq_zero_of_makns_riccati {V' : ℂ → ℂ} {q qb u r s Q : ℝ × ℝ → ℂ}
    {ζ : ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hζ : Differentiable ℝ ζ)
    (hmakns : IsMaknsSolution V' q qb)
    (hricc : ∀ p : ℝ × ℝ,
      partialX u p = -2 * I * ζ p.2 * u p + q p + qb p * u p ^ 2 ∧
        partialT u p =
          2 * maknsA V' q qb (ζ p.2) p * u p - maknsC qb (ζ p.2) p * u p ^ 2 +
            maknsB q (ζ p.2) p + r p - u p * s p)
    (haux : ∀ p : ℝ × ℝ,
      partialX r p = q p * s p + (-2 * I * ζ p.2 + Q p * u p) * r p ∧
        partialX s p =
          Q p * r p - 2 * qb p * r p + u p * qb p * s p +
            2 * I * deformationAnomalyX V' q qb p)
    {p : ℝ × ℝ} (hu_ne : u p ≠ 0) :
    deriv ζ p.2 = 0 := by
  have hc := riccati_compatibility_identity hq hqb hu hr hs hV' hζ hricc haux p
  have hm := (isMaknsSolution_iff V' q qb).mp hmakns p
  have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
  have he1 : partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p) = 0 := by
    have : (-I) * (I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p) = 0 := by
      rw [hm.1, mul_zero]
    linear_combination this + hII * partialT q p
  have he2 : partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p) = 0 := by
    have : I * (-I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p) = 0 := by
      rw [hm.2, mul_zero]
    linear_combination this + hII * partialT qb p
  rw [he1, he2] at hc
  have hprod : (-2 * I * u p) * deriv ζ p.2 = 0 := by linear_combination hc
  refine (mul_eq_zero.mp hprod).resolve_left ?_
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hu_ne

/-! ### Standard AKNS Limit (`nlspot`) and MNLS Reduction (`nlspsi`, `nlsd`, `potder`) -/

/-- For the standard AKNS potential `V_NLS(ρ) = -ρ²` (`nlspot`), `V'_NLS(q̄ q) = -2 q̄ q` makes
the deformation anomaly `X` vanish identically (`X = 0`). -/
theorem deformationAnomalyX_aknsPotential (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    deformationAnomalyX (deriv aknsPotential) q qb p = 0 := by
  rw [deformationAnomalyX_apply]
  have hfun : (fun z ↦ (1 / 2 : ℂ) * deriv aknsPotential (qb z * q z) + qb z * q z) =
      fun _ ↦ 0 := by
    ext z
    rw [deriv_aknsPotential]
    ring
  rw [hfun, partialX_const, neg_zero]

/-- In the standard AKNS limit `V' = deriv aknsPotential`, the trivial auxiliary pair `r = s = 0`
solves `IsAuxiliaryRS` for any arbitrary field `Q` and spectral parameter `ζ`. -/
theorem isAuxiliaryRS_zero_of_aknsPotential (q qb u Q : ℝ × ℝ → ℂ) (ζ : ℂ) :
    IsAuxiliaryRS (deriv aknsPotential) q qb u (fun _ ↦ 0) (fun _ ↦ 0) Q ζ := by
  rw [isAuxiliaryRS_iff]
  intro p
  rw [deformationAnomalyX_aknsPotential q qb p]
  simp only [partialX_const]
  constructor <;> ring

/-- Reduction `MAKNS → MNLS` (`nlspsi` → `nlsd`): setting `q = i c ψ` and `q̄ = -i c ψ̄` with
`η : ℝ`, `c : ℂ`, `c ^ 2 = -η`, and `c ≠ 0` (covering both focusing `η < 0` with real `c` and
defocusing `η > 0` with purely imaginary `c`) reduces `IsMaknsSolution V' q qb` to
`IsMnlsSolution` with reduced potential derivative `I ↦ V' (-η * I)`. -/
theorem isMnlsSolution_of_isMaknsSolution {V' : ℂ → ℂ} {ψ : ℝ × ℝ → ℂ} {η : ℝ} {c : ℂ}
    (hη : c ^ 2 = -(η : ℂ)) (hc : c ≠ 0)
    (hmakns : IsMaknsSolution V' (fun p ↦ I * c * ψ p)
      (fun p ↦ -I * c * star (ψ p))) :
    IsMnlsSolution (fun Ival : ℂ ↦ V' (-(η : ℂ) * Ival)) ψ := by
  rw [isMnlsSolution_iff]
  intro p
  let q : ℝ × ℝ → ℂ := fun z ↦ I * c * ψ z
  let qb : ℝ × ℝ → ℂ := fun z ↦ -I * c * star (ψ z)
  have h1 := ((isMaknsSolution_iff V' q qb).mp hmakns p).1
  have hqbq : qb p * q p = -(η : ℂ) * ((Complex.normSq (ψ p) : ℝ) : ℂ) := by
    have hns : star (ψ p) * ψ p = ((Complex.normSq (ψ p) : ℝ) : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj (ψ p)
    calc
      qb p * q p = (-(I * I)) * (c ^ 2) * (star (ψ p) * ψ p) := by dsimp [q, qb]; ring
      _ = c ^ 2 * ((Complex.normSq (ψ p) : ℝ) : ℂ) := by rw [Complex.I_mul_I, hns]; ring
      _ = -(η : ℂ) * ((Complex.normSq (ψ p) : ℝ) : ℂ) := by rw [hη]
  have hqt : partialT q p = I * c * partialT ψ p := by
    simp [q]
  have hqx_fn : partialX q = fun z ↦ I * c * partialX ψ z :=
    funext fun z ↦ by simp [q]
  have hqxx : partialX (partialX q) p = I * c * partialX (partialX ψ) p := by
    rw [hqx_fn, partialX_const_mul]
  rw [hqbq, hqt, hqxx] at h1
  have hfac : (I * c) * (I * partialT ψ p + partialX (partialX ψ) p -
      V' (-(η : ℂ) * ((Complex.normSq (ψ p) : ℝ) : ℂ)) * ψ p) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero Complex.I_ne_zero hc)

/-- Standard NLS sign under the `nlspsi` reduction: when `q = i (-η)^{1/2} ψ`,
`q̄ = -i (-η)^{1/2} ψ̄` (`η : ℝ`, `c : ℂ` with `c ^ 2 = -η` and `c ≠ 0`) solves MAKNS with
standard AKNS potential `V_NLS(ρ) = -ρ²`, `ψ` solves MNLS with `V'_MNLS(I) = +2 η I` (repairing
the sign of `potder` for both `η < 0` and `η > 0`). -/
theorem isMnlsSolution_aknsPotential_repaired {ψ : ℝ × ℝ → ℂ} {η : ℝ} {c : ℂ}
    (hη : c ^ 2 = -(η : ℂ)) (hc : c ≠ 0)
    (hmakns : IsMaknsSolution (deriv aknsPotential) (fun p ↦ I * c * ψ p)
      (fun p ↦ -I * c * star (ψ p))) :
    IsMnlsSolution (fun Ival : ℂ ↦ 2 * (η : ℂ) * Ival) ψ := by
  have h := isMnlsSolution_of_isMaknsSolution hη hc hmakns
  rw [isMnlsSolution_iff] at h ⊢
  intro p
  have hp := h p
  rw [deriv_aknsPotential] at hp
  convert hp using 2
  ring

/-- For every nonzero `η : ℝ` (focusing `η < 0` or defocusing `η > 0`), the canonical branch
`c = √(-η)` (for `η < 0`) or `c = i √η` (for `η > 0`) satisfies `c ^ 2 = -η` and `c ≠ 0`,
witnessing the `MAKNS → MNLS` reduction without sign restriction. -/
theorem isMnlsSolution_of_isMaknsSolution_nonzero {V' : ℂ → ℂ} {ψ : ℝ × ℝ → ℂ} {η : ℝ}
    (hη : η ≠ 0)
    (hmakns : let c : ℂ := if η < 0 then (Real.sqrt (-η) : ℂ) else I * (Real.sqrt η : ℂ);
      IsMaknsSolution V' (fun p ↦ I * c * ψ p) (fun p ↦ -I * c * star (ψ p))) :
    IsMnlsSolution (fun Ival : ℂ ↦ V' (-(η : ℂ) * Ival)) ψ := by
  dsimp only at hmakns
  by_cases hneg : η < 0
  · have hpos : 0 < -η := neg_pos.mpr hneg
    have hsq : ((Real.sqrt (-η) : ℂ)) ^ 2 = -(η : ℂ) := by
      exact_mod_cast Real.sq_sqrt hpos.le
    have hne : (Real.sqrt (-η) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
    exact isMnlsSolution_of_isMaknsSolution hsq hne (by simpa [hneg] using hmakns)
  · have hpos : 0 < η := lt_of_le_of_ne (not_lt.mp hneg) hη.symm
    have hsq : (I * (Real.sqrt η : ℂ)) ^ 2 = -(η : ℂ) := by
      have hrsq : ((Real.sqrt η : ℂ)) ^ 2 = (η : ℂ) := by
        exact_mod_cast Real.sq_sqrt hpos.le
      calc
        (I * (Real.sqrt η : ℂ)) ^ 2 = (I * I) * ((Real.sqrt η : ℂ)) ^ 2 := by ring
        _ = -(η : ℂ) := by rw [Complex.I_mul_I, hrsq]; ring
    have hne : I * (Real.sqrt η : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos))
    exact isMnlsSolution_of_isMaknsSolution hsq hne (by simpa [hneg] using hmakns)

/-- Converse `MNLS → MAKNS` under `nlspsi`: if `ψ` is smooth, `V'` maps real inputs to real
outputs (`∀ r : ℝ, (V' r).im = 0`), and `c ^ 2 = -η` (`η : ℝ`, `c : ℂ`), then `IsMnlsSolution`
for `I ↦ V' (-η * I)` lifts to `IsMaknsSolution V'` for `(i c ψ, -i c ψ̄)`. -/
theorem isMaknsSolution_of_isMnlsSolution {V' : ℂ → ℂ} {ψ : ℝ × ℝ → ℂ} {η : ℝ} {c : ℂ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hV'_real : ∀ r : ℝ, (V' (r : ℂ)).im = 0) (hη : c ^ 2 = -(η : ℂ))
    (hmnls : IsMnlsSolution (fun Ival : ℂ ↦ V' (-(η : ℂ) * Ival)) ψ) :
    IsMaknsSolution V' (fun p ↦ I * c * ψ p) (fun p ↦ -I * c * star (ψ p)) := by
  rw [isMaknsSolution_iff]
  intro p
  let q : ℝ × ℝ → ℂ := fun z ↦ I * c * ψ z
  let qb : ℝ × ℝ → ℂ := fun z ↦ -I * c * star (ψ z)
  have hp := (isMnlsSolution_iff _ ψ).mp hmnls p
  have hqbq : qb p * q p = ((-η * Complex.normSq (ψ p) : ℝ) : ℂ) := by
    have hns : star (ψ p) * ψ p = ((Complex.normSq (ψ p) : ℝ) : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj (ψ p)
    calc
      qb p * q p = (-(I * I)) * (c ^ 2) * (star (ψ p) * ψ p) := by dsimp [q, qb]; ring
      _ = -(η : ℂ) * ((Complex.normSq (ψ p) : ℝ) : ℂ) := by rw [Complex.I_mul_I, hns, hη]; ring
      _ = ((-η * Complex.normSq (ψ p) : ℝ) : ℂ) := by push_cast; ring
  have hqt : partialT q p = I * c * partialT ψ p := by simp [q]
  have hqx_fn : partialX q = fun z ↦ I * c * partialX ψ z := funext fun z ↦ by simp [q]
  have hqxx : partialX (partialX q) p = I * c * partialX (partialX ψ) p := by
    rw [hqx_fn, partialX_const_mul]
  have hψt : DifferentiableAt ℝ (fun s ↦ ψ (p.1, s)) p.2 := differentiableAt_t_of_contDiff hψ p
  have hψx_fn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialX ψ) := contDiff_partialX_infty hψ
  have hψxx : DifferentiableAt ℝ (fun y ↦ partialX ψ (y, p.2)) p.1 :=
    differentiableAt_x_of_contDiff hψx_fn p
  have px_star : ∀ {f : ℝ × ℝ → ℂ} {z : ℝ × ℝ},
      DifferentiableAt ℝ (fun y ↦ f (y, z.2)) z.1 →
      partialX (fun w ↦ star (f w)) z = star (partialX f z) := fun {f z} hf ↦ by
    simpa [partialX_apply, Function.comp_def, Complex.conjCLE_apply] using
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z.1 hf.hasDerivAt).deriv
  have pt_star : ∀ {f : ℝ × ℝ → ℂ} {z : ℝ × ℝ},
      DifferentiableAt ℝ (fun s ↦ f (z.1, s)) z.2 →
      partialT (fun w ↦ star (f w)) z = star (partialT f z) := fun {f z} hf ↦ by
    simpa [partialT_apply, Function.comp_def, Complex.conjCLE_apply] using
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z.2 hf.hasDerivAt).deriv
  have hqbt : partialT qb p = -I * c * star (partialT ψ p) := by
    change partialT (fun z ↦ -I * c * star (ψ z)) p = _
    rw [partialT_const_mul, pt_star hψt]
  have hqbx_fn : partialX qb = fun z ↦ -I * c * star (partialX ψ z) := funext fun z ↦ by
    change partialX (fun w ↦ -I * c * star (ψ w)) z = _
    rw [partialX_const_mul, px_star (differentiableAt_x_of_contDiff hψ z)]
  have hqbxx : partialX (partialX qb) p = -I * c * star (partialX (partialX ψ) p) := by
    rw [hqbx_fn, partialX_const_mul, px_star hψxx]
  have hVstar : star (V' (qb p * q p)) = V' (qb p * q p) := by
    rw [hqbq, Complex.star_def, Complex.conj_eq_iff_im.mpr (hV'_real _)]
  have hconj : -I * star (partialT ψ p) + star (partialX (partialX ψ) p) -
      V' (qb p * q p) * star (ψ p) = 0 := by
    have hs := congrArg star hp
    rw [star_zero] at hs
    have hV'c : star (V' (-(η : ℂ) * ((Complex.normSq (ψ p) : ℝ) : ℂ))) = V' (qb p * q p) := by
      rw [← hVstar]; congr 1; rw [hqbq]; push_cast; ring
    have hI : star I = -I := by simp
    simp only [star_sub, star_add, star_mul, hV'c, hI] at hs
    linear_combination hs
  refine ⟨?_, ?_⟩
  · rw [hqt, hqxx, hqbq]
    have hp' : I * partialT ψ p + partialX (partialX ψ) p -
        V' (((-η * Complex.normSq (ψ p) : ℝ) : ℂ)) * ψ p = 0 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_neg] using hp
    calc
      I * (I * c * partialT ψ p) + I * c * partialX (partialX ψ) p -
          V' (((-η * Complex.normSq (ψ p) : ℝ) : ℂ)) * (I * c * ψ p)
        = (I * c) * (I * partialT ψ p + partialX (partialX ψ) p -
            V' (((-η * Complex.normSq (ψ p) : ℝ) : ℂ)) * ψ p) := by ring
      _ = 0 := by rw [hp', mul_zero]
  · rw [hqbt, hqbxx]
    calc
      -I * (-I * c * star (partialT ψ p)) + -I * c * star (partialX (partialX ψ) p) -
          V' (qb p * q p) * (-I * c * star (ψ p))
        = (-I * c) * (-I * star (partialT ψ p) + star (partialX (partialX ψ) p) -
            V' (qb p * q p) * star (ψ p)) := by ring
      _ = 0 := by rw [hconj, mul_zero]

/-- Defocusing (`η = 1 > 0`, `c = i`) non-vacuity witness for `isMnlsSolution_of_isMaknsSolution`
and `isMnlsSolution_aknsPotential_repaired` via `ψ(x, t) = exp(i(x - 3t))`. -/
example :
    let η : ℝ := 1; let c : ℂ := I;
    let ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * (p.1 - 3 * p.2));
    c ^ 2 = -(η : ℂ) ∧ c ≠ 0 ∧
      IsMaknsSolution (deriv aknsPotential) (fun p ↦ I * c * ψ p) (fun p ↦ -I * c * star (ψ p)) ∧
      IsMnlsSolution (fun Ival : ℂ ↦ 2 * (η : ℂ) * Ival) ψ := by
  intro η c ψ
  have hη : c ^ 2 = -(η : ℂ) := by simp [c, η, Complex.I_sq]
  have hc : c ≠ 0 := Complex.I_ne_zero
  have hψ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
    have hofReal1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hofReal2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (Complex.contDiff_exp (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp
      (contDiff_const.mul (hofReal1.sub (contDiff_const.mul hofReal2)))
  have hmnls : IsMnlsSolution (fun Ival : ℂ ↦ deriv aknsPotential (-(η : ℂ) * Ival)) ψ := by
    rw [isMnlsSolution_iff]; intro p
    have hns : ((Complex.normSq (ψ p) : ℝ) : ℂ) = 1 := by
      have harg : (I * ((p.1 : ℂ) - 3 * (p.2 : ℂ))) = ((p.1 - 3 * p.2 : ℝ) : ℂ) * I := by
        push_cast; ring
      have hnorm : ‖ψ p‖ = 1 := by
        dsimp [ψ]; rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hnsR : Complex.normSq (ψ p) = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      exact_mod_cast hnsR
    have hψt : partialT ψ p = -3 * I * ψ p := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 p.2 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
      have h1 : HasDerivAt (fun s : ℝ ↦ I * ((p.1 : ℂ) - 3 * (s : ℂ))) (-(I * 3)) p.2 := by
        simpa using ((hid.const_mul (3 : ℂ)).const_sub (p.1 : ℂ)).const_mul I
      have he := (Complex.hasDerivAt_exp _).scomp p.2 h1
      rw [partialT_apply]
      change deriv (Complex.exp ∘ fun s : ℝ ↦ I * ((p.1 : ℂ) - 3 * (s : ℂ))) p.2 = _
      rw [he.deriv]; dsimp [ψ, smul_eq_mul]; ring
    have hψx_at : ∀ z : ℝ × ℝ, partialX ψ z = I * ψ z := fun z ↦ by
      have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 z.1 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1 (hasDerivAt_id z.1)
      have h1 : HasDerivAt (fun y : ℝ ↦ I * ((y : ℂ) - 3 * (z.2 : ℂ))) I z.1 := by
        simpa using (hid.sub_const (3 * (z.2 : ℂ))).const_mul I
      have he := (Complex.hasDerivAt_exp _).scomp z.1 h1
      rw [partialX_apply]
      change deriv (Complex.exp ∘ fun y : ℝ ↦ I * ((y : ℂ) - 3 * (z.2 : ℂ))) z.1 = _
      rw [he.deriv]; dsimp [ψ, smul_eq_mul]
    have hψxx : partialX (partialX ψ) p = -ψ p := by
      rw [show partialX ψ = fun z ↦ I * ψ z from funext hψx_at, partialX_const_mul, hψx_at]
      calc I * (I * ψ p) = (I * I) * ψ p := by ring
        _ = -ψ p := by rw [Complex.I_mul_I]; ring
    rw [hψt, hψxx, hns, deriv_aknsPotential]
    simp only [η]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hmakns : IsMaknsSolution (deriv aknsPotential)
      (fun p ↦ I * c * ψ p) (fun p ↦ -I * c * star (ψ p)) :=
    isMaknsSolution_of_isMnlsSolution hψ_cd (fun r ↦ by rw [deriv_aknsPotential]; simp) hη hmnls
  exact ⟨hη, hc, hmakns, isMnlsSolution_aknsPotential_repaired hη hc hmakns⟩

/-! ### Shifted Parity Symmetry of Deformation `X` (`Xtr`) -/

/-- Shifted parity + delayed time reversal makes `X = -∂ₓ(½ V'(q̄ q) + q̄ q)` parity-odd
(`Xtr`) whenever `(q, q̄)` is a parity-conjugate pair (`P̃(q) = q̄`). -/
theorem IsParityConjugatePair.deformationAnomalyX_odd {x₀ t₀ : ℝ} {V' : ℂ → ℂ}
    {q qb : ℝ × ℝ → ℂ} (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hdiff : Differentiable ℝ (fun z : ℝ × ℝ ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z)) :
    IsParityOdd x₀ t₀ (deformationAnomalyX V' q qb) := by
  have heven : IsParityEven x₀ t₀
      (fun z : ℝ × ℝ ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) := by
    rw [isParityEven_iff]
    intro p
    have hqp := (isParityConjugatePair_iff x₀ t₀ q qb).mp hp p
    have hprod : qb (shiftedParity x₀ t₀ p) * q (shiftedParity x₀ t₀ p) = qb p * q p := by
      rw [hp.qb_apply p, hqp, mul_comm]
    simp only [hprod]
  have hodd := IsParityEven.partialX hdiff heven
  rw [isParityOdd_iff]
  intro p
  have hodd_p := (isParityOdd_iff x₀ t₀ _).mp hodd p
  rw [deformationAnomalyX_apply, deformationAnomalyX_apply, hodd_p, neg_neg]

/-! ### Local Conservation Law (`qcons`) and Auxiliary ODE (`chi0`) -/

/-- Off-shell conservation identity behind (`qcons`) relating `∂ₜ(i q̄ u) - ∂ₓ(2 i ζ q̄ u - q̄ q +
u ∂ₓ q̄)` to `χ = i q̄ (r - u s)` and the second MAKNS equation. -/
theorem riccati_qcons_off_shell {V' : ℂ → ℂ} {q qb u r s : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hricc : IsRiccatiSystem V' q qb u r s ζ) (p : ℝ × ℝ) :
    partialT (fun z ↦ I * qb z * u z) p -
      partialX (fun z ↦ 2 * I * ζ * qb z * u z - qb z * q z + u z * partialX qb z) p =
      I * qb p * (r p - u p * s p) -
        u p * (-I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p) := by
  have hq_x := differentiableAt_x_of_contDiff hq p
  have hqb_x := differentiableAt_x_of_contDiff hqb p
  have hqb_t := differentiableAt_t_of_contDiff hqb p
  have hu_x := differentiableAt_x_of_contDiff hu p
  have hu_t := differentiableAt_t_of_contDiff hu p
  have hqbx_x := differentiableAt_x_of_contDiff (contDiff_partialX_infty hqb) p
  have ht : partialT (fun z ↦ I * qb z * u z) p =
      (I * partialT qb p) * u p + (I * qb p) * partialT u p := by
    let f1 : ℝ × ℝ → ℂ := fun z ↦ I * qb z
    have hf1 : DifferentiableAt ℝ (fun s ↦ f1 (p.1, s)) p.2 := hqb_t.const_mul I
    have hmul := partialT_mul hf1 hu_t
    change partialT (fun z ↦ f1 z * u z) p = _
    rw [hmul]
    simp only [f1, partialT_const_mul]
  have hx : partialX (fun z ↦ 2 * I * ζ * qb z * u z - qb z * q z + u z * partialX qb z) p =
      ((2 * I * ζ * partialX qb p) * u p + (2 * I * ζ * qb p) * partialX u p) -
        (partialX qb p * q p + qb p * partialX q p) +
        (partialX u p * partialX qb p + u p * partialX (partialX qb) p) := by
    have d1 : DifferentiableAt ℝ (fun y ↦ 2 * I * ζ * qb (y, p.2) * u (y, p.2)) p.1 :=
      (hqb_x.const_mul _).mul hu_x
    have d2 : DifferentiableAt ℝ (fun y ↦ qb (y, p.2) * q (y, p.2)) p.1 := hqb_x.mul hq_x
    have d3 : DifferentiableAt ℝ (fun y ↦ u (y, p.2) * partialX qb (y, p.2)) p.1 :=
      hu_x.mul hqbx_x
    rw [partialX_add (d1.sub d2) d3, partialX_sub d1 d2]
    have h1 : partialX (fun z ↦ 2 * I * ζ * qb z * u z) p =
        (2 * I * ζ * partialX qb p) * u p + (2 * I * ζ * qb p) * partialX u p := by
      let f1 : ℝ × ℝ → ℂ := fun z ↦ 2 * I * ζ * qb z
      have hf1 : DifferentiableAt ℝ (fun y ↦ f1 (y, p.2)) p.1 := hqb_x.const_mul (2 * I * ζ)
      have hmul := partialX_mul hf1 hu_x
      change partialX (fun z ↦ f1 z * u z) p = _
      rw [hmul]
      simp only [f1, partialX_const_mul]
    rw [h1, partialX_mul hqb_x hq_x, partialX_mul hu_x hqbx_x]
  have h1 := ((isRiccatiSystem_iff V' q qb u r s ζ).mp hricc p).1
  have h2 := ((isRiccatiSystem_iff V' q qb u r s ζ).mp hricc p).2
  simp only [maknsA_apply, maknsB_apply, maknsC_apply] at h2
  rw [ht, hx, h1, h2]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Local quasi-conservation law (`qcons`): on any MAKNS solution equipped with a Riccati
system, `∂ₜ(i q̄ u) - ∂ₓ(2 i ζ q̄ u - q̄ q + u ∂ₓ q̄) = i q̄ (r - s u) = χ`. -/
theorem riccati_qcons {V' : ℂ → ℂ} {q qb u r s : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hmakns : IsMaknsSolution V' q qb)
    (hricc : IsRiccatiSystem V' q qb u r s ζ) (p : ℝ × ℝ) :
    partialT (fun z ↦ I * qb z * u z) p -
      partialX (fun z ↦ 2 * I * ζ * qb z * u z - qb z * q z + u z * partialX qb z) p =
      I * qb p * (r p - u p * s p) := by
  have h := riccati_qcons_off_shell hq hqb hu hricc p
  rw [((isMaknsSolution_iff V' q qb).mp hmakns p).2, mul_zero, sub_zero] at h
  exact h

/-- Denominator-cleared first-order differential equation (`chi0`) for `χ := i q̄ (r - s u)`. -/
theorem riccati_chi0_cleared {V' : ℂ → ℂ} {q qb u r s Q : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hricc : IsRiccatiSystem V' q qb u r s ζ)
    (haux : IsAuxiliaryRS V' q qb u r s Q ζ) (p : ℝ × ℝ) :
    let χ : ℝ × ℝ → ℂ := fun z ↦ I * qb z * (r z - u z * s z)
    qb p * partialX χ p =
      ((-2 * I * ζ + 2 * u p * qb p) * qb p + partialX qb p) * χ p +
        2 * qb p ^ 2 * u p * deformationAnomalyX V' q qb p := by
  intro χ
  have hq_x := differentiableAt_x_of_contDiff hq p
  have hqb_x := differentiableAt_x_of_contDiff hqb p
  have hu_x := differentiableAt_x_of_contDiff hu p
  have hr_x := differentiableAt_x_of_contDiff hr p
  have hs_x := differentiableAt_x_of_contDiff hs p
  have hV'_x : DifferentiableAt ℝ (fun y : ℝ ↦ V' (qb (y, p.2) * q (y, p.2))) p.1 :=
    diffAt_line_x hV' p
  have hchix : partialX χ p =
      I * partialX qb p * (r p - u p * s p) +
        I * qb p * (partialX r p - (partialX u p * s p + u p * partialX s p)) := by
    let f1 : ℝ × ℝ → ℂ := fun z ↦ I * qb z
    let f2 : ℝ × ℝ → ℂ := fun z ↦ r z - u z * s z
    have d1 : DifferentiableAt ℝ (fun y ↦ f1 (y, p.2)) p.1 := hqb_x.const_mul I
    have d2 : DifferentiableAt ℝ (fun y ↦ f2 (y, p.2)) p.1 := hr_x.fun_sub (hu_x.fun_mul hs_x)
    have hmul := partialX_mul d1 d2
    change partialX (fun z ↦ f1 z * f2 z) p = _
    rw [hmul]
    simp only [f1, f2, partialX_const_mul]
    rw [partialX_sub hr_x (hu_x.fun_mul hs_x), partialX_mul hu_x hs_x]
  have h1 := ((isRiccatiSystem_iff V' q qb u r s ζ).mp hricc p).1
  have ha1 := ((isAuxiliaryRS_iff V' q qb u r s Q ζ).mp haux p).1
  have ha2 := ((isAuxiliaryRS_iff V' q qb u r s Q ζ).mp haux p).2
  have hX : deformationAnomalyX V' q qb p =
      -(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
        (partialX qb p * q p + qb p * partialX q p) := by
    rw [deformationAnomalyX_apply]
    have hxprod : DifferentiableAt ℝ (fun y ↦ qb (y, p.2) * q (y, p.2)) p.1 := hqb_x.mul hq_x
    rw [partialX_add (hV'_x.const_mul (1 / 2 : ℂ)) hxprod,
      partialX_const_mul (1 / 2 : ℂ) _ p, partialX_mul hqb_x hq_x]
    ring
  dsimp only [χ] at hchix ⊢
  rw [hchix, h1, ha1, ha2, hX]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Fractional form of (`chi0`) when `q̄ p ≠ 0`. -/
theorem riccati_chi0 {V' : ℂ → ℂ} {q qb u r s Q : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hricc : IsRiccatiSystem V' q qb u r s ζ)
    (haux : IsAuxiliaryRS V' q qb u r s Q ζ) {p : ℝ × ℝ} (hqb_ne : qb p ≠ 0) :
    let χ : ℝ × ℝ → ℂ := fun z ↦ I * qb z * (r z - u z * s z)
    partialX χ p =
      (-2 * I * ζ + 2 * u p * qb p + partialX qb p / qb p) * χ p +
        2 * qb p * u p * deformationAnomalyX V' q qb p := by
  intro χ
  have hc := riccati_chi0_cleared hq hqb hu hr hs hV' hricc haux p
  dsimp only [χ] at hc ⊢
  apply mul_left_cancel₀ hqb_ne
  calc
    qb p * partialX (fun z ↦ I * qb z * (r z - u z * s z)) p
      = ((-2 * I * ζ + 2 * u p * qb p) * qb p + partialX qb p) *
          (I * qb p * (r p - u p * s p)) +
          2 * qb p ^ 2 * u p * deformationAnomalyX V' q qb p := hc
    _ = qb p * ((-2 * I * ζ + 2 * u p * qb p + partialX qb p / qb p) *
          (I * qb p * (r p - u p * s p)) +
          2 * qb p * u p * deformationAnomalyX V' q qb p) := by
        field_simp [hqb_ne]

end Papers.arxiv_2203_14745

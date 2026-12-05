module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v1), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.Defs
public import Papers.arxiv_2203_14745.RiccatiMakns
public import Papers.arxiv_2203_14745.RiccatiTower
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Section 2 & Appendix C: Dual Riccati Formulation and Infinite Expansion Tower

This module formalizes the dual Riccati pseudo-potential formulation of Section 2 (`sec:dual1`)
and Appendix C (`app:uchid`) of `arXiv:2203.14745v1`:

* `IsChiRiccatiSystem` (`ricc1n1`–`chi01`), its derivation from `(IsRiccatiSystem, IsAuxiliaryRS)`,
  and shifted-parity conjugacy (`ubu`–`chibchi`) with `IsDualRiccatiSystem` (`ricc1d`–`chi0d`).
* Compatibility `[∂ₜ, ∂ₓ] ū = 0` of `IsDualRiccatiSystem`, deriving the MAKNS equations from two
  dual branches and isospectrality `∂ₜ ζ = 0`, together with the dual local quasi-conservation law
  (`qua2d`), combined law (`quasidual`), and shifted-parity properties.
* Dual expansion sequences `dualUSeq`, `dualTauSeq`, `dualChiSeq` (`expandual`), explicit formulas
  of Appendix C (`app:uchid`: `ū₁`–`ū₆` and `χ̄₁`–`χ̄₅`), the dual and combined infinite towers
  (`dual_anocons`, `quasidual_anocons`), and shifted-parity conjugacy with `uSeq` and `chiSeq`
  (`ubun`, `chibchin`) for all `n : ℕ`.

The novel `(ū u)^k` and kinetic quasi-conservation towers (`nor1`–`kindual`) live in
`Papers.arxiv_2203_14745.DualAnomalousTowers`.

## Main declarations

* `Papers.arxiv_2203_14745.IsChiRiccatiSystem`,
  `Papers.arxiv_2203_14745.isChiRiccatiSystem_of_riccati`,
  `Papers.arxiv_2203_14745.IsParityConjugatePair.isChiRiccatiSystem_iff_isDualRiccatiSystem`.
* `Papers.arxiv_2203_14745.dualRiccati_compatibility_identity`,
  `Papers.arxiv_2203_14745.isMaknsSolution_of_dualRiccati_two_branches`,
  `Papers.arxiv_2203_14745.deriv_zeta_eq_zero_of_makns_dualRiccati`.
* `Papers.arxiv_2203_14745.dualRiccati_qua2d`, `Papers.arxiv_2203_14745.riccati_quasidual`,
  `Papers.arxiv_2203_14745.isParityOdd_quasidual_rhs`,
  `Papers.arxiv_2203_14745.isParityEven_quasidual_density`.
* `Papers.arxiv_2203_14745.dualUSeq`, `Papers.arxiv_2203_14745.dualTauSeq`,
  `Papers.arxiv_2203_14745.dualChiSeq`, `Papers.arxiv_2203_14745.dualChiSeq_succ_of_q_ne_zero`,
  `Papers.arxiv_2203_14745.dual_anocons`, `Papers.arxiv_2203_14745.quasidual_anocons`,
  `Papers.arxiv_2203_14745.IsParityConjugatePair.uSeq_shiftedParity`,
  `Papers.arxiv_2203_14745.IsParityConjugatePair.chiSeq_shiftedParity`.
* Explicit Appendix C formulas: `dualUSeq_one_eq`–`dualUSeq_six_eq` and
  `dualChiSeq_one_eq`–`dualChiSeq_five_eq`.

## Source correspondence

* Section 2 (`sec:dual1`): rewritten Riccati system (`ricc1n1`–`chi01`), dual Riccati system
  (`ricc1d`–`A33d`), dual expansion (`expandual`), shifted parity (`ubu`–`chibchin`), and
  quasi-conservation laws (`qua1d`–`quasidual`).
* Appendix C (`app:uchid`): `ū₁`–`ū₆` and `χ̄₁`–`χ̄₅` (`chisd`).

## Formalization Notes

None in the rewritten/dual Riccati systems (`ricc1n1`–`quasidual`) or Appendix C formulas
(`app:uchid`). Downstream `Papers.arxiv_2203_14745.DualAnomalousTowers` documents and repairs
sign/factor discrepancies in the novel `(ū u)^k` tower (`and1` and `k = 2` orders `n = 4, 5`).
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Private Spacetime Calculus Helpers -/

private lemma diffAt_x {F : ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ F (y, p.2)) p.1 :=
  (hF p).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))

private lemma cdiff_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialX^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_partialX_infty ih

private lemma dx_at {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p

private lemma dt_at {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := differentiableAt_t_of_contDiff hf p

private lemma partialX_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by rw [partialX_pow hf 2]; norm_num

private lemma partialT_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2) :
    partialT (fun z ↦ f z ^ 2) p = 2 * f p * partialT f p := by rw [partialT_pow hf 2]; norm_num

private lemma makns_t_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    partialT q p = I * (partialX (partialX q) p - V' (qb p * q p) * q p) ∧
      partialT qb p = -I * (partialX (partialX qb) p - V' (qb p * q p) * qb p) := by
  have hm := (isMaknsSolution_iff V' q qb).mp hmakns p
  have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
  exact ⟨by linear_combination (-I) * hm.1 + hII * partialT q p,
    by linear_combination I * hm.2 + hII * partialT qb p⟩

private lemma anomalyX_expand {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    deformationAnomalyX V' q qb p =
      -(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
        (partialX qb p * q p + qb p * partialX q p) := by
  rw [deformationAnomalyX_apply]
  have hVx := diffAt_x hV' p
  have hqx := dx_at hq p
  have hqbx := dx_at hqb p
  rw [partialX_add (hVx.const_mul (1 / 2 : ℂ)) (hqbx.fun_mul hqx),
    partialX_const_mul (1 / 2 : ℂ) _ p, partialX_mul hqbx hqx]
  ring

/-! ### Section 2.1: Dual Riccati Compatibility and Quasi-Conservation (`ricc1n1`–`quasidual`) -/

/-- Rewritten Riccati-type pseudo-potential system (`ricc1n1`–`chi01`) for `(u, χ)`, cleared of
`q̄` denominators analogously to `IsDualRiccatiSystem`. -/
def IsChiRiccatiSystem (V' : ℂ → ℂ) (q qb u chi : ℝ × ℝ → ℂ) (ζ : ℂ) : Prop :=
  ∀ p : ℝ × ℝ,
    partialX u p = -2 * I * ζ * u p + q p + qb p * u p ^ 2 ∧
      qb p * partialT u p =
        qb p * (2 * maknsA V' q qb ζ p * u p -
          maknsC qb ζ p * u p ^ 2 + maknsB q ζ p) - I * chi p ∧
      qb p * partialX chi p =
        ((-2 * I * ζ + 2 * u p * qb p) * qb p + partialX qb p) * chi p +
          2 * qb p ^ 2 * u p * deformationAnomalyX V' q qb p

/-- Unfolding lemma for `IsChiRiccatiSystem`. -/
@[simp]
theorem isChiRiccatiSystem_iff (V' : ℂ → ℂ) (q qb u chi : ℝ × ℝ → ℂ) (ζ : ℂ) :
    IsChiRiccatiSystem V' q qb u chi ζ ↔
      ∀ p : ℝ × ℝ,
        partialX u p = -2 * I * ζ * u p + q p + qb p * u p ^ 2 ∧
          qb p * partialT u p =
            qb p * (2 * maknsA V' q qb ζ p * u p -
              maknsC qb ζ p * u p ^ 2 + maknsB q ζ p) - I * chi p ∧
          qb p * partialX chi p =
            ((-2 * I * ζ + 2 * u p * qb p) * qb p + partialX qb p) * chi p +
              2 * qb p ^ 2 * u p * deformationAnomalyX V' q qb p :=
  (Iff.rfl)

/-- Any smooth solution of `(IsRiccatiSystem, IsAuxiliaryRS)` yields `IsChiRiccatiSystem` (`ricc1n1`
–`chi01`) with `χ(z) = i q̄(z) (r(z) - u(z) s(z))`. -/
theorem isChiRiccatiSystem_of_riccati {V' : ℂ → ℂ} {q qb u r s Q : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hricc : IsRiccatiSystem V' q qb u r s ζ)
    (haux : IsAuxiliaryRS V' q qb u r s Q ζ) :
    IsChiRiccatiSystem V' q qb u (fun z ↦ I * qb z * (r z - u z * s z)) ζ := by
  rw [isChiRiccatiSystem_iff]
  intro p
  obtain ⟨h1, h2⟩ := (isRiccatiSystem_iff V' q qb u r s ζ).mp hricc p
  refine ⟨h1, ?_, riccati_chi0_cleared hq hqb hu hr hs hV' hricc haux p⟩
  rw [h2]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma shiftedParity_deriv_helpers {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    partialX qb (shiftedParity x₀ t₀ p) = -partialX q p ∧
      partialX q (shiftedParity x₀ t₀ p) = -partialX qb p := by
  have hc1 := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀) (hqb.differentiable (by simp)) p
  have hc2 := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀) (hq.differentiable (by simp)) p
  rw [funext hp.qb_apply] at hc1
  rw [funext ((isParityConjugatePair_iff x₀ t₀ q qb).mp hp)] at hc2
  exact ⟨by linear_combination hc1, by linear_combination hc2⟩

/-- PDE shifted-parity symmetry (`ubu`–`chibchi`): under `P̃(q) = q̄` (`IsParityConjugatePair`),
a smooth pair `(u, χ)` satisfies `IsChiRiccatiSystem V' q qb u chi ζ` if and only if
`ū(p) := -u(P̃(p))` and `χ̄(p) := -χ(P̃(p))` satisfy `IsDualRiccatiSystem V' q qb ū χ̄ ζ`. -/
theorem IsParityConjugatePair.isChiRiccatiSystem_iff_isDualRiccatiSystem
    {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb u chi : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hchi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ V' (qb p * q p))) :
    IsChiRiccatiSystem V' q qb u chi ζ ↔
      IsDualRiccatiSystem V' q qb (fun p ↦ -u (shiftedParity x₀ t₀ p))
        (fun p ↦ -chi (shiftedParity x₀ t₀ p)) ζ := by
  have hu_d : Differentiable ℝ u := hu.differentiable (by simp)
  have hchi_d : Differentiable ℝ chi := hchi.differentiable (by simp)
  have hdiffX : Differentiable ℝ (fun z : ℝ × ℝ ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) :=
    ((contDiff_const.mul hV').add (hqb.mul hq)).differentiable (by simp)
  have hX_odd := hp.deformationAnomalyX_odd hdiffX
  constructor
  · intro hsys
    rw [isDualRiccatiSystem_iff]; intro p
    set sp := shiftedParity x₀ t₀ p
    obtain ⟨hs1, hs2, hs3⟩ := (isChiRiccatiSystem_iff V' q qb u chi ζ).mp hsys sp
    have hqp : q sp = qb p := (isParityConjugatePair_iff x₀ t₀ q qb).mp hp p
    have hqbp : qb sp = q p := hp.qb_apply p
    obtain ⟨hqbx_sp, hqx_sp⟩ := shiftedParity_deriv_helpers hp hq hqb p
    have hXp : deformationAnomalyX V' q qb sp = -deformationAnomalyX V' q qb p :=
      (isParityOdd_iff x₀ t₀ _).mp hX_odd p
    rw [partialX_neg, partialX_comp_shiftedParity hu_d p, neg_neg,
      partialT_neg, partialT_comp_shiftedParity hu_d p, neg_neg,
      partialX_neg, partialX_comp_shiftedParity hchi_d p, neg_neg]
    simp only [dualMaknsA_apply, dualMaknsB_apply, dualMaknsC_apply]
    simp only [maknsA_apply, maknsB_apply, maknsC_apply] at hs2
    rw [hs1, hqp, hqbp]
    rw [hqbp, hqp, hqx_sp, hqbx_sp, mul_comm (q p) (qb p)] at hs2
    rw [hqbp, hqbx_sp, hXp] at hs3
    exact ⟨by ring, by linear_combination hs2, by linear_combination hs3⟩
  · intro hdual
    rw [isChiRiccatiSystem_iff]; intro p
    set sp := shiftedParity x₀ t₀ p
    obtain ⟨hd1, hd2, hd3⟩ := (isDualRiccatiSystem_iff V' q qb _ _ ζ).mp hdual sp
    have hqp : q sp = qb p := (isParityConjugatePair_iff x₀ t₀ q qb).mp hp p
    have hqbp : qb sp = q p := hp.qb_apply p
    obtain ⟨hqbx_sp, hqx_sp⟩ := shiftedParity_deriv_helpers hp hq hqb p
    have hXp : deformationAnomalyX V' q qb sp = -deformationAnomalyX V' q qb p :=
      (isParityOdd_iff x₀ t₀ _).mp hX_odd p
    have hub_x : partialX (fun z ↦ -u (shiftedParity x₀ t₀ z)) sp = partialX u p := by
      rw [partialX_neg, partialX_comp_shiftedParity hu_d sp, neg_neg, shiftedParity_involutive]
    have hub_t : partialT (fun z ↦ -u (shiftedParity x₀ t₀ z)) sp = partialT u p := by
      rw [partialT_neg, partialT_comp_shiftedParity hu_d sp, neg_neg, shiftedParity_involutive]
    have hchib_x : partialX (fun z ↦ -chi (shiftedParity x₀ t₀ z)) sp = partialX chi p := by
      rw [partialX_neg, partialX_comp_shiftedParity hchi_d sp, neg_neg, shiftedParity_involutive]
    rw [hub_x, shiftedParity_involutive] at hd1
    rw [hub_t, shiftedParity_involutive] at hd2
    rw [hchib_x, shiftedParity_involutive] at hd3
    simp only [dualMaknsA_apply, dualMaknsB_apply, dualMaknsC_apply] at hd2
    simp only [maknsA_apply, maknsB_apply, maknsC_apply]
    rw [hqp, hqbp] at hd1
    rw [hqp, hqbp, hqx_sp, hqbx_sp, mul_comm (q p) (qb p)] at hd2
    rw [hqp, hqx_sp, hXp] at hd3
    exact ⟨by linear_combination hd1, by linear_combination hd2, by linear_combination hd3⟩

/-- Exact compatibility identity (`[∂ₜ, ∂ₓ] ū = 0`, cleared of `q` denominators) for the dual
Riccati system (`ricc1d`–`chi0d`) with a time-dependent spectral parameter `ζ : ℝ → ℂ`. -/
theorem dualRiccati_compatibility_identity {V' : ℂ → ℂ} {q qb ub chib : ℝ × ℝ → ℂ}
    {ζ : ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hchib : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hζ : Differentiable ℝ ζ)
    (hdual : ∀ p : ℝ × ℝ,
      partialX ub p = 2 * I * ζ p.2 * ub p + qb p + q p * ub p ^ 2 ∧
        q p * partialT ub p =
          q p * (2 * dualMaknsA V' q qb (ζ p.2) p * ub p -
            dualMaknsC q (ζ p.2) p * ub p ^ 2 + dualMaknsB qb (ζ p.2) p) + I * chib p ∧
        q p * partialX chib p =
          ((2 * I * ζ p.2 + 2 * ub p * q p) * q p + partialX q p) * chib p +
            2 * q p ^ 2 * ub p * deformationAnomalyX V' q qb p)
    (p : ℝ × ℝ) :
    q p ^ 2 * ((partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p)) +
      ub p ^ 2 * (partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p)) +
      2 * I * deriv ζ p.2 * ub p) = 0 := by
  have hubx_fn : partialX ub = fun z ↦ 2 * I * ζ z.2 * ub z + qb z + q z * ub z ^ 2 :=
    funext fun z ↦ (hdual z).1
  have hqubt_fn : (fun z ↦ q z * partialT ub z) = fun z ↦
      q z * (2 * dualMaknsA V' q qb (ζ z.2) z * ub z -
        dualMaknsC q (ζ z.2) z * ub z ^ 2 + dualMaknsB qb (ζ z.2) z) + I * chib z :=
    funext fun z ↦ (hdual z).2.1
  have hschwarz : partialT (partialX ub) p = partialX (partialT ub) p :=
    partialT_partialX_eq (hub.of_le (by simp)) p
  have hub_t := dt_at hub p; have hq_t := dt_at hq p; have hqb_t := dt_at hqb p
  have hub_x := dx_at hub p; have hq_x := dx_at hq p; have hqb_x := dx_at hqb p
  have hqx_x := dx_at (contDiff_partialX_infty hq) p
  have hqbx_x := dx_at (contDiff_partialX_infty hqb) p
  have hubt_x := dx_at (contDiff_partialT_infty hub) p; have hchib_x := dx_at hchib p
  have hζ_t : DifferentiableAt ℝ (fun s : ℝ ↦ (ζ s : ℂ)) p.2 := hζ p.2
  have hV'_x := diffAt_x hV' p
  have hub2_t := hub_t.pow 2; have hub2_x := hub_x.pow 2
  have ht_rhs : partialT (partialX ub) p =
      (2 * I * deriv ζ p.2 * ub p + 2 * I * ζ p.2 * partialT ub p) + partialT qb p +
        (partialT q p * ub p ^ 2 + q p * (2 * ub p * partialT ub p)) := by
    rw [hubx_fn]
    have d1 := (hζ_t.const_mul (2 * I)).fun_mul hub_t
    rw [partialT_add (d1.fun_add hqb_t) (hq_t.fun_mul hub2_t), partialT_add d1 hqb_t]
    have ha := partialT_mul (f := fun z : ℝ × ℝ ↦ 2 * I * ζ z.2) (hζ_t.const_mul (2 * I)) hub_t
    have hc : partialT (fun z : ℝ × ℝ ↦ (2 * I) * ζ z.2) p = 2 * I * deriv ζ p.2 := by
      simp [partialT_apply]
    rw [show partialT (fun z ↦ 2 * I * ζ z.2 * ub z) p =
        (2 * I * deriv ζ p.2) * ub p + (2 * I * ζ p.2) * partialT ub p by
          simpa [hc, mul_assoc] using ha,
      partialT_mul hq_t hub2_t, partialT_sq hub_t]
  have hqubt_lhs : partialX (fun z ↦ q z * partialT ub z) p =
      partialX q p * partialT ub p + q p * partialX (partialT ub) p := partialX_mul hq_x hubt_x
  have hqubt_rhs : partialX (fun z ↦ q z * partialT ub z) p =
      partialX q p * (2 * dualMaknsA V' q qb (ζ p.2) p * ub p -
          dualMaknsC q (ζ p.2) p * ub p ^ 2 + dualMaknsB qb (ζ p.2) p) +
        q p * (2 * (((1 / 2 : ℂ) * I * partialX (fun z ↦ V' (qb z * q z)) p) * ub p +
            dualMaknsA V' q qb (ζ p.2) p * partialX ub p) -
          ((-2 * ζ p.2 * partialX q p - I * partialX (partialX q) p) * ub p ^ 2 +
            dualMaknsC q (ζ p.2) p * (2 * ub p * partialX ub p)) +
          (2 * ζ p.2 * partialX qb p - I * partialX (partialX qb) p)) +
        I * partialX chib p := by
    rw [hqubt_fn, show partialX (fun z ↦ q z * (2 * dualMaknsA V' q qb (ζ z.2) z * ub z -
        dualMaknsC q (ζ z.2) z * ub z ^ 2 + dualMaknsB qb (ζ z.2) z) + I * chib z) p =
        partialX (fun z ↦ q z * (2 * dualMaknsA V' q qb (ζ p.2) z * ub z -
          dualMaknsC q (ζ p.2) z * ub z ^ 2 + dualMaknsB qb (ζ p.2) z) + I * chib z) p by
      simp only [partialX_apply]]
    have dA : DifferentiableAt ℝ (fun y ↦ dualMaknsA V' q qb (ζ p.2) (y, p.2)) p.1 := by
      simp only [dualMaknsA_apply]; exact (differentiableAt_const _).fun_add (hV'_x.const_mul _)
    have dC : DifferentiableAt ℝ (fun y ↦ dualMaknsC q (ζ p.2) (y, p.2)) p.1 := by
      simp only [dualMaknsC_apply]; exact (hq_x.const_mul _).fun_sub (hqx_x.const_mul _)
    have dB : DifferentiableAt ℝ (fun y ↦ dualMaknsB qb (ζ p.2) (y, p.2)) p.1 := by
      simp only [dualMaknsB_apply]; exact (hqb_x.const_mul _).fun_sub (hqbx_x.const_mul _)
    have dt1 := (dA.const_mul 2).fun_mul hub_x; have dt2 := dC.fun_mul hub2_x
    have d_inner := (dt1.fun_sub dt2).fun_add dB
    rw [partialX_add (hq_x.fun_mul d_inner) (hchib_x.const_mul I),
      partialX_mul hq_x d_inner, partialX_const_mul I chib p,
      partialX_add (dt1.fun_sub dt2) dB, partialX_sub dt1 dt2,
      partialX_mul (dA.const_mul 2) hub_x, partialX_const_mul 2 _ p,
      show partialX (fun z ↦ dualMaknsA V' q qb (ζ p.2) z) p =
        (1 / 2 : ℂ) * I * partialX (fun z ↦ V' (qb z * q z)) p by
        rw [dualMaknsA_def, partialX_add (differentiableAt_const _) (hV'_x.const_mul _),
          partialX_const, zero_add, partialX_const_mul],
      partialX_mul dC hub2_x, partialX_sq hub_x,
      show partialX (dualMaknsC q (ζ p.2)) p =
        -2 * ζ p.2 * partialX q p - I * partialX (partialX q) p by
        rw [dualMaknsC_def, partialX_sub (hq_x.const_mul _) (hqx_x.const_mul _),
          partialX_const_mul, partialX_const_mul],
      show partialX (dualMaknsB qb (ζ p.2)) p =
        2 * ζ p.2 * partialX qb p - I * partialX (partialX qb) p by
        rw [dualMaknsB_def, partialX_sub (hqb_x.const_mul _) (hqbx_x.const_mul _),
          partialX_const_mul, partialX_const_mul]]
    ring
  obtain ⟨hd1, hd2, hd3⟩ := hdual p
  have hX := anomalyX_expand hq hqb hV' p
  have heq_q := hqubt_lhs.symm.trans hqubt_rhs
  rw [← hschwarz, ht_rhs] at heq_q
  simp only [dualMaknsA_apply, dualMaknsB_apply, dualMaknsC_apply] at hd2 heq_q
  by_cases hq0 : q p = 0
  · simp [hq0]
  · have hchibx : partialX chib p =
        (((2 * I * ζ p.2 + 2 * ub p * q p) * q p + partialX q p) * chib p +
          2 * q p ^ 2 * ub p * deformationAnomalyX V' q qb p) / q p :=
      (eq_div_iff hq0).mpr (by linear_combination hd3)
    have hubt : partialT ub p =
        (q p * (2 * (2 * I * ζ p.2 ^ 2 + 1 / 2 * I * V' (qb p * q p)) * ub p -
          (-2 * ζ p.2 * q p - I * partialX q p) * ub p ^ 2 +
          (2 * ζ p.2 * qb p - I * partialX qb p)) + I * chib p) / q p :=
      (eq_div_iff hq0).mpr (by linear_combination hd2)
    rw [hd1, hubt, hchibx, hX] at heq_q
    have hsub := sub_eq_zero.mpr heq_q
    field_simp [hq0] at hsub
    ring_nf at hsub ⊢
    simp only [Complex.I_sq] at hsub ⊢
    linear_combination hsub

/-- Constant-`ζ` specialization of `dualRiccati_compatibility_identity`. -/
theorem dualRiccati_compatibility_const_zeta {V' : ℂ → ℂ} {q qb ub chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hchib : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hdual : IsDualRiccatiSystem V' q qb ub chib ζ) (p : ℝ × ℝ) :
    q p ^ 2 * ((partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p)) +
      ub p ^ 2 * (partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p))) = 0 := by
  simpa [deriv_const'] using dualRiccati_compatibility_identity hq hqb hub hchib hV'
    (differentiable_const ζ) (fun z ↦ (isDualRiccatiSystem_iff V' q qb ub chib ζ).mp hdual z) p

/-- Pointwise MAKNS equations of motion (`mnls11`–`mnls22`) follow when `q p ≠ 0` and two
constant-`ζ` dual Riccati branches `(ū₁, ū₂)` satisfy `ū₁ p ^ 2 ≠ ū₂ p ^ 2`. -/
theorem isMaknsSolution_at_of_dualRiccati_two_branches {V' : ℂ → ℂ}
    {q qb ub₁ ub₂ chib₁ chib₂ : ℝ × ℝ → ℂ} {ζ₁ ζ₂ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hub₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub₁)
    (hchib₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib₁)
    (hub₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub₂)
    (hchib₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib₂)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hdual₁ : IsDualRiccatiSystem V' q qb ub₁ chib₁ ζ₁)
    (hdual₂ : IsDualRiccatiSystem V' q qb ub₂ chib₂ ζ₂)
    {p : ℝ × ℝ} (hq_ne : q p ≠ 0) (hne : ub₁ p ^ 2 ≠ ub₂ p ^ 2) :
    I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p = 0 ∧
      -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p = 0 := by
  have h1 := (mul_eq_zero.mp (dualRiccati_compatibility_const_zeta hq hqb hub₁ hchib₁ hV'
    hdual₁ p)).resolve_left (pow_ne_zero 2 hq_ne)
  have h2 := (mul_eq_zero.mp (dualRiccati_compatibility_const_zeta hq hqb hub₂ hchib₂ hV'
    hdual₂ p)).resolve_left (pow_ne_zero 2 hq_ne)
  have he1 : partialT q p - I * (partialX (partialX q) p - V' (qb p * q p) * q p) = 0 :=
    (mul_eq_zero.mp (by linear_combination h1 - h2 :
      (ub₁ p ^ 2 - ub₂ p ^ 2) * _ = 0)).resolve_left (sub_ne_zero.mpr hne)
  have he2 : partialT qb p + I * (partialX (partialX qb) p - V' (qb p * q p) * qb p) = 0 := by
    linear_combination h1 - ub₁ p ^ 2 * he1
  have hII : (I * I + 1 : ℂ) = 0 := by rw [Complex.I_mul_I]; ring
  exact ⟨by linear_combination I * he1 + hII * (partialX (partialX q) p - V' (qb p * q p) * q p),
    by linear_combination (-I) * he2 + hII * (partialX (partialX qb) p - V' (qb p * q p) * qb p)⟩

/-- Global MAKNS solution (`IsMaknsSolution V' q qb`) from two nondegenerate constant-`ζ` dual
Riccati branches when `q` vanishes nowhere. -/
theorem isMaknsSolution_of_dualRiccati_two_branches {V' : ℂ → ℂ}
    {q qb ub₁ ub₂ chib₁ chib₂ : ℝ × ℝ → ℂ} {ζ₁ ζ₂ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hub₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub₁)
    (hchib₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib₁)
    (hub₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub₂)
    (hchib₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib₂)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hdual₁ : IsDualRiccatiSystem V' q qb ub₁ chib₁ ζ₁)
    (hdual₂ : IsDualRiccatiSystem V' q qb ub₂ chib₂ ζ₂)
    (hq_ne : ∀ p : ℝ × ℝ, q p ≠ 0) (hne : ∀ p : ℝ × ℝ, ub₁ p ^ 2 ≠ ub₂ p ^ 2) :
    IsMaknsSolution V' q qb := by
  rw [isMaknsSolution_iff]
  intro p
  exact isMaknsSolution_at_of_dualRiccati_two_branches hq hqb hub₁ hchib₁ hub₂ hchib₂ hV'
    hdual₁ hdual₂ (hq_ne p) (hne p)

/-- Isospectrality (`∂ₜ ζ = 0`) in the dual Riccati formulation: on a MAKNS solution with
`q p ≠ 0` and `ū p ≠ 0`, compatibility forces `deriv ζ p.2 = 0`. -/
theorem deriv_zeta_eq_zero_of_makns_dualRiccati {V' : ℂ → ℂ} {q qb ub chib : ℝ × ℝ → ℂ}
    {ζ : ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hchib : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chib)
    (hV' : Differentiable ℝ (fun p : ℝ × ℝ ↦ V' (qb p * q p)))
    (hζ : Differentiable ℝ ζ)
    (hmakns : IsMaknsSolution V' q qb)
    (hdual : ∀ p : ℝ × ℝ,
      partialX ub p = 2 * I * ζ p.2 * ub p + qb p + q p * ub p ^ 2 ∧
        q p * partialT ub p =
          q p * (2 * dualMaknsA V' q qb (ζ p.2) p * ub p -
            dualMaknsC q (ζ p.2) p * ub p ^ 2 + dualMaknsB qb (ζ p.2) p) + I * chib p ∧
        q p * partialX chib p =
          ((2 * I * ζ p.2 + 2 * ub p * q p) * q p + partialX q p) * chib p +
            2 * q p ^ 2 * ub p * deformationAnomalyX V' q qb p)
    {p : ℝ × ℝ} (hq_ne : q p ≠ 0) (hub_ne : ub p ≠ 0) :
    deriv ζ p.2 = 0 := by
  have hc := dualRiccati_compatibility_identity hq hqb hub hchib hV' hζ hdual p
  obtain ⟨hqt, hqbt⟩ := makns_t_eq hmakns p
  rw [hqt, hqbt] at hc
  have hprod : (2 * I * q p ^ 2 * ub p) * deriv ζ p.2 = 0 := by linear_combination hc
  refine (mul_eq_zero.mp hprod).resolve_left ?_
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (pow_ne_zero 2 hq_ne)) hub_ne

/-- Dual local quasi-conservation law (`qua2d`): on any MAKNS solution equipped with a dual
Riccati system, `∂ₜ(i q ū) - ∂ₓ(2 i ζ q ū + q̄ q - ū ∂ₓ q) = -χ̄`. -/
theorem dualRiccati_qua2d {V' : ℂ → ℂ} {q qb ub chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hmakns : IsMaknsSolution V' q qb)
    (hdual : IsDualRiccatiSystem V' q qb ub chib ζ) (p : ℝ × ℝ) :
    partialT (fun z ↦ I * q z * ub z) p -
      partialX (fun z ↦ 2 * I * ζ * q z * ub z + qb z * q z - ub z * partialX q z) p =
      -chib p := by
  have hq_x := dx_at hq p; have hqb_x := dx_at hqb p; have hq_t := dt_at hq p
  have hub_x := dx_at hub p; have hub_t := dt_at hub p
  have hqx_x := dx_at (contDiff_partialX_infty hq) p
  have ht : partialT (fun z ↦ I * q z * ub z) p =
      I * partialT q p * ub p + I * (q p * partialT ub p) := by
    simpa only [partialT_const_mul, mul_assoc] using
      partialT_mul (f := fun z ↦ I * q z) (hq_t.const_mul I) hub_t
  have hx : partialX (fun z ↦ 2 * I * ζ * q z * ub z + qb z * q z - ub z * partialX q z) p =
      ((2 * I * ζ * partialX q p) * ub p + (2 * I * ζ * q p) * partialX ub p) +
        (partialX qb p * q p + qb p * partialX q p) -
        (partialX ub p * partialX q p + ub p * partialX (partialX q) p) := by
    have d1 := (hq_x.const_mul (2 * I * ζ)).fun_mul hub_x
    rw [partialX_sub (d1.fun_add (hqb_x.fun_mul hq_x)) (hub_x.fun_mul hqx_x),
      partialX_add d1 (hqb_x.fun_mul hq_x),
      partialX_mul (f := fun z ↦ 2 * I * ζ * q z) (hq_x.const_mul (2 * I * ζ)) hub_x,
      partialX_const_mul, partialX_mul hqb_x hq_x, partialX_mul hub_x hqx_x]
  obtain ⟨hd1, hd2, _⟩ := (isDualRiccatiSystem_iff V' q qb ub chib ζ).mp hdual p
  simp only [dualMaknsA_apply, dualMaknsB_apply, dualMaknsC_apply] at hd2
  rw [ht, hx, hd1, hd2, (makns_t_eq hmakns p).1]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Combined Riccati / dual-Riccati quasi-conservation law (`quasidual`) obtained by subtracting
(`qua2d`) from (`qua1d`). -/
theorem riccati_quasidual {V' : ℂ → ℂ} {q qb u r s ub chib : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hub : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ub)
    (hmakns : IsMaknsSolution V' q qb) (hricc : IsRiccatiSystem V' q qb u r s ζ)
    (hdual : IsDualRiccatiSystem V' q qb ub chib ζ) (p : ℝ × ℝ) :
    let χ : ℝ × ℝ → ℂ := fun z ↦ I * qb z * (r z - u z * s z)
    partialT (fun z ↦ I * qb z * u z - I * q z * ub z) p -
      partialX (fun z ↦ 2 * I * ζ * (qb z * u z - q z * ub z) - 2 * qb z * q z +
        u z * partialX qb z + ub z * partialX q z) p =
      χ p + chib p := by
  intro χ
  have h1 := riccati_qcons hq hqb hu hmakns hricc p
  have h2 := dualRiccati_qua2d hq hqb hub hmakns hdual p
  have hqx := dx_at hq p; have hqbx := dx_at hqb p; have hux := dx_at hu p; have hubx := dx_at hub p
  have dx1 := (((hqbx.const_mul (2 * I * ζ)).fun_mul hux).fun_sub (hqbx.fun_mul hqx)).fun_add
    (hux.fun_mul (dx_at (contDiff_partialX_infty hqb) p))
  have dx2 := (((hqx.const_mul (2 * I * ζ)).fun_mul hubx).fun_add (hqbx.fun_mul hqx)).fun_sub
    (hubx.fun_mul (dx_at (contDiff_partialX_infty hq) p))
  rw [partialT_sub (((dt_at hqb p).const_mul I).fun_mul (dt_at hu p))
      (((dt_at hq p).const_mul I).fun_mul (dt_at hub p)),
    show (fun z ↦ 2 * I * ζ * (qb z * u z - q z * ub z) - 2 * qb z * q z +
        u z * partialX qb z + ub z * partialX q z) =
      fun z ↦ (2 * I * ζ * qb z * u z - qb z * q z + u z * partialX qb z) -
        (2 * I * ζ * q z * ub z + qb z * q z - ub z * partialX q z) by ext z; ring,
    partialX_sub dx1 dx2, show I * qb p * (r p - u p * s p) = χ p from rfl] at *
  linear_combination h1 - h2

/-- Under `P̃(χ) = -χ̄`, the combined anomaly `χ + χ̄` of (`quasidual`) is parity-odd (`chibchi`),
while the summed combination `χ - χ̄` is parity-even. -/
theorem isParityOdd_quasidual_rhs {x₀ t₀ : ℝ} {χ chib : ℝ × ℝ → ℂ}
    (hχ : ∀ p : ℝ × ℝ, χ (shiftedParity x₀ t₀ p) = -chib p) :
    IsParityOdd x₀ t₀ (fun z ↦ χ z + chib z) ∧
      IsParityEven x₀ t₀ (fun z ↦ χ z - chib z) := by
  have hchib : ∀ p : ℝ × ℝ, chib (shiftedParity x₀ t₀ p) = -χ p := fun p ↦ by
    have h1 := hχ (shiftedParity x₀ t₀ p); rw [shiftedParity_involutive] at h1
    linear_combination h1
  exact ⟨(isParityOdd_iff _ _ _).mpr fun p ↦ by rw [hχ p, hchib p]; ring,
    (isParityEven_iff _ _ _).mpr fun p ↦ by rw [hχ p, hchib p]; ring⟩

/-- Under `P̃(q) = q̄` and `P̃(u) = -ū` (`ubu`), the density `i (q̄ u - q ū)` of (`quasidual`) is
parity-even, whereas the summed density `i (q̄ u + q ū)` is parity-odd. -/
theorem isParityEven_quasidual_density {x₀ t₀ : ℝ} {q qb u ub : ℝ × ℝ → ℂ}
    (hq : IsParityConjugatePair x₀ t₀ q qb)
    (hu : ∀ p : ℝ × ℝ, u (shiftedParity x₀ t₀ p) = -ub p) :
    IsParityEven x₀ t₀ (fun z ↦ I * qb z * u z - I * q z * ub z) ∧
      IsParityOdd x₀ t₀ (fun z ↦ I * qb z * u z + I * q z * ub z) := by
  have hub : ∀ p : ℝ × ℝ, ub (shiftedParity x₀ t₀ p) = -u p := fun p ↦ by
    have h1 := hu (shiftedParity x₀ t₀ p); rw [shiftedParity_involutive] at h1
    linear_combination h1
  exact ⟨(isParityEven_iff _ _ _).mpr fun p ↦ by
      rw [hq.qb_apply p, (isParityConjugatePair_iff x₀ t₀ q qb).mp hq p, hu p, hub p]; ring,
    (isParityOdd_iff _ _ _).mpr fun p ↦ by
      rw [hq.qb_apply p, (isParityConjugatePair_iff x₀ t₀ q qb).mp hq p, hu p, hub p]; ring⟩

/-! ### Section 2.2 & Appendix C: Dual Sequences, Infinite Tower, and Parity Conjugacy -/

private lemma dual_sum_fin_succ (n : ℕ) (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    ∑ i : Fin (n + 1), f i.1 = ∑ i ∈ Finset.Icc 1 n, f i := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ', hf0, add_zero]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)

private lemma dual_sum_fin_pred (n : ℕ) (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    ∑ i : Fin n, f i.1 = ∑ i ∈ Finset.Icc 1 (n - 1), f i := by
  rcases n with _ | n
  · simp
  · simpa using dual_sum_fin_succ n f hf0

/-- Dual expansion coefficients `ū_n` (`expandual`, `app:uchid`) solving
`∂ₓ ū = 2 i ζ ū + q̄ + q ū²` order by order in `ζ⁻¹`, with `ū_0 = 0`, `ū_1 = (i/2) q̄`. -/
@[expose] noncomputable def dualUSeq (q qb : ℝ × ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0 => fun _ ↦ 0
  | 1 => fun p ↦ (1 / 2 : ℂ) * I * qb p
  | n + 2 => fun p ↦
    -(1 / 2 : ℂ) * I *
      (-q p * ∑ i : Fin (n + 1), dualUSeq q qb i.1 p * dualUSeq q qb (n + 1 - i.1) p +
        partialX (dualUSeq q qb (n + 1)) p)
termination_by n => n
decreasing_by all_goals (try have := i.isLt); omega

/-- Unfolding lemma for `dualUSeq`. -/
theorem dualUSeq_def (q qb : ℝ × ℝ → ℂ) (n : ℕ) :
    dualUSeq q qb n = match n with
      | 0 => fun _ ↦ 0
      | 1 => fun p ↦ (1 / 2 : ℂ) * I * qb p
      | m + 2 => fun p ↦ -(1 / 2 : ℂ) * I *
          (-q p * ∑ i : Fin (m + 1), dualUSeq q qb i.1 p * dualUSeq q qb (m + 1 - i.1) p +
            partialX (dualUSeq q qb (m + 1)) p) := by
  rcases n with _ | _ | m <;> rw [dualUSeq]

@[simp]
theorem dualUSeq_zero (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : dualUSeq q qb 0 p = 0 := by rw [dualUSeq]

@[simp]
theorem dualUSeq_one (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualUSeq q qb 1 p = (1 / 2 : ℂ) * I * qb p := by rw [dualUSeq]

@[simp]
theorem dualUSeq_succ_succ (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    dualUSeq q qb (n + 2) p =
      -(1 / 2 : ℂ) * I *
        (-q p * ∑ i ∈ Finset.Icc 1 n, dualUSeq q qb i p * dualUSeq q qb (n + 1 - i) p +
          partialX (dualUSeq q qb (n + 1)) p) := by
  rw [dualUSeq]; dsimp only
  rw [dual_sum_fin_succ n (fun i ↦ dualUSeq q qb i p * dualUSeq q qb (n + 1 - i) p)
    (by rw [dualUSeq_zero, zero_mul])]

/-- Pointwise evaluation formula for `dualUSeq`. -/
theorem dualUSeq_apply (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    dualUSeq q qb n p =
      if n = 0 then 0 else if n = 1 then (1 / 2 : ℂ) * I * qb p else
        -(1 / 2 : ℂ) * I *
          (-q p * ∑ i ∈ Finset.Icc 1 (n - 2), dualUSeq q qb i p * dualUSeq q qb (n - 1 - i) p +
            partialX (dualUSeq q qb (n - 1)) p) := by
  rcases n with _ | _ | m <;> simp

/-- Divided dual auxiliary anomaly sequence `τ̄_n := χ̄_n / q` (smooth and division-free) with
`τ̄_0 = 0` and `τ̄_{n+1} = i ū_{n+1} X + i q ∑ ū_i τ̄_{n-i} - (i/2) ∂ₓ τ̄_n`. -/
@[expose] noncomputable def dualTauSeq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0 => fun _ ↦ 0
  | n + 1 => fun p ↦
    I * dualUSeq q qb (n + 1) p * deformationAnomalyX V' q qb p +
      I * q p * ∑ i : Fin n, dualUSeq q qb i.1 p * dualTauSeq V' q qb (n - i.1) p -
      (1 / 2 : ℂ) * I * partialX (dualTauSeq V' q qb n) p
termination_by n => n
decreasing_by all_goals omega

/-- Unfolding lemma for `dualTauSeq`. -/
theorem dualTauSeq_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) :
    dualTauSeq V' q qb n = match n with
      | 0 => fun _ ↦ 0
      | m + 1 => fun p ↦
        I * dualUSeq q qb (m + 1) p * deformationAnomalyX V' q qb p +
          I * q p * ∑ i : Fin m, dualUSeq q qb i.1 p * dualTauSeq V' q qb (m - i.1) p -
          (1 / 2 : ℂ) * I * partialX (dualTauSeq V' q qb m) p := by
  rcases n with _ | m <;> rw [dualTauSeq]

@[simp]
theorem dualTauSeq_zero (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualTauSeq V' q qb 0 p = 0 := by rw [dualTauSeq]

/-- First coefficient `τ̄₁ = -(1/2) q̄ X`. -/
theorem dualTauSeq_one (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualTauSeq V' q qb 1 p = -(1 / 2 : ℂ) * qb p * deformationAnomalyX V' q qb p := by
  rw [dualTauSeq]; dsimp only
  rw [show dualTauSeq V' q qb 0 = fun _ ↦ 0 from funext (dualTauSeq_zero V' q qb),
    partialX_const, dualUSeq_one]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, sub_zero]
  ring_nf; rw [Complex.I_sq]; ring

@[simp]
theorem dualTauSeq_succ (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    dualTauSeq V' q qb (n + 1) p =
      I * dualUSeq q qb (n + 1) p * deformationAnomalyX V' q qb p +
        I * q p * ∑ i ∈ Finset.Icc 1 (n - 1), dualUSeq q qb i p * dualTauSeq V' q qb (n - i) p -
        (1 / 2 : ℂ) * I * partialX (dualTauSeq V' q qb n) p := by
  rw [dualTauSeq]; dsimp only
  rw [dual_sum_fin_pred n (fun i ↦ dualUSeq q qb i p * dualTauSeq V' q qb (n - i) p)
    (by rw [dualUSeq_zero, zero_mul])]

/-- Pointwise evaluation formula for `dualTauSeq`. -/
theorem dualTauSeq_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    dualTauSeq V' q qb n p =
      if n = 0 then 0 else
        I * dualUSeq q qb n p * deformationAnomalyX V' q qb p +
          I * q p * ∑ i ∈ Finset.Icc 1 (n - 2),
            dualUSeq q qb i p * dualTauSeq V' q qb (n - 1 - i) p -
          (1 / 2 : ℂ) * I * partialX (dualTauSeq V' q qb (n - 1)) p := by
  rcases n with _ | m <;> simp

/-- Dual auxiliary expansion coefficients `χ̄_n := q τ̄_n` (`expandual`, `chisd`). -/
noncomputable def dualChiSeq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  q p * dualTauSeq V' q qb n p

/-- Unfolding lemma for `dualChiSeq`. -/
theorem dualChiSeq_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) :
    dualChiSeq V' q qb n = fun p ↦ q p * dualTauSeq V' q qb n p := (rfl)

@[simp]
theorem dualChiSeq_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    dualChiSeq V' q qb n p = q p * dualTauSeq V' q qb n p := (rfl)

/-- Zeroth dual anomaly coefficient `χ̄₀ = 0`. -/
theorem dualChiSeq_zero (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualChiSeq V' q qb 0 p = 0 := by simp

/-- Division-free recurrence for `χ̄_{n+1}` via `dualTauSeq`. -/
theorem dualChiSeq_succ (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    dualChiSeq V' q qb (n + 1) p =
      q p * (I * dualUSeq q qb (n + 1) p * deformationAnomalyX V' q qb p +
        I * q p * ∑ i ∈ Finset.Icc 1 (n - 1), dualUSeq q qb i p * dualTauSeq V' q qb (n - i) p -
        (1 / 2 : ℂ) * I * partialX (dualTauSeq V' q qb n) p) := by
  rw [dualChiSeq_apply, dualTauSeq_succ]

private lemma star_I_eq : star (I : ℂ) = -I := by simp

private lemma contDiff_star_field {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ star (f z)) :=
  Complex.conjCLE.contDiff.comp hf

private lemma partialX_star_field (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ star (f z)) p = star (partialX f p) := by
  simpa [partialX_apply, Function.comp_def, Complex.conjCLE_apply] using
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.1 hf.hasDerivAt).deriv

private lemma partialT_star_field (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2) :
    partialT (fun z ↦ star (f z)) p = star (partialT f p) := by
  simpa [partialT_apply, Function.comp_def, Complex.conjCLE_apply] using
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.2 hf.hasDerivAt).deriv

private lemma dualUSeq_eq_star_uSeq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (n : ℕ) :
    dualUSeq q qb n = fun p ↦ star (uSeq (fun z ↦ star (qb z)) (fun z ↦ star (q z)) n p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    ext p; rcases n with _ | _ | k
    · simp
    · simp
    · rw [dualUSeq_succ_succ, uSeq_succ_succ]
      have hdx : partialX (dualUSeq q qb (k + 1)) p =
          star (partialX (uSeq (fun z ↦ star (qb z)) (fun z ↦ star (q z)) (k + 1)) p) := by
        rw [ih (k + 1) (by omega)]
        exact partialX_star_field _ p (dx_at (contDiff_uSeq (contDiff_star_field hqb)
          (contDiff_star_field hq) (k + 1)) p)
      have hsum : ∑ i ∈ Finset.Icc 1 k, dualUSeq q qb i p * dualUSeq q qb (k + 1 - i) p =
          star (∑ i ∈ Finset.Icc 1 k,
            uSeq (fun z ↦ star (qb z)) (fun z ↦ star (q z)) i p *
              uSeq (fun z ↦ star (qb z)) (fun z ↦ star (q z)) (k + 1 - i) p) := by
        rw [star_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [congrFun (ih i (by omega)) p, congrFun (ih (k + 1 - i) (by omega)) p, star_mul']
      rw [hdx, hsum]
      simp only [star_add, star_mul', star_neg, star_div₀, star_one, star_ofNat, star_I_eq,
        star_star]
      ring

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `dualUSeq q qb n` for all `n : ℕ`. -/
theorem contDiff_dualUSeq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dualUSeq q qb n) := by
  rw [dualUSeq_eq_star_uSeq hq hqb n]
  exact contDiff_star_field (contDiff_uSeq (contDiff_star_field hqb) (contDiff_star_field hq) n)

private lemma dualTauSeq_eq_star_tauSeq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    let V's : ℂ → ℂ := fun w ↦ star (V' (star w))
    dualTauSeq V' q qb n =
      fun p ↦ star (tauSeq V's (fun z ↦ star (qb z)) (fun z ↦ star (q z)) n p) := by
  intro V's
  have hV's_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ V's ((star (q z)) * (star (qb z)))) := by
    rw [show (fun z ↦ V's ((star (q z)) * (star (qb z)))) = fun z ↦ star (V' (qb z * q z)) by
      ext z; simp [V's, mul_comm]]
    exact contDiff_star_field hV'
  have hXs : ∀ p, deformationAnomalyX V's (fun z ↦ star (qb z)) (fun z ↦ star (q z)) p =
      star (deformationAnomalyX V' q qb p) := fun p ↦ by
    rw [deformationAnomalyX_apply, deformationAnomalyX_apply,
      show (fun z ↦ (1 / 2 : ℂ) * V's (star (q z) * star (qb z)) + star (q z) * star (qb z)) =
        fun z ↦ star ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) by ext z; simp [V's, mul_comm],
      partialX_star_field _ p (dx_at ((contDiff_const.mul hV').add (hqb.mul hq)) p), star_neg]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    ext p; rcases n with _ | k
    · simp
    · rw [dualTauSeq_succ, tauSeq_succ]
      have hdx : partialX (dualTauSeq V' q qb k) p =
          star (partialX (tauSeq V's (fun z ↦ star (qb z)) (fun z ↦ star (q z)) k) p) := by
        rw [ih k (by omega)]
        exact partialX_star_field _ p (dx_at (contDiff_tauSeq (contDiff_star_field hqb)
          (contDiff_star_field hq) hV's_cd k) p)
      have hsum : ∑ i ∈ Finset.Icc 1 (k - 1), dualUSeq q qb i p * dualTauSeq V' q qb (k - i) p =
          star (∑ i ∈ Finset.Icc 1 (k - 1),
            uSeq (fun z ↦ star (qb z)) (fun z ↦ star (q z)) i p *
              tauSeq V's (fun z ↦ star (qb z)) (fun z ↦ star (q z)) (k - i) p) := by
        rw [star_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [congrFun (dualUSeq_eq_star_uSeq hq hqb i) p,
          congrFun (ih (k - i) (by omega)) p, star_mul']
      rw [congrFun (dualUSeq_eq_star_uSeq hq hqb (k + 1)) p, hXs p, hdx, hsum]
      simp only [star_add, star_sub, star_mul', star_neg, star_div₀, star_one, star_ofNat,
        star_I_eq, star_star]
      ring

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `dualTauSeq V' q qb n` for all `n : ℕ`. -/
theorem contDiff_dualTauSeq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dualTauSeq V' q qb n) := by
  let V's : ℂ → ℂ := fun w ↦ star (V' (star w))
  have hV's_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ V's ((star (q z)) * (star (qb z)))) := by
    rw [show (fun z ↦ V's ((star (q z)) * (star (qb z)))) = fun z ↦ star (V' (qb z * q z)) by
      ext z; simp [V's, mul_comm]]
    exact contDiff_star_field hV'
  rw [dualTauSeq_eq_star_tauSeq hq hqb hV' n]
  exact contDiff_star_field
    (contDiff_tauSeq (contDiff_star_field hqb) (contDiff_star_field hq) hV's_cd n)

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `dualChiSeq V' q qb n` for all `n : ℕ`. -/
theorem contDiff_dualChiSeq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dualChiSeq V' q qb n) := by
  rw [dualChiSeq_def]; exact hq.mul (contDiff_dualTauSeq hq hqb hV' n)

/-- Dual infinite tower of quasi-conservation laws for all `n : ℕ` (the dual counterpart of
`anocons_succ`, transferred from the generating `PowerSeries ℂ` proof via `q ↔ q̄`, `i ↔ -i`):
`∂ₜ (-i q ū_{n+1}) - ∂ₓ (-2 i q ū_{n+2} + ∂ₓ q ū_{n+1}) = χ̄_n`. -/
theorem dual_anocons {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (n : ℕ) (p : ℝ × ℝ) :
    partialT (fun z ↦ -I * q z * dualUSeq q qb (n + 1) z) p -
      partialX (fun z ↦ -2 * I * q z * dualUSeq q qb (n + 2) z +
        partialX q z * dualUSeq q qb (n + 1) z) p =
      dualChiSeq V' q qb n p := by
  let qs : ℝ × ℝ → ℂ := fun z ↦ star (qb z)
  let qbs : ℝ × ℝ → ℂ := fun z ↦ star (q z)
  let V's : ℂ → ℂ := fun w ↦ star (V' (star w))
  have hqs := contDiff_star_field hqb; have hqbs := contDiff_star_field hq
  have hV's_eq : (fun z ↦ V's (qbs z * qs z)) = fun z ↦ star (V' (qb z * q z)) := by
    ext z; simp [V's, qs, qbs, mul_comm]
  have hV's_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ V's (qbs z * qs z)) := by
    rw [hV's_eq]; exact contDiff_star_field hV'
  have hmakns_s : IsMaknsSolution V's qs qbs := by
    rw [isMaknsSolution_iff]; intro z
    have hm := (isMaknsSolution_iff V' q qb).mp hmakns z
    have hqsx : partialX qs = fun w ↦ star (partialX qb w) :=
      funext fun w ↦ partialX_star_field qb w (dx_at hqb w)
    have hqbsx : partialX qbs = fun w ↦ star (partialX q w) :=
      funext fun w ↦ partialX_star_field q w (dx_at hq w)
    rw [partialT_star_field qb z (dt_at hqb z), partialT_star_field q z (dt_at hq z),
      show partialX (partialX qs) z = star (partialX (partialX qb) z) by
        rw [hqsx]; exact partialX_star_field _ z (dx_at (contDiff_partialX_infty hqb) z),
      show partialX (partialX qbs) z = star (partialX (partialX q) z) by
        rw [hqbsx]; exact partialX_star_field _ z (dx_at (contDiff_partialX_infty hq) z),
      congrFun hV's_eq z]
    refine ⟨?_, ?_⟩
    · have h2 := congrArg star hm.2
      simp only [star_sub, star_add, star_mul', star_neg, star_I_eq, star_zero] at h2
      simpa [qs] using h2
    · have h1 := congrArg star hm.1
      simp only [star_sub, star_add, star_mul', star_I_eq, star_zero] at h1
      simpa [qbs] using h1
  have hano := congrArg star (anocons_succ hqs hqbs hV's_cd hmakns_s n p)
  have hu1 := dualUSeq_eq_star_uSeq hq hqb (n + 1)
  have hu2 := dualUSeq_eq_star_uSeq hq hqb (n + 2)
  have hax_eq : (fun z ↦ -I * q z * dualUSeq q qb (n + 1) z) =
      fun z ↦ star (maknsAx qs qbs (n + 1) z) := by
    ext z; rw [congrFun hu1 z, maknsAx_apply]
    simp only [qbs, qs, star_mul', star_I_eq, star_star]
  have hat_eq : (fun z ↦ -2 * I * q z * dualUSeq q qb (n + 2) z +
      partialX q z * dualUSeq q qb (n + 1) z) =
      fun z ↦ -star (maknsAt qs qbs (n + 1) z) := by
    ext z; rw [congrFun hu2 z, congrFun hu1 z, maknsAt_apply]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, partialX_star_field q z (dx_at hq z),
      qbs, star_neg, star_add, star_mul', star_ofNat, star_I_eq, star_star]
    ring
  have ht_star := partialT_star_field (maknsAx qs qbs (n + 1)) p (dt_at (by
    rw [maknsAx_def]; exact (contDiff_const.mul hqbs).mul (contDiff_uSeq hqs hqbs (n + 1))) p)
  have hx_star := partialX_star_field (maknsAt qs qbs (n + 1)) p (by
    rw [maknsAt_def, show (fun y ↦ -(2 * I * qbs (y, p.2) * uSeq qs qbs (n + 2) (y, p.2) -
        (if n + 1 = 0 then qbs (y, p.2) * qs (y, p.2) else 0) +
        partialX qbs (y, p.2) * uSeq qs qbs (n + 1) (y, p.2))) =
        fun y ↦ -(2 * I * qbs (y, p.2) * uSeq qs qbs (n + 2) (y, p.2) +
          partialX qbs (y, p.2) * uSeq qs qbs (n + 1) (y, p.2)) by ext y; simp]
    exact ((((dx_at hqbs p).const_mul (2 * I)).fun_mul
      (dx_at (contDiff_uSeq hqs hqbs (n + 2)) p)).fun_add
      ((dx_at (contDiff_partialX_infty hqbs) p).fun_mul
        (dx_at (contDiff_uSeq hqs hqbs (n + 1)) p))).neg)
  rw [hax_eq, hat_eq, partialX_neg, ht_star, hx_star, dualChiSeq_apply,
    congrFun (dualTauSeq_eq_star_tauSeq hq hqb hV' n) p]
  simp only [star_add, chiSeq_apply, star_mul', star_star] at hano
  linear_combination hano

/-- Shifted-parity conjugacy (`ubun`) between `uSeq` and `dualUSeq` for ALL `n : ℕ`:
`P̃(u_n) = -ū_n` and `P̃(ū_n) = -u_n` whenever `P̃(q) = q̄`. -/
theorem IsParityConjugatePair.uSeq_shiftedParity {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (n : ℕ) (p : ℝ × ℝ) :
    uSeq q qb n (shiftedParity x₀ t₀ p) = -dualUSeq q qb n p ∧
      dualUSeq q qb n (shiftedParity x₀ t₀ p) = -uSeq q qb n p := by
  suffices h1 : ∀ m : ℕ, ∀ z : ℝ × ℝ, uSeq q qb m (shiftedParity x₀ t₀ z) = -dualUSeq q qb m z by
    refine ⟨h1 n p, ?_⟩
    have hinv := h1 n (shiftedParity x₀ t₀ p); rw [shiftedParity_involutive] at hinv
    linear_combination hinv
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro z; rcases m with _ | _ | k
    · simp
    · rw [uSeq_one, dualUSeq_one, (isParityConjugatePair_iff x₀ t₀ q qb).mp hp z]; ring
    · rw [uSeq_succ_succ, dualUSeq_succ_succ, hp.qb_apply z]
      have hdx := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀)
        ((contDiff_uSeq hq hqb (k + 1)).differentiable (by simp)) z
      rw [funext (ih (k + 1) (by omega)), partialX_neg] at hdx
      rw [show partialX (uSeq q qb (k + 1)) (shiftedParity x₀ t₀ z) =
          partialX (dualUSeq q qb (k + 1)) z by linear_combination hdx,
        show ∑ i ∈ Finset.Icc 1 k,
            uSeq q qb i (shiftedParity x₀ t₀ z) * uSeq q qb (k + 1 - i) (shiftedParity x₀ t₀ z) =
          ∑ i ∈ Finset.Icc 1 k, dualUSeq q qb i z * dualUSeq q qb (k + 1 - i) z from
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            rw [ih i (by omega) z, ih (k + 1 - i) (by omega) z, neg_mul_neg]]
      ring

private lemma tauSeq_shiftedParity {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    ∀ p : ℝ × ℝ, tauSeq V' q qb n (shiftedParity x₀ t₀ p) = -dualTauSeq V' q qb n p := by
  have hX_odd := hp.deformationAnomalyX_odd
    (((contDiff_const.mul hV').add (hqb.mul hq)).differentiable (by simp))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p; rcases n with _ | k
    · simp
    · rw [tauSeq_succ, dualTauSeq_succ, hp.qb_apply p,
        (hp.uSeq_shiftedParity hq hqb (k + 1) p).1, (isParityOdd_iff x₀ t₀ _).mp hX_odd p]
      have hdx := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀)
        ((contDiff_tauSeq hq hqb hV' k).differentiable (by simp)) p
      rw [funext (ih k (by omega)), partialX_neg] at hdx
      rw [show partialX (tauSeq V' q qb k) (shiftedParity x₀ t₀ p) =
          partialX (dualTauSeq V' q qb k) p by linear_combination hdx,
        show ∑ i ∈ Finset.Icc 1 (k - 1),
            uSeq q qb i (shiftedParity x₀ t₀ p) * tauSeq V' q qb (k - i) (shiftedParity x₀ t₀ p) =
          ∑ i ∈ Finset.Icc 1 (k - 1), dualUSeq q qb i p * dualTauSeq V' q qb (k - i) p from
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            rw [(hp.uSeq_shiftedParity hq hqb i p).1, ih (k - i) (by omega) p, neg_mul_neg]]
      ring

/-- Shifted-parity conjugacy (`chibchin`) between `chiSeq` and `dualChiSeq` for ALL `n : ℕ`:
`P̃(χ_n) = -χ̄_n`, hence `χ_n + χ̄_n` is parity-odd and `χ_n - χ̄_n` is parity-even. -/
theorem IsParityConjugatePair.chiSeq_shiftedParity {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    (∀ p : ℝ × ℝ, chiSeq V' q qb n (shiftedParity x₀ t₀ p) = -dualChiSeq V' q qb n p) ∧
      IsParityOdd x₀ t₀ (fun z ↦ chiSeq V' q qb n z + dualChiSeq V' q qb n z) ∧
      IsParityEven x₀ t₀ (fun z ↦ chiSeq V' q qb n z - dualChiSeq V' q qb n z) := by
  have hχ : ∀ p : ℝ × ℝ, chiSeq V' q qb n (shiftedParity x₀ t₀ p) = -dualChiSeq V' q qb n p :=
    fun p ↦ by
      rw [chiSeq_apply, dualChiSeq_apply, hp.qb_apply p, tauSeq_shiftedParity hp hq hqb hV' n p]
      ring
  exact ⟨hχ, isParityOdd_quasidual_rhs hχ⟩

/-- Fractional recurrence (`chisd`) for `χ̄_{n+1}` when `q p ≠ 0`. -/
theorem dualChiSeq_succ_of_q_ne_zero {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (htau : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dualTauSeq V' q qb n))
    (n : ℕ) {p : ℝ × ℝ} (hq_ne : q p ≠ 0) :
    dualChiSeq V' q qb (n + 1) p =
      I * q p * dualUSeq q qb (n + 1) p * deformationAnomalyX V' q qb p +
        I * q p * ∑ i ∈ Finset.Icc 1 (n - 1), dualUSeq q qb i p * dualChiSeq V' q qb (n - i) p -
        (1 / 2 : ℂ) * I * partialX (dualChiSeq V' q qb n) p +
        (1 / 2 : ℂ) * I * dualChiSeq V' q qb n p * (partialX q p / q p) := by
  have hchix : partialX (dualChiSeq V' q qb n) p =
      partialX q p * dualTauSeq V' q qb n p + q p * partialX (dualTauSeq V' q qb n) p := by
    rw [dualChiSeq_def]; exact partialX_mul (dx_at hq p) (dx_at (htau n) p)
  simp only [dualChiSeq_apply, dualTauSeq_succ]
  rw [hchix]
  have hsum : ∑ i ∈ Finset.Icc 1 (n - 1),
      dualUSeq q qb i p * (q p * dualTauSeq V' q qb (n - i) p) =
      q p * ∑ i ∈ Finset.Icc 1 (n - 1), dualUSeq q qb i p * dualTauSeq V' q qb (n - i) p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; field_simp [hq_ne]; ring

/-- Order-by-order combined quasi-conservation tower (`quasidual`) for all `n : ℕ`:
`∂ₜ(i q̄ u_{n+1} - i q ū_{n+1}) - ∂ₓ(2i(q̄ u_{n+2} - q ū_{n+2}) + u_{n+1} ∂ₓ q̄ + ū_{n+1} ∂ₓ q) =
χ_n + χ̄_n`. -/
theorem quasidual_anocons {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (n : ℕ) (p : ℝ × ℝ) :
    partialT (fun z ↦ I * qb z * uSeq q qb (n + 1) z - I * q z * dualUSeq q qb (n + 1) z) p -
      partialX (fun z ↦ 2 * I * (qb z * uSeq q qb (n + 2) z - q z * dualUSeq q qb (n + 2) z) +
        uSeq q qb (n + 1) z * partialX qb z + dualUSeq q qb (n + 1) z * partialX q z) p =
      chiSeq V' q qb n p + dualChiSeq V' q qb n p := by
  have h1 := anocons_succ hq hqb hV' hmakns n p
  have h2 := dual_anocons hq hqb hV' hmakns n p
  have dt1 := ((dt_at hqb p).const_mul I).fun_mul (dt_at (contDiff_uSeq hq hqb (n + 1)) p)
  have dt2 := ((dt_at hq p).const_mul I).fun_mul (dt_at (contDiff_dualUSeq hq hqb (n + 1)) p)
  have hdt2_neg : partialT (fun z ↦ -I * q z * dualUSeq q qb (n + 1) z) p =
      -partialT (fun z ↦ I * q z * dualUSeq q qb (n + 1) z) p := by
    rw [show (fun z ↦ -I * q z * dualUSeq q qb (n + 1) z) =
      fun z ↦ -(I * q z * dualUSeq q qb (n + 1) z) by ext z; ring, partialT_neg]
  have dx1 := (((dx_at hqb p).const_mul (2 * I)).fun_mul
    (dx_at (contDiff_uSeq hq hqb (n + 2)) p)).fun_add
    ((dx_at (contDiff_partialX_infty hqb) p).fun_mul (dx_at (contDiff_uSeq hq hqb (n + 1)) p))
  have dx2 := (((dx_at hq p).const_mul (-2 * I)).fun_mul
    (dx_at (contDiff_dualUSeq hq hqb (n + 2)) p)).fun_add
    ((dx_at (contDiff_partialX_infty hq) p).fun_mul (dx_at (contDiff_dualUSeq hq hqb (n + 1)) p))
  have hat1 : maknsAt q qb (n + 1) =
      fun z ↦ -(2 * I * qb z * uSeq q qb (n + 2) z + partialX qb z * uSeq q qb (n + 1) z) := by
    ext z; simp [maknsAt_apply]
  have hflux : (fun z ↦ 2 * I * (qb z * uSeq q qb (n + 2) z - q z * dualUSeq q qb (n + 2) z) +
      uSeq q qb (n + 1) z * partialX qb z + dualUSeq q qb (n + 1) z * partialX q z) =
      fun z ↦ (2 * I * qb z * uSeq q qb (n + 2) z + partialX qb z * uSeq q qb (n + 1) z) +
        (-2 * I * q z * dualUSeq q qb (n + 2) z + partialX q z * dualUSeq q qb (n + 1) z) := by
    ext z; ring
  rw [maknsAx_def, hat1, partialX_neg] at h1
  rw [hdt2_neg] at h2
  rw [partialT_sub dt1 dt2, hflux, partialX_add dx1 dx2]
  linear_combination h1 + h2

/-- Under `P̃(q) = q̄`, the charge density `i q̄ u_{n+1} - i q ū_{n+1}` of `quasidual_anocons` is
parity-even for all `n : ℕ` (and the summed density `i q̄ u_{n+1} + i q ū_{n+1}` is parity-odd). -/
theorem IsParityConjugatePair.isParityEven_quasidual_anocons_density
    {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (n : ℕ) :
    IsParityEven x₀ t₀ (fun z ↦ I * qb z * uSeq q qb (n + 1) z -
      I * q z * dualUSeq q qb (n + 1) z) ∧
      IsParityOdd x₀ t₀ (fun z ↦ I * qb z * uSeq q qb (n + 1) z +
        I * q z * dualUSeq q qb (n + 1) z) :=
  isParityEven_quasidual_density hp fun p ↦ (hp.uSeq_shiftedParity hq hqb (n + 1) p).1

/-! ### Appendix C (`app:uchid`): Closed-Form Dual Coefficients `ū₁`–`ū₆` and `χ̄₁`–`χ̄₅` -/

private lemma hd_x {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ (partialX^[k] f) (y, p.2)) ((partialX^[k + 1] f) p) p.1 := by
  rw [Function.iterate_succ_apply', partialX_apply]
  exact (dx_at (cdiff_x hf k) p).hasDerivAt

private lemma hd_pow {g : ℝ → ℂ} {x v : ℂ} {t : ℝ}
    (h : HasDerivAt g v t) (n : ℕ) (hx : g t = x) :
    HasDerivAt (fun y ↦ g y ^ n) ((n : ℂ) * x ^ (n - 1) * v) t := by
  simpa [hx, Pi.pow_def, mul_comm, mul_left_comm, mul_assoc] using h.pow n

/-- Explicit Appendix C formula (`app:uchid`) for `ū₁ = (1/2) i q̄`. -/
theorem dualUSeq_one_eq (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualUSeq q qb 1 p = (1 / 2 : ℂ) * I * qb p := dualUSeq_one q qb p

/-- Explicit Appendix C formula (`app:uchid`) for `ū₂ = (1/4) ∂ₓ q̄`. -/
theorem dualUSeq_two_eq (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualUSeq q qb 2 p = (1 / 4 : ℂ) * partialX qb p := by
  rw [dualUSeq_succ_succ q qb 0 p,
    show dualUSeq q qb 1 = fun z ↦ (1 / 2 : ℂ) * I * qb z from funext (dualUSeq_one q qb),
    partialX_const_mul]
  simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, mul_zero, zero_add]
  have hII : (I ^ 2 + 1 : ℂ) = 0 := by rw [Complex.I_sq]; ring
  linear_combination -(1 / 4 : ℂ) * partialX qb p * hII

/-- Explicit Appendix C formula (`app:uchid`) for `ū₃ = -(i/8) (q q̄² + ∂ₓ² q̄)`. -/
theorem dualUSeq_three_eq (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualUSeq q qb 3 p = -(1 / 8 : ℂ) * I * (q p * qb p ^ 2 + partialX^[2] qb p) := by
  rw [dualUSeq_succ_succ q qb 1 p,
    show dualUSeq q qb 2 = fun z ↦ (1 / 4 : ℂ) * partialX qb z from funext (dualUSeq_two_eq q qb),
    partialX_const_mul]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel, dualUSeq_one,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hII : (I ^ 2 + 1 : ℂ) = 0 := by rw [Complex.I_sq]; ring
  linear_combination (1 / 8 : ℂ) * I * q p * qb p ^ 2 * hII

/-- Explicit Appendix C formula (`app:uchid`) for `ū₄ = -(1/16) (4 q q̄ ∂ₓ q̄ + q̄² ∂ₓ q +
∂ₓ³ q̄)`. -/
theorem dualUSeq_four_eq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    dualUSeq q qb 4 p =
      -(1 / 16 : ℂ) * (4 * q p * qb p * partialX qb p + qb p ^ 2 * partialX q p +
        partialX^[3] qb p) := by
  have hdx3 := ((((hd_x hq 0 p).fun_mul (hd_pow (hd_x hqb 0 p) 2 rfl)).fun_add
    (hd_x hqb 2 p)).const_mul (-(1 / 8 : ℂ) * I)).deriv
  rw [dualUSeq_succ_succ q qb 2 p,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide),
    show 2 + 1 - 1 = 2 from rfl, show 2 + 1 - 2 = 1 from rfl,
    dualUSeq_one, dualUSeq_two_eq, funext (dualUSeq_three_eq q qb)]
  rw [show partialX (fun x ↦ -(1 / 8 : ℂ) * I * (q x * qb x ^ 2 + partialX^[2] qb x)) p = _ from
    (partialX_apply _ p).trans hdx3]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit Appendix C formula (`app:uchid`) for `ū₅`. -/
theorem dualUSeq_five_eq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    dualUSeq q qb 5 p = (1 / 32 : ℂ) * I *
      (2 * (qb p * q p) ^ 2 * qb p + 5 * q p * partialX qb p ^ 2 +
        6 * qb p * (partialX qb p * partialX q p + q p * partialX^[2] qb p) +
        qb p ^ 2 * partialX^[2] q p + partialX^[4] qb p) := by
  have hdx4 := ((((((hd_x hq 0 p).const_mul 4).fun_mul (hd_x hqb 0 p)).fun_mul
    (hd_x hqb 1 p)).fun_add ((hd_pow (hd_x hqb 0 p) 2 rfl).fun_mul (hd_x hq 1 p))).fun_add
    (hd_x hqb 3 p) |>.const_mul (-(1 / 16 : ℂ))).deriv
  rw [dualUSeq_succ_succ q qb 3 p, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    show 3 + 1 - 1 = 3 from rfl, show 3 + 1 - 2 = 2 from rfl, show 3 + 1 - 3 = 1 from rfl,
    dualUSeq_one, dualUSeq_two_eq, dualUSeq_three_eq, funext (dualUSeq_four_eq hq hqb)]
  rw [show partialX (fun x ↦ -(1 / 16 : ℂ) * (4 * q x * qb x * partialX qb x +
      qb x ^ 2 * partialX q x + partialX^[3] qb x)) p = _ from (partialX_apply _ p).trans hdx4]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta]
  have hII : (I ^ 2 + 1 : ℂ) = 0 := by rw [Complex.I_sq]; ring
  linear_combination -(1 / 16 : ℂ) * I * q p * qb p * (q p * qb p ^ 2 + partialX (partialX qb) p) *
    hII

/-- Explicit Appendix C formula (`app:uchid`) for `ū₆`. -/
theorem dualUSeq_six_eq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    dualUSeq q qb 6 p = (1 / 64 : ℂ) *
      (6 * qb p ^ 3 * q p * partialX q p + 11 * partialX q p * partialX qb p ^ 2 +
        18 * q p * partialX qb p * partialX^[2] qb p +
        4 * qb p * (3 * partialX^[2] qb p * partialX q p +
          2 * partialX qb p * partialX^[2] q p + 2 * q p * partialX^[3] qb p) +
        qb p ^ 2 * (16 * q p ^ 2 * partialX qb p + partialX^[3] q p) +
        partialX^[5] qb p) := by
  have hdx5 := (((((((hd_pow ((hd_x hqb 0 p).fun_mul (hd_x hq 0 p)) 2 rfl).const_mul 2).fun_mul
    (hd_x hqb 0 p)).fun_add (((hd_x hq 0 p).const_mul 5).fun_mul
      (hd_pow (hd_x hqb 1 p) 2 rfl))).fun_add
    (((hd_x hqb 0 p).const_mul 6).fun_mul
      (((hd_x hqb 1 p).fun_mul (hd_x hq 1 p)).fun_add
        ((hd_x hq 0 p).fun_mul (hd_x hqb 2 p))))).fun_add
    ((hd_pow (hd_x hqb 0 p) 2 rfl).fun_mul (hd_x hq 2 p))).fun_add
    (hd_x hqb 4 p) |>.const_mul ((1 / 32 : ℂ) * I)).deriv
  rw [dualUSeq_succ_succ q qb 4 p, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
    show 4 + 1 - 1 = 4 from rfl, show 4 + 1 - 2 = 3 from rfl,
    show 4 + 1 - 3 = 2 from rfl, show 4 + 1 - 4 = 1 from rfl,
    dualUSeq_one, dualUSeq_two_eq, dualUSeq_three_eq, dualUSeq_four_eq hq hqb,
    funext (dualUSeq_five_eq hq hqb)]
  rw [show partialX (fun x ↦ (1 / 32 : ℂ) * I * (2 * (qb x * q x) ^ 2 * qb x +
      5 * q x * partialX qb x ^ 2 +
      6 * qb x * (partialX qb x * partialX q x + q x * partialX^[2] qb x) +
      qb x ^ 2 * partialX^[2] q x + partialX^[4] qb x)) p = _ from (partialX_apply _ p).trans hdx5]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit Appendix C formula (`chisd`) for `χ̄₁ = -(1/2) q̄ q X`. -/
theorem dualChiSeq_one_eq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    dualChiSeq V' q qb 1 p = -(1 / 2 : ℂ) * qb p * q p * deformationAnomalyX V' q qb p := by
  rw [dualChiSeq_apply, dualTauSeq_one]; ring

private lemma dualTauSeq_two_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    dualTauSeq V' q qb 2 p = (1 / 4 : ℂ) * I *
      (2 * partialX qb p * deformationAnomalyX V' q qb p +
        qb p * partialX (deformationAnomalyX V' q qb) p) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  rw [dualTauSeq_succ V' q qb 1 p, dualUSeq_two_eq,
    funext (dualTauSeq_one V' q qb), partialX_mul ((dx_at hqb p).const_mul _) (dx_at hX p),
    partialX_const_mul]
  simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, mul_zero,
    add_zero]
  ring

/-- Explicit Appendix C formula (`chisd`) for `χ̄₂ = (i/4) (2 q ∂ₓ q̄ X + q̄ q ∂ₓ X)`. -/
theorem dualChiSeq_two_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    dualChiSeq V' q qb 2 p = (1 / 4 : ℂ) * I *
      (2 * q p * partialX qb p * deformationAnomalyX V' q qb p +
        qb p * q p * partialX (deformationAnomalyX V' q qb) p) := by
  rw [dualChiSeq_apply, dualTauSeq_two_eq hq hqb hV']; ring

private lemma dualTauSeq_three_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    dualTauSeq V' q qb 3 p = (1 / 8 : ℂ) *
      (3 * partialX qb p * partialX (deformationAnomalyX V' q qb) p +
        3 * deformationAnomalyX V' q qb p * (q p * qb p ^ 2 + partialX^[2] qb p) +
        qb p * partialX^[2] (deformationAnomalyX V' q qb) p) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hdx := (((((hd_x hqb 1 p).const_mul 2).fun_mul (hd_x hX 0 p)).fun_add
    ((hd_x hqb 0 p).fun_mul (hd_x hX 1 p))).const_mul ((1 / 4 : ℂ) * I)).deriv
  rw [dualTauSeq_succ V' q qb 2 p, dualUSeq_three_eq, funext (dualTauSeq_two_eq hq hqb hV')]
  rw [show partialX (fun x ↦ (1 / 4 : ℂ) * I * (2 * partialX qb x * deformationAnomalyX V' q qb x +
      qb x * partialX (deformationAnomalyX V' q qb) x)) p = _ from (partialX_apply _ p).trans hdx]
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, dualUSeq_one, dualTauSeq_one,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, Prod.mk.eta]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit Appendix C formula (`chisd`) for `χ̄₃`. -/
theorem dualChiSeq_three_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    dualChiSeq V' q qb 3 p = (1 / 8 : ℂ) *
      (3 * q p * partialX qb p * partialX (deformationAnomalyX V' q qb) p +
        3 * q p * deformationAnomalyX V' q qb p * (q p * qb p ^ 2 + partialX^[2] qb p) +
        qb p * q p * partialX^[2] (deformationAnomalyX V' q qb) p) := by
  rw [dualChiSeq_apply, dualTauSeq_three_eq hq hqb hV']; ring

private lemma dualTauSeq_four_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    dualTauSeq V' q qb 4 p = -(I / 16 : ℂ) *
      (qb p ^ 2 * (5 * q p * partialX (deformationAnomalyX V' q qb) p +
          4 * deformationAnomalyX V' q qb p * partialX q p) +
        6 * partialX^[2] qb p * partialX (deformationAnomalyX V' q qb) p +
        4 * partialX qb p * partialX^[2] (deformationAnomalyX V' q qb) p +
        4 * deformationAnomalyX V' q qb p * partialX^[3] qb p +
        qb p * (16 * deformationAnomalyX V' q qb p * q p * partialX qb p +
          partialX^[3] (deformationAnomalyX V' q qb) p)) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hdx := ((((((hd_x hqb 1 p).const_mul 3).fun_mul (hd_x hX 1 p)).fun_add
    (((hd_x hX 0 p).const_mul 3).fun_mul
      (((hd_x hq 0 p).fun_mul (hd_pow (hd_x hqb 0 p) 2 rfl)).fun_add (hd_x hqb 2 p)))).fun_add
    ((hd_x hqb 0 p).fun_mul (hd_x hX 2 p))).const_mul (1 / 8 : ℂ)).deriv
  rw [dualTauSeq_succ V' q qb 3 p, dualUSeq_four_eq hq hqb,
    funext (dualTauSeq_three_eq hq hqb hV'),
    show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide),
    show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    dualUSeq_one, dualUSeq_two_eq, dualTauSeq_two_eq hq hqb hV', dualTauSeq_one]
  rw [show partialX (fun x ↦ (1 / 8 : ℂ) * (3 * partialX qb x *
      partialX (deformationAnomalyX V' q qb) x +
      3 * deformationAnomalyX V' q qb x * (q x * qb x ^ 2 + partialX^[2] qb x) +
      qb x * partialX^[2] (deformationAnomalyX V' q qb) x)) p = _ from
      (partialX_apply _ p).trans hdx]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta]
  have hII : (I ^ 2 + 1 : ℂ) = 0 := by rw [Complex.I_sq]; ring
  linear_combination ((1 / 4 : ℂ) * I * q p * qb p * partialX qb p *
      deformationAnomalyX V' q qb p +
    (1 / 8 : ℂ) * I * q p * qb p ^ 2 * partialX (deformationAnomalyX V' q qb) p) * hII

/-- Explicit Appendix C formula (`chisd`) for `χ̄₄`. -/
theorem dualChiSeq_four_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    dualChiSeq V' q qb 4 p = -(I / 16 : ℂ) *
      (q p * qb p ^ 2 * (5 * q p * partialX (deformationAnomalyX V' q qb) p +
          4 * deformationAnomalyX V' q qb p * partialX q p) +
        6 * q p * partialX^[2] qb p * partialX (deformationAnomalyX V' q qb) p +
        4 * q p * partialX qb p * partialX^[2] (deformationAnomalyX V' q qb) p +
        4 * q p * deformationAnomalyX V' q qb p * partialX^[3] qb p +
        qb p * q p * (16 * deformationAnomalyX V' q qb p * q p * partialX qb p +
          partialX^[3] (deformationAnomalyX V' q qb) p)) := by
  rw [dualChiSeq_apply, dualTauSeq_four_eq hq hqb hV']; ring

/-- Explicit Appendix C formula (`chisd`) for `χ̄₅`. -/
theorem dualChiSeq_five_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (p : ℝ × ℝ) :
    let X := deformationAnomalyX V' q qb
    dualChiSeq V' q qb 5 p = -(1 / 32 : ℂ) * q p *
      (10 * qb p ^ 3 * q p ^ 2 * X p +
        qb p ^ 2 * (9 * partialX X p * partialX q p + 7 * q p * partialX^[2] X p +
          5 * X p * partialX^[2] q p) +
        5 * (2 * partialX^[2] qb p * partialX^[2] X p +
          2 * partialX^[3] qb p * partialX X p + partialX^[3] X p * partialX qb p +
          X p * (5 * q p * partialX qb p ^ 2 + partialX^[4] qb p)) +
        qb p * (2 * partialX qb p * (17 * q p * partialX X p + 15 * X p * partialX q p) +
          30 * X p * q p * partialX^[2] qb p + partialX^[4] X p)) := by
  intro X
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  have hdx := (((((((hd_pow (hd_x hqb 0 p) 2 rfl).fun_mul
    ((((hd_x hq 0 p).const_mul 5).fun_mul (hd_x hX 1 p)).fun_add
      (((hd_x hX 0 p).const_mul 4).fun_mul (hd_x hq 1 p)))).fun_add
    (((hd_x hqb 2 p).const_mul 6).fun_mul (hd_x hX 1 p))).fun_add
    (((hd_x hqb 1 p).const_mul 4).fun_mul (hd_x hX 2 p))).fun_add
    (((hd_x hX 0 p).const_mul 4).fun_mul (hd_x hqb 3 p))).fun_add
    ((hd_x hqb 0 p).fun_mul
      (((((hd_x hX 0 p).const_mul 16).fun_mul (hd_x hq 0 p)).fun_mul (hd_x hqb 1 p)).fun_add
        (hd_x hX 3 p)))).const_mul (-(I / 16 : ℂ))).deriv
  rw [dualChiSeq_apply, dualTauSeq_succ V' q qb 4 p,
    dualUSeq_five_eq hq hqb, funext (dualTauSeq_four_eq hq hqb hV'),
    show Finset.Icc 1 (4 - 1) = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl,
    dualUSeq_one, dualUSeq_two_eq, dualUSeq_three_eq,
    dualTauSeq_three_eq hq hqb hV', dualTauSeq_two_eq hq hqb hV', dualTauSeq_one]
  rw [show partialX (fun x ↦ -(I / 16 : ℂ) *
      (qb x ^ 2 * (5 * q x * partialX (deformationAnomalyX V' q qb) x +
          4 * deformationAnomalyX V' q qb x * partialX q x) +
        6 * partialX^[2] qb x * partialX (deformationAnomalyX V' q qb) x +
        4 * partialX qb x * partialX^[2] (deformationAnomalyX V' q qb) x +
        4 * deformationAnomalyX V' q qb x * partialX^[3] qb x +
        qb x * (16 * deformationAnomalyX V' q qb x * q x * partialX qb x +
          partialX^[3] (deformationAnomalyX V' q qb) x))) p = _ from
      (partialX_apply _ p).trans hdx]
  simp only [X, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Prod.mk.eta]
  ring_nf; simp only [Complex.I_sq]; ring

end Papers.arxiv_2203_14745

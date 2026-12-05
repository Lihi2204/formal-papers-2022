module

public import Papers.arxiv_2207_05274.DiskAutomorphismRep

import Mathlib.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Multiplier Bounds for Unit Disc Automorphisms (`arXiv:2207.05274v2`, Section 2)

This module establishes multiplier constraints for biholomorphic automorphisms
`φ : TauCeti.unitDiscAut` of the open unit disc $\mathbb{D}$ acting on `OnePoint ℂ`
($\widehat{\mathbb{C}} = \mathbb{C} \cup \{\infty\}$):

* any automorphism admitting a multiplier `lam` with `‖lam‖ < 1` (and hence any `‖lam‖ ≠ 1`) fixes
  no point in `Complex.UnitDisc`;
* any automorphism fixing two distinct points `w₀ ≠ w₁` on the unit circle `‖w₀‖ = ‖w₁‖ = 1` admits
  a strictly positive real multiplier `lam > 0`.

## Main declarations

* `Papers.arxiv_2207_05274.no_disc_fixedPt_of_norm_multiplier_lt_one`:
  absence of interior fixed points in `Complex.UnitDisc` when `‖lam‖ < 1`.
* `Papers.arxiv_2207_05274.no_disc_fixedPt_of_norm_multiplier_ne_one`:
  absence of interior fixed points in `Complex.UnitDisc` when `‖lam‖ ≠ 1`.
* `Papers.arxiv_2207_05274.two_boundary_fixedPts_implies_positive_multiplier`:
  existence of a strictly positive real multiplier `lam > 0` when two distinct boundary points on
  the unit circle are fixed.

## Source correspondence

In `main.tex` (Section 2):
* Multiplier constraints and boundary fixed-point lemmas used in Proposition 2.4.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2207_05274

section MultiplierBounds

private lemma conj_mul_self_one {z : ℂ} (hz : ‖z‖ = 1) : starRingEnd ℂ z * z = 1 := by
  rw [mul_comm, Complex.mul_conj', hz]
  norm_cast

/-- If `φ : TauCeti.unitDiscAut` has a multiplier `lam` satisfying `‖lam‖ < 1`, then `φ` fixes no
point in `Complex.UnitDisc`. -/
lemma no_disc_fixedPt_of_norm_multiplier_lt_one {φ : TauCeti.unitDiscAut} {lam : ℂ}
    (hmult : HasLFTMultiplier (unitDiscAutMatrix φ) lam) (hlt : ‖lam‖ < 1) :
    ∀ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a ≠ a := by
  intro a hfix
  have hlam_ne : lam ≠ 0 := hasLFTMultiplier_ne_zero hmult
  rcases (hasLFTMultiplier_def _ _).mp hmult with ⟨z₀, z₁, S, hne, hz₀, hz₁, hSz₀, hSz₁, hconj⟩
  have hlam_ne1 : lam ≠ 1 := by
    intro h1; rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  let M := unitDiscAutMatrix φ
  have ha_fixed : M • ((a : ℂ) : OnePoint ℂ) = (a : ℂ) := by
    dsimp only [M]
    rw [smul_coe_unitDiscAutMatrix φ (le_of_lt a.norm_lt_one),
      TauCeti.unitDiscAut.unitDiscAutFormula_eqOn_unitDisc, hfix]
  have hrho_fixed : M • (OnePoint.unitCircleInversion (a : ℂ)) =
      OnePoint.unitCircleInversion (a : ℂ) := by
    dsimp only [M]
    rw [unitDiscAutMatrix_smul_unitCircleInversion, ha_fixed]
  have ha_ne_rho : ((a : ℂ) : OnePoint ℂ) ≠ OnePoint.unitCircleInversion (a : ℂ) := by
    intro heq
    obtain ⟨w, hw, ha_eq⟩ := (OnePoint.unitCircleInversion_eq_self_iff (a : ℂ)).mp heq.symm
    have hwa : (a : ℂ) = w := OnePoint.coe_eq_coe.mp ha_eq.symm
    have ha1 := a.norm_lt_one
    rw [hwa, hw] at ha1
    exact lt_irrefl 1 ha1
  let b : Complex.UnitDisc := if (a : ℂ) = 0 then ⟨1 / 2, by norm_num⟩ else 0
  have hba : (b : ℂ) ≠ (a : ℂ) := by
    dsimp only [b]
    by_cases ha0 : (a : ℂ) = 0
    · simp only [ha0, ↓reduceIte]
      change (1 / 2 : ℂ) ≠ 0
      norm_num
    · simp only [ha0, ↓reduceIte, Complex.UnitDisc.coe_zero]
      exact Ne.symm ha0
  have hb_ne_rho : ((b : ℂ) : OnePoint ℂ) ≠ OnePoint.unitCircleInversion (a : ℂ) := by
    intro heq
    rcases (unitCircleInversion_mem_ball_iff (a : ℂ)).mp ⟨(a : ℂ), a.norm_lt_one, rfl⟩ with
      hinf | ⟨w, hw, hw_eq⟩
    · exact OnePoint.coe_ne_infty _ (heq.trans hinf)
    · have hbw : (b : ℂ) = w := OnePoint.coe_eq_coe.mp (heq.trans hw_eq)
      have hb1 := b.norm_lt_one
      rw [hbw] at hb1
      linarith
  have hall_fix : ∀ x : OnePoint ℂ, M • x = x → x = z₀ ∨ x = z₁ := by
    intro x hx
    by_cases hxz₁ : x = z₁
    · exact Or.inr hxz₁
    · left
      have hSx : S • x ≠ OnePoint.infty := by
        intro hinf; exact hxz₁ ((Homeomorph.smul S).injective (hinf.trans hSz₁.symm))
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hSx
      have hw0 : w = 0 := by
        have hc : (S * M * S⁻¹) • (S • x) = S • (M • x) := by
          simp only [mul_smul, inv_smul_smul]
        rw [hx, ← hw, hconj w, OnePoint.coe_eq_coe] at hc
        have h0 : (lam - 1) * w = 0 := by linear_combination hc
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hlam_ne1)
      subst hw0
      exact (Homeomorph.smul S).injective (hw.symm.trans hSz₀.symm)
  have hb_ne_z₀ : ((b : ℂ) : OnePoint ℂ) ≠ z₀ := by
    intro hbz₀
    rcases hall_fix _ ha_fixed with ha0 | ha1
    · exact hba (OnePoint.coe_eq_coe.mp (hbz₀.trans ha0.symm))
    · rcases hall_fix _ hrho_fixed with hr0 | hr1
      · exact hb_ne_rho (hbz₀.trans hr0.symm)
      · exact ha_ne_rho (ha1.trans hr1.symm)
  have hb_ne_z₁ : ((b : ℂ) : OnePoint ℂ) ≠ z₁ := by
    intro hbz₁
    rcases hall_fix _ ha_fixed with ha0 | ha1
    · rcases hall_fix _ hrho_fixed with hr0 | hr1
      · exact ha_ne_rho (ha0.trans hr0.symm)
      · exact hb_ne_rho (hbz₁.trans hr1.symm)
    · exact hba (OnePoint.coe_eq_coe.mp (hbz₁.trans ha1.symm))
  have hSb_ne_inf : S • ((b : ℂ) : OnePoint ℂ) ≠ OnePoint.infty := by
    intro hinf
    exact hb_ne_z₁ ((Homeomorph.smul S).injective (hinf.trans hSz₁.symm))
  obtain ⟨w₀, hw₀⟩ := OnePoint.ne_infty_iff_exists.mp hSb_ne_inf
  have hM'_pow : ∀ n : ℕ,
      (fun y : OnePoint ℂ ↦ (S * M * S⁻¹) • y)^[n] (w₀ : OnePoint ℂ) = ↑(lam ^ n * w₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hconj, OnePoint.coe_eq_coe]
        ring
  have horbit_b :
      Tendsto (fun n : ℕ ↦ (fun y : OnePoint ℂ ↦ M • y)^[n] ((b : ℂ) : OnePoint ℂ))
        atTop (𝓝 z₀) := by
    have hconj_iter : ∀ n : ℕ,
        (fun y : OnePoint ℂ ↦ M • y)^[n] ((b : ℂ) : OnePoint ℂ) = S⁻¹ • ↑(lam ^ n * w₀) := by
      intro n
      have hpow : M ^ n = S⁻¹ * (S * M * S⁻¹) ^ n * S := by rw [conj_pow]; group
      calc (fun y : OnePoint ℂ ↦ M • y)^[n] ((b : ℂ) : OnePoint ℂ)
          = (M ^ n) • ((b : ℂ) : OnePoint ℂ) := (pow_smul_onePoint M n _).symm
        _ = (S⁻¹ * (S * M * S⁻¹) ^ n * S) • ((b : ℂ) : OnePoint ℂ) := by rw [hpow]
        _ = S⁻¹ • (((S * M * S⁻¹) ^ n) • (S • ((b : ℂ) : OnePoint ℂ))) := by
              rw [mul_smul, mul_smul]
        _ = S⁻¹ • ((fun y : OnePoint ℂ ↦ (S * M * S⁻¹) • y)^[n] (w₀ : OnePoint ℂ)) := by
              rw [pow_smul_onePoint, ← hw₀]
        _ = S⁻¹ • ↑(lam ^ n * w₀) := by rw [hM'_pow]
    have hlim0 : Tendsto (fun n : ℕ ↦ lam ^ n * w₀) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      by_cases hw0 : w₀ = 0
      · subst hw0; simp [hε]
      · have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw0
        have hinv_gt : 1 < ‖lam⁻¹‖ := by
          rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hlam_ne)).mpr hlt
        obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖w₀‖ / ε) hinv_gt
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [dist_zero_right, norm_mul, norm_pow]
        have hpow_le : ‖lam⁻¹‖ ^ N ≤ ‖lam⁻¹‖ ^ n := pow_le_pow_right₀ hinv_gt.le hn
        have hlt_n : ‖w₀‖ / ε < ‖lam⁻¹‖ ^ n := lt_of_lt_of_le hN hpow_le
        have hlt_mul : ‖w₀‖ < ‖lam⁻¹‖ ^ n * ε := (div_lt_iff₀ hε).mp hlt_n
        have hinv_pow : ‖lam‖ ^ n * ‖lam⁻¹‖ ^ n = 1 := by
          rw [norm_inv, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hlam_ne), one_pow]
        have hlam_pos : 0 < ‖lam‖ ^ n := pow_pos (norm_pos_iff.mpr hlam_ne) n
        calc ‖lam‖ ^ n * ‖w₀‖
            < ‖lam‖ ^ n * (‖lam⁻¹‖ ^ n * ε) := mul_lt_mul_of_pos_left hlt_mul hlam_pos
          _ = (‖lam‖ ^ n * ‖lam⁻¹‖ ^ n) * ε := by ring
          _ = ε := by rw [hinv_pow, one_mul]
    have hSinv0 : S⁻¹ • ((0 : ℂ) : OnePoint ℂ) = z₀ := by
      rw [← hSz₀, inv_smul_smul]
    have hcomp :=
      ((continuous_const_smul S⁻¹ : Continuous fun y : OnePoint ℂ ↦ S⁻¹ • y).tendsto
        ((0 : ℂ) : OnePoint ℂ)).comp ((OnePoint.continuous_coe.tendsto 0).comp hlim0)
    rw [hSinv0] at hcomp
    simp_rw [hconj_iter]
    exact hcomp
  have horbit_disc : ∀ n : ℕ,
      (fun y : OnePoint ℂ ↦ M • y)^[n] ((b : ℂ) : OnePoint ℂ) =
        ↑(((φ ^ n : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) b : ℂ) := by
    intro n
    dsimp only [M]
    rw [← smul_unitDiscAutMatrix_pow,
      smul_coe_unitDiscAutMatrix (φ ^ n) (le_of_lt b.norm_lt_one),
      TauCeti.unitDiscAut.unitDiscAutFormula_eqOn_unitDisc]
  rcases hall_fix _ ha_fixed with ha0 | ha1
  · rw [← ha0] at horbit_b
    have hlim_a : Tendsto (fun n : ℕ ↦ (((φ ^ n : TauCeti.unitDiscAut) :
        Equiv.Perm Complex.UnitDisc) b : ℂ)) atTop (𝓝 (a : ℂ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hopen : IsOpen (OnePoint.some '' Metric.ball (a : ℂ) ε) :=
        OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball
      have hmem0 : ((a : ℂ) : OnePoint ℂ) ∈ OnePoint.some '' Metric.ball (a : ℂ) ε :=
        ⟨a, Metric.mem_ball_self hε, rfl⟩
      filter_upwards [horbit_b.eventually (hopen.mem_nhds hmem0)] with n hn
      rw [horbit_disc] at hn
      rcases hn with ⟨w, hw, hweq⟩
      rwa [OnePoint.coe_eq_coe.mp hweq] at hw
    have hfix_pow :
        ∀ n : ℕ, ((φ ^ n : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) a = a := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ']
          exact (congrArg (φ : Equiv.Perm Complex.UnitDisc) ih).trans hfix
    have hph : ∀ n : ℕ, TauCeti.pseudoHyperbolicExpr
        ((((φ ^ n : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) b : ℂ)) (a : ℂ) =
        TauCeti.pseudoHyperbolicExpr (b : ℂ) (a : ℂ) := by
      intro n
      obtain ⟨un, an, hφn, _⟩ := unitDiscAutMatrix_eq (φ ^ n)
      have h1 := TauCeti.pseudoHyperbolicExpr_unitDiscStandardAutomorphismEquiv un an b a
      rw [← hφn, hfix_pow n] at h1
      exact h1
    have hph_pos : 0 < TauCeti.pseudoHyperbolicExpr (b : ℂ) (a : ℂ) := by
      rw [TauCeti.pseudoHyperbolicExpr_def, norm_div]
      apply div_pos
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr hba)
      · have hden1 : 1 - starRingEnd ℂ (a : ℂ) * (b : ℂ) ≠ 0 := by
          intro h0
          have heq : 1 = starRingEnd ℂ (a : ℂ) * (b : ℂ) := sub_eq_zero.mp h0
          have hn : (1 : ℝ) = ‖starRingEnd ℂ (a : ℂ) * (b : ℂ)‖ := by
            simpa using congrArg norm heq
          rw [norm_mul, Complex.norm_conj] at hn
          have : ‖(a : ℂ)‖ * ‖(b : ℂ)‖ < 1 * 1 :=
            mul_lt_mul'' a.norm_lt_one b.norm_lt_one (norm_nonneg _) (norm_nonneg _)
          linarith
        exact norm_pos_iff.mpr hden1
    have hph_tend : Tendsto (fun n : ℕ ↦ TauCeti.pseudoHyperbolicExpr
        ((((φ ^ n : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) b : ℂ)) (a : ℂ))
        atTop (𝓝 0) := by
      simp_rw [TauCeti.pseudoHyperbolicExpr_def]
      have hnum : Tendsto (fun n : ℕ ↦ (((φ ^ n : TauCeti.unitDiscAut) :
          Equiv.Perm Complex.UnitDisc) b : ℂ) - (a : ℂ)) atTop (𝓝 ((a : ℂ) - (a : ℂ))) :=
        hlim_a.sub tendsto_const_nhds
      rw [sub_self] at hnum
      have hden : Tendsto (fun n : ℕ ↦ 1 - starRingEnd ℂ (a : ℂ) *
          (((φ ^ n : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) b : ℂ))
          atTop (𝓝 (1 - starRingEnd ℂ (a : ℂ) * (a : ℂ))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim_a)
      have hden_ne : 1 - starRingEnd ℂ (a : ℂ) * (a : ℂ) ≠ 0 := by
        intro h0
        have heq : 1 = starRingEnd ℂ (a : ℂ) * (a : ℂ) := sub_eq_zero.mp h0
        have hn : (1 : ℝ) = ‖starRingEnd ℂ (a : ℂ) * (a : ℂ)‖ := by
          simpa using congrArg norm heq
        rw [norm_mul, Complex.norm_conj] at hn
        have : ‖(a : ℂ)‖ * ‖(a : ℂ)‖ < 1 * 1 :=
          mul_lt_mul'' a.norm_lt_one a.norm_lt_one (norm_nonneg _) (norm_nonneg _)
        linarith
      have hdiv : Tendsto (fun n : ℕ ↦ ((((φ ^ n : TauCeti.unitDiscAut) :
          Equiv.Perm Complex.UnitDisc) b : ℂ) - (a : ℂ)) /
          (1 - starRingEnd ℂ (a : ℂ) * (((φ ^ n : TauCeti.unitDiscAut) :
          Equiv.Perm Complex.UnitDisc) b : ℂ))) atTop
          (𝓝 (0 / (1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)))) :=
        hnum.div hden hden_ne
      rw [zero_div] at hdiv
      simpa using hdiv.norm
    simp_rw [hph] at hph_tend
    exact hph_pos.ne' (tendsto_const_nhds_iff.mp hph_tend)
  · rcases hall_fix _ hrho_fixed with hr0 | hr1
    · rw [← hr0] at horbit_b
      have hclosed : IsClosed (OnePoint.some '' Metric.closedBall (0 : ℂ) 1) :=
        ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
      have hmem_all : ∀ n : ℕ,
          (fun y : OnePoint ℂ ↦ M • y)^[n] ((b : ℂ) : OnePoint ℂ) ∈
            OnePoint.some '' Metric.closedBall (0 : ℂ) 1 := by
        intro n
        rw [horbit_disc]
        refine ⟨_, Metric.mem_closedBall.mpr ?_, rfl⟩
        rw [dist_zero_right]
        exact le_of_lt (((φ ^ n : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) b).norm_lt_one
      have hlim_mem : OnePoint.unitCircleInversion (a : ℂ) ∈
          OnePoint.some '' Metric.closedBall (0 : ℂ) 1 :=
        hclosed.mem_of_tendsto horbit_b (Filter.Eventually.of_forall hmem_all)
      rcases hlim_mem with ⟨w, hw, hweq⟩
      rcases (unitCircleInversion_mem_ball_iff (a : ℂ)).mp ⟨(a : ℂ), a.norm_lt_one, rfl⟩ with
        hinf | ⟨w', hw', hweq'⟩
      · exact OnePoint.coe_ne_infty _ (hweq.trans hinf)
      · have hww' : w = w' := OnePoint.coe_eq_coe.mp (hweq.trans hweq')
        rw [hww', Metric.mem_closedBall, dist_zero_right] at hw
        linarith
    · exact ha_ne_rho (ha1.trans hr1.symm)

/-- If `φ : TauCeti.unitDiscAut` has a multiplier `lam` satisfying `‖lam‖ ≠ 1`, then `φ` fixes no
point in `Complex.UnitDisc`. -/
lemma no_disc_fixedPt_of_norm_multiplier_ne_one {φ : TauCeti.unitDiscAut} {lam : ℂ}
    (hmult : HasLFTMultiplier (unitDiscAutMatrix φ) lam) (hnorm : ‖lam‖ ≠ 1) :
    ∀ a : Complex.UnitDisc, (φ : Equiv.Perm Complex.UnitDisc) a ≠ a := by
  rcases lt_or_gt_of_ne hnorm with hlt | hgt
  · exact no_disc_fixedPt_of_norm_multiplier_lt_one hmult hlt
  · refine no_disc_fixedPt_of_norm_multiplier_lt_one (hasLFTMultiplier_inv hmult) ?_
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt

/-- If `φ : TauCeti.unitDiscAut` fixes two distinct points `w₀ ≠ w₁` on the unit circle
`‖w₀‖ = ‖w₁‖ = 1`, then `φ` has a strictly positive real multiplier `λ > 0`. -/
lemma two_boundary_fixedPts_implies_positive_multiplier {φ : TauCeti.unitDiscAut}
    {w₀ w₁ : ℂ} (hw₀_norm : ‖w₀‖ = 1) (hw₁_norm : ‖w₁‖ = 1) (hw_ne : w₀ ≠ w₁)
    (hfix₀ : (unitDiscAutMatrix φ) • (w₀ : OnePoint ℂ) = (w₀ : ℂ))
    (hfix₁ : (unitDiscAutMatrix φ) • (w₁ : OnePoint ℂ) = (w₁ : ℂ)) :
    ∃ lam : ℂ, HasLFTMultiplier (unitDiscAutMatrix φ) lam ∧ 0 < lam.re ∧ lam.im = 0 := by
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hw₁_ne : w₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let ω : ℂ := w₁ / w₀
  have hω_ne : ω ≠ 0 := div_ne_zero hw₁_ne hw₀_ne
  have hω_ne1 : ω ≠ 1 := by
    intro h1; exact hw_ne ((div_eq_one_iff_eq hw₀_ne).mp h1).symm
  let α : ℂ := Complex.exp (Complex.log ω / 2)
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  have hα_sq : α ^ 2 = ω := by
    dsimp only [α]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hω_ne]
  have hα_norm : ‖α‖ = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by
      rw [← norm_pow, hα_sq]
      dsimp only [ω]
      rw [norm_div, hw₁_norm, hw₀_norm, div_one]
    nlinarith [norm_nonneg α]
  have hα_sq_ne1 : α ^ 2 ≠ 1 := hα_sq ▸ hω_ne1
  have hα_inv_ne_α : α⁻¹ ≠ α := by
    intro h
    apply hα_sq_ne1
    calc α ^ 2 = α * α := sq α
      _ = α * α⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ hα_ne
  have hα_conj : starRingEnd ℂ α = α⁻¹ := by
    have hmul : starRingEnd ℂ α * α = 1 := conj_mul_self_one hα_norm
    calc starRingEnd ℂ α = starRingEnd ℂ α * (α * α⁻¹) := by rw [mul_inv_cancel₀ hα_ne, mul_one]
      _ = (starRingEnd ℂ α * α) * α⁻¹ := by ring
      _ = α⁻¹ := by rw [hmul, one_mul]
  have hα_inv_im_ne : (α⁻¹).im ≠ 0 := by
    intro him
    have heq : starRingEnd ℂ α⁻¹ = α⁻¹ := by
      apply Complex.ext
      · rfl
      · simp only [Complex.conj_im, him, neg_zero]
    rw [map_inv₀, hα_conj, inv_inv] at heq
    exact hα_inv_ne_α heq.symm
  let S := Matrix.GeneralLinearGroup.mkOfDetNeZero !![α, -α * w₀; 1, -w₁] (by
    rw [Matrix.det_fin_two_of]
    have heq : α * (-w₁) - (-α * w₀) * 1 = α * (w₀ - w₁) := by ring
    rw [heq]
    exact mul_ne_zero hα_ne (sub_ne_zero.mpr hw_ne))
  have hS_mat : (S : Matrix (Fin 2) (Fin 2) ℂ) = !![α, -α * w₀; 1, -w₁] := rfl
  have hS_coe : ∀ z : ℂ, z ≠ w₁ →
      S • (z : OnePoint ℂ) = ↑(α * (z - w₀) / (z - w₁)) := by
    intro z hz
    have hden : (1 : ℂ) * z + (-w₁) ≠ 0 := by
      rw [one_mul, ← sub_eq_add_neg]; exact sub_ne_zero.mpr hz
    simp only [OnePoint.smul_some_eq_ite, hS_mat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hden, ↓reduceIte,
      OnePoint.coe_eq_coe]
    congr 1 <;> ring
  have hSw₀ : S • (w₀ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hS_coe w₀ hw_ne]; simp
  have hSw₁ : S • (w₁ : OnePoint ℂ) = OnePoint.infty := by
    simp [OnePoint.smul_some_eq_ite, hS_mat]
  let M := unitDiscAutMatrix φ
  let M' := S * M * S⁻¹
  have hM'_0 : M' • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    have h : M' • (S • (w₀ : OnePoint ℂ)) = S • (M • (w₀ : OnePoint ℂ)) := by
      dsimp only [M']; simp only [mul_smul, inv_smul_smul]
    have hM0 : M • (w₀ : OnePoint ℂ) = (w₀ : ℂ) := hfix₀
    rw [hSw₀, hM0, hSw₀] at h
    exact h
  have hM'_inf : M' • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
    have h : M' • (S • (w₁ : OnePoint ℂ)) = S • (M • (w₁ : OnePoint ℂ)) := by
      dsimp only [M']; simp only [mul_smul, inv_smul_smul]
    have hM1 : M • (w₁ : OnePoint ℂ) = (w₁ : ℂ) := hfix₁
    rw [hSw₁, hM1, hSw₁] at h
    exact h
  have hM'_c : (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.mp hM'_inf
  have hM'_d : (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    intro hd; exact det_fin_two_ne_zero M' (by simp [hM'_c, hd])
  have hM'_b : (M' : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    simp only [OnePoint.smul_some_eq_ite, hM'_c, mul_zero, zero_add, hM'_d, ↓reduceIte,
      OnePoint.coe_eq_coe, div_eq_zero_iff, or_false] at hM'_0
    exact hM'_0
  let lam : ℂ :=
    (M' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hconj : ∀ z : ℂ, M' • (z : OnePoint ℂ) = ↑(lam * z) := by
    intro z
    simp only [OnePoint.smul_some_eq_ite, hM'_c, zero_mul, zero_add, hM'_d, ↓reduceIte,
      hM'_b, add_zero, OnePoint.coe_eq_coe, lam]
    ring
  have hmult : HasLFTMultiplier M lam := (hasLFTMultiplier_def M lam).mpr
    ⟨(w₀ : OnePoint ℂ), (w₁ : OnePoint ℂ), S, by simp [hw_ne], hfix₀, hfix₁, hSw₀, hSw₁, hconj⟩
  have hw₀_conj : starRingEnd ℂ w₀ = w₀⁻¹ := by
    have hmul : starRingEnd ℂ w₀ * w₀ = 1 := conj_mul_self_one hw₀_norm
    calc starRingEnd ℂ w₀
        = starRingEnd ℂ w₀ * (w₀ * w₀⁻¹) := by rw [mul_inv_cancel₀ hw₀_ne, mul_one]
      _ = (starRingEnd ℂ w₀ * w₀) * w₀⁻¹ := by ring
      _ = w₀⁻¹ := by rw [hmul, one_mul]
  have hw₁_conj : starRingEnd ℂ w₁ = w₁⁻¹ := by
    have hmul : starRingEnd ℂ w₁ * w₁ = 1 := conj_mul_self_one hw₁_norm
    calc starRingEnd ℂ w₁
        = starRingEnd ℂ w₁ * (w₁ * w₁⁻¹) := by rw [mul_inv_cancel₀ hw₁_ne, mul_one]
      _ = (starRingEnd ℂ w₁ * w₁) * w₁⁻¹ := by ring
      _ = w₁⁻¹ := by rw [hmul, one_mul]
  have hS_real_iff : ∀ z : ℂ, z ≠ w₁ →
      (starRingEnd ℂ (α * (z - w₀) / (z - w₁)) = α * (z - w₀) / (z - w₁) ↔ ‖z‖ = 1) := by
    intro z hz
    have hsub1 : z - w₁ ≠ 0 := sub_ne_zero.mpr hz
    have hsub2 : starRingEnd ℂ z - w₁⁻¹ ≠ 0 := by
      rw [← hw₁_conj]
      intro h0
      exact hz (starRingEnd_self_apply z ▸ starRingEnd_self_apply w₁ ▸
        congrArg (starRingEnd ℂ) (sub_eq_zero.mp h0))
    simp only [map_div₀, map_mul, map_sub, hα_conj, hw₀_conj, hw₁_conj]
    rw [div_eq_div_iff hsub2 hsub1]
    have hα_rel : α⁻¹ * (w₁ / w₀) = α := by
      calc α⁻¹ * (w₁ / w₀) = α⁻¹ * ω := rfl
        _ = α⁻¹ * (α ^ 2) := by rw [← hα_sq]
        _ = (α⁻¹ * α) * α := by ring
        _ = α := by rw [inv_mul_cancel₀ hα_ne, one_mul]
    have hident : (α⁻¹ * (starRingEnd ℂ z - w₀⁻¹)) * (z - w₁) -
        (α * (z - w₀)) * (starRingEnd ℂ z - w₁⁻¹) =
        α⁻¹ * (w₀ - w₁) / w₀ * (starRingEnd ℂ z * z - 1) := by
      rw [show α * (z - w₀) = (α⁻¹ * (w₁ / w₀)) * (z - w₀) by rw [hα_rel]]
      field_simp [hα_ne, hw₀_ne, hw₁_ne]
      ring
    constructor
    · intro h
      have h0 : α⁻¹ * (w₀ - w₁) / w₀ * (starRingEnd ℂ z * z - 1) = 0 := by
        rw [← hident, h, sub_self]
      have hpref : α⁻¹ * (w₀ - w₁) / w₀ ≠ 0 :=
        div_ne_zero (mul_ne_zero (inv_ne_zero hα_ne) (sub_ne_zero.mpr hw_ne)) hw₀_ne
      rcases mul_eq_zero.mp h0 with hp | hzz
      · exact absurd hp hpref
      · have hsq : (‖z‖ : ℂ) ^ 2 = 1 := by
          rw [← Complex.mul_conj', mul_comm]; exact sub_eq_zero.mp hzz
        have hsq' : ‖z‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using hsq)
        nlinarith [norm_nonneg z]
    · intro hzn
      have hsq : starRingEnd ℂ z * z = 1 := conj_mul_self_one hzn
      rw [← sub_eq_zero, hident, hsq, sub_self, mul_zero]
  have hSinv1_ne_inf : S⁻¹ • ((1 : ℂ) : OnePoint ℂ) ≠ OnePoint.infty := by
    intro hinf
    have h1 := smul_inv_smul S ((1 : ℂ) : OnePoint ℂ)
    rw [hinf] at h1
    simp only [OnePoint.smul_infty_eq_ite, hS_mat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      one_ne_zero, ↓reduceIte, div_one, OnePoint.coe_eq_coe] at h1
    apply hα_sq_ne1
    rw [h1, one_pow]
  obtain ⟨z₁, hz₁⟩ := OnePoint.ne_infty_iff_exists.mp hSinv1_ne_inf
  have hz₁_ne_w₁ : z₁ ≠ w₁ := by
    intro heq; subst heq
    have h1 := smul_inv_smul S ((1 : ℂ) : OnePoint ℂ)
    rw [← hz₁, hSw₁] at h1
    exact OnePoint.infty_ne_coe (x := 1) h1
  have hz₁_S : α * (z₁ - w₀) / (z₁ - w₁) = 1 := by
    have h1 := smul_inv_smul S ((1 : ℂ) : OnePoint ℂ)
    rw [← hz₁, hS_coe z₁ hz₁_ne_w₁, OnePoint.coe_eq_coe] at h1
    exact h1
  have hz₁_norm : ‖z₁‖ = 1 := (hS_real_iff z₁ hz₁_ne_w₁).mp (by rw [hz₁_S, map_one])
  let z₂ := TauCeti.unitDiscAut.unitDiscAutFormula φ z₁
  have hz₂_norm : ‖z₂‖ = 1 := by
    have hmem : z₂ ∈ Metric.sphere (0 : ℂ) 1 :=
      TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_sphere φ (by simpa using hz₁_norm)
    simpa using hmem
  have hz₂_ne_w₁ : z₂ ≠ w₁ := by
    intro heq
    have hM_z₁ : (Homeomorph.smul (unitDiscAutMatrix φ)) (z₁ : OnePoint ℂ) =
        (Homeomorph.smul (unitDiscAutMatrix φ)) (w₁ : OnePoint ℂ) := by
      change (unitDiscAutMatrix φ) • (z₁ : OnePoint ℂ) =
        (unitDiscAutMatrix φ) • (w₁ : OnePoint ℂ)
      rw [smul_coe_unitDiscAutMatrix φ hz₁_norm.le, hfix₁]
      exact congrArg OnePoint.some heq
    have hinj := (Homeomorph.smul (unitDiscAutMatrix φ)).injective hM_z₁
    exact hz₁_ne_w₁ (OnePoint.coe_eq_coe.mp hinj)
  have hlam_eq : lam = α * (z₂ - w₀) / (z₂ - w₁) := by
    have hc := hconj 1
    have h1 : M' • ((1 : ℂ) : OnePoint ℂ) = S • (z₂ : OnePoint ℂ) := by
      have hinv1 := smul_inv_smul S ((1 : ℂ) : OnePoint ℂ)
      rw [← hz₁] at hinv1
      calc M' • ((1 : ℂ) : OnePoint ℂ)
          = (S * M * S⁻¹) • (S • (z₁ : OnePoint ℂ)) := by
              dsimp only [M']; rw [hinv1]
        _ = S • (M • (z₁ : OnePoint ℂ)) := by simp only [mul_smul, inv_smul_smul]
        _ = S • (z₂ : OnePoint ℂ) := by
              dsimp only [M, z₂]; rw [smul_coe_unitDiscAutMatrix φ hz₁_norm.le]
    rw [h1, hS_coe z₂ hz₂_ne_w₁, OnePoint.coe_eq_coe, mul_one] at hc
    exact hc.symm
  have hlam_im : lam.im = 0 := by
    have hconj_lam : starRingEnd ℂ lam = lam := by
      rw [hlam_eq]
      exact (hS_real_iff z₂ hz₂_ne_w₁).mpr hz₂_norm
    have him := congrArg Complex.im hconj_lam
    simp only [Complex.conj_im] at him
    linarith
  have hS0 : S • ((0 : ℂ) : OnePoint ℂ) = ↑(α⁻¹) := by
    rw [hS_coe 0 hw₁_ne.symm, OnePoint.coe_eq_coe]
    have hω_val : w₁ / w₀ = α ^ 2 := hα_sq.symm
    calc α * (0 - w₀) / (0 - w₁) = α * (w₀ / w₁) := by ring
      _ = α * (w₁ / w₀)⁻¹ := by rw [inv_div]
      _ = α * (α ^ 2)⁻¹ := by rw [hω_val]
      _ = α⁻¹ := by field_simp [hα_ne]
  let z₀ := TauCeti.unitDiscAut.unitDiscAutFormula φ 0
  have hz₀_lt : ‖z₀‖ < 1 := by
    have hb : TauCeti.unitDiscAut.unitDiscAutFormula φ 0 ∈ Metric.ball (0 : ℂ) 1 :=
      TauCeti.unitDiscAut.mapsTo_unitDiscAutFormula_ball φ (by simp)
    simpa [z₀] using hb
  have hlam_alpha : lam * α⁻¹ = α * (z₀ - w₀) / (z₀ - w₁) := by
    have hc := hconj (α⁻¹)
    have h1 : M' • (↑(α⁻¹) : OnePoint ℂ) = S • (z₀ : OnePoint ℂ) := by
      calc M' • (↑(α⁻¹) : OnePoint ℂ)
          = (S * M * S⁻¹) • (S • ((0 : ℂ) : OnePoint ℂ)) := by
              dsimp only [M']; rw [hS0]
        _ = S • (M • ((0 : ℂ) : OnePoint ℂ)) := by simp only [mul_smul, inv_smul_smul]
        _ = S • (z₀ : OnePoint ℂ) := by
              dsimp only [M, z₀]
              rw [smul_coe_unitDiscAutMatrix φ (by norm_num)]
    have hz₀_ne_w₁ : z₀ ≠ w₁ := fun h ↦ by rw [h, hw₁_norm] at hz₀_lt; linarith
    rw [h1, hS_coe z₀ hz₀_ne_w₁, OnePoint.coe_eq_coe] at hc
    exact hc.symm
  let g : ℝ → ℝ := fun t ↦ (α * ((t : ℂ) * z₀ - w₀) / ((t : ℂ) * z₀ - w₁)).im
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine Complex.continuous_im.comp_continuousOn ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t ht h0
    have heq : (t : ℂ) * z₀ = w₁ := sub_eq_zero.mp h0
    have hnorm : ‖(t : ℂ) * z₀‖ = 1 := by rw [heq, hw₁_norm]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at hnorm
    have : t * ‖z₀‖ ≤ 1 * ‖z₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    linarith
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ht him0
    have htz_lt : ‖(t : ℂ) * z₀‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have : t * ‖z₀‖ ≤ 1 * ‖z₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      linarith
    have hden_ne : (t : ℂ) * z₀ - w₁ ≠ 0 := by
      intro h0; have heq := sub_eq_zero.mp h0; rw [heq, hw₁_norm] at htz_lt; linarith
    have htz_ne_w₁ : (t : ℂ) * z₀ ≠ w₁ := sub_ne_zero.mp hden_ne
    have hconj_eq : starRingEnd ℂ (α * ((t : ℂ) * z₀ - w₀) / ((t : ℂ) * z₀ - w₁)) =
        α * ((t : ℂ) * z₀ - w₀) / ((t : ℂ) * z₀ - w₁) := by
      refine Complex.ext rfl ?_
      dsimp only [g] at him0
      rw [Complex.conj_im, him0, neg_zero]
    have hnorm1 : ‖(t : ℂ) * z₀‖ = 1 := (hS_real_iff ((t : ℂ) * z₀) htz_ne_w₁).mp hconj_eq
    linarith
  have hg0 : g 0 = (α⁻¹).im := by
    dsimp only [g]
    have h0 : α * ((0 : ℂ) * z₀ - w₀) / ((0 : ℂ) * z₀ - w₁) = α⁻¹ := by
      have hω_val : w₁ / w₀ = α ^ 2 := hα_sq.symm
      calc α * ((0 : ℂ) * z₀ - w₀) / ((0 : ℂ) * z₀ - w₁) = α * (w₀ / w₁) := by ring
        _ = α * (w₁ / w₀)⁻¹ := by rw [inv_div]
        _ = α * (α ^ 2)⁻¹ := by rw [hω_val]
        _ = α⁻¹ := by field_simp [hα_ne]
    rw [Complex.ofReal_zero, h0]
  have hg1 : g 1 = lam.re * (α⁻¹).im := by
    dsimp only [g]
    rw [Complex.ofReal_one, one_mul, ← hlam_alpha, Complex.mul_im, hlam_im, zero_mul, add_zero]
  have hsame_sign : 0 < lam.re := by
    by_contra hle
    push Not at hle
    have hle0 : lam.re < 0 := lt_of_le_of_ne hle (by
      intro h0
      have hlam0 : lam = 0 := Complex.ext h0 hlam_im
      exact hasLFTMultiplier_ne_zero hmult hlam0)
    rcases lt_or_gt_of_ne hα_inv_im_ne with hneg | hpos
    · have h0_lt : g 0 < 0 := hg0 ▸ hneg
      have h1_gt : 0 < g 1 := by rw [hg1]; exact mul_pos_of_neg_of_neg hle0 hneg
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨h0_lt.le, h1_gt.le⟩
      obtain ⟨t, ht, hgt0⟩ :=
        intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont h0_mem
      exact hg_ne t ht hgt0
    · have h0_gt : 0 < g 0 := hg0 ▸ hpos
      have h1_lt : g 1 < 0 := by rw [hg1]; exact mul_neg_of_neg_of_pos hle0 hpos
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨h1_lt.le, h0_gt.le⟩
      obtain ⟨t, ht, hgt0⟩ :=
        intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont h0_mem
      exact hg_ne t ht hgt0
  exact ⟨lam, hmult, hsame_sign, hlam_im⟩

end MultiplierBounds

end Papers.arxiv_2207_05274

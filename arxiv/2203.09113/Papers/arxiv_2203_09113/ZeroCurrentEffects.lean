module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2203_09113.ZeroCurrentMatching

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Qualitative Ion-Size Effects on Zero-Current Fluxes (Theorem 4.1)

Sharp repaired form of Theorem 4.1 on the qualitative dependence of the first-order zero-current
flux $J_{11}$ on the transmembrane potential $V$, permanent charge $Q$, channel geometry
$(\alpha, \beta)$, and boundary concentrations $(l, r)$; exact near-equal-concentration asymptotic
limit of $\partial M_{01} / \partial V$ as $r \to l$; a joint non-vacuity witness; and four
counterexamples refuting literal printed claims of Theorem 4.1 in Weishi Liu and Hamid Mofidi
(`arXiv:2203.09113v1`, Section 4). All proofs use only standard Lean axioms.

## Main declarations

* `criticalPotential`: unique critical potential $V^c = -M_{01}(0) / (\partial M_{01}/\partial V)$
  where $\partial J_{11} / \partial Q = 0$.
* `theorem_4_1_repaired`: sharp repaired Theorem 4.1 covering $Q = 0$, the sign of
  $\partial J_{11} / \partial V$ for both $Q > 0$ and $Q < 0$ when $\mathrm{M01Slope} < 0$, and
  parts (a)–(c) for $Q > 0$ and $\mathrm{M01Slope} < 0$ with the sharp equivalence
  $V^c < 0 \iff M_{01}(0) < 0$.
* `M01Slope_tendsto_near_equal_conc`, `M01Slope_neg_near_equal_conc`: exact limit
  $-2 \alpha (\lambda + 1) l (\beta - \alpha) (1 - (\beta - \alpha)) / z_1 < 0$ of `M01Slope`
  as $r \to l$ ($r \neq l$), proving $\mathrm{M01Slope} < 0$ in the near-$l = r$ regime.
* `theorem_4_1_nonvacuity`: concrete witness simultaneously inhabiting all standing assumptions,
  $\mathrm{M01Slope} < 0$, and $V^c < 0$.
* `thm41_literal_Q0_missing_Ha_counterexample`, `thm41_literal_negQ_sign_counterexample`,
  `thm41_literal_dM01_dV_pos_counterexample`, `thm41_literal_Vc_nonneg_counterexample`:
  four counterexamples refuting the literal printed claims of Theorem 4.1.

## Source correspondence

* `arXiv:2203.09113v1`, `main.tex`, Section 4, Theorem 4.1
  (lines 1475–1482): `criticalPotential`, `theorem_4_1_repaired`,
  `M01Slope_tendsto_near_equal_conc`, `M01Slope_neg_near_equal_conc`, `theorem_4_1_nonvacuity`,
  and the four literal counterexamples.

## Formalization Notes

* In `arXiv:2203.09113v1`, Theorem 4.1 (lines 1475–1482):
  1. Line 1475 omits the factor $1 / H(a)$ in $J_{11,0} = M_{00} / H(a)$
     (`thm41_literal_Q0_missing_Ha_counterexample`).
  2. Line 1475 asserts $\partial J_{11} / \partial V < 0$ for all small $Q \neq 0$, which fails
     for every $Q < 0$ whenever $\mathrm{M01Slope} < 0$
     (`thm41_literal_negQ_sign_counterexample`).
  3. Even for $Q > 0$, $\mathrm{M01Slope}$ is not globally negative: at $l = 1$, $r = e^6$,
     $\alpha = 1/100$, $\beta = 1/50$, $\mathrm{M01Slope} > 0$, giving
     $\partial J_{11} / \partial V > 0$ for every $Q > 0$
     (`thm41_literal_dM01_dV_pos_counterexample`).
  4. Even when $Q > 0$ and $\mathrm{M01Slope} < 0$, the unique critical potential $V^c$ need not
     satisfy $V^c < 0$: $V^c = 0$ at $\lambda = 1$ and $V^c > 0$ at $\lambda = 1/2$, $l = e$,
     $r = 1$, $\alpha = 1/4$, $\beta = 3/4$ (`thm41_literal_Vc_nonneg_counterexample`).
-/

public section

namespace Papers.arxiv_2203_09113

open Filter Topology

/-! ### Critical potential and sharp repaired Theorem 4.1 -/

/-- Critical transmembrane potential $V^c = -M_{01}(0) / (\partial M_{01}/\partial V)$ where
$M_{01}(V^c) = 0$ and $\partial J_{11} / \partial Q = 0$. -/
noncomputable def criticalPotential (z₁ lam l r α β : ℝ) : ℝ :=
  -M01Intercept z₁ lam l r α β / M01Slope z₁ lam l r α β

/-- Definitional equation for `criticalPotential`. -/
lemma criticalPotential_def (z₁ lam l r α β : ℝ) :
    criticalPotential z₁ lam l r α β =
      -M01Intercept z₁ lam l r α β / M01Slope z₁ lam l r α β := by rfl

/-- Evaluation of $M_{01}$ at `criticalPotential` vanishes whenever `M01Slope` is nonzero. -/
theorem M01_criticalPotential {z₁ lam l r α β : ℝ} (hs : M01Slope z₁ lam l r α β ≠ 0) :
    M01 z₁ (-z₁) lam l r α β (criticalPotential z₁ lam l r α β) = 0 := by
  rw [M01_eq_affine, criticalPotential_def]
  field_simp [hs]
  ring

/-- Factorization $M_{01}(V) = \mathrm{M01Slope} \cdot (V - V^c)$ whenever `M01Slope` is nonzero. -/
theorem M01_eq_slope_mul_sub_criticalPotential {z₁ lam l r α β V : ℝ}
    (hs : M01Slope z₁ lam l r α β ≠ 0) :
    M01 z₁ (-z₁) lam l r α β V =
      M01Slope z₁ lam l r α β * (V - criticalPotential z₁ lam l r α β) := by
  rw [M01_eq_affine, criticalPotential_def]
  field_simp [hs]
  ring

/-- Sharp repaired Theorem 4.1 on qualitative ion-size effects for the zero-current flux
$J_{11} = (M_{00} + M_{01}(V) Q) / H(a)$ under symmetric valences $z_2 = -z_1$. -/
theorem theorem_4_1_repaired {z₁ lam H_a α β l r : ℝ}
    (hz₁ : 0 < z₁) (hlam : 0 < lam) (hHa : 0 < H_a)
    (hα : 0 < α) (hl : 0 < l) (hr : 0 < r) :
    -- Part 0: Q = 0
    (∀ V,
      zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V 0 = M00 z₁ (-z₁) lam α l r / H_a ∧
      (l < r → zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V 0 < 0) ∧
      (r < l → 0 < zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V 0)) ∧
    -- Part 1: sign of ∂J₁₁/∂V when M01Slope < 0
    (M01Slope z₁ lam l r α β < 0 → ∀ V Q,
      HasDerivAt (fun v ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β v Q)
        (Q / H_a * M01Slope z₁ lam l r α β) V ∧
      (0 < Q → Q / H_a * M01Slope z₁ lam l r α β < 0) ∧
      (Q < 0 → 0 < Q / H_a * M01Slope z₁ lam l r α β)) ∧
    -- Part 2: Q > 0 and M01Slope < 0, critical potential V_c
    (M01Slope z₁ lam l r α β < 0 → ∀ Q, 0 < Q →
      let Vc := criticalPotential z₁ lam l r α β
      -- (a) sign of ∂J₁₁/∂Q, vanishing of M01 at V_c, sign of J₁₁(V_c), and sign of V_c
      (∀ V < Vc,
        HasDerivAt (fun q ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V q)
          (M01 z₁ (-z₁) lam l r α β V / H_a) Q ∧
        0 < M01 z₁ (-z₁) lam l r α β V / H_a) ∧
      (∀ V > Vc,
        HasDerivAt (fun q ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V q)
          (M01 z₁ (-z₁) lam l r α β V / H_a) Q ∧
        M01 z₁ (-z₁) lam l r α β V / H_a < 0) ∧
      M01 z₁ (-z₁) lam l r α β Vc = 0 ∧
      zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β Vc Q = M00 z₁ (-z₁) lam α l r / H_a ∧
      (r < l → 0 < zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β Vc Q) ∧
      (l < r → zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β Vc Q < 0) ∧
      (Vc < 0 ↔ M01Intercept z₁ lam l r α β < 0) ∧
      -- (b) l > r => J₁₁ > 0 for all V ≤ V_c
      (r < l → ∀ V ≤ Vc, 0 < zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V Q) ∧
      -- (c) l < r => J₁₁ < 0 for all V ≥ V_c
      (l < r → ∀ V ≥ Vc, zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V Q < 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V
    have h0 : zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V 0 = M00 z₁ (-z₁) lam α l r / H_a := by
      simp [zeroCurrentJ11_def]
    refine ⟨h0, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · rw [h0]; exact div_neg_of_neg_of_pos (M00_neg_of_lt hz₁ hlam hα hl hr hlt) hHa
    · rw [h0]; exact div_pos (M00_pos_of_gt hz₁ hlam hα hl hr hgt) hHa
  · intro hsl V Q
    refine ⟨hasDerivAt_zeroCurrentJ11_V z₁ lam H_a α l r β V Q, fun hQ ↦ ?_, fun hQ ↦ ?_⟩
    · exact mul_neg_of_pos_of_neg (div_pos hQ hHa) hsl
    · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hQ hHa) hsl
  · intro hsl Q hQ
    dsimp only
    have hs_ne : M01Slope z₁ lam l r α β ≠ 0 := hsl.ne
    have hVc0 : M01 z₁ (-z₁) lam l r α β (criticalPotential z₁ lam l r α β) = 0 :=
      M01_criticalPotential hs_ne
    have hJVc : zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β (criticalPotential z₁ lam l r α β) Q =
        M00 z₁ (-z₁) lam α l r / H_a := by
      rw [zeroCurrentJ11_def, hVc0]; ring
    refine ⟨?_, ?_, hVc0, hJVc, ?_, ?_, ?_, ?_, ?_⟩
    · intro V hV
      refine ⟨hasDerivAt_zeroCurrentJ11_Q z₁ lam H_a α l r β V Q, ?_⟩
      rw [M01_eq_slope_mul_sub_criticalPotential hs_ne]
      exact div_pos (mul_pos_of_neg_of_neg hsl (sub_neg.mpr hV)) hHa
    · intro V hV
      refine ⟨hasDerivAt_zeroCurrentJ11_Q z₁ lam H_a α l r β V Q, ?_⟩
      rw [M01_eq_slope_mul_sub_criticalPotential hs_ne]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsl (sub_pos.mpr hV)) hHa
    · intro hgt; rw [hJVc]; exact div_pos (M00_pos_of_gt hz₁ hlam hα hl hr hgt) hHa
    · intro hlt; rw [hJVc]; exact div_neg_of_neg_of_pos (M00_neg_of_lt hz₁ hlam hα hl hr hlt) hHa
    · rw [criticalPotential_def, div_neg_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · linarith
      · intro hic
        exact Or.inl ⟨by linarith, hsl⟩
    · intro hgt V hV
      rw [zeroCurrentJ11_def, M01_eq_slope_mul_sub_criticalPotential hs_ne]
      have hM00 : 0 < M00 z₁ (-z₁) lam α l r := M00_pos_of_gt hz₁ hlam hα hl hr hgt
      have hM01 : 0 ≤ M01Slope z₁ lam l r α β * (V - criticalPotential z₁ lam l r α β) :=
        mul_nonneg_of_nonpos_of_nonpos hsl.le (sub_nonpos.mpr hV)
      exact div_pos (by nlinarith) hHa
    · intro hlt V hV
      rw [zeroCurrentJ11_def, M01_eq_slope_mul_sub_criticalPotential hs_ne]
      have hM00 : M00 z₁ (-z₁) lam α l r < 0 := M00_neg_of_lt hz₁ hlam hα hl hr hlt
      have hM01 : M01Slope z₁ lam l r α β * (V - criticalPotential z₁ lam l r α β) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsl.le (sub_nonneg.mpr hV)
      exact div_neg_of_neg_of_pos (by nlinarith) hHa

/-! ### Near-equal-concentration ($r \to l$) asymptotic regime for `M01Slope` -/

private lemma hasDerivAt_log_ratio {l α β : ℝ} (hl : 0 < l) :
    HasDerivAt (fun r ↦ Real.log (((1 - α) * l + α * r) / ((1 - β) * l + β * r)))
      ((α - β) / l) l := by
  have ha : HasDerivAt (fun r ↦ (1 - α) * l + α * r) α l := by
    simpa using (hasDerivAt_const l ((1 - α) * l)).fun_add ((hasDerivAt_id l).const_mul α)
  have hb : HasDerivAt (fun r ↦ (1 - β) * l + β * r) β l := by
    simpa using (hasDerivAt_const l ((1 - β) * l)).fun_add ((hasDerivAt_id l).const_mul β)
  have hva : (1 - α) * l + α * l = l := by ring
  have hvb : (1 - β) * l + β * l = l := by ring
  have hq : HasDerivAt (fun r ↦ ((1 - α) * l + α * r) / ((1 - β) * l + β * r))
      ((α * l - l * β) / l ^ 2) l := by
    have hdiv := ha.fun_div hb (by rw [hvb]; exact hl.ne')
    simpa [hva, hvb] using hdiv
  have hq_val : ((1 - α) * l + α * l) / ((1 - β) * l + β * l) = 1 := by
    rw [hva, hvb, div_self hl.ne']
  have hlog := hq.log (by rw [hq_val]; exact one_ne_zero)
  rw [hq_val, div_one] at hlog
  exact hlog.congr_deriv (by field_simp [hl.ne'])

private lemma hasDerivAt_log_l_div {l : ℝ} (hl : 0 < l) :
    HasDerivAt (fun r ↦ Real.log (l / r)) (-1 / l) l := by
  have hq : HasDerivAt (fun r ↦ l / r) (-l / l ^ 2) l := by
    simpa using (hasDerivAt_const l l).fun_div (hasDerivAt_id l) hl.ne'
  have hlog := hq.log (by rw [div_self hl.ne']; exact one_ne_zero)
  rw [div_self hl.ne', div_one] at hlog
  exact hlog.congr_deriv (by field_simp [hl.ne'])

/-- Exact limit of `M01Slope z₁ lam l r α β` as $r \to l$ ($r \neq l$):
$-2 \alpha (\lambda + 1) l (\beta - \alpha) (1 - (\beta - \alpha)) / z_1$. -/
theorem M01Slope_tendsto_near_equal_conc {z₁ lam l α β : ℝ}
    (hz₁ : 0 < z₁) (hl : 0 < l) :
    Tendsto (fun r ↦ M01Slope z₁ lam l r α β) (nhdsWithin l {l}ᶜ)
      (nhds (-2 * α * (lam + 1) * l * (β - α) * (1 - (β - α)) / z₁)) := by
  have hnhds_r : ∀ᶠ r in nhdsWithin l {l}ᶜ, 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hl)
  have hnhds_ne : ∀ᶠ r in nhdsWithin l {l}ᶜ, l ≠ r :=
    eventually_nhdsWithin_of_forall fun r hr ↦ Ne.symm hr
  have hcont_a : Continuous (fun r ↦ (1 - α) * l + α * r) := by fun_prop
  have hcont_b : Continuous (fun r ↦ (1 - β) * l + β * r) := by fun_prop
  have hnhds_la : ∀ᶠ r in nhdsWithin l {l}ᶜ, 0 < (1 - α) * l + α * r :=
    nhdsWithin_le_nhds
      (hcont_a.continuousAt.eventually (Ioi_mem_nhds (by linarith : 0 < (1 - α) * l + α * l)))
  have hnhds_lb : ∀ᶠ r in nhdsWithin l {l}ᶜ, 0 < (1 - β) * l + β * r :=
    nhdsWithin_le_nhds
      (hcont_b.continuousAt.eventually (Ioi_mem_nhds (by linarith : 0 < (1 - β) * l + β * l)))
  -- 1. Slope limit for f(r) = log(la/lb) and g(r) = log(l/r)
  have hf_slope : Tendsto
      (fun r ↦ (r - l)⁻¹ * Real.log (((1 - α) * l + α * r) / ((1 - β) * l + β * r)))
      (nhdsWithin l {l}ᶜ) (nhds ((α - β) / l)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log_ratio (α := α) (β := β) hl)
    have hfl : Real.log (((1 - α) * l + α * l) / ((1 - β) * l + β * l)) = 0 := by
      have hva : (1 - α) * l + α * l = l := by ring
      have hvb : (1 - β) * l + β * l = l := by ring
      rw [hva, hvb, div_self hl.ne', Real.log_one]
    refine h.congr fun r ↦ ?_
    rw [slope_def_field, hfl, sub_zero, div_eq_inv_mul]
  have hg_slope : Tendsto (fun r ↦ (r - l)⁻¹ * Real.log (l / r))
      (nhdsWithin l {l}ᶜ) (nhds (-1 / l)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log_l_div hl)
    refine h.congr fun r ↦ ?_
    rw [slope_def_field, div_self hl.ne', Real.log_one, sub_zero, div_eq_inv_mul]
  have hg_ne : (-1 : ℝ) / l ≠ 0 := div_ne_zero (by norm_num) hl.ne'
  -- 2. q(r) = log(la/lb) / log(l/r) -> β - α
  have hq_lim : Tendsto
      (fun r ↦ Real.log (((1 - α) * l + α * r) / ((1 - β) * l + β * r)) / Real.log (l / r))
      (nhdsWithin l {l}ᶜ) (nhds (β - α)) := by
    have hdiv := hf_slope.div hg_slope hg_ne
    have hval : (α - β) / l / (-1 / l) = β - α := by field_simp [hl.ne']; ring
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hnhds_ne] with r hr
    have hrl : r - l ≠ 0 := sub_ne_zero.mpr hr.symm
    simp only [Pi.div_apply]
    field_simp [hrl]
  -- 3. p(r) = (l - r) / log(l/r) -> l
  have hp_lim : Tendsto (fun r ↦ (l - r) / Real.log (l / r)) (nhdsWithin l {l}ᶜ) (nhds l) := by
    have hinv := (hg_slope.inv₀ hg_ne).neg
    have hval : -((-1 : ℝ) / l)⁻¹ = l := by field_simp [hl.ne']
    rw [hval] at hinv
    refine hinv.congr' ?_
    filter_upwards [hnhds_ne] with r hr
    have hrl : r - l ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp [hrl]
    ring
  -- 4. P1(r) -> -2 * l * (α - β + 1)
  have hP1_lim : Tendsto
      (fun r ↦ 2 * ((α ^ 2 - β ^ 2) * (l - r) - (α - 2 * β + 1) * l - β * r))
      (nhdsWithin l {l}ᶜ) (nhds (-2 * l * (α - β + 1))) := by
    have hcont : Continuous
        (fun r ↦ 2 * ((α ^ 2 - β ^ 2) * (l - r) - (α - 2 * β + 1) * l - β * r)) := by fun_prop
    convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    ring
  -- 5. Q0(r) -> α - β
  have hQ0_lim : Tendsto
      (fun r ↦ (α - β) * (α * β * (l - r) ^ 2 - (α + β) * l * (l - r) + l * (l + r)) /
        (2 * ((1 - α) * l + α * r) * ((1 - β) * l + β * r)))
      (nhdsWithin l {l}ᶜ) (nhds (α - β)) := by
    have hnum : Continuous
        (fun r ↦ (α - β) * (α * β * (l - r) ^ 2 - (α + β) * l * (l - r) + l * (l + r))) := by
      fun_prop
    have hden : Continuous (fun r ↦ 2 * ((1 - α) * l + α * r) * ((1 - β) * l + β * r)) := by
      fun_prop
    have hden_ne : 2 * ((1 - α) * l + α * l) * ((1 - β) * l + β * l) ≠ 0 := by
      have : 2 * ((1 - α) * l + α * l) * ((1 - β) * l + β * l) = 2 * l ^ 2 := by ring
      rw [this]; positivity
    convert (hnum.continuousAt.div hden.continuousAt hden_ne).tendsto.mono_left
      nhdsWithin_le_nhds using 2
    simp only [Pi.div_apply]
    field_simp [hl.ne']
    ring
  -- 6. Combine all pieces via M01Slope_eq_simplified
  have hcomb := ((hP1_lim.mul hq_lim).add (hp_lim.mul (hq_lim.add hQ0_lim))).const_mul
    (α * (lam + 1) / z₁)
  have hlim_eq :
      α * (lam + 1) / z₁ * ((-2 * l * (α - β + 1)) * (β - α) + l * ((β - α) + (α - β))) =
        -2 * α * (lam + 1) * l * (β - α) * (1 - (β - α)) / z₁ := by
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hnhds_r, hnhds_ne, hnhds_la, hnhds_lb] with r hr hlr hla hlb
  exact (M01Slope_eq_simplified hz₁.ne' hl hr hlr hla hlb).symm

/-- Near-equal-concentration regime: for any valid channel parameters with $0 < \alpha < \beta < 1$
and $l > 0$, `M01Slope z₁ lam l r α β < 0` for all $r \neq l$ sufficiently close to $l$. -/
theorem M01Slope_neg_near_equal_conc {z₁ lam l α β : ℝ}
    (hz₁ : 0 < z₁) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hl : 0 < l) :
    ∀ᶠ r in nhdsWithin l {l}ᶜ, M01Slope z₁ lam l r α β < 0 := by
  have hlim : -2 * α * (lam + 1) * l * (β - α) * (1 - (β - α)) / z₁ < 0 := by
    have hba : 0 < β - α := sub_pos.mpr hαβ
    have h1ba : 0 < 1 - (β - α) := by linarith
    have hnum : 0 < 2 * α * (lam + 1) * l * (β - α) * (1 - (β - α)) := by positivity
    have hneg : -2 * α * (lam + 1) * l * (β - α) * (1 - (β - α)) < 0 := by linarith
    exact div_neg_of_neg_of_pos hneg hz₁
  exact (M01Slope_tendsto_near_equal_conc (lam := lam) (α := α) (β := β) hz₁ hl).eventually
    (gt_mem_nhds hlim)

/-! ### Shared numerical estimates for $l = e$, $r = 1$, $\alpha = 1/4$, $\beta = 3/4$ -/

private lemma exp_one_bounds : (2.71 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.72 := by
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

private lemma log_e1_bounds :
    let la : ℝ := (1 - 1 / 4) * Real.exp 1 + 1 / 4 * 1
    let lb : ℝ := (1 - 3 / 4) * Real.exp 1 + 3 / 4 * 1
    (1 : ℝ) / 3 < Real.log (la / lb) ∧ Real.log (la / lb) < 1 / 2 := by
  dsimp only
  set e := Real.exp 1
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have hla : 0 < (1 - 1 / 4) * e + 1 / 4 * 1 := by linarith
  have hlb : 0 < (1 - 3 / 4) * e + 3 / 4 * 1 := by linarith
  set u := ((1 - 1 / 4) * e + 1 / 4 * 1) / ((1 - 3 / 4) * e + 3 / 4 * 1)
  have hu_pos : 0 < u := div_pos hla hlb
  have hu_gt : (3 : ℝ) / 2 < u := by
    rw [lt_div_iff₀ hlb]; linarith
  have hu_lt : u < (161 : ℝ) / 100 := by
    rw [div_lt_iff₀ hlb]; linarith
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hu_pos
    have hinv : u⁻¹ < 2 / 3 := by
      rw [inv_lt_comm₀ hu_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith
    linarith
  · rw [Real.log_lt_iff_lt_exp hu_pos]
    have hexp_half_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hexp_sq : (Real.exp (1 / 2)) ^ 2 = e := by
      rw [sq, ← Real.exp_add]; norm_num; rfl
    nlinarith [sq_nonneg (Real.exp (1 / 2) - u)]

private lemma M01Slope_e1_neg {lam : ℝ} (hlam : 0 < lam) :
    M01Slope 1 lam (Real.exp 1) 1 (1 / 4) (3 / 4) < 0 := by
  set e := Real.exp 1
  obtain ⟨he_lo, he_hi⟩ := exp_one_bounds
  have he_pos : 0 < e := by linarith
  have hne : e ≠ 1 := by linarith
  have hla : 0 < (1 - 1 / 4) * e + 1 / 4 * 1 := by linarith
  have hlb : 0 < (1 - 3 / 4) * e + 3 / 4 * 1 := by linarith
  have hsimp := M01Slope_eq_simplified (z₁ := 1) (lam := lam) (l := e) (r := 1)
    (α := 1 / 4) (β := 3 / 4) one_ne_zero he_pos one_pos hne hla hlb
  dsimp only at hsimp
  have hL : Real.log (e / 1) = 1 := by rw [div_one, Real.log_exp]
  rw [hsimp, hL, div_one, div_one, div_one]
  set q := Real.log (((1 - 1 / 4) * e + 1 / 4 * 1) / ((1 - 3 / 4) * e + 3 / 4 * 1))
  have hq_lo : (1 : ℝ) / 3 < q := log_e1_bounds.1
  have hq_hi : q < 1 / 2 := log_e1_bounds.2
  have hP1 : 2 * (((1 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2) * (e - 1) -
      (1 / 4 - 2 * (3 / 4) + 1) * e - 3 / 4 * 1) < -1.8 := by linarith
  have hQ0_num : ((1 / 4 : ℝ) - 3 / 4) *
      ((1 / 4) * (3 / 4) * (e - 1) ^ 2 - (1 / 4 + 3 / 4) * e * (e - 1) + e * (e + 1)) < -2.9 := by
    nlinarith
  have hQ0_den_pos : 0 < 2 * ((1 - 1 / 4) * e + 1 / 4 * 1) * ((1 - 3 / 4) * e + 3 / 4 * 1) := by
    positivity
  have hQ0_den_hi : 2 * ((1 - 1 / 4) * e + 1 / 4 * 1) * ((1 - 3 / 4) * e + 3 / 4 * 1) < 6.6 := by
    nlinarith
  have hQ0 : ((1 / 4 : ℝ) - 3 / 4) *
      ((1 / 4) * (3 / 4) * (e - 1) ^ 2 - (1 / 4 + 3 / 4) * e * (e - 1) + e * (e + 1)) /
      (2 * ((1 - 1 / 4) * e + 1 / 4 * 1) * ((1 - 3 / 4) * e + 3 / 4 * 1)) < -0.43 := by
    rw [div_lt_iff₀ hQ0_den_pos]; linarith
  have hinner :
      2 * (((1 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2) * (e - 1) -
          (1 / 4 - 2 * (3 / 4) + 1) * e - 3 / 4 * 1) * q +
        (e - 1) * (q + ((1 / 4 : ℝ) - 3 / 4) *
          ((1 / 4) * (3 / 4) * (e - 1) ^ 2 - (1 / 4 + 3 / 4) * e * (e - 1) + e * (e + 1)) /
          (2 * ((1 - 1 / 4) * e + 1 / 4 * 1) * ((1 - 3 / 4) * e + 3 / 4 * 1))) < 0 := by
    nlinarith
  exact mul_neg_of_pos_of_neg (by positivity) hinner

private lemma M01Intercept_e1_eq (lam : ℝ) :
    M01Intercept 1 lam (Real.exp 1) 1 (1 / 4) (3 / 4) =
      -(1 - lam) * (1 / 4) * (Real.exp 1 - 1) / 2 *
        (Real.log (((1 - 1 / 4) * Real.exp 1 + 1 / 4 * 1) /
          ((1 - 3 / 4) * Real.exp 1 + 3 / 4 * 1)) - 1 / 2) := by
  set e := Real.exp 1
  obtain ⟨he_lo, _⟩ := exp_one_bounds
  have he_pos : 0 < e := by linarith
  have hne : e ≠ 1 := by linarith
  have hla : 0 < (1 - 1 / 4) * e + 1 / 4 * 1 := by linarith
  have hlb : 0 < (1 - 3 / 4) * e + 3 / 4 * 1 := by linarith
  rw [M01Intercept_eq_one_sub_lam_mul one_ne_zero he_pos one_pos hne hla hlb]
  have hL : Real.log (e / 1) = 1 := by rw [div_one, Real.log_exp]
  rw [hL, div_one]
  ring

/-! ### Non-vacuity witness for `theorem_4_1_repaired` -/

/-- Joint non-vacuity witness: there exist parameters satisfying all standing assumptions of
Theorem 4.1 together with $Q > 0$, $\mathrm{M01Slope} < 0$, and $V^c < 0$. -/
theorem theorem_4_1_nonvacuity :
    ∃ z₁ lam H_a α β l r Q : ℝ,
      0 < z₁ ∧ 0 < lam ∧ 0 < H_a ∧ 0 < α ∧ α < β ∧ β < 1 ∧ 0 < l ∧ 0 < r ∧ l ≠ r ∧ 0 < Q ∧
      M01Slope z₁ lam l r α β < 0 ∧ criticalPotential z₁ lam l r α β < 0 := by
  refine ⟨1, 2, 1 / 4, 1 / 4, 3 / 4, Real.exp 1, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Real.exp_pos 1, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · linarith [exp_one_bounds.1]
  · exact M01Slope_e1_neg (by norm_num)
  · have hsl : M01Slope 1 2 (Real.exp 1) 1 (1 / 4) (3 / 4) < 0 := M01Slope_e1_neg (by norm_num)
    have hic : M01Intercept 1 2 (Real.exp 1) 1 (1 / 4) (3 / 4) < 0 := by
      rw [M01Intercept_e1_eq]
      have h1 : 0 < Real.exp 1 - 1 := by linarith [exp_one_bounds.1]
      have h2 : Real.log (((1 - 1 / 4) * Real.exp 1 + 1 / 4 * 1) /
          ((1 - 3 / 4) * Real.exp 1 + 3 / 4 * 1)) - 1 / 2 < 0 := by linarith [log_e1_bounds.2]
      nlinarith
    rw [criticalPotential_def]
    exact div_neg_of_pos_of_neg (neg_pos.mpr hic) hsl

/-! ### Four counterexamples to literal printed claims of Theorem 4.1 -/

/-- Counterexample 1 (omitted $1 / H(a)$ factor at $Q = 0$): under all standing assumptions,
$J_{11}(V, 0) = M_{00} / H(a) \neq M_{00}$ whenever $H(a) \neq 1$. -/
theorem thm41_literal_Q0_missing_Ha_counterexample :
    ∃ z₁ lam H_a α β l r V : ℝ,
      0 < z₁ ∧ 0 < lam ∧ 0 < H_a ∧ 0 < α ∧ α < β ∧ β < 1 ∧ 0 < l ∧ 0 < r ∧ l ≠ r ∧
      zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β V 0 ≠ M00 z₁ (-z₁) lam α l r := by
  refine ⟨1, 1, 1 / 2, 1 / 4, 3 / 4, 2, 1, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  rw [zeroCurrentJ11_def, M00_def]
  norm_num

/-- Counterexample 2 (sign reversal for $Q < 0$): under all standing assumptions with
$\mathrm{M01Slope} < 0$, every negative permanent charge $Q < 0$ (arbitrarily small) yields
$\partial J_{11} / \partial V > 0$, refuting the unqualified printed claim
$\partial J_{11} / \partial V < 0$ for non-zero small $Q$. -/
theorem thm41_literal_negQ_sign_counterexample :
    ∃ z₁ lam H_a α β l r : ℝ,
      0 < z₁ ∧ 0 < lam ∧ 0 < H_a ∧ 0 < α ∧ α < β ∧ β < 1 ∧ 0 < l ∧ 0 < r ∧ l ≠ r ∧
      M01Slope z₁ lam l r α β < 0 ∧
      ∀ Q < 0, ∀ V,
        HasDerivAt (fun v ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β v Q)
          (Q / H_a * M01Slope z₁ lam l r α β) V ∧
        0 < Q / H_a * M01Slope z₁ lam l r α β := by
  refine ⟨1, 1, 1 / 4, 1 / 4, 3 / 4, Real.exp 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Real.exp_pos 1, by norm_num, ?_, ?_, ?_⟩
  · linarith [exp_one_bounds.1]
  · exact M01Slope_e1_neg (by norm_num)
  · intro Q hQ V
    have hsl : M01Slope 1 1 (Real.exp 1) 1 (1 / 4) (3 / 4) < 0 := M01Slope_e1_neg (by norm_num)
    exact ⟨hasDerivAt_zeroCurrentJ11_V 1 1 (1 / 4) (1 / 4) (Real.exp 1) 1 (3 / 4) V Q,
      mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos hQ (by norm_num)) hsl⟩

/-- Counterexample 3 (positivity of $\partial M_{01} / \partial V$ for $Q > 0$): at $z_1 = 1$,
$\lambda = 1$, $l = 1$, $r = e^6$, $\alpha = 1/100$, $\beta = 1/50$, $H(a) = 1/100$, all standing
assumptions hold yet $\mathrm{M01Slope} > 0$, so $\partial J_{11} / \partial V > 0$ for every
$Q > 0$ (arbitrarily small). -/
theorem thm41_literal_dM01_dV_pos_counterexample :
    ∃ z₁ lam H_a α β l r : ℝ,
      0 < z₁ ∧ 0 < lam ∧ 0 < H_a ∧ 0 < α ∧ α < β ∧ β < 1 ∧ 0 < l ∧ 0 < r ∧ l ≠ r ∧
      0 < M01Slope z₁ lam l r α β ∧
      ∀ Q > 0, ∀ V,
        HasDerivAt (fun v ↦ zeroCurrentJ11 z₁ (-z₁) lam H_a α l r β v Q)
          (Q / H_a * M01Slope z₁ lam l r α β) V ∧
        0 < Q / H_a * M01Slope z₁ lam l r α β := by
  have he6_eq : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he_lo : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
  have he6_lo : (403 : ℝ) < Real.exp 6 := by
    rw [he6_eq]
    have hpow : (2.718 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
    norm_num at hpow ⊢; linarith
  have he6_hi : Real.exp 6 < 405 := by
    rw [he6_eq]
    have hpow : (Real.exp 1) ^ 6 < (2.719 : ℝ) ^ 6 := by gcongr
    norm_num at hpow ⊢; linarith
  have hslope_pos : 0 < M01Slope 1 1 1 (Real.exp 6) (1 / 100) (1 / 50) := by
    set E := Real.exp 6
    have hE_pos : 0 < E := by linarith
    have hne : (1 : ℝ) ≠ E := by linarith
    have hla : 0 < (1 - 1 / 100) * 1 + 1 / 100 * E := by linarith
    have hlb : 0 < (1 - 1 / 50) * 1 + 1 / 50 * E := by linarith
    have hsimp := M01Slope_eq_simplified (z₁ := 1) (lam := 1) (l := 1) (r := E)
      (α := 1 / 100) (β := 1 / 50) one_ne_zero one_pos hE_pos hne hla hlb
    dsimp only at hsimp
    have hL : Real.log (1 / E) = -6 := by rw [one_div, Real.log_inv, Real.log_exp]
    rw [hsimp, hL]
    set la := (1 - 1 / 100) * 1 + 1 / 100 * E with hla_def
    set lb := (1 - 1 / 50) * 1 + 1 / 50 * E with hlb_def
    set q := Real.log (la / lb) / (-6)
    have hq_eq : q = Real.log (lb / la) / 6 := by
      have : Real.log (la / lb) = -Real.log (lb / la) := by
        rw [Real.log_div hla.ne' hlb.ne', Real.log_div hlb.ne' hla.ne']; ring
      change Real.log (la / lb) / (-6) = Real.log (lb / la) / 6
      rw [this]; ring
    have hlog_gt : (1 : ℝ) / 2 < Real.log (lb / la) := by
      rw [Real.lt_log_iff_exp_lt (div_pos hlb hla)]
      have hexp_sq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hrat_gt : (179 : ℝ) / 100 < lb / la := by
        rw [lt_div_iff₀ hla, hla_def, hlb_def]; linarith
      have hexp_lt : Real.exp (1 / 2) < 179 / 100 := by
        have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
        nlinarith [sq_nonneg (Real.exp (1 / 2) - 179 / 100)]
      linarith
    have hq_gt : (1 : ℝ) / 12 < q := by rw [hq_eq]; linarith
    have hP1p : (49 : ℝ) <
        2 * (((1 / 100 : ℝ) ^ 2 - (1 / 50) ^ 2) * (1 - E) -
          (1 / 100 - 2 * (1 / 50) + 1) * 1 - 1 / 50 * E) + (1 - E) / (-6) := by
      linarith
    have hQ0_den_pos : 0 < 2 * la * lb := by positivity
    have hQ0_gt : (-1 : ℝ) / 20 <
        ((1 / 100 : ℝ) - 1 / 50) *
          ((1 / 100) * (1 / 50) * (1 - E) ^ 2 - (1 / 100 + 1 / 50) * 1 * (1 - E) + 1 * (1 + E)) /
          (2 * la * lb) := by
      rw [lt_div_iff₀ hQ0_den_pos, hla_def, hlb_def]
      nlinarith
    have hp_lo : (67 : ℝ) < (1 - E) / (-6) := by linarith
    have hp_hi : (1 - E) / (-6) < 68 := by linarith
    have hinner :
        0 < 2 * (((1 / 100 : ℝ) ^ 2 - (1 / 50) ^ 2) * (1 - E) -
              (1 / 100 - 2 * (1 / 50) + 1) * 1 - 1 / 50 * E) * q +
          (1 - E) / (-6) *
            (q + ((1 / 100 : ℝ) - 1 / 50) *
              ((1 / 100) * (1 / 50) * (1 - E) ^ 2 -
                (1 / 100 + 1 / 50) * 1 * (1 - E) + 1 * (1 + E)) /
              (2 * la * lb)) := by
      nlinarith
    exact mul_pos (by norm_num) hinner
  refine ⟨1, 1, 1 / 100, 1 / 100, 1 / 50, 1, Real.exp 6,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Real.exp_pos 6, by linarith, hslope_pos, ?_⟩
  intro Q hQ V
  exact ⟨hasDerivAt_zeroCurrentJ11_V 1 1 (1 / 100) (1 / 100) 1 (Real.exp 6) (1 / 50) V Q,
    mul_pos (div_pos hQ (by norm_num)) hslope_pos⟩

/-- Counterexample 4 (non-negativity of the critical potential $V^c$): even with $Q > 0$ and
$\mathrm{M01Slope} < 0$, the unique critical potential $V^c$ need not satisfy $V^c < 0$:
(i) at $\lambda = 1$, $V^c = 0$; (ii) at $\lambda = 1/2$, $z_1 = 1$, $l = e$, $r = 1$,
$\alpha = 1/4$, $\beta = 3/4$, $V^c > 0$. In both cases no $V^c < 0$ can separate the regions
$\partial J_{11}/\partial Q > 0$ and $\partial J_{11}/\partial Q < 0$. -/
theorem thm41_literal_Vc_nonneg_counterexample :
    (∃ z₁ lam H_a α β l r : ℝ,
      0 < z₁ ∧ 0 < lam ∧ 0 < H_a ∧ 0 < α ∧ α < β ∧ β < 1 ∧ 0 < l ∧ 0 < r ∧ l ≠ r ∧
      M01Slope z₁ lam l r α β < 0 ∧
      criticalPotential z₁ lam l r α β = 0 ∧
      ¬ ∃ Vc < 0,
        (∀ V < Vc, 0 < M01 z₁ (-z₁) lam l r α β V / H_a) ∧
        (∀ V > Vc, M01 z₁ (-z₁) lam l r α β V / H_a < 0)) ∧
    (∃ z₁ lam H_a α β l r : ℝ,
      0 < z₁ ∧ 0 < lam ∧ 0 < H_a ∧ 0 < α ∧ α < β ∧ β < 1 ∧ 0 < l ∧ 0 < r ∧ l ≠ r ∧
      M01Slope z₁ lam l r α β < 0 ∧
      0 < criticalPotential z₁ lam l r α β ∧
      ¬ ∃ Vc < 0,
        (∀ V < Vc, 0 < M01 z₁ (-z₁) lam l r α β V / H_a) ∧
        (∀ V > Vc, M01 z₁ (-z₁) lam l r α β V / H_a < 0)) := by
  constructor
  · have hsl : M01Slope 1 1 (Real.exp 1) 1 (1 / 4) (3 / 4) < 0 := M01Slope_e1_neg (by norm_num)
    have hVc : criticalPotential 1 1 (Real.exp 1) 1 (1 / 4) (3 / 4) = 0 := by
      rw [criticalPotential_def, M01Intercept_lam_one one_ne_zero]; simp
    refine ⟨1, 1, 1 / 4, 1 / 4, 3 / 4, Real.exp 1, 1,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      Real.exp_pos 1, by norm_num, by linarith [exp_one_bounds.1], hsl, hVc, ?_⟩
    rintro ⟨Vc, hVc_neg, -, hgt⟩
    have h0 := M01_criticalPotential hsl.ne
    rw [hVc] at h0
    have hlt := hgt 0 hVc_neg
    rw [h0, zero_div] at hlt
    exact lt_irrefl 0 hlt
  · have hsl : M01Slope 1 (1 / 2) (Real.exp 1) 1 (1 / 4) (3 / 4) < 0 :=
      M01Slope_e1_neg (by norm_num)
    have hic_pos : 0 < M01Intercept 1 (1 / 2) (Real.exp 1) 1 (1 / 4) (3 / 4) := by
      rw [M01Intercept_e1_eq]
      have h1 : 0 < Real.exp 1 - 1 := by linarith [exp_one_bounds.1]
      have h2 : Real.log (((1 - 1 / 4) * Real.exp 1 + 1 / 4 * 1) /
          ((1 - 3 / 4) * Real.exp 1 + 3 / 4 * 1)) - 1 / 2 < 0 := by linarith [log_e1_bounds.2]
      nlinarith
    have hVc_pos : 0 < criticalPotential 1 (1 / 2) (Real.exp 1) 1 (1 / 4) (3 / 4) := by
      rw [criticalPotential_def]
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hic_pos) hsl
    refine ⟨1, 1 / 2, 1 / 4, 1 / 4, 3 / 4, Real.exp 1, 1,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      Real.exp_pos 1, by norm_num, by linarith [exp_one_bounds.1], hsl, hVc_pos, ?_⟩
    rintro ⟨Vc, hVc_neg, -, hgt⟩
    have h0 := M01_criticalPotential hsl.ne
    have hlt := hgt (criticalPotential 1 (1 / 2) (Real.exp 1) 1 (1 / 4) (3 / 4))
      (lt_trans hVc_neg hVc_pos)
    rw [h0, zero_div] at hlt
    exact lt_irrefl 0 hlt

end Papers.arxiv_2203_09113

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12256.Attractivity

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Asymptotic Stability of the Desired Equilibrium (Corollary 1)

Formalization of Corollary 1 of A. Tayyebi and F. Dörfler, *Hybrid Angle
Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids*
(`arXiv:2203.12256v1`):

1. **Local quadratic coercivity and upper bound**
   (`HybridGrid.exists_quadratic_bounds_lasalleV_closedBall`):
   on the closed Euclidean ball $\overline{B}(x_{\mathrm{s,lift}}^\star, \pi)$, the LaSalle
   candidate $\mathcal{V}(x)$ satisfies uniform quadratic bounds
   $c_{\mathrm{low}} \mathrm{dist}(x, x_{\mathrm{s,lift}}^\star)^2 \le \mathcal{V}(x) \le
   c_{\mathrm{high}} \mathrm{dist}(x, x_{\mathrm{s,lift}}^\star)^2$ with
   $c_{\mathrm{low}}, c_{\mathrm{high}} > 0$, proved via $1 - \cos u = 2 \sin^2(u / 2)$ and
   Jordan's inequality.
2. **Metric-compatible manifold lifting (`HybridGrid.exists_lift_dist_le_of_StateManifold`)**:
   every $z \in \mathbb{M}^n \times \mathbb{R}^{10n + m}$ admits a lift
   $x \in \mathbb{R}^{11n + m}$ realizing the $4\pi$-quotient circle distance on each angle
   coordinate and satisfying $\mathrm{dist}(x, x_{\mathrm{s,lift}}^\star) \le \sqrt{n + 1}\,
   \mathrm{dist}(z, x_{\mathrm{s}}^\star)$.
3. **Lifted and manifold local asymptotic stability**:
   - `HybridGrid.localStability_liftedDesiredEquilibrium_of_stabilityCond` and
     `HybridGrid.localAsymptoticStability_liftedDesiredEquilibrium_of_stabilityCond`:
     Lyapunov stability via intermediate-value sublevel trapping and local attractivity via
     $2\pi$-separation of $\Omega_{\mathrm{lift}}^\star$ on `FullState n m`.
   - `HybridGrid.localStability_desiredEquilibrium_of_stabilityCond` and
     `HybridGrid.localAsymptoticStability_desiredEquilibrium_of_stabilityCond`:
     Lyapunov stability and local attractivity of `desiredEquilibrium` on `StateManifold n m` for
     every trajectory starting from any lift of a nearby manifold point.
4. **Two-grid example (`HybridGrid.sampleTwoGridBalanced_localAsymptoticStability`)**:
   instantiation on the non-synchronous balanced two-grid witness `sampleTwoGridBalanced`.

## Main declarations

* `HybridGrid.exists_quadratic_bounds_lasalleV_closedBall`
* `HybridGrid.exists_lift_dist_le_of_StateManifold`
* `HybridGrid.localStability_liftedDesiredEquilibrium_of_stabilityCond`
* `HybridGrid.localAsymptoticStability_liftedDesiredEquilibrium_of_stabilityCond`
* `HybridGrid.localStability_desiredEquilibrium_of_stabilityCond`
* `HybridGrid.localAsymptoticStability_desiredEquilibrium_of_stabilityCond`
* `HybridGrid.sampleTwoGridBalanced_localAsymptoticStability`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`), Section III.B:
  - Corollary 1 (lines 661–666): local asymptotic stability of
    $x_{\mathrm{s}}^\star$.
-/

public section

open Filter Metric Real Set Topology

namespace Papers.arxiv_2203_12256

open scoped Papers.arxiv_2203_12256

namespace HybridGrid

section QuadraticBoundsAndLifting

variable {n m : ℕ} (p : HybridGrid n m)

private lemma dist_sq_liftedDesiredEquilibrium (x : FullState n m) :
    dist x p.liftedDesiredEquilibrium ^ 2 =
      (∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2) +
        ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, ← deltaOf_eq, ← deltaOf_eq,
      deltaOf_liftedDesiredEquilibrium]
  · rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, ← nonAnglePart_apply, ← nonAnglePart_apply,
      nonAnglePart_liftedDesiredEquilibrium]

private lemma angle_term_bounds_of_abs_le_pi (j : Fin n) {d : ℝ} (hd : |d| ≤ Real.pi) :
    (2 / (p.eta j * Real.pi ^ 2)) * d ^ 2 ≤
        2 * ((2 / p.eta j) * (1 - Real.cos (d / 2))) ∧
      2 * ((2 / p.eta j) * (1 - Real.cos (d / 2))) ≤ (1 / (2 * p.eta j)) * d ^ 2 := by
  have hη : 0 < p.eta j := p.heta j
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : 1 - Real.cos (d / 2) = 2 * Real.sin (d / 4) ^ 2 := by
    have h2 := Real.cos_two_mul (d / 4)
    have h1 := Real.cos_sq_add_sin_sq (d / 4)
    rw [show 2 * (d / 4) = d / 2 by ring] at h2
    linarith
  have hval : 2 * ((2 / p.eta j) * (1 - Real.cos (d / 2))) =
      (8 / p.eta j) * Real.sin (d / 4) ^ 2 := by
    rw [hcos]; ring
  have hsin_low : (2 / Real.pi) * |d / 4| ≤ |Real.sin (d / 4)| := by
    refine Real.mul_abs_le_abs_sin ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hsin_sq_low : d ^ 2 / (4 * Real.pi ^ 2) ≤ Real.sin (d / 4) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (2 / Real.pi) * |d / 4|) hsin_low 2
    rw [sq_abs] at hsq
    have hid : ((2 / Real.pi) * |d / 4|) ^ 2 = d ^ 2 / (4 * Real.pi ^ 2) := by
      rw [mul_pow, sq_abs]; ring
    linarith
  have hsin_sq_high : Real.sin (d / 4) ^ 2 ≤ d ^ 2 / 16 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := d / 4)) 2
    rw [sq_abs, sq_abs] at hsq
    linarith [show (d / 4) ^ 2 = d ^ 2 / 16 by ring]
  rw [hval]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hsin_sq_low (by positivity : 0 ≤ 8 / p.eta j)
    have heq : (8 / p.eta j) * (d ^ 2 / (4 * Real.pi ^ 2)) =
        (2 / (p.eta j * Real.pi ^ 2)) * d ^ 2 := by
      have hη0 := hη.ne'; have hpi0 := hpi.ne'
      field_simp; ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hsin_sq_high (by positivity : 0 ≤ 8 / p.eta j)
    have heq : (8 / p.eta j) * (d ^ 2 / 16) = (1 / (2 * p.eta j)) * d ^ 2 := by
      have hη0 := hη.ne'
      field_simp; ring
    linarith

/-- On the closed ball `closedBall p.liftedDesiredEquilibrium π` in `FullState n m`, the LaSalle
function `p.lasalleV` admits uniform positive quadratic lower and upper bounds in the Euclidean
distance to `p.liftedDesiredEquilibrium`. -/
theorem exists_quadratic_bounds_lasalleV_closedBall :
    ∃ cLow cHigh : ℝ, 0 < cLow ∧ 0 < cHigh ∧
      ∀ x ∈ closedBall p.liftedDesiredEquilibrium Real.pi,
        cLow * dist x p.liftedDesiredEquilibrium ^ 2 ≤ p.lasalleV x ∧
          p.lasalleV x ≤ cHigh * dist x p.liftedDesiredEquilibrium ^ 2 := by
  obtain ⟨cH, hcH, hH_lower⟩ := p.exists_pos_mul_norm_sq_le_energyH
  obtain ⟨CH, hCH, hH_upper⟩ := p.exists_energyH_le_mul_norm_sq
  have hAng : ∃ cA CA : ℝ, 0 < cA ∧ 0 < CA ∧
      ∀ j : Fin n, cA ≤ 2 / (p.eta j * Real.pi ^ 2) ∧ 1 / (2 * p.eta j) ≤ CA := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨jMin, -, hjMin⟩ := (Finset.univ : Finset (Fin n)).exists_min_image
        (fun j ↦ 2 / (p.eta j * Real.pi ^ 2)) Finset.univ_nonempty
      obtain ⟨jMax, -, hjMax⟩ := (Finset.univ : Finset (Fin n)).exists_max_image
        (fun j ↦ 1 / (2 * p.eta j)) Finset.univ_nonempty
      refine ⟨2 / (p.eta jMin * Real.pi ^ 2), 1 / (2 * p.eta jMax), ?_, ?_, fun j ↦ ?_⟩
      · exact div_pos two_pos (mul_pos (p.heta jMin) (sq_pos_of_pos Real.pi_pos))
      · exact div_pos one_pos (mul_pos two_pos (p.heta jMax))
      · exact ⟨hjMin j (Finset.mem_univ j), hjMax j (Finset.mem_univ j)⟩
    · exact ⟨1, 1, one_pos, one_pos, fun j ↦ False.elim (hn ⟨j⟩)⟩
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := hAng
  refine ⟨min cA cH, max CA CH, lt_min hcA hcH, lt_max_of_lt_left hCA, fun x hx ↦ ?_⟩
  have hdist_sq := p.dist_sq_liftedDesiredEquilibrium x
  have hx_dist : dist x p.liftedDesiredEquilibrium ^ 2 ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hx) 2
  have hδ_le_pi : ∀ j : Fin n, |deltaOf x j - p.deltaR j| ≤ Real.pi := fun j ↦ by
    have hj_sq : |deltaOf x j - p.deltaR j| ^ 2 ≤ Real.pi ^ 2 := by
      rw [sq_abs]
      have hterm : (deltaOf x j - p.deltaR j) ^ 2 ≤
          ∑ i : Fin n, (deltaOf x i - p.deltaR i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin n ↦ (deltaOf x i - p.deltaR i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg ‖nonAnglePart x - p.refNonAngleEq‖]
    nlinarith [abs_nonneg (deltaOf x j - p.deltaR j), Real.pi_pos]
  have hS_bounds :
      cA * ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2 ≤
          p.anglePotentialS (fun j ↦ deltaOf x j - p.deltaR j) ∧
        p.anglePotentialS (fun j ↦ deltaOf x j - p.deltaR j) ≤
          CA * ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2 := by
    rw [p.anglePotentialS_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      have hb := (p.angle_term_bounds_of_abs_le_pi j (hδ_le_pi j)).1
      have hc := mul_le_mul_of_nonneg_right (hA j).1 (sq_nonneg (deltaOf x j - p.deltaR j))
      exact hc.trans hb
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      have hb := (p.angle_term_bounds_of_abs_le_pi j (hδ_le_pi j)).2
      have hc := mul_le_mul_of_nonneg_right (hA j).2 (sq_nonneg (deltaOf x j - p.deltaR j))
      exact hb.trans hc
  have hH_low := hH_lower (nonAnglePart x - p.refNonAngleEq)
  have hH_up := hH_upper (nonAnglePart x - p.refNonAngleEq)
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_nonneg : 0 ≤ ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 := sq_nonneg _
  rw [p.lasalleV_def, hdist_sq]
  constructor
  · have h1 : min cA cH * ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2 ≤
        cA * ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hsum_nonneg
    have h2 : min cA cH * ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 ≤
        cH * ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_nonneg
    linarith [hS_bounds.1]
  · have h1 : CA * ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2 ≤
        max CA CH * ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nonneg
    have h2 : CH * ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 ≤
        max CA CH * ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnorm_nonneg
    linarith [hS_bounds.2]

/-- Every state `z : StateManifold n m` admits a lifted representative `x : FullState n m`
projecting to `z`, realizing the `4π`-circle distance to `p.deltaR j` on every angle coordinate,
and satisfying `dist x p.liftedDesiredEquilibrium ≤ √(n + 1) * dist z p.desiredEquilibrium`. -/
theorem exists_lift_dist_le_of_StateManifold (z : StateManifold n m) :
    ∃ x : FullState n m,
      projectState x = z ∧
      (∀ j : Fin n, |deltaOf x j - p.deltaR j| =
        dist (z.1 j) (p.deltaR j : AddCircle (4 * Real.pi))) ∧
      nonAnglePart x = z.2 ∧
      dist x p.liftedDesiredEquilibrium ≤ Real.sqrt (n + 1) * dist z p.desiredEquilibrium := by
  let d : Fin n → ℝ := fun j ↦
    (AddCircle.equivIco (4 * Real.pi) (-(2 * Real.pi))
      (z.1 j - (p.deltaR j : AddCircle (4 * Real.pi))) : ℝ)
  let x : FullState n m := toFullState (fun j ↦ p.deltaR j + d j) z.2
  have hd_coe : ∀ j : Fin n,
      (d j : AddCircle (4 * Real.pi)) = z.1 j - (p.deltaR j : AddCircle (4 * Real.pi)) :=
    fun j ↦ AddCircle.coe_equivIco
  have hproj : projectState x = z := by
    rw [projectState_def]
    refine Prod.ext (funext fun j ↦ ?_) (nonAnglePart_toFullState _ _)
    dsimp only
    rw [deltaOf_toFullState, AddCircle.coe_add, hd_coe j, add_sub_cancel]
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdist_ang : ∀ j : Fin n, |deltaOf x j - p.deltaR j| =
      dist (z.1 j) (p.deltaR j : AddCircle (4 * Real.pi)) := fun j ↦ by
    have hd_mem := (AddCircle.equivIco (4 * Real.pi) (-(2 * Real.pi))
      (z.1 j - (p.deltaR j : AddCircle (4 * Real.pi)))).2
    have hd_abs : |d j| ≤ 2 * Real.pi := abs_le.mpr ⟨hd_mem.1, by linarith [hd_mem.2]⟩
    have hnorm : ‖(d j : AddCircle (4 * Real.pi))‖ = |d j| :=
      (AddCircle.norm_coe_eq_abs_iff (4 * Real.pi) h4pi).mpr (by
        rw [abs_of_pos (by positivity : 0 < 4 * Real.pi)]
        linarith)
    have hsub : deltaOf x j - p.deltaR j = d j := by
      rw [deltaOf_toFullState]; ring
    rw [hsub, dist_eq_norm, ← hd_coe j, hnorm]
  have hnonang : nonAnglePart x = z.2 := nonAnglePart_toFullState _ _
  have hdes_eq : p.desiredEquilibrium =
      (fun j ↦ (p.deltaR j : AddCircle (4 * Real.pi)), p.refNonAngleEq) := by
    rw [← p.projectState_liftedDesiredEquilibrium, projectState_def,
      nonAnglePart_liftedDesiredEquilibrium]
    refine Prod.ext (funext fun j ↦ ?_) rfl
    dsimp only
    rw [deltaOf_liftedDesiredEquilibrium]
  have hdist_le :
      dist x p.liftedDesiredEquilibrium ≤ Real.sqrt (n + 1) * dist z p.desiredEquilibrium := by
    have hcoord_le : ∀ j : Fin n,
        (deltaOf x j - p.deltaR j) ^ 2 ≤ dist z p.desiredEquilibrium ^ 2 := fun j ↦ by
      have h1 : |deltaOf x j - p.deltaR j| ≤ dist z p.desiredEquilibrium := by
        rw [hdist_ang j]
        have hdes1 : (p.deltaR j : AddCircle (4 * Real.pi)) = p.desiredEquilibrium.1 j := by
          rw [hdes_eq]
        rw [hdes1, Prod.dist_eq]
        exact (dist_le_pi_dist z.1 p.desiredEquilibrium.1 j).trans (le_max_left _ _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hy_le : ‖nonAnglePart x - p.refNonAngleEq‖ ^ 2 ≤ dist z p.desiredEquilibrium ^ 2 := by
      have h1 : ‖nonAnglePart x - p.refNonAngleEq‖ ≤ dist z p.desiredEquilibrium := by
        rw [hnonang, ← dist_eq_norm]
        have hdes2 : p.refNonAngleEq = p.desiredEquilibrium.2 := by rw [hdes_eq]
        rw [hdes2, Prod.dist_eq]
        exact le_max_right _ _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq_le : dist x p.liftedDesiredEquilibrium ^ 2 ≤
        ((n : ℝ) + 1) * dist z p.desiredEquilibrium ^ 2 := by
      rw [p.dist_sq_liftedDesiredEquilibrium x]
      have hsum_le : (∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2) ≤
          (n : ℝ) * dist z p.desiredEquilibrium ^ 2 := by
        calc ∑ j : Fin n, (deltaOf x j - p.deltaR j) ^ 2
            ≤ ∑ _ : Fin n, dist z p.desiredEquilibrium ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hcoord_le j
          _ = (n : ℝ) * dist z p.desiredEquilibrium ^ 2 := by simp
      linarith
    calc dist x p.liftedDesiredEquilibrium
        = Real.sqrt (dist x p.liftedDesiredEquilibrium ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (((n : ℝ) + 1) * dist z p.desiredEquilibrium ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((n : ℝ) + 1) * Real.sqrt (dist z p.desiredEquilibrium ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (n + 1) * dist z p.desiredEquilibrium := by rw [Real.sqrt_sq dist_nonneg]
  exact ⟨x, hproj, hdist_ang, hnonang, hdist_le⟩

end QuadraticBoundsAndLifting

section LiftedLocalStability

variable {n m : ℕ} (p : HybridGrid n m)

private lemma stay_ball_of_lasalleV_lt (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {cLow : ℝ}
    (hlow : ∀ x ∈ closedBall p.liftedDesiredEquilibrium Real.pi,
      cLow * dist x p.liftedDesiredEquilibrium ^ 2 ≤ p.lasalleV x)
    {r : ℝ} (hr_le : r ≤ Real.pi)
    {γ : ℝ → FullState n m} (hγ : IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0))
    (h0_lt : dist (γ 0) p.liftedDesiredEquilibrium < r)
    (hV0_lt : p.lasalleV (γ 0) < cLow * r ^ 2) :
    ∀ t ∈ Ici (0 : ℝ), dist (γ t) p.liftedDesiredEquilibrium < r := by
  obtain ⟨γ', hγ'0, -, hV_le', huniq⟩ :=
    p.existsUnique_globalForward_of_stabilityCond hreg hstab (γ 0)
  have heq : EqOn γ γ' (Ici 0) := huniq γ rfl hγ
  intro t ht
  by_contra hnot
  push Not at hnot
  have hcont : ContinuousOn (fun s ↦ dist (γ s) p.liftedDesiredEquilibrium) (Icc 0 t) :=
    (continuous_id.dist continuous_const).comp_continuousOn
      fun s hs ↦ ((hγ s hs.1).continuousWithinAt).mono (fun _ hq ↦ hq.1)
  have hmem : r ∈ Icc (dist (γ 0) p.liftedDesiredEquilibrium)
      (dist (γ t) p.liftedDesiredEquilibrium) := ⟨h0_lt.le, hnot⟩
  obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht hcont hmem
  have hs_cb : γ s ∈ closedBall p.liftedDesiredEquilibrium Real.pi :=
    mem_closedBall.mpr (hs_eq.le.trans hr_le)
  have hlow_s := hlow (γ s) hs_cb
  dsimp only at hs_eq
  rw [hs_eq] at hlow_s
  have hV_s : p.lasalleV (γ s) ≤ p.lasalleV (γ 0) := by
    rw [heq hs.1]
    exact hV_le' s hs.1
  linarith

/-- **Lyapunov stability of the lifted desired equilibrium**: under `IsRegulated` and
`HasStabilityCond`, for every `ε > 0` there exists `δ > 0` such that every forward integral curve
starting inside `ball p.liftedDesiredEquilibrium δ` remains inside
`ball p.liftedDesiredEquilibrium ε` for all `t ≥ 0`. -/
theorem localStability_liftedDesiredEquilibrium_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ : FullState n m,
      dist x₀ p.liftedDesiredEquilibrium < δ →
      ∀ γ : ℝ → FullState n m, γ 0 = x₀ →
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
        ∀ t ∈ Ici (0 : ℝ), dist (γ t) p.liftedDesiredEquilibrium < ε := by
  obtain ⟨cLow, cHigh, hcLow, hcHigh, hbounds⟩ :=
    p.exists_quadratic_bounds_lasalleV_closedBall
  intro ε hε
  let r : ℝ := min ε Real.pi
  have hr_pos : 0 < r := lt_min hε Real.pi_pos
  have hr_le_pi : r ≤ Real.pi := min_le_right _ _
  have hr_le_eps : r ≤ ε := min_le_left _ _
  let δ : ℝ := min (r / 2) (r * Real.sqrt (cLow / (2 * cHigh)))
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos)
    (mul_pos hr_pos (Real.sqrt_pos.mpr (div_pos hcLow (mul_pos two_pos hcHigh))))
  refine ⟨δ, hδ_pos, fun x₀ hx₀ γ hγ0 hγ t ht ↦ ?_⟩
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have h0_lt : dist (γ 0) p.liftedDesiredEquilibrium < r := by
    rw [hγ0]; exact hx₀.trans hδ_lt_r
  have h0_cb : γ 0 ∈ closedBall p.liftedDesiredEquilibrium Real.pi :=
    mem_closedBall.mpr (h0_lt.le.trans hr_le_pi)
  have hV0_lt : p.lasalleV (γ 0) < cLow * r ^ 2 := by
    have hup := (hbounds (γ 0) h0_cb).2
    have hsq0 : dist (γ 0) p.liftedDesiredEquilibrium ^ 2 < δ ^ 2 := by
      rw [hγ0]
      exact pow_lt_pow_left₀ hx₀ dist_nonneg two_ne_zero
    have hδ_le : δ ≤ r * Real.sqrt (cLow / (2 * cHigh)) := min_le_right _ _
    have hδ_sq : δ ^ 2 ≤ r ^ 2 * (cLow / (2 * cHigh)) := by
      calc δ ^ 2 ≤ (r * Real.sqrt (cLow / (2 * cHigh))) ^ 2 :=
            pow_le_pow_left₀ hδ_pos.le hδ_le 2
        _ = r ^ 2 * Real.sqrt (cLow / (2 * cHigh)) ^ 2 := by ring
        _ = r ^ 2 * (cLow / (2 * cHigh)) := by rw [Real.sq_sqrt (by positivity)]
    have hcH_lt : cHigh * δ ^ 2 ≤ (cLow * r ^ 2) / 2 := by
      have hc : cHigh * (r ^ 2 * (cLow / (2 * cHigh))) = (cLow * r ^ 2) / 2 := by
        have hch0 := hcHigh.ne'; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hδ_sq hcHigh.le]
    have hc_pos : 0 < cLow * r ^ 2 := mul_pos hcLow (sq_pos_of_pos hr_pos)
    nlinarith [mul_lt_mul_of_pos_left hsq0 hcHigh]
  exact (p.stay_ball_of_lasalleV_lt hreg hstab (fun x hx ↦ (hbounds x hx).1)
    hr_le_pi hγ h0_lt hV0_lt t ht).trans_le hr_le_eps

/-- **Local asymptotic stability of the lifted desired equilibrium**: under `IsRegulated` and
`HasStabilityCond`, `p.liftedDesiredEquilibrium` is an equilibrium of `p.vectorField`, is Lyapunov
stable, and attracts all forward solutions starting in a sufficiently small neighborhood. -/
theorem localAsymptoticStability_liftedDesiredEquilibrium_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    p.vectorField p.liftedDesiredEquilibrium = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x₀ : FullState n m,
      dist x₀ p.liftedDesiredEquilibrium < δ →
      ∀ γ : ℝ → FullState n m, γ 0 = x₀ →
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
        ∀ t ∈ Ici (0 : ℝ), dist (γ t) p.liftedDesiredEquilibrium < ε) ∧
    (∃ δ > 0, ∀ x₀ : FullState n m,
      dist x₀ p.liftedDesiredEquilibrium < δ →
      ∀ γ : ℝ → FullState n m, γ 0 = x₀ →
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
        Tendsto γ atTop (𝓝 p.liftedDesiredEquilibrium)) := by
  have hlyap := p.localStability_liftedDesiredEquilibrium_of_stabilityCond hreg hstab
  obtain ⟨δ, hδ_pos, hstay⟩ := hlyap Real.pi Real.pi_pos
  refine ⟨p.isEquilibrium_of_mem_liftedEquilibriumSet hreg
    p.liftedDesiredEquilibrium_mem_liftedEquilibriumSet, hlyap, ⟨δ, hδ_pos, ?_⟩⟩
  intro x₀ hx₀ γ hγ0 hγ
  obtain ⟨xStar, hxStar, hpt⟩ :=
    p.exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond hreg hstab hγ
  have heq : xStar = p.liftedDesiredEquilibrium := by
    by_contra hne
    have hsep := p.dist_ge_two_pi_of_mem_liftedEquilibriumSet_ne
      hxStar p.liftedDesiredEquilibrium_mem_liftedEquilibriumSet hne
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hpt Real.pi Real.pi_pos
    set T : ℝ := max T0 0
    have hT_nonneg : T ∈ Ici (0 : ℝ) := le_max_right T0 0
    have h1 : dist (γ T) xStar < Real.pi := hT0 T (le_max_left T0 0)
    have h2 : dist (γ T) p.liftedDesiredEquilibrium < Real.pi :=
      hstay x₀ hx₀ γ hγ0 hγ T hT_nonneg
    have htri := dist_triangle xStar (γ T) p.liftedDesiredEquilibrium
    rw [dist_comm xStar (γ T)] at htri
    linarith
  rwa [← heq]

end LiftedLocalStability

section ManifoldLocalStability

variable {n m : ℕ} (p : HybridGrid n m)

/-- **Lyapunov stability of the desired equilibrium on `StateManifold n m`**: under `IsRegulated`
and `HasStabilityCond`, for every `ε > 0` there exists `δ > 0` such that every forward integral
curve starting at any lift of a manifold state `z₀ ∈ ball p.desiredEquilibrium δ` projects inside
`ball p.desiredEquilibrium ε` for all `t ≥ 0`. -/
theorem localStability_desiredEquilibrium_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    ∀ ε > 0, ∃ δ > 0, ∀ z₀ : StateManifold n m,
      dist z₀ p.desiredEquilibrium < δ →
      ∀ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
        projectState (γ 0) = z₀ →
        ∀ t ∈ Ici (0 : ℝ), dist (projectState (γ t)) p.desiredEquilibrium < ε := by
  intro ε hε
  obtain ⟨δF, hδF_pos, hstabF⟩ :=
    p.localStability_liftedDesiredEquilibrium_of_stabilityCond hreg hstab ε hε
  have hsq_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨δF / Real.sqrt (n + 1), div_pos hδF_pos hsq_pos, fun z₀ hz₀ γ hγ hproj0 t ht ↦ ?_⟩
  obtain ⟨x₀', hx₀'_proj, -, -, hx₀'_dist⟩ := p.exists_lift_dist_le_of_StateManifold z₀
  have hx₀'_lt : dist x₀' p.liftedDesiredEquilibrium < δF := by
    calc dist x₀' p.liftedDesiredEquilibrium
        ≤ Real.sqrt (n + 1) * dist z₀ p.desiredEquilibrium := hx₀'_dist
      _ < Real.sqrt (n + 1) * (δF / Real.sqrt (n + 1)) := mul_lt_mul_of_pos_left hz₀ hsq_pos
      _ = δF := mul_div_cancel₀ δF hsq_pos.ne'
  obtain ⟨γ', hγ'0, hγ'_deriv, -, -⟩ :=
    p.existsUnique_globalForward_of_stabilityCond hreg hstab x₀'
  have hγ'_ic : IsIntegralCurveOn γ' (fun _ w ↦ p.vectorField w) (Ici 0) :=
    fun s hs ↦ (hγ'_deriv s hs).hasDerivWithinAt
  have hproj_γ'0 : projectState (γ 0) = projectState (γ' 0) := by
    rw [hproj0, hγ'0, hx₀'_proj]
  obtain ⟨-, -, hproj_eq⟩ := p.eqOn_Ici_of_projectState_eq hγ hγ'_ic hproj_γ'0
  rw [hproj_eq t ht, ← p.projectState_liftedDesiredEquilibrium]
  exact (dist_projectState_le (γ' t) p.liftedDesiredEquilibrium).trans_lt
    (hstabF x₀' hx₀'_lt γ' hγ'0 hγ'_ic t ht)

/-- **Local asymptotic stability of `desiredEquilibrium` on `StateManifold n m`**: under
`IsRegulated` and `HasStabilityCond`, `p.desiredEquilibrium ∈ p.equilibriumSet` is Lyapunov
stable on `StateManifold n m` and locally attractive along projections of forward solutions from
arbitrary lifts of nearby manifold initial states. -/
theorem localAsymptoticStability_desiredEquilibrium_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) :
    p.desiredEquilibrium ∈ p.equilibriumSet ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z₀ : StateManifold n m,
      dist z₀ p.desiredEquilibrium < δ →
      ∀ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
        projectState (γ 0) = z₀ →
        ∀ t ∈ Ici (0 : ℝ), dist (projectState (γ t)) p.desiredEquilibrium < ε) ∧
    (∃ δ > 0, ∀ z₀ : StateManifold n m,
      dist z₀ p.desiredEquilibrium < δ →
      ∀ γ : ℝ → FullState n m,
        IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
        projectState (γ 0) = z₀ →
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium)) := by
  obtain ⟨-, -, δF, hδF_pos, hattrF⟩ :=
    p.localAsymptoticStability_liftedDesiredEquilibrium_of_stabilityCond hreg hstab
  have hsq_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨p.desiredEquilibrium_mem_equilibriumSet,
    p.localStability_desiredEquilibrium_of_stabilityCond hreg hstab,
    ⟨δF / Real.sqrt (n + 1), div_pos hδF_pos hsq_pos, fun z₀ hz₀ γ hγ hproj0 ↦ ?_⟩⟩
  obtain ⟨x₀', hx₀'_proj, -, -, hx₀'_dist⟩ := p.exists_lift_dist_le_of_StateManifold z₀
  have hx₀'_lt : dist x₀' p.liftedDesiredEquilibrium < δF := by
    calc dist x₀' p.liftedDesiredEquilibrium
        ≤ Real.sqrt (n + 1) * dist z₀ p.desiredEquilibrium := hx₀'_dist
      _ < Real.sqrt (n + 1) * (δF / Real.sqrt (n + 1)) := mul_lt_mul_of_pos_left hz₀ hsq_pos
      _ = δF := mul_div_cancel₀ δF hsq_pos.ne'
  obtain ⟨γ', hγ'0, hγ'_deriv, -, -⟩ :=
    p.existsUnique_globalForward_of_stabilityCond hreg hstab x₀'
  have hγ'_ic : IsIntegralCurveOn γ' (fun _ w ↦ p.vectorField w) (Ici 0) :=
    fun s hs ↦ (hγ'_deriv s hs).hasDerivWithinAt
  have hproj_γ'0 : projectState (γ 0) = projectState (γ' 0) := by
    rw [hproj0, hγ'0, hx₀'_proj]
  obtain ⟨-, -, hproj_eq⟩ := p.eqOn_Ici_of_projectState_eq hγ hγ'_ic hproj_γ'0
  have htend' : Tendsto (fun t ↦ projectState (γ' t)) atTop (𝓝 p.desiredEquilibrium) := by
    rw [← p.projectState_liftedDesiredEquilibrium]
    exact continuous_projectState.continuousAt.tendsto.comp
      (hattrF x₀' hx₀'_lt γ' hγ'0 hγ'_ic)
  exact htend'.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hproj_eq t ht).symm⟩)

end ManifoldLocalStability

section SampleWitness

/-- Corollary 1 instantiated on `sampleTwoGridBalanced`
(`ω_r = (50, 60)`), both on `FullState 2 1` and on `StateManifold 2 1`. -/
theorem sampleTwoGridBalanced_localAsymptoticStability :
    (sampleTwoGridBalanced.vectorField sampleTwoGridBalanced.liftedDesiredEquilibrium = 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : FullState 2 1,
        dist x₀ sampleTwoGridBalanced.liftedDesiredEquilibrium < δ →
        ∀ γ : ℝ → FullState 2 1, γ 0 = x₀ →
          IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) →
          ∀ t ∈ Ici (0 : ℝ), dist (γ t) sampleTwoGridBalanced.liftedDesiredEquilibrium < ε) ∧
      (∃ δ > 0, ∀ x₀ : FullState 2 1,
        dist x₀ sampleTwoGridBalanced.liftedDesiredEquilibrium < δ →
        ∀ γ : ℝ → FullState 2 1, γ 0 = x₀ →
          IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) →
          Tendsto γ atTop (𝓝 sampleTwoGridBalanced.liftedDesiredEquilibrium))) ∧
    (sampleTwoGridBalanced.desiredEquilibrium ∈ sampleTwoGridBalanced.equilibriumSet ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z₀ : StateManifold 2 1,
        dist z₀ sampleTwoGridBalanced.desiredEquilibrium < δ →
        ∀ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) →
          projectState (γ 0) = z₀ →
          ∀ t ∈ Ici (0 : ℝ),
            dist (projectState (γ t)) sampleTwoGridBalanced.desiredEquilibrium < ε) ∧
      (∃ δ > 0, ∀ z₀ : StateManifold 2 1,
        dist z₀ sampleTwoGridBalanced.desiredEquilibrium < δ →
        ∀ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ sampleTwoGridBalanced.vectorField w) (Ici 0) →
          projectState (γ 0) = z₀ →
          Tendsto (fun t ↦ projectState (γ t)) atTop
            (𝓝 sampleTwoGridBalanced.desiredEquilibrium))) :=
  ⟨sampleTwoGridBalanced.localAsymptoticStability_liftedDesiredEquilibrium_of_stabilityCond
      sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond,
    sampleTwoGridBalanced.localAsymptoticStability_desiredEquilibrium_of_stabilityCond
      sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond⟩

end SampleWitness

end HybridGrid

end Papers.arxiv_2203_12256

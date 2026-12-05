module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.GrowthMBtGap

/-!
# Witnesses and Counterexamples for Growth Condition `(M_B^t)`

This module formalizes concrete two-dimensional counterexamples and non-degenerate witnesses for
Section 6, Remark 6.1(1) (`\eqref{tag:MMinfREM}`–`\eqref{tag:MMsupREM}`,
`Lavrentiev_1DIM_CONVEX2.tex:1573–1586`) of Carlo Mariconda, *Avoidance of the Lavrentiev gap for
one-dimensional non autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».exists_counterexample_weak_MBt`:
  counterexample separating the existential-`ρ` reading (`∃ ρ > 0`) of `\eqref{tag:MMinfREM}` from
  `HasGrowthConditionMBt` (`∀ ρ > 0`) under all standing and local hypotheses of Remark 6.1(1).
* `Papers.«arxiv-2201.07222».exists_radiallyConvex_witness_dim2`:
  unconditional, non-degenerate two-dimensional witness jointly inhabiting all standing hypotheses,
  Lavrentiev gap and phenomenon avoidance, and Growth Condition `(M_B^t)` along a non-constant
  trajectory.

## Source correspondence

* Section 6 (Remark 6.1(1), `\eqref{tag:MMinfREM}`–`\eqref{tag:MMsupREM}`,
  `Lavrentiev_1DIM_CONVEX2.tex:1573–1586`):
  `exists_counterexample_weak_MBt`, `exists_radiallyConvex_witness_dim2`.

## Formalization notes

In Remark 6.1(1) (`Lavrentiev_1DIM_CONVEX2.tex:1573`), the printed condition writes "for some ...
`ρ > 0`" instead of `∀ ρ > 0`. `exists_counterexample_weak_MBt` exhibits a lower semicontinuous,
radially convex, boundary-divergent Lagrangian on `[0, 1] × {‖z‖ < 1} × ℝ²` with a genuine
perspective subgradient selection `P ∈ perspectiveSubdiff Λ` satisfying `\eqref{tag:MMsupREM}` and
vacuously satisfying the existential-`ρ` bound at `ρ = 3`, yet failing `HasGrowthConditionMBt` at
`ρ = 1 / 2`. `exists_radiallyConvex_witness_dim2` provides a non-degenerate two-dimensional witness
on `[1, 3]` with proper state constraint `S ≠ univ`, non-constant trajectory
`y(s) = s • single 0 1`, non-constant weight `Ψ(s, z) = ENNReal.ofReal (1 + s)`, and
extended-valued radially convex Lagrangian on `{‖z‖ < 25}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Witnesses and Counterexamples for Growth Condition `(M_B^t)` -/

section GrowthConditionMBtWitnesses

/-- Genuine counterexample separating the existential-`ρ` reading (`∃ ρ > 0`) of
`\eqref{tag:MMinfREM}` from `HasGrowthConditionMBt` (`∀ ρ > 0`) under all standing and local
hypotheses of Remark 6.1(1) (`LowerSemicontinuous`, `IsFactoredLagrangianOn`, `HasConditionSOn`,
`HasStructurePropsOn`, `HasConditionDOn`, `TendstoTopAtDomBoundary`, finite-energy trajectory,
`P ∈ perspectiveSubdiff Λ` everywhere on `effectiveDom`, and `\eqref{tag:MMsupREM}`): on `[0, 1]`
with `n = 2`, `Ψ ≡ 1`, `y ≡ 0`, `d = euclidDistLike`, `Λ(s, z, v) = (1 - ‖z‖)⁻¹ +`
`(if v 1 = 0 then 0 else ‖v‖ ^ 3 / |v 1|)` on `{‖z‖ < 1}` (`⊤` elsewhere), and
`P(s, z, v) = (1 - ‖z‖)⁻¹ - (if v 1 = 0 then 0 else ‖v‖ ^ 3 / |v 1|)` satisfy the existential-`ρ`
lower bound vacuously at `ρ = 3`, yet fail `HasGrowthConditionMBt` at `ρ = 1 / 2`. -/
theorem exists_counterexample_weak_MBt :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (P : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ),
      let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
      IsFactoredLagrangianOn 0 1 Λ Ψ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        LowerSemicontinuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          Λ (s, q.1, q.2))) ∧
      HasConditionSOn 1 0 1 Λ ∧
      HasStructurePropsOn 0 1 Λ ∧
      HasConditionDOn 0 1 Λ euclidDistLike ∧
      TendstoTopAtDomBoundary 0 1 Λ euclidDistLike (Icc (0 : ℝ) 1 ×ˢ (y '' Icc 0 1)) ∧
      y ∈ twoEndpointTraj 1 0 1 0 0 Set.univ ∧
      factoredEnergy 0 1 Λ Ψ y < ⊤ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z v, (s, z, v) ∈ effectiveDom 0 1 Λ →
        P (s, z, v) ∈ perspectiveSubdiff Λ s z v) ∧
      (∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ,
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 2),
          ν₀ ≤ ‖v‖ → (s, z, v) ∈ effectiveDom 0 1 Λ → P (s, z, v) ≤ M_sup) ∧
      (∃ lam : ℝ, (∫ s in Icc (0 : ℝ) 1, ‖deriv y s‖) / (1 - 0) < lam ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∃ m_inf : ℝ,
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 2),
            ‖v‖ < lam → (s, z, v) ∈ effectiveDom 0 1 Λ →
            ENNReal.ofReal ρ ≤ setDistLike euclidDistLike (s, z, v) (ambientDomCompl 0 1 Λ) →
            m_inf ≤ P (s, z, v)) ∧
      ¬ HasGrowthConditionMBt 0 1 Λ euclidDistLike y P := by
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦
    if ‖z‖ < 1 then ENNReal.ofReal (1 - ‖z‖)⁻¹ else ⊤
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    if v 1 = 0 then 0 else ‖v‖ ^ 3 / |v 1|
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (g₂ v)
  let Λ₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p ↦
    if ‖p.1‖ < 1 then ENNReal.ofReal ((1 - ‖p.1‖)⁻¹ + g₂ p.2) else ⊤
  let Λ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun ω ↦ Λ₀ ω.2
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun _ ↦ 1
  let P : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦
    (1 - ‖ω.2.1‖)⁻¹ - g₂ ω.2.2
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hg₂_nn : ∀ v, 0 ≤ g₂ v := fun v ↦ by dsimp [g₂]; split_ifs <;> positivity
  have hg₂_smul : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)), 0 < r →
      g₂ (r • v) = r ^ 2 * g₂ v := fun r v hr ↦ by
    by_cases hv1 : v 1 = 0
    · simp [g₂, hv1]
    · suffices h : ‖r • v‖ ^ 3 / |(r • v) 1| = r ^ 2 * (‖v‖ ^ 3 / |v 1|) by
        simpa [g₂, hv1, hr.ne'] using h
      simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
      have habs : 0 < |v 1| := abs_pos.mpr hv1
      field_simp [hr.ne', habs.ne']
  have hz_of_dom : ∀ {s z v}, (s, z, v) ∈ effectiveDom 0 1 Λ → ‖z‖ < 1 := by
    intro s z v hdom
    have hfin := (mem_effectiveDom_iff.mp hdom).2
    dsimp [Λ, Λ₀] at hfin; by_contra hnot; simp [hnot] at hfin
  have hf₁_lsc : LowerSemicontinuous f₁ := lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ by
    rcases eq_or_ne r ⊤ with rfl | hr_ne
    · rw [show f₁ ⁻¹' Ioi ⊤ = ∅ by ext z; simp]; exact isOpen_empty
    · have hpre : f₁ ⁻¹' Ioi r = {z | r.toReal * (1 - ‖z‖) < 1} := by
        ext z; simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]; dsimp [f₁]
        by_cases hz : ‖z‖ < 1
        · simp only [hz, ↓reduceIte, ENNReal.lt_ofReal_iff_toReal_lt hr_ne, inv_eq_one_div,
            lt_div_iff₀ (sub_pos.mpr hz)]
        · simp only [hz, ↓reduceIte]
          have hmul : r.toReal * (1 - ‖z‖) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.mpr (not_lt.mp hz))
          exact ⟨fun _ ↦ hmul.trans_lt zero_lt_one, fun _ ↦ lt_top_iff_ne_top.mpr hr_ne⟩
      rw [hpre]; exact isOpen_lt (continuous_const.mul (continuous_const.sub continuous_norm))
        continuous_const
  have hf₂_lsc : LowerSemicontinuous f₂ := lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ by
    rcases eq_or_ne r ⊤ with rfl | hr_ne
    · rw [show f₂ ⁻¹' Ioi ⊤ = ∅ by ext v; simp [f₂]]; exact isOpen_empty
    · have hpre : f₂ ⁻¹' Ioi r = {v | v 1 ≠ 0 ∧ r.toReal * |v 1| < ‖v‖ ^ 3} := by
        ext v; simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]; dsimp [f₂, g₂]
        by_cases hv1 : v 1 = 0
        · simp [hv1]
        · simp only [hv1, ↓reduceIte, not_false_eq_true, true_and,
            ENNReal.lt_ofReal_iff_toReal_lt hr_ne, lt_div_iff₀ (abs_pos.mpr hv1)]
      rw [hpre]
      have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      exact (isOpen_ne.preimage hcoord).inter
        (isOpen_lt (continuous_const.mul hcoord.abs) (continuous_norm.pow 3))
  have hΛ₀_lsc : LowerSemicontinuous Λ₀ := by
    have hfun : Λ₀ = fun p ↦ f₁ p.1 + f₂ p.2 := funext fun p ↦ by
      dsimp [Λ₀, f₁, f₂]; by_cases hz : ‖p.1‖ < 1
      · simp only [hz, ↓reduceIte]; exact ENNReal.ofReal_add (inv_nonneg.mpr (sub_pos.mpr hz).le)
          (hg₂_nn p.2)
      · simp only [hz, ↓reduceIte, top_add]
    rw [hfun]; exact (hf₁_lsc.comp continuous_fst).add (hf₂_lsc.comp continuous_snd)
  have hBasic : IsFactoredLagrangianOn 0 1 Λ Ψ := isFactoredLagrangianOn_iff.mpr
    ⟨hΛ₀_lsc.measurable.comp measurable_snd, measurable_const, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  have hS : HasConditionSOn 1 0 1 Λ := hasConditionSOn_of_autonomous (Λ₀ := Λ₀) fun _ _ _ ↦ rfl
  have hstar : HasStarShapedVelDom 0 1 Λ := hasStarShapedVelDom_iff.mpr fun _ _ z _ _ hv _ _ ↦ by
    dsimp [Λ, Λ₀] at hv ⊢; split_ifs at hv ⊢ <;> simp_all [ENNReal.ofReal_lt_top]
  have hrad : IsRadiallyConvexVelOn 0 1 Λ := by
    rw [isRadiallyConvexVelOn_iff]
    refine Filter.Eventually.of_forall fun s z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_
    by_cases hz : ‖z‖ < 1
    · have hval : ∀ r : ℝ, 0 < r →
          Λ (s, z, r • v) = ENNReal.ofReal ((1 - ‖z‖)⁻¹ + r ^ 2 * g₂ v) := fun r hr ↦ by
        simp only [Λ, Λ₀, hz, ↓reduceIte, hg₂_smul r v hr]
      have hr_comb : 0 < a * r₁ + b * r₂ := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simpa [show b = 1 by linarith] using hr₂
        · linarith [mul_pos ha_pos hr₁, mul_nonneg hb hr₂.le]
      have hterm_nn : ∀ r : ℝ, 0 ≤ (1 - ‖z‖)⁻¹ + r ^ 2 * g₂ v := fun r ↦
        add_nonneg (inv_nonneg.mpr (sub_pos.mpr hz).le) (mul_nonneg (sq_nonneg _) (hg₂_nn v))
      rw [hval (a * r₁ + b * r₂) hr_comb, hval r₁ hr₁, hval r₂ hr₂,
        ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (mul_nonneg ha (hterm_nn r₁)) (mul_nonneg hb (hterm_nn r₂))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
        have hid : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 = a * b * (r₁ - r₂) ^ 2 := by
          calc a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2
              = (a + b) * (a * r₁ ^ 2 + b * r₂ ^ 2) - (a * r₁ + b * r₂) ^ 2 := by rw [hab, one_mul]
            _ = a * b * (r₁ - r₂) ^ 2 := by ring
        nlinarith [mul_nonneg ha hb, sq_nonneg (r₁ - r₂)]
      have hconst : (1 - ‖z‖)⁻¹ = a * (1 - ‖z‖)⁻¹ + b * (1 - ‖z‖)⁻¹ := by
        calc (1 - ‖z‖)⁻¹ = (a + b) * (1 - ‖z‖)⁻¹ := by rw [hab, one_mul]
          _ = a * (1 - ‖z‖)⁻¹ + b * (1 - ‖z‖)⁻¹ := by ring
      nlinarith [mul_le_mul_of_nonneg_right hsq (hg₂_nn v)]
    · simp only [Λ, Λ₀, hz, ↓reduceIte]
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [show b = 1 by linarith, ENNReal.ofReal_one, one_mul, add_top]
      · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', top_add]
  have hdist_lower : ∀ (s : ℝ) (z v : EuclideanSpace ℝ (Fin 2)), (s, z, v) ∈ effectiveDom 0 1 Λ →
      ENNReal.ofReal (1 - ‖z‖) ≤ setDistLike euclidDistLike (s, z, v) (ambientDomCompl 0 1 Λ) := by
    intro s z v hdom; have hz_lt := hz_of_dom hdom
    rw [setDistLike_apply]; refine le_sInf fun x hx ↦ ?_; rcases hx with ⟨ω', hω', rfl⟩
    have hω'z : 1 ≤ ‖ω'.2.1‖ := by
      have htop := (mem_ambientDomCompl_iff.mp hω').2
      dsimp [Λ, Λ₀] at htop; by_contra! hlt; simp [hlt] at htop
    rw [euclidDistLike_apply]; refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have hsq := pow_le_pow_left₀ (sub_pos.mpr hz_lt).le
      (by linarith [norm_sub_norm_le ω'.2.1 z] : 1 - ‖z‖ ≤ ‖ω'.2.1 - z‖) 2
    nlinarith [sq_nonneg (ω'.1 - s), sq_nonneg ‖ω'.2.2 - v‖]
  have hD : HasConditionDOn 0 1 Λ euclidDistLike := hasConditionDOn_iff.mpr fun s z v hdom ↦
    ⟨v, le_rfl, hdom, (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hz_of_dom hdom))).trans_le
      (hdist_lower s z v hdom)⟩
  have hL : TendstoTopAtDomBoundary 0 1 Λ euclidDistLike (Icc (0 : ℝ) 1 ×ˢ (y '' Icc 0 1)) := by
    rw [tendstoTopAtDomBoundary_iff]; intro r hr
    refine ⟨(r + 1)⁻¹, inv_pos.mpr (by linarith), fun s z v hdom hdist _ ↦ ?_⟩
    have hz_lt := hz_of_dom hdom
    have h1z_le_inv : 1 - ‖z‖ ≤ (r + 1)⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr (by linarith)).le).mp
        ((hdist_lower s z v hdom).trans hdist)
    have hr1_le : r + 1 ≤ (1 - ‖z‖)⁻¹ :=
      (le_inv_comm₀ (by linarith : 0 < r + 1) (sub_pos.mpr hz_lt)).mpr h1z_le_inv
    simp only [Λ, Λ₀, hz_lt, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (by linarith [hg₂_nn v])
  have hy_lip : IsLipschitzCurveOn 0 1 y :=
    isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  have hy_mem : y ∈ twoEndpointTraj 1 0 1 0 0 Set.univ :=
    mem_twoEndpointTraj_iff.mpr ⟨hy_lip.memW1pInterval zero_le_one, rfl, rfl, fun _ _ ↦ trivial⟩
  have hFy : factoredEnergy 0 1 Λ Ψ y < ⊤ := by
    rw [factoredEnergy_apply,
      show (fun s ↦ Λ (s, y s, deriv y s) * Ψ (s, y s)) = fun _ ↦ (1 : ℝ≥0∞) by
        ext s; have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1 := by simp
        simp only [y, Ψ, mul_one, show deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) s =
          0 by simp, Λ, Λ₀, h0, ↓reduceIte, g₂, PiLp.zero_apply]; norm_num,
      setLIntegral_const, Real.volume_Icc]; norm_num
  have hP_mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z v, (s, z, v) ∈ effectiveDom 0 1 Λ →
      P (s, z, v) ∈ perspectiveSubdiff Λ s z v := by
    intro s _ z v hdom; have hz_lt := hz_of_dom hdom
    rw [mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff, mem_radialSubdiff_iff]
    refine ⟨(mem_effectiveDom_iff.mp hdom).2, fun r hr _ ↦ ?_⟩
    have htoReal : ∀ u, (Λ (s, z, u)).toReal = (1 - ‖z‖)⁻¹ + g₂ u := fun u ↦ by
      simp only [Λ, Λ₀, hz_lt, ↓reduceIte]
      exact ENNReal.toReal_ofReal (add_nonneg (inv_nonneg.mpr (sub_pos.mpr hz_lt).le) (hg₂_nn u))
    rw [htoReal (r • v), htoReal v, hg₂_smul r v hr]; dsimp [P]
    nlinarith [hg₂_nn v, sq_nonneg (r - 1)]
  have hMMsup : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 2),
        ν₀ ≤ ‖v‖ → (s, z, v) ∈ effectiveDom 0 1 Λ → P (s, z, v) ≤ M_sup := by
    refine ⟨1, zero_lt_one, 1, fun s _ z hz v _ _ ↦ ?_⟩
    rcases hz with ⟨_, _, rfl⟩; dsimp [P, y]; simp only [norm_zero, sub_zero, inv_one]
    linarith [hg₂_nn v]
  have hweak : ∃ lam : ℝ, (∫ s in Icc (0 : ℝ) 1, ‖deriv y s‖) / (1 - 0) < lam ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ m_inf : ℝ,
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ y '' Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 2),
          ‖v‖ < lam → (s, z, v) ∈ effectiveDom 0 1 Λ →
          ENNReal.ofReal ρ ≤ setDistLike euclidDistLike (s, z, v) (ambientDomCompl 0 1 Λ) →
          m_inf ≤ P (s, z, v) := by
    refine ⟨1, by simp [y], 3, by norm_num, 0, fun s hs z hz v _ hdom hdist ↦ ?_⟩
    have hz_lt := hz_of_dom hdom
    let z₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hcompl : (s, z₁, v) ∈ ambientDomCompl 0 1 Λ := by
      rw [mem_ambientDomCompl_iff]; refine ⟨hs, ?_⟩; dsimp [Λ, Λ₀, z₁]; simp
    have hle_d : setDistLike euclidDistLike (s, z, v) (ambientDomCompl 0 1 Λ) ≤
        ENNReal.ofReal 2 := by
      rw [setDistLike_apply]
      refine (sInf_le (mem_image_of_mem (euclidDistLike (s, z, v)) hcompl)).trans ?_
      rw [euclidDistLike_apply]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
      have hdz : ‖z₁ - z‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [show ‖z₁‖ = 1 by simp [z₁], hz_lt])
      have hsq : ‖z₁ - z‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdz 2
      simpa using hsq
    linarith [(ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp (hdist.trans hle_d)]
  have hnot_MBt : ¬ HasGrowthConditionMBt 0 1 Λ euclidDistLike y P := by
    rw [hasGrowthConditionMBt_iff]; rintro ⟨lam, hlam_gt, hinf, -⟩
    have hlam_pos : 0 < lam := by
      have h0 : (∫ s in Icc (0 : ℝ) 1, ‖deriv y s‖) / (1 - 0) = 0 := by simp [y]
      linarith
    obtain ⟨m_inf, hm_inf⟩ := hinf (1 / 2) (by norm_num)
    let a₀ : ℝ := min (lam / 4) (1 / 2)
    have ha₀_pos : 0 < a₀ := lt_min (by positivity) (by positivity)
    let b₀ : ℝ := min a₀ (a₀ ^ 3 / (|m_inf| + 3))
    have hb₀_pos : 0 < b₀ := lt_min ha₀_pos (by positivity)
    let v : EuclideanSpace ℝ (Fin 2) :=
      a₀ • EuclideanSpace.single 0 1 + b₀ • EuclideanSpace.single 1 1
    have hv0 : v 0 = a₀ := by simp [v]
    have hv1 : v 1 = b₀ := by simp [v]
    have hv_lt : ‖v‖ < lam := by
      have hle : ‖v‖ ≤ a₀ + b₀ := (norm_add_le _ _).trans (by
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos ha₀_pos, abs_of_pos hb₀_pos])
      linarith [min_le_left a₀ (a₀ ^ 3 / (|m_inf| + 3)), min_le_left (lam / 4) (1 / 2 : ℝ)]
    have ha₀_le_v : a₀ ≤ ‖v‖ := by
      have hsq_eq := EuclideanSpace.norm_sq_eq v
      simp only [Fin.sum_univ_two, hv0, hv1, Real.norm_eq_abs, sq_abs] at hsq_eq
      exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg b₀] : a₀ ^ 2 ≤ ‖v‖ ^ 2)
        (norm_nonneg v)).2
    have hdom : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), v) ∈ effectiveDom 0 1 Λ :=
      mem_effectiveDom_iff.mpr ⟨by norm_num, by dsimp [Λ, Λ₀]; simp [ENNReal.ofReal_lt_top]⟩
    have hdist_one : ENNReal.ofReal (1 / 2) ≤
        setDistLike euclidDistLike (0, 0, v) (ambientDomCompl 0 1 Λ) :=
      (ENNReal.ofReal_le_ofReal
        (by norm_num : (1 / 2 : ℝ) ≤ 1 - ‖(0 : EuclideanSpace ℝ (Fin 2))‖)).trans
        (hdist_lower 0 0 v hdom)
    have hbound := hm_inf 0 (by norm_num) 0 ⟨0, by norm_num, rfl⟩ v hv_lt hdom hdist_one
    have hP_val : P (0, 0, v) = 1 - ‖v‖ ^ 3 / b₀ := by
      dsimp [P, g₂]; simp [hv1, hb₀_pos.ne', abs_of_pos hb₀_pos]
    have hdiv_ge : |m_inf| + 3 ≤ ‖v‖ ^ 3 / b₀ := by
      have hm3_pos : 0 < |m_inf| + 3 := by positivity
      have h1 : |m_inf| + 3 ≤ a₀ ^ 3 / b₀ := (le_div_iff₀ hb₀_pos).mpr (by
        calc (|m_inf| + 3) * b₀ ≤ (|m_inf| + 3) * (a₀ ^ 3 / (|m_inf| + 3)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hm3_pos.le
          _ = a₀ ^ 3 := by field_simp [hm3_pos.ne'])
      exact h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha₀_pos.le ha₀_le_v 3)
        hb₀_pos.le)
    rw [hP_val] at hbound; linarith [neg_le_abs m_inf]
  exact ⟨Λ, Ψ, P, hBasic, fun _ _ ↦ hΛ₀_lsc, hS, hasStructurePropsOn_iff.mpr ⟨hstar, hrad⟩,
    hD, hL, hy_mem, hFy, hP_mem, hMMsup, hweak, hnot_MBt⟩

/-- Unconditional, non-degenerate two-dimensional witness with proper state constraint `S ≠ univ`,
non-constant trajectory `y(s) = s • single 0 1`, non-constant weight
`Ψ(s, z) = ENNReal.ofReal (1 + s)`, and extended-valued radially convex Lagrangian
`Λ(s, z, v) = if ‖z‖ < 25 then ENNReal.ofReal ((1 + s) * ‖v‖ ^ 2 + (25 - ‖z‖)⁻¹ + 1 / 5) else ⊤`
jointly inhabiting Basic Assumptions, Condition `(S)`, Structure Assumptions, Condition `(D)` and
velocity-triangle compatibility for `euclidDistLike`, boundary divergence on
`[1, 3] × closedBall 0 4`, linear growth from below, finite factored energy, absence of the
Lavrentiev gap for one-endpoint, terminal-endpoint, and two-endpoint problems, absence of the
Lavrentiev phenomenon for the two-endpoint problem, and Growth Condition `(M_B^t)` along `y` for a
perspective subgradient selection `P`. -/
theorem exists_radiallyConvex_witness_dim2 :
    ∃ (Λ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (Ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (S : Set (EuclideanSpace ℝ (Fin 2)))
      (y : ℝ → EuclideanSpace ℝ (Fin 2)),
      S ≠ Set.univ ∧
      y 1 ≠ y 3 ∧
      (∃ ω, ω.1 ∈ Icc (1 : ℝ) 3 ∧ Λ ω = ⊤) ∧
      IsFactoredLagrangianOn 1 3 Λ Ψ ∧
      HasConditionSOn 2 1 3 Λ ∧
      HasStructurePropsOn 1 3 Λ ∧
      IsDistanceLikeOn (n := 2) 1 3 euclidDistLike ∧
      HasVelTriangleOn (n := 2) 1 3 euclidDistLike ∧
      HasConditionDOn 1 3 Λ euclidDistLike ∧
      TendstoTopAtDomBoundary 1 3 Λ euclidDistLike (Icc 1 3 ×ˢ Metric.closedBall 0 4) ∧
      HasLinearGrowthBelow 1 3 Λ 1 0 ∧
      y ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S ∧
      factoredEnergy 1 3 Λ Ψ y < ⊤ ∧
      NoLavrentievGapAt 2 1 3 Λ Ψ (oneEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) S) y ∧
      NoLavrentievGapAt 2 1 3 Λ Ψ (rightEndpointTraj 2 1 3 (EuclideanSpace.single 0 3) S) y ∧
      NoLavrentievGapAt 2 1 3 Λ Ψ
        (twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S) y ∧
      NoLavrentievPhenomenon 2 1 3 Λ Ψ
        (twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S) ∧
      ∃ P : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ s ∈ Icc (1 : ℝ) 3, ∀ z v, (s, z, v) ∈ effectiveDom 1 3 Λ →
          P (s, z, v) ∈ perspectiveSubdiff Λ s z v) ∧
        HasGrowthConditionMBt 1 3 Λ euclidDistLike y P := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let Λ : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun ω ↦
    if ‖ω.2.1‖ < 25 then
      ENNReal.ofReal ((1 + ω.1) * ‖ω.2.2‖ ^ 2 + (25 - ‖ω.2.1‖)⁻¹ + 1 / 5)
    else ⊤
  let Ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (1 + p.1)
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0}
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • e₀
  let P : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦
    (25 - ‖ω.2.1‖)⁻¹ + 1 / 5 - (1 + ω.1) * ‖ω.2.2‖ ^ 2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hy_norm : ∀ s : ℝ, 0 < s → ‖y s‖ = s := fun s hs ↦ by
    simp [y, he₀_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hinv25_le : ∀ s : ℝ, 0 < s → s ≤ 3 → (25 - ‖y s‖)⁻¹ ≤ 1 / 22 := fun s hs hs3 ↦ by
    rw [hy_norm s hs]; exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hz_dom : ∀ {s z v}, (s, z, v) ∈ effectiveDom 1 3 Λ → ‖z‖ < 25 := by
    intro s z v hdom; have hfin := (mem_effectiveDom_iff.mp hdom).2
    dsimp [Λ] at hfin; by_contra h; simp [h] at hfin
  have hS_ne : S ≠ Set.univ := fun h ↦ by
    have : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := h.symm ▸ Set.mem_univ _; simp [S] at this
  have hy_ne : y 1 ≠ y 3 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [y, e₀] at h0
  have hΛ_top : ∃ ω, ω.1 ∈ Icc (1 : ℝ) 3 ∧ Λ ω = ⊤ :=
    ⟨(1, EuclideanSpace.single 0 25, 0), by norm_num, by simp [Λ]⟩
  have hBasic : IsFactoredLagrangianOn 1 3 Λ Ψ := by
    rw [isFactoredLagrangianOn_iff]
    have hnormZ : Continuous (fun ω : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖ω.2.1‖) := continuous_norm.comp (continuous_fst.comp continuous_snd)
    have hnormV : Continuous (fun ω : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖ω.2.2‖) := continuous_norm.comp (continuous_snd.comp continuous_snd)
    refine ⟨Measurable.ite (isOpen_lt hnormZ continuous_const).measurableSet
      (ENNReal.measurable_ofReal.comp ((((measurable_const.add measurable_fst).mul
        (hnormV.measurable.pow_const 2)).add (measurable_const.sub hnormZ.measurable).inv).add
        measurable_const))
      measurable_const, ENNReal.measurable_ofReal.comp (measurable_const.add measurable_fst),
      fun _ _ _ _ z v ↦ by dsimp [Λ]; split_ifs <;> simp⟩
  have hS_cond : HasConditionSOn 2 1 3 Λ := by
    rw [hasConditionSOn_iff]; rintro K -
    refine ⟨0, le_rfl, 1, zero_le_one, fun _ ↦ 0, integrableOn_zero, 1, zero_lt_one,
      Filter.Eventually.of_forall fun s s₁ hs₁ s₂ hs₂ z _ v hv ↦ ?_⟩
    have hz : ‖z‖ < 25 := by dsimp [Λ] at hv; by_contra h; simp [h] at hv
    have hs₁_nn : 0 ≤ (1 + s₁) * ‖v‖ ^ 2 + (25 - ‖z‖)⁻¹ + 1 / 5 :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith [hs₁.2.1]) (sq_nonneg _))
        (inv_nonneg.mpr (by linarith))) (by norm_num)
    have hs₂_nn : 0 ≤ (1 + s₂) * ‖v‖ ^ 2 + (25 - ‖z‖)⁻¹ + 1 / 5 :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith [hs₂.2.1]) (sq_nonneg _))
        (inv_nonneg.mpr (by linarith))) (by norm_num)
    dsimp [Λ]; simp only [hz, ↓reduceIte, ENNReal.toReal_ofReal hs₁_nn,
      ENNReal.toReal_ofReal hs₂_nn]
    rw [show ((1 + s₂) * ‖v‖ ^ 2 + (25 - ‖z‖)⁻¹ + 1 / 5) -
        ((1 + s₁) * ‖v‖ ^ 2 + (25 - ‖z‖)⁻¹ + 1 / 5) = ‖v‖ ^ 2 * (s₂ - s₁) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
    simp
  have hstar : HasStarShapedVelDom 1 3 Λ := hasStarShapedVelDom_iff.mpr fun s _ z v r hv _ _ ↦ by
    dsimp [Λ] at hv ⊢; split_ifs at hv ⊢ <;> simp_all [ENNReal.ofReal_lt_top]
  have hrad : IsRadiallyConvexVelOn 1 3 Λ := by
    rw [isRadiallyConvexVelOn_iff, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun s hs z v r₁ hr₁ r₂ hr₂ a ha b hb hab ↦ ?_
    by_cases hz : ‖z‖ < 25
    · have hval : ∀ r : ℝ, 0 < r →
          Λ (s, z, r • v) =
            ENNReal.ofReal ((1 + s) * (r ^ 2 * ‖v‖ ^ 2) + ((25 - ‖z‖)⁻¹ + 1 / 5)) :=
        fun r hr ↦ by
          simp only [Λ, hz, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos hr]; ring_nf
      have hr_comb : 0 < a * r₁ + b * r₂ := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simpa [show b = 1 by linarith] using hr₂
        · linarith [mul_pos ha_pos hr₁, mul_nonneg hb hr₂.le]
      have hs1 : 0 ≤ 1 + s := by linarith [hs.1]
      have hterm_nn : ∀ r : ℝ, 0 ≤ (1 + s) * (r ^ 2 * ‖v‖ ^ 2) + ((25 - ‖z‖)⁻¹ + 1 / 5) :=
        fun r ↦ add_nonneg (mul_nonneg hs1 (by positivity))
          (add_nonneg (inv_nonneg.mpr (by linarith)) (by norm_num))
      rw [hval (a * r₁ + b * r₂) hr_comb, hval r₁ hr₁, hval r₂ hr₂,
        ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (mul_nonneg ha (hterm_nn r₁)) (mul_nonneg hb (hterm_nn r₂))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
        have hid : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 = a * b * (r₁ - r₂) ^ 2 := by
          calc a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2
              = (a + b) * (a * r₁ ^ 2 + b * r₂ ^ 2) - (a * r₁ + b * r₂) ^ 2 := by rw [hab, one_mul]
            _ = a * b * (r₁ - r₂) ^ 2 := by ring
        nlinarith [mul_nonneg ha hb, sq_nonneg (r₁ - r₂)]
      have hsqv := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖v‖)
      have hconst : (25 - ‖z‖)⁻¹ + 1 / 5 =
          a * ((25 - ‖z‖)⁻¹ + 1 / 5) + b * ((25 - ‖z‖)⁻¹ + 1 / 5) := by
        calc (25 - ‖z‖)⁻¹ + 1 / 5 = (a + b) * ((25 - ‖z‖)⁻¹ + 1 / 5) := by rw [hab, one_mul]
          _ = a * ((25 - ‖z‖)⁻¹ + 1 / 5) + b * ((25 - ‖z‖)⁻¹ + 1 / 5) := by ring
      nlinarith
    · simp only [Λ, hz, ↓reduceIte]
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [show b = 1 by linarith, ENNReal.ofReal_one, one_mul, add_top]
      · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', top_add]
  have hdist_lower : ∀ s z v, (s, z, v) ∈ effectiveDom 1 3 Λ →
      ENNReal.ofReal (25 - ‖z‖) ≤
        setDistLike euclidDistLike (s, z, v) (ambientDomCompl 1 3 Λ) := by
    intro s z v hdom; have hz := hz_dom hdom
    rw [setDistLike_apply]; refine le_sInf fun x hx ↦ ?_; rcases hx with ⟨ω', hω', rfl⟩
    have hω'z : 25 ≤ ‖ω'.2.1‖ := by
      have htop := (mem_ambientDomCompl_iff.mp hω').2
      dsimp [Λ] at htop; by_contra! hlt; simp [hlt] at htop
    rw [euclidDistLike_apply]; refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have hsq := pow_le_pow_left₀ (sub_pos.mpr hz).le
      (by linarith [norm_sub_norm_le ω'.2.1 z] : 25 - ‖z‖ ≤ ‖ω'.2.1 - z‖) 2
    nlinarith [sq_nonneg (ω'.1 - s), sq_nonneg ‖ω'.2.2 - v‖]
  have hD : HasConditionDOn 1 3 Λ euclidDistLike := hasConditionDOn_iff.mpr fun s z v hdom ↦
    ⟨v, le_rfl, hdom, (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hz_dom hdom))).trans_le
      (hdist_lower s z v hdom)⟩
  have hL22 : TendstoTopAtDomBoundary 1 3 Λ euclidDistLike
      (Icc 1 3 ×ˢ Metric.closedBall 0 22) := by
    rw [tendstoTopAtDomBoundary_iff]; intro r hr
    refine ⟨(r + 1)⁻¹, inv_pos.mpr (by linarith), fun s z v hdom hdist hG ↦ ?_⟩
    have hz := hz_dom hdom
    have hle := (ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr (by linarith)).le).mp
      ((hdist_lower s z v hdom).trans hdist)
    have hinv := (le_inv_comm₀ (sub_pos.mpr hz) (by linarith : 0 < r + 1)).mp hle
    simp only [Λ, hz, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hG.1.1, sq_nonneg ‖v‖])
  have hL_sub : ∀ G ⊆ Icc (1 : ℝ) 3 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 22,
      TendstoTopAtDomBoundary 1 3 Λ euclidDistLike G := fun G hG_sub ↦ by
    rw [tendstoTopAtDomBoundary_iff]; intro r hr
    obtain ⟨ρ, hρ, hbd⟩ := tendstoTopAtDomBoundary_iff.mp hL22 r hr
    exact ⟨ρ, hρ, fun s z v hdom hdist hG ↦ hbd s z v hdom hdist (hG_sub hG)⟩
  have hL : TendstoTopAtDomBoundary 1 3 Λ euclidDistLike (Icc 1 3 ×ˢ Metric.closedBall 0 4) :=
    hL_sub _ (prod_mono Subset.rfl fun _ hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢; linarith)
  have hG : HasLinearGrowthBelow 1 3 Λ 1 0 := by
    rw [hasLinearGrowthBelow_iff, ae_restrict_iff' measurableSet_Icc]
    refine ⟨zero_lt_one, le_rfl, Filter.Eventually.of_forall fun s hs z v ↦ ?_⟩
    dsimp [Λ]; split_ifs with hz
    · refine ENNReal.ofReal_le_ofReal ?_
      have hinv_nn : (0 : ℝ) ≤ (25 - ‖z‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hz).le
      nlinarith [hs.1, sq_nonneg (‖v‖ - 1 / 4), sq_nonneg ‖v‖]
    · exact le_top
  have hy_lip : IsLipschitzCurveOn 1 3 y := isLipschitzCurveOn_iff.mpr ⟨1,
    LipschitzOnWith.of_dist_le_mul fun s₁ _ s₂ _ ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
        NNReal.coe_one, one_mul, Real.dist_eq]⟩
  have hy_deriv : ∀ s, deriv y s = e₀ := fun s ↦ by
    simpa [y] using ((hasDerivAt_id s).smul_const e₀).deriv
  have hy_img : y '' Icc (1 : ℝ) 3 ⊆ S := by
    rintro _ ⟨s, hs, rfl⟩; simp [S, y, e₀]; linarith [hs.1]
  have hy_mem : y ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 3) S :=
    mem_twoEndpointTraj_iff.mpr ⟨hy_lip.memW1pInterval (by norm_num),
      by simp [y, e₀], by ext i; fin_cases i <;> simp [y, e₀], hy_img⟩
  have hFy_le40 : factoredEnergy 1 3 Λ Ψ y ≤ ENNReal.ofReal 40 := by
    rw [factoredEnergy_apply]
    have hle : (∫⁻ s in Icc (1 : ℝ) 3, Λ (s, y s, deriv y s) * Ψ (s, y s)) ≤
        ∫⁻ _ in Icc (1 : ℝ) 3, ENNReal.ofReal 20 := by
      refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
      have hys : ‖y s‖ < 25 := by rw [hy_norm s (by linarith [hs.1])]; linarith [hs.2]
      have hinv25 := hinv25_le s (by linarith [hs.1]) hs.2
      simp only [Λ, Ψ, hys, ↓reduceIte, hy_deriv s, he₀_norm]
      have h1s : 0 ≤ 1 + s := by linarith [hs.1]
      have hinv_nn : 0 ≤ (25 - ‖y s‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hys).le
      have hfac : (1 + s) * (1 : ℝ) ^ 2 + (25 - ‖y s‖)⁻¹ + 1 / 5 ≤ 5 := by linarith [hs.2]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hs.1, hs.2])
    refine hle.trans ?_
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hFy : factoredEnergy 1 3 Λ Ψ y < ⊤ := hFy_le40.trans_lt ENNReal.ofReal_lt_top
  have hPΨ_all : ∀ s ∈ Icc (1 : ℝ) 3, ∀ z, ENNReal.ofReal 2 ≤ Ψ (s, z) :=
    fun s hs _ ↦ ENNReal.ofReal_le_ofReal (by dsimp [Ψ]; linarith [hs.1])
  have hPΨ : ∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ y '' Icc 1 3, ENNReal.ofReal mΨ ≤ Ψ (s, z) :=
    ⟨2, by norm_num, fun s hs z _ ↦ hPΨ_all s hs z⟩
  have hΛ_int : (∫⁻ s in Icc (1 : ℝ) 3, Λ (s, y s, deriv y s)) < ⊤ := by
    obtain ⟨mΨ, hmΨ, hPΨ'⟩ := hPΨ
    exact (lintegral_lagrangian_le_div_of_psi_ge hmΨ hPΨ').trans_lt
      (ENNReal.div_lt_top hFy.ne (ENNReal.ofReal_pos.mpr hmΨ).ne')
  have hBΨ : ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ y '' Icc 1 3, Ψ (s, z) ≤ ENNReal.ofReal MΨ :=
    ⟨4, by norm_num, fun s hs _ _ ↦ ENNReal.ofReal_le_ofReal (by dsimp [Ψ]; linarith [hs.2])⟩
  have hCΨ_all : ∀ z : EuclideanSpace ℝ (Fin 2), ContinuousOn (fun s ↦ Ψ (s, z)) (Icc 1 3) :=
    fun _ ↦ ENNReal.continuous_ofReal.comp_continuousOn
      (continuous_const.add continuous_id).continuousOn
  have hCΨ : ∀ z ∈ y '' Icc (1 : ℝ) 3, ContinuousOn (fun s ↦ Ψ (s, z)) (Icc 1 3) :=
    fun z _ ↦ hCΨ_all z
  have hBw22 : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 22, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom 1 3 Λ → (Λ (s, z, v)).toReal ≤ M₀ := by
    refine ⟨1, zero_lt_one, 5, by norm_num, fun s hs z hz v hv _ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz25 : ‖z‖ < 25 := by linarith
    have hinv25 : (25 - ‖z‖)⁻¹ ≤ 1 / 3 :=
      (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have h1s : 0 ≤ 1 + s := by linarith [hs.1]
    have h1s4 : 1 + s ≤ 4 := by linarith [hs.2]
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hinv_nn : 0 ≤ (25 - ‖z‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hz25).le
    simp only [Λ, hz25, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg ‖v‖])]
    nlinarith
  have hy_sub22 : y '' Icc (1 : ℝ) 3 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 22 := by
    rintro _ ⟨s', hs', rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hy_norm s' (by linarith [hs'.1])]
    linarith [hs'.2]
  have hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc (1 : ℝ) 3, ∀ z ∈ y '' Icc 1 3, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom 1 3 Λ → (Λ (s, z, v)).toReal ≤ M₀ := by
    obtain ⟨ν₀, hν₀, M₀, hM₀, h⟩ := hBw22
    exact ⟨ν₀, hν₀, M₀, hM₀, fun s hs z hz v hv hdom ↦ h s hs z (hy_sub22 hz) v hv hdom⟩
  have hgap1 := noLavrentievGapAt_oneEndpointTraj (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (1 : ℝ) ≤ 2) hBasic hS_cond (hasStructurePropsOn_iff.mpr ⟨hstar, hrad⟩)
    (mem_oneEndpointTraj_iff.mpr ⟨(mem_twoEndpointTraj_iff.mp hy_mem).1,
      (mem_twoEndpointTraj_iff.mp hy_mem).2.1, hy_img⟩) hΛ_int hBΨ hCΨ hBw
  have hgapR := noLavrentievGapAt_rightEndpointTraj (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (1 : ℝ) ≤ 2) hBasic hS_cond (hasStructurePropsOn_iff.mpr ⟨hstar, hrad⟩)
    (mem_rightEndpointTraj_iff.mpr ⟨(mem_twoEndpointTraj_iff.mp hy_mem).1,
      (mem_twoEndpointTraj_iff.mp hy_mem).2.2.1, hy_img⟩) hΛ_int hBΨ hCΨ hBw
  have hP_mem : ∀ s ∈ Icc (1 : ℝ) 3, ∀ z v, (s, z, v) ∈ effectiveDom 1 3 Λ →
      P (s, z, v) ∈ perspectiveSubdiff Λ s z v := by
    intro s hs z v hdom; have hz := hz_dom hdom
    rw [mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff, mem_radialSubdiff_iff]
    refine ⟨(mem_effectiveDom_iff.mp hdom).2, fun r hr _ ↦ ?_⟩
    have htoReal : ∀ u, (Λ (s, z, u)).toReal = (1 + s) * ‖u‖ ^ 2 + (25 - ‖z‖)⁻¹ + 1 / 5 :=
      fun u ↦ by
        simp only [Λ, hz, ↓reduceIte]
        exact ENNReal.toReal_ofReal (add_nonneg (add_nonneg
          (mul_nonneg (by linarith [hs.1]) (sq_nonneg ‖u‖))
          (inv_nonneg.mpr (sub_pos.mpr hz).le)) (by norm_num))
    rw [htoReal (r • v), htoReal v, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    dsimp [P]
    have h1s_nn : 0 ≤ 1 + s := by linarith [hs.1]
    have hmul_eq : (1 + s) * (r * ‖v‖) ^ 2 = (1 + s) * ‖v‖ ^ 2 * r ^ 2 := by ring
    nlinarith [mul_nonneg h1s_nn (sq_nonneg ‖v‖), sq_nonneg (r - 1)]
  have hMBt : HasGrowthConditionMBt 1 3 Λ euclidDistLike y P := by
    rw [hasGrowthConditionMBt_iff]
    refine ⟨2, ?_, fun ρ _ ↦ ⟨-16, fun s hs z _ v hv hdom_in _ ↦ ?_⟩, 1, zero_lt_one, 1,
      fun s hs z hz v _ _ ↦ ?_⟩
    · have hint : (∫ s in Icc (1 : ℝ) 3, ‖deriv y s‖) = 2 := by
        simp [hy_deriv, he₀_norm, Measure.real_def, Real.volume_Icc]
        norm_num
      linarith
    · have hz25 : ‖z‖ < 25 := hz_dom hdom_in
      dsimp [P]
      have h1s4 : 1 + s ≤ 4 := by linarith [hs.2]
      have hv4 : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
      have hprod : (1 + s) * ‖v‖ ^ 2 ≤ 16 := by nlinarith [hs.1]
      nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 25 - ‖z‖)]
    · rcases hz with ⟨s', hs', rfl⟩
      have hinv25 := hinv25_le s' (by linarith [hs'.1]) hs'.2
      dsimp [P]; nlinarith [hs.1, sq_nonneg ‖v‖]
  have hgap2 := noLavrentievGapAt_twoEndpointTraj_of_hasGrowthConditionMBt
    (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 2) hBasic hS_cond
    (hasStructurePropsOn_iff.mpr ⟨hstar, hrad⟩) isDistanceLikeOn_euclidDistLike
    hy_mem hFy hBΨ hCΨ hPΨ (ae_restrict_of_forall_mem measurableSet_Icc
      fun s hs z _ v hne ↦ by
        obtain ⟨_, hp⟩ := hne
        exact hP_mem s hs z v (mem_effectiveDom_iff.mpr ⟨hs, (mem_perspectiveSubdiff_iff.mp hp).1⟩))
    hMBt (Or.inr (hL_sub _ (prod_mono Subset.rfl hy_sub22)))
  have hphen : NoLavrentievPhenomenon 2 1 3 Λ Ψ
      (twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S) := by
    have hy_in : y ∈ {w | MemW1pInterval 2 1 3 w ∧
        w ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S} :=
      ⟨(mem_twoEndpointTraj_iff.mp hy_mem).1, hy_mem⟩
    have hinf_le : sInf (factoredEnergy 1 3 Λ Ψ '' {w | MemW1pInterval 2 1 3 w ∧
        w ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S}) ≤
        factoredEnergy 1 3 Λ Ψ y := sInf_le (mem_image_of_mem _ hy_in)
    have hinf : sInf (factoredEnergy 1 3 Λ Ψ '' {w | MemW1pInterval 2 1 3 w ∧
        w ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 3) S}) < ⊤ :=
      hinf_le.trans_lt hFy
    have hinf_le40 : (sInf (factoredEnergy 1 3 Λ Ψ '' {w | MemW1pInterval 2 1 3 w ∧
        w ∈ twoEndpointTraj 2 1 3 (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 3) S})).toReal ≤ 40 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) (hinf_le.trans hFy_le40)
    have hsingle_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp
    refine noLavrentievPhenomenon_twoEndpointTraj_of_linearGrowth (K := 22) (lam := 12)
      (by norm_num : (1 : ℝ) < 3) (by norm_num : (1 : ℝ) ≤ 2) hBasic hS_cond
      (hasStructurePropsOn_iff.mpr ⟨hstar, hrad⟩) isDistanceLikeOn_euclidDistLike
      hG (by norm_num : (0 : ℝ) < 2) hPΨ_all hinf
      (by linarith) (by linarith)
      ⟨4, by norm_num, fun s hs _ _ ↦ ENNReal.ofReal_le_ofReal (by dsimp [Ψ]; linarith [hs.2])⟩
      (fun z _ ↦ hCΨ_all z) hBw22 (fun B hB_sub _ ↦ ⟨577, fun ω hω ↦ ?_⟩) (Or.inr hL22)
    obtain ⟨hs, hz, hv⟩ := hB_sub hω
    rw [Metric.mem_closedBall, dist_zero_right] at hz hv
    have hz25 : ‖ω.2.1‖ < 25 := by linarith
    have hinv25 : (25 - ‖ω.2.1‖)⁻¹ ≤ 1 / 3 :=
      (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have h1s : 0 ≤ 1 + ω.1 := by linarith [hs.1]
    have h1s4 : 1 + ω.1 ≤ 4 := by linarith [hs.2]
    have hv2 : ‖ω.2.2‖ ^ 2 ≤ 144 := by nlinarith [norm_nonneg ω.2.2]
    have hinv_nn : 0 ≤ (25 - ‖ω.2.1‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hz25).le
    simp only [Λ, hz25, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg ‖ω.2.2‖])]
    nlinarith
  exact ⟨Λ, Ψ, S, y, hS_ne, hy_ne, hΛ_top, hBasic, hS_cond,
    hasStructurePropsOn_iff.mpr ⟨hstar, hrad⟩, isDistanceLikeOn_euclidDistLike,
    hasVelTriangleOn_euclidDistLike, hD, hL, hG, hy_mem, hFy, hgap1, hgapR, hgap2, hphen,
    ⟨P, hP_mem, hMBt⟩⟩

end GrowthConditionMBtWitnesses

end Papers.arxiv_2201_07222

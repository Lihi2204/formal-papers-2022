module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06158.GrowthConditions
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Counterexample Witnesses for Control-Distance, Section 4, and Section 5 Errata

Self-contained one- and two-dimensional Bolza counterexamples on `EuclideanSpace ℝ (Fin n)` under
standard Lean axioms documenting the four remaining statement discrepancies in P. Bettiol and
C. Mariconda, *Uniform boundedness for the optimal controls of a discontinuous, non--convex Bolza
problem* (`arXiv:2201.06158v1`).

## Main declarations

* `Papers.arxiv_2201_06158.errata_def36_wellInside_control_radial_vs_ball`: autonomous Bolza
  problem with control space $\mathbb{R}^2$ and effective domain $\{u_2 = 0\}$ whose singleton
  $\{(0, 0, e_1)\}$ satisfies the literal ray containment
  $(s, y, u + r u) \in \mathrm{Dom}(\Lambda)$ ($0 < r < 1$) while having
  $\mathrm{dist}_u((0, 0, e_1), \mathrm{Dom}(\Lambda)^c) = 0$.
* `Papers.arxiv_2201_06158.errata_remark43_b_not_implies_c_control`: autonomous Bolza problem
  with effective domain $\{u = 0\}$ satisfying `BasicAssumptions`, `IsStarShapedDom`,
  `ConditionH` for $\chi = u$, lower semicontinuity, and radial domain openness, while
  $\mathrm{dist}_u((s, y_*(s), u_*(s)), \mathrm{Dom}(\Lambda)^c) = 0$ on all of $[0, 1]$.
* `Papers.arxiv_2201_06158.errata_coro45_case1_requires_g_bddBelow`: quadratic Lagrangian
  $\Lambda(s, y, u) = \|u\|^2$ with $g(y) = -\|y\|^2$ satisfying every stated hypothesis of
  Corollary 4.5 Case 1, yet admitting a family of global minimizers at $(0, 0)$ with unbounded
  controls $u_c(s) = c$.
* `Papers.arxiv_2201_06158.errata_coro51_case2_not_locally_lipschitz`: quadratic Lagrangian
  $\Lambda(s, y, u) = \|u\|^2$ with $\mathcal{U} = [0, \infty)$, $\mathcal{S} = \mathbb{R}$,
  and $g(y) = \sqrt{\max(y, 0)}$ satisfying every hypothesis of Corollary 4.5 Case 2 and
  admitting global minimizers everywhere, yet yielding a value function
  $V(t, x) = \sqrt{\max(x, 0)}$ that is not locally Lipschitz at $(0, 0)$.

## Source correspondence

* Section 3.3, Definition 3.6 (second bullet): `errata_def36_wellInside_control_radial_vs_ball`.
* Section 4, Remark 4.3 (first bullet): `errata_remark43_b_not_implies_c_control`.
* Section 4, Corollary 4.5 (Case 1): `errata_coro45_case1_requires_g_bddBelow`.
* Section 5, Corollary 5.1 (under Case 2): `errata_coro51_case2_not_locally_lipschitz`.

## Formalization notes

* Section 3.3, Definition 3.6: $\mathrm{dist}_u((s, y, u), \mathrm{Dom}(\Lambda)^c) \ge \rho$
  requires $(s, y, u + v) \in \mathrm{Dom}(\Lambda)$ for all $\|v\| < \rho$, not merely radial
  perturbations $v = r u$ ($0 < r < \rho$).
* Section 4, Remark 4.3: for $\chi = u$, radial domain openness along $(0, \infty) u$ does not
  imply $\mathrm{dist}_u((s, y_*(s), u_*(s)), \mathrm{Dom}(\Lambda)^c) > 0$ a.e.
* Section 4, Corollary 4.5 (Case 1): uniform boundedness of optimal controls requires $g$ to be
  bounded from below on $\mathcal{S}$ (or on reachable terminal states).
* Section 5, Corollary 5.1: local Lipschitz continuity of $V(t, x)$ on $[t_0, T) \times
  \mathbb{R}^n$ fails under Case 2 when $\mathcal{U} \neq \mathbb{R}^n$ (in fact Case 2 allows
  $g$ not locally Lipschitz when $0 \in \mathcal{U}$, and the proof constructs a linear segment
  requiring $b \equiv \mathrm{id}$ and $\mathcal{U} = \mathbb{R}^n$ as in Case 1).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section Helpers

private def fin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun v := v.ofLp 0
  invFun r := WithLp.toLp 2 fun _ ↦ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, abs_abs]; rfl

private lemma abs_fin1Equiv (v : EuclideanSpace ℝ (Fin 1)) : |fin1Equiv v| = ‖v‖ := by
  rw [← Real.norm_eq_abs, fin1Equiv.norm_map]

private lemma norm_fin1Equiv_symm (r : ℝ) : ‖fin1Equiv.symm r‖ = |r| := by
  rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

private lemma deriv_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (y : ℝ → E) (s : ℝ) : deriv (L ∘ y) s = L (deriv y s) := by
  by_cases h : DifferentiableAt ℝ y s
  · exact (L.hasFDerivAt.comp_hasDerivAt s h.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt (L.comp_differentiableAt_iff.not.mpr h),
      deriv_zero_of_not_differentiableAt h, map_zero]

private lemma memW11_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) {t T : ℝ} {y : ℝ → E} (hy : MemW11 t T y) : MemW11 t T (L ∘ y) := by
  rw [memW11_iff] at hy ⊢
  refine ⟨L.lipschitzWith.comp_absolutelyContinuousOnInterval hy.1, ?_⟩
  rw [show deriv (L ∘ y) = fun s ↦ L (deriv y s) from funext (deriv_comp_linearIsometryEquiv L y)]
  exact L.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hy.2

private lemma basicAssumptions_const_b {n m : ℕ} {d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hb₀ : ‖b₀‖ ≤ 1) (hU : IsControlCone U) (h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ U)
    (hg_bot : ∀ y, g y ≠ ⊥) (hg_top : ∀ y, g y < ⊤)
    (hlg : HasLinearGrowthBelow 0 1 Λ U 1 d)
    (hΛ0 : ∀ s (x : EuclideanSpace ℝ (Fin n)), Λ s x 0 = (0 : EReal)) :
    BasicAssumptions 0 1 Λ (fun _ ↦ b₀) U univ g 1 1 d := by
  rw [basicAssumptions_iff]
  refine ⟨zero_lt_one, hnb, hmeas, measurable_const, zero_le_one,
    fun y ↦ le_trans hb₀ (by linarith [norm_nonneg y]), univ_nonempty, hU, hg_bot,
    ⟨0, hg_top 0⟩, hlg, fun t _ x _ ↦ ⟨fun _ ↦ x, fun _ ↦ 0, ?_⟩⟩
  rw [isBolzaAdmissible_iff, memW11_iff]
  refine ⟨⟨(LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩,
    measurable_const.aemeasurable, Eventually.of_forall fun _ ↦ by simp [deriv_const'], rfl,
    Eventually.of_forall fun _ ↦ h0U, fun _ _ ↦ mem_univ _, ?_⟩
  · simp only [deriv_const']; exact MemLp.zero
  · rw [bolzaCost_def]
    have hfun : (fun s ↦ Λ s x (0 : EuclideanSpace ℝ (Fin m))) = fun _ ↦ ((0 : ℝ) : EReal) :=
      funext fun s ↦ by simpa using hΛ0 s x
    rw [hfun, erealSetIntegral_coe_eq_integral integrableOn_zero]
    simp [hg_top x]

private lemma ennreal_eq_zero_of_forall_pos_le {a : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ENNReal.ofReal ε) : a = 0 := by
  by_contra hne
  cases a using ENNReal.recTopCoe with
  | top => exact not_lt_of_ge (h 1 zero_lt_one) ENNReal.ofReal_lt_top
  | coe r =>
    have hr : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (by simpa using hne))
    have hle := h ((r : ℝ) / 2) (half_pos hr)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (half_pos hr).le] at hle
    linarith

private lemma conditionH_sq_norm {n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (B δ : ℝ) (χ : DistKind) :
    ConditionH 0 1
      (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) ↦
        ((‖u‖ ^ 2 : ℝ) : EReal))
      U 1 1 B δ χ := by
  set Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal :=
    fun _ _ u ↦ ((‖u‖ ^ 2 : ℝ) : EReal)
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ EReal.coe_ne_bot _
  have hfin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y u, Λ s y u < ⊤ := fun _ _ _ _ ↦ EReal.coe_lt_top _
  have hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M := fun C hC ↦
    ⟨C ^ 2, sq_nonneg C, fun _ _ y u hyu ↦ by
      have huC : ‖u‖ ≤ C := by linarith [norm_nonneg y]
      rw [EReal.toReal_coe, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg u) huC 2⟩
  have hS : ConditionSWitness 0 1 Λ 0 0 (fun _ ↦ 0) 1 :=
    conditionSWitness_of_autonomous (fun _ u ↦ ((‖u‖ ^ 2 : ℝ) : EReal))
      (fun _ _ _ _ ↦ rfl) zero_lt_one
  have hG : ConditionG 0 1 Λ U := by
    refine conditionG_of_superlinear (Θ := fun r ↦ r ^ 2) hnb (fun _ _ _ _ _ ↦ le_rfl) ?_
      zero_lt_one ?_
    · refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [id_eq, sq, mul_div_cancel_right₀ r hr.ne']
    · exact fun K _ ↦ ⟨1, fun _ _ _ _ w hw ↦
        ⟨EReal.coe_lt_top _, by dsimp only [Λ]; rw [EReal.toReal_coe, hw, one_pow]⟩⟩
  have hCtrl : ConditionHWitness 0 1 Λ U 1 1 B δ .control 0 0 (fun _ ↦ 0) 1 :=
    conditionH_of_conditionG_of_finite (Or.inr rfl) hnb hfin hbnd hS hG
  rw [conditionH_iff]
  cases χ with
  | euclid =>
    exact ⟨0, 0, fun _ ↦ 0, 1,
      conditionH_of_conditionG_of_finite (Or.inl rfl) hnb hfin hbnd hS hG⟩
  | control => exact ⟨0, 0, fun _ ↦ 0, 1, hCtrl⟩
  | infty =>
    refine ⟨0, 0, fun _ ↦ 0, 1, ?_⟩
    rw [conditionHWitness_iff] at hCtrl ⊢
    refine ⟨hCtrl.1, fun K hK ↦ ?_⟩
    rcases hCtrl.2 K hK with ⟨νbar, hν, c, hc, hgap⟩
    refine ⟨νbar, hν, c, hc, fun ρ hρ ↦ ?_⟩
    have hlow : lowPValues 0 1 Λ U .infty K c ρ = lowPValues 0 1 Λ U .control K c ρ := by
      ext q
      simp only [mem_lowPValues_iff, distChi_eq_top_of_finite hfin]
    rw [hlow]
    exact hgap ρ hρ

end Helpers

section Errata1Def36

/-- Counterexample on `[0, 1]` with state dimension $1$ and control dimension $2$ showing that
literal ray containment $(s, y, u + r u) \in \mathrm{Dom}(\Lambda)$ for all $0 < r < \rho$ does
not imply `WellInsideDom 0 1 Λ .control A` when non-radial perturbations leave
$\mathrm{Dom}(\Lambda)$. -/
theorem errata_def36_wellInside_control_radial_vs_ball :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → EReal :=
      fun _ _ u ↦ if u.ofLp 1 = 0 then ((‖u‖ ^ 2 : ℝ) : EReal) else ⊤
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 1) 1)
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    let u₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let A : Set (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := {(0, 0, u₁)}
    BasicAssumptions 0 1 Λ b univ univ g 1 1 1 ∧
      IsStarShapedDom 0 1 Λ ∧
      A ⊆ domLambda 0 1 Λ ∧
      (∀ ω ∈ A, ∀ r : ℝ, 0 < r → r < 1 →
        (ω.1, ω.2.1, ω.2.2 + r • ω.2.2) ∈ domLambda 0 1 Λ) ∧
      distChi Λ 0 1 .control (0, 0, u₁) = 0 ∧
      ¬ WellInsideDom 0 1 Λ .control A := by
  intro Λ b g u₁ A
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ u ↦ by
    dsimp only [Λ]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
  have hmeas_set : MeasurableSet
      {p : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) | p.2.2.ofLp 1 = 0} := by
    change MeasurableSet ((fun p : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) p.2.2) ⁻¹' {0})
    exact (measurableSet_singleton (0 : ℝ)).preimage
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd.snd).measurable
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (Measurable.ite hmeas_set
      (measurable_coe_real_ereal.comp
        ((continuous_norm.pow 2).comp continuous_snd.snd).measurable)
      measurable_const)
  have hb₀ : ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, norm_smul,
      Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, one_mul, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le u (0 : Fin 2)
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 1 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, zero_le_one, Eventually.of_forall fun _ _ u _ ↦ ?_⟩
    dsimp only [Λ]; split_ifs
    · exact EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg u])
    · exact le_top
  have hΛ0 : ∀ s (x : EuclideanSpace ℝ (Fin 1)), Λ s x 0 = (0 : EReal) := fun _ _ ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := rfl
    dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; simp
  have hu₁_1 : u₁.ofLp 1 = 0 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0
    simp
  have hdist0 : distChi Λ 0 1 .control (0, 0, u₁) = 0 := by
    refine ennreal_eq_zero_of_forall_pos_le fun ε hε ↦ ?_
    set vε : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) ε
    have hvε_1 : (u₁ + vε).ofLp 1 = ε := by
      have h1 : vε.ofLp 1 = ε := by simp [vε]
      change u₁.ofLp 1 + vε.ofLp 1 = ε; rw [hu₁_1, zero_add, h1]
    have hnot : (0, (0 : EuclideanSpace ℝ (Fin 1)), u₁ + vε) ∉ domLambda 0 1 Λ := by
      rw [mem_domLambda_iff]
      rintro ⟨_, hlt⟩
      dsimp only [Λ] at hlt
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd (hvε_1.symm.trans heq) hε.ne'] at hlt
      exact (lt_irrefl ⊤) hlt
    have hle : distChi Λ 0 1 .control (0, (0 : EuclideanSpace ℝ (Fin 1)), u₁) ≤
        distChiPair .control (0, (0 : EuclideanSpace ℝ (Fin 1)), u₁) (0, 0, u₁ + vε) := by
      rw [distChi_def]
      exact sInf_le ⟨(0, 0, u₁ + vε), ⟨le_rfl, zero_le_one⟩, hnot, rfl⟩
    have hpair : distChiPair .control
        (0, (0 : EuclideanSpace ℝ (Fin 1)), u₁) (0, 0, u₁ + vε) = ENNReal.ofReal ε := by
      simp only [distChiPair_control, and_self, ↓reduceIte]
      rw [show u₁ - (u₁ + vε) = -vε by abel, norm_neg]
      simp [vε, PiLp.norm_single, Real.norm_of_nonneg hε.le]
    exact hle.trans_eq hpair
  refine ⟨basicAssumptions_const_b hnb hmeas hb₀
      (by rw [isControlCone_iff]; intro _ _ _ _; exact mem_univ _) (mem_univ _)
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_lt_top _) hlg hΛ0,
    ?_, ?_, ?_, hdist0, ?_⟩
  · rw [isStarShapedDom_iff]
    refine Eventually.of_forall fun s y u hfin r _ _ ↦ ?_
    have hu1 : u.ofLp 1 = 0 := by
      by_contra hne; dsimp only [Λ] at hfin
      exact (lt_irrefl ⊤) (ite_eq_right_iff.mpr (fun h ↦ absurd h hne) ▸ hfin)
    have hru1 : (r • u).ofLp 1 = 0 := by
      change r * u.ofLp 1 = 0; rw [hu1, mul_zero]
    dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hru1 h]; exact EReal.coe_lt_top _
  · rintro ω hω
    rcases mem_singleton_iff.mp hω with rfl
    rw [mem_domLambda_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu₁_1 h]; exact EReal.coe_lt_top _
  · rintro ω hω r _ _
    rcases mem_singleton_iff.mp hω with rfl
    rw [mem_domLambda_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    have hr1 : (u₁ + r • u₁).ofLp 1 = 0 := by
      change u₁.ofLp 1 + r * u₁.ofLp 1 = 0; rw [hu₁_1, mul_zero, add_zero]
    dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h]; exact EReal.coe_lt_top _
  · rw [wellInsideDom_iff]
    rintro ⟨_, ρ, hρ, hdist⟩
    have hle := hdist (0, 0, u₁) (mem_singleton _)
    rw [hdist0] at hle
    exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hρ)

end Errata1Def36

section Errata2Remark43

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that radial
openness of $\{r > 0 : \Lambda(s, y, r u) < +\infty\}$ does not imply
$\mathrm{dist}_u((s, y_*(s), u_*(s)), \mathrm{Dom}(\Lambda)^c) > 0$ a.e. when
$\mathrm{Dom}(\Lambda) = [0, 1] \times \mathbb{R} \times \{0\}$. -/
theorem errata_remark43_b_not_implies_c_control :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun _ _ u ↦ if u = 0 then (0 : EReal) else ⊤
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    let y_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    BasicAssumptions 0 1 Λ b univ univ g 1 1 0 ∧
      IsStarShapedDom 0 1 Λ ∧
      (∀ (B δ : ℝ), 0 ≤ B → δ ∈ Ico 0 1 → ConditionH 0 1 Λ univ 1 0 B δ .control) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        LowerSemicontinuousWithinAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Λ q.1 y q.2)
          (Icc 0 1 ×ˢ univ) (s, u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) ∧
      IsBolzaMin 0 1 Λ b univ univ g 0 y_star u_star ∧
      erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) 0 1 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, distChi Λ 0 1 .control (s, y_star s, u_star s) = 0) ∧
      ¬ (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ 0 1 .control (s, y_star s, u_star s)) := by
  intro Λ b g y_star u_star
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ u ↦ by
    dsimp only [Λ]; split_ifs <;> [exact EReal.coe_ne_bot 0; exact top_ne_bot]
  have hmeas_set : MeasurableSet
      {p : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | p.2.2 = 0} :=
    (measurableSet_singleton 0).preimage continuous_snd.snd.measurable
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable
      (Measurable.ite hmeas_set measurable_const measurable_const)
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 0 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, le_rfl, Eventually.of_forall fun _ _ u _ ↦ ?_⟩
    dsimp only [Λ]; split_ifs with hu0
    · simp [hu0]
    · exact le_top
  have hfin_eq0 : ∀ s y (u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ → u = 0 := by
    intro s y u hfin; by_contra hne; dsimp only [Λ] at hfin
    exact (lt_irrefl ⊤) (ite_eq_right_iff.mpr (fun h ↦ absurd h hne) ▸ hfin)
  have hdist0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y : EuclideanSpace ℝ (Fin 1)),
      distChi Λ 0 1 .control (s, y, 0) = 0 := by
    intro s hs y
    refine ennreal_eq_zero_of_forall_pos_le fun ε hε ↦ ?_
    set vε : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm ε
    have hvε_ne : vε ≠ 0 := by
      intro h0
      have hn : ‖vε‖ = 0 := h0 ▸ norm_zero
      rw [norm_fin1Equiv_symm, abs_of_pos hε] at hn
      exact hε.ne' hn
    have hnot : (s, y, vε) ∉ domLambda 0 1 Λ := by
      rw [mem_domLambda_iff]
      rintro ⟨_, hlt⟩
      exact hvε_ne (hfin_eq0 s y vε hlt)
    have hle : distChi Λ 0 1 .control (s, y, 0) ≤
        distChiPair .control (s, y, 0) (s, y, vε) := by
      rw [distChi_def]
      exact sInf_le ⟨(s, y, vε), hs, hnot, rfl⟩
    have hpair : distChiPair .control (s, y, 0) (s, y, vε) = ENNReal.ofReal ε := by
      simp only [distChiPair_control, and_self, ↓reduceIte, zero_sub, norm_neg]
      rw [norm_fin1Equiv_symm, abs_of_pos hε]
    exact hle.trans_eq hpair
  have hint0 : erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) 0 1 = 0 := by
    have hfun : (fun s ↦ Λ s (y_star s) (u_star s)) = fun _ ↦ ((0 : ℝ) : EReal) := by
      ext s; dsimp only [Λ, u_star]; simp
    rw [hfun, erealSetIntegral_coe_eq_integral integrableOn_zero]
    simp
  have hadm0 : IsBolzaAdmissible 0 1 Λ b univ univ g 0 y_star u_star := by
    rw [isBolzaAdmissible_iff, memW11_iff]
    refine ⟨⟨(LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval,
        by simp only [y_star, deriv_const']; exact MemLp.zero⟩,
      measurable_const.aemeasurable, Eventually.of_forall fun _ ↦ by simp [y_star, u_star, b],
      rfl, Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
    rw [bolzaCost_def, hint0]; simp [g]
  refine ⟨basicAssumptions_const_b hnb hmeas ContinuousLinearMap.norm_id_le
      (by rw [isControlCone_iff]; intro _ _ _ _; exact mem_univ _) (mem_univ _)
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_lt_top _) hlg
      (fun _ _ ↦ by dsimp only [Λ]; simp),
    ?_, ?_, ?_, ?_, (isBolzaMin_iff ..).mpr ⟨hadm0, fun y u _ ↦ ?_⟩,
    hint0, fun s hs ↦ hdist0 s hs 0, ?_⟩
  · rw [isStarShapedDom_iff]
    refine Eventually.of_forall fun s y u hfin r _ _ ↦ ?_
    rw [hfin_eq0 s y u hfin, smul_zero]; dsimp only [Λ]; simp
  · intro B δ _ _
    rw [conditionH_iff]
    refine ⟨0, 0, fun _ ↦ 0, 1, ?_⟩
    rw [conditionHWitness_iff]
    refine ⟨conditionSWitness_of_autonomous (fun _ u ↦ if u = 0 then (0 : EReal) else ⊤)
        (fun _ _ _ _ ↦ rfl) zero_lt_one, fun K _ ↦ ?_⟩
    refine ⟨1, zero_lt_one, cParam δ 1 1 0 B + 1, lt_add_one _, fun ρ hρ ↦ ?_⟩
    have hhigh : highPValues 0 1 Λ univ K 1 = ∅ := by
      ext q
      simp only [mem_highPValues_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s _ y _ u _ hu1 hfin
      rw [hfin_eq0 s y u hfin, norm_zero] at hu1
      linarith
    have hlow : lowPValues 0 1 Λ univ .control K (cParam δ 1 1 0 B + 1) ρ = ∅ := by
      ext q
      simp only [mem_lowPValues_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hs y _ u _ _ hfin hdist _ _ _
      rw [hfin_eq0 s y u hfin, hdist0 s hs y] at hdist
      exact not_lt_of_ge hdist (ENNReal.ofReal_pos.mpr hρ)
    rw [hhigh, hlow, sSup_empty, sInf_empty, phiParam_autonomous, EReal.coe_zero, add_zero]
    exact bot_lt_top
  · intro s _ y u hfin c hc
    rw [hfin_eq0 s y u hfin] at hc
    dsimp only [Λ] at hc ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
    refine Eventually.of_forall fun q ↦ ?_
    split_ifs
    · exact hc
    · exact hc.trans (EReal.zero_lt_top)
  · intro s _ y u hfin
    have heq : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} = Ioi 0 := by
      ext r; simp only [Set.mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
      intro _; rw [hfin_eq0 s y u hfin, smul_zero]; dsimp only [Λ]; simp
    rw [heq]; exact isOpen_Ioi
  · rw [bolzaCost_def, hint0]
    simp only [g, zero_add]
    have hnonneg : ∀ s, (0 : EReal) ≤ Λ s (y s) (u s) := fun s ↦ by
      dsimp only [Λ]; split_ifs <;> [exact le_rfl; exact le_top]
    have hneg0 : ∫⁻ s in Icc (0 : ℝ) 1, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ := by
      have h0 : (fun s ↦ (-Λ s (y s) (u s)).toENNReal) = fun _ ↦ 0 := by
        ext s; apply EReal.toENNReal_of_nonpos
        simpa using EReal.neg_le_neg_iff.mpr (hnonneg s)
      rw [h0, lintegral_zero]; exact ENNReal.zero_lt_top
    have hmono := erealSetIntegral_mono_ae (Eventually.of_forall fun s ↦ hnonneg s)
      (by simp) hneg0
    have hz : erealSetIntegral (fun _ ↦ (0 : EReal)) 0 1 = 0 := by
      rw [show (fun _ : ℝ ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
        erealSetIntegral_coe_eq_integral integrableOn_zero]
      simp
    simpa [hz] using hmono
  · intro hae
    have hae_false : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), False := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s ⟨ρ_s, hρ, hle⟩ hs
      rw [hdist0 s hs 0] at hle
      exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hρ)
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
    have hvol_pos : 0 < volume (Icc (0 : ℝ) 1) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]; norm_num
    exact hvol_pos.ne' hae_false

end Errata2Remark43

section Errata3Coro45Case1

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that
uniform boundedness of optimal controls in the calculus of variations setting
($b \equiv \mathrm{id}$, $\mathcal{S} = \mathbb{R}$, $\mathcal{U} = \mathbb{R}$) requires $g$ to
be bounded from below: $\Lambda(s, y, u) = \|u\|^2$ and $g(y) = -\|y\|^2$ satisfy `ConditionH`
for every $B \ge 0$, $\delta \in [0, 1)$, and $\chi$, yet $(y_c(s) = c s, u_c(s) = c)$ is a
global minimizer at $(0, 0)$ for every $c \in \mathbb{R}$. -/
theorem errata_coro45_case1_requires_g_bddBelow :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun _ _ u ↦ ((‖u‖ ^ 2 : ℝ) : EReal)
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun y ↦ ((-‖y‖ ^ 2 : ℝ) : EReal)
    let y_c : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun c s ↦ WithLp.toLp 2 fun _ ↦ c * s
    let u_c : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun c _ ↦ WithLp.toLp 2 fun _ ↦ c
    BasicAssumptions 0 1 Λ b univ univ g 1 1 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤) ∧
      (∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ (y u : EuclideanSpace ℝ (Fin 1)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M) ∧
      Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ (B δ : ℝ), 0 ≤ B → δ ∈ Ico 0 1 → ∀ χ : DistKind, ConditionH 0 1 Λ univ 1 1 B δ χ) ∧
      (∀ c : ℝ, IsBolzaMin 0 1 Λ b univ univ g 0 (y_c c) (u_c c)) ∧
      ¬ ∃ νbar : ℝ, ∀ c : ℝ,
        ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ‖u_c c s‖ ≤ νbar := by
  intro Λ b g y_c u_c
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ EReal.coe_ne_bot _
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (measurable_coe_real_ereal.comp
      ((continuous_norm.pow 2).comp continuous_snd.snd).measurable)
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 1 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, zero_le_one, Eventually.of_forall fun _ _ u _ ↦ ?_⟩
    exact EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg u])
  have hbnd : ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (y u : EuclideanSpace ℝ (Fin 1)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M :=
    fun C _ ↦ ⟨C ^ 2, sq_nonneg C, fun _ _ y u hyu ↦ by
      have huC : ‖u‖ ≤ C := by linarith [norm_nonneg y]
      rw [EReal.toReal_coe, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg u) huC 2⟩
  refine ⟨basicAssumptions_const_b hnb hmeas ContinuousLinearMap.norm_id_le
      (by rw [isControlCone_iff]; intro _ _ _ _; exact mem_univ _) (mem_univ _)
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_lt_top _) hlg
      (fun _ _ ↦ by dsimp only [Λ]; simp),
    fun _ _ _ _ ↦ EReal.coe_lt_top _, hbnd, convex_univ,
    fun B δ _ _ χ ↦ conditionH_sq_norm univ B δ χ, ?_, ?_⟩
  · intro c
    have hyc_eq : y_c c = fun s ↦ fin1Equiv.symm (c * s) := rfl
    have huc_eq : u_c c = fun _ ↦ fin1Equiv.symm c := rfl
    have hyc_deriv : ∀ s : ℝ, HasDerivAt (y_c c) (u_c c s) s := fun s ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ c * r) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      let L := fin1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
      exact L.hasFDerivAt.comp_hasDerivAt s hd
    have hyc_lip : LipschitzWith (Real.toNNReal |c|) (y_c c) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s₁ s₂
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg c)]
      have hsub : y_c c s₁ - y_c c s₂ = fin1Equiv.symm (c * (s₁ - s₂)) := by
        rw [hyc_eq, ← map_sub]; congr 1; ring
      rw [hsub, norm_fin1Equiv_symm, abs_mul]
    have hyc_w11 : MemW11 0 1 (y_c c) := by
      rw [memW11_iff]
      refine ⟨hyc_lip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
      rw [show deriv (y_c c) = u_c c from funext fun s ↦ (hyc_deriv s).deriv]
      have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
      exact memLp_const _
    have hcost_c : bolzaCost 0 1 Λ g (y_c c) (u_c c) = 0 := by
      rw [bolzaCost_def]
      have hnorm_u : ∀ s, ‖u_c c s‖ = |c| := fun _ ↦ by
        rw [huc_eq, norm_fin1Equiv_symm]
      have hfun : (fun s ↦ Λ s (y_c c s) (u_c c s)) = fun _ ↦ ((c ^ 2 : ℝ) : EReal) := by
        ext s; dsimp only [Λ]; rw [hnorm_u s, sq_abs]
      have hint : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Icc (0 : ℝ) 1) volume :=
        integrableOn_const (C := c ^ 2) (hs := measure_Icc_lt_top.ne)
      rw [hfun, erealSetIntegral_coe_eq_integral hint]
      simp only [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul,
        one_mul]
      have hnorm_y1 : ‖y_c c 1‖ = |c| := by
        rw [hyc_eq]; dsimp only; rw [mul_one, norm_fin1Equiv_symm]
      dsimp only [g]
      rw [hnorm_y1, sq_abs, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    have hadm_c : IsBolzaAdmissible 0 1 Λ b univ univ g 0 (y_c c) (u_c c) := by
      rw [isBolzaAdmissible_iff]
      refine ⟨hyc_w11, measurable_const.aemeasurable,
        Eventually.of_forall fun s ↦ by simp [(hyc_deriv s).deriv, b], ?_,
        Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
      · rw [hyc_eq]; simp [fin1Equiv]
      · rw [hcost_c]; exact EReal.zero_lt_top
    rw [isBolzaMin_iff]
    refine ⟨hadm_c, fun y u hadm ↦ ?_⟩
    rw [hcost_c, bolzaCost_def]
    have hadm' := (isBolzaAdmissible_iff ..).mp hadm
    have hint_lt : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) 0 1 < ⊤ := by
      have htot := hadm'.2.2.2.2.2.2
      rw [bolzaCost_def] at htot
      by_contra! htop
      rw [top_le_iff.mp htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at htot
      exact (lt_irrefl ⊤) htot
    have hneg_lt : ∫⁻ s in Icc (0 : ℝ) 1, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ := by
      have h0 : (fun s ↦ (-Λ s (y s) (u s)).toENNReal) = fun _ ↦ 0 := by
        ext s; apply EReal.toENNReal_of_nonpos
        have hnn : (0 : EReal) ≤ Λ s (y s) (u s) := EReal.coe_nonneg.mpr (sq_nonneg _)
        simpa using EReal.neg_le_neg_iff.mpr hnn
      rw [h0, lintegral_zero]; exact ENNReal.zero_lt_top
    have hcomp : AEMeasurable (fun s ↦ Λ s (y s) (u s)) (volume.restrict (Icc (0 : ℝ) 1)) :=
      aeMeasurable_comp_pair hmeas hadm'.1.continuousOn hadm'.2.1
    obtain ⟨_, hint_sq, _⟩ := erealSetIntegral_lt_top_implies_integrableOn hcomp
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_bot _) hneg_lt hint_lt
    let u₀ : ℝ → ℝ := fin1Equiv ∘ u
    let y₀ : ℝ → ℝ := fin1Equiv ∘ y
    have hsq_eq : (fun s ↦ u₀ s ^ 2) = fun s ↦ (Λ s (y s) (u s)).toReal := by
      ext s; dsimp only [Λ, u₀]
      rw [Function.comp_apply, EReal.toReal_coe, ← abs_fin1Equiv (u s), sq_abs]
    have hint_u0_sq : IntegrableOn (fun s ↦ u₀ s ^ 2) (Icc (0 : ℝ) 1) volume := by
      rwa [hsq_eq]
    have hu0_meas : AEMeasurable u₀ (volume.restrict (Icc (0 : ℝ) 1)) :=
      fin1Equiv.continuous.measurable.comp_aemeasurable hadm'.2.1
    have hint_u0 : IntegrableOn u₀ (Icc (0 : ℝ) 1) volume := by
      refine (hint_u0_sq.add
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))).mono'
        hu0_meas.aestronglyMeasurable ?_
      filter_upwards with s
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (u₀ s), sq_abs (u₀ s)]
    have hy0_w11 := memW11_comp_linearIsometryEquiv fin1Equiv hadm'.1
    have hy0_deriv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), deriv y₀ s = u₀ s := by
      filter_upwards [hadm'.2.2.1] with s hs
      dsimp only [y₀, u₀]
      rw [deriv_comp_linearIsometryEquiv fin1Equiv y s, hs]; simp [b]
    have hy0_1 : y₀ 1 = ∫ s in Icc (0 : ℝ) 1, u₀ s ∂volume := by
      have hsub := ((memW11_iff ..).mp hy0_w11).1.integral_deriv_eq_sub
      have hy0_0 : (fin1Equiv ∘ y) 0 = 0 := by simp [hadm'.2.2.2.1]
      rw [hy0_0, sub_zero, intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioc_ae_eq_Icc] at hsub
      dsimp only [y₀, u₀]
      rw [← hsub]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hy0_deriv
      filter_upwards [hy0_deriv] with s hs hsIcc
      exact hs hsIcc
    set μ : ℝ := y₀ 1
    have h_calc : ∫ s in Icc (0 : ℝ) 1, (u₀ s - μ) ^ 2 ∂volume =
        (∫ s in Icc (0 : ℝ) 1, u₀ s ^ 2 ∂volume) - μ ^ 2 := by
      have h1 : IntegrableOn (fun s ↦ u₀ s ^ 2 - 2 * μ * u₀ s) (Icc (0 : ℝ) 1) volume :=
        hint_u0_sq.sub (hint_u0.const_mul (2 * μ))
      have h2 : IntegrableOn (fun _ : ℝ ↦ μ ^ 2) (Icc (0 : ℝ) 1) volume :=
        integrableOn_const (C := μ ^ 2) (hs := measure_Icc_lt_top.ne)
      have heq_f : (fun s ↦ (u₀ s - μ) ^ 2) = fun s ↦ (u₀ s ^ 2 - 2 * μ * u₀ s) + μ ^ 2 := by
        ext s; ring
      rw [heq_f, integral_add h1 h2, integral_sub hint_u0_sq (hint_u0.const_mul (2 * μ)),
        integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one,
        ← hy0_1]
      ring
    have hnonneg : 0 ≤ ∫ s in Icc (0 : ℝ) 1, (u₀ s - μ) ^ 2 ∂volume :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have h_coe_int : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) 0 1 =
        ((∫ s in Icc (0 : ℝ) 1, u₀ s ^ 2 ∂volume : ℝ) : EReal) := by
      have hfun : (fun s ↦ Λ s (y s) (u s)) = fun s ↦ ((u₀ s ^ 2 : ℝ) : EReal) := by
        ext s; dsimp only [Λ, u₀]; rw [Function.comp_apply, ← abs_fin1Equiv (u s), sq_abs]
      rw [hfun, erealSetIntegral_coe_eq_integral hint_u0_sq]
    have hy1_sq : ‖y 1‖ ^ 2 = μ ^ 2 := by
      rw [← abs_fin1Equiv (y 1), sq_abs]; rfl
    rw [h_coe_int]
    dsimp only [g]
    rw [hy1_sq, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith
  · rintro ⟨νbar, hν⟩
    set c : ℝ := max 0 νbar + 1
    have hc_pos : 0 < c := by positivity
    have hae_false : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), False := by
      filter_upwards [hν c] with s hs
      have hnorm : ‖u_c c s‖ = c := by
        change ‖fin1Equiv.symm c‖ = c
        rw [norm_fin1Equiv_symm, abs_of_pos hc_pos]
      rw [hnorm] at hs
      linarith [le_max_right 0 νbar]
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
    have hvol_pos : 0 < volume (Icc (0 : ℝ) 1) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]; norm_num
    exact hvol_pos.ne' hae_false

end Errata3Coro45Case1

section Errata4Coro51Case2

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that local
Lipschitz continuity of the value function $V(t, x)$ on $[t_0, T) \times \mathbb{R}$ fails when
$\mathcal{U} \neq \mathbb{R}$ and $g$ is bounded from below and locally bounded but not locally
Lipschitz: for $\Lambda(s, y, u) = \|u\|^2$, $\mathcal{U} = [0, \infty)$,
$\mathcal{S} = \mathbb{R}$, and $g(y) = \sqrt{\max(y, 0)}$, every problem $(P_{t,x})$ has
value $\sqrt{\max(x, 0)}$, which is not locally Lipschitz at $(0, 0)$. -/
theorem errata_coro51_case2_not_locally_lipschitz :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun _ _ u ↦ ((‖u‖ ^ 2 : ℝ) : EReal)
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | 0 ≤ u.ofLp 0}
    let S : Set (EuclideanSpace ℝ (Fin 1)) := univ
    let g : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun y ↦ ((Real.sqrt (max (y.ofLp 0) 0) : ℝ) : EReal)
    BasicAssumptions 0 1 Λ b U S g 1 1 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤) ∧
      (∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ (y u : EuclideanSpace ℝ (Fin 1)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M) ∧
      (∀ z, g z < ⊤) ∧
      (∀ z₀ : EuclideanSpace ℝ (Fin 1), ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧
        ∀ z ∈ Metric.ball z₀ r, |(g z).toReal| ≤ M) ∧
      (∃ m_g : ℝ, ∀ z, (m_g : EReal) ≤ g z) ∧
      ((0 : EuclideanSpace ℝ (Fin 1)) ∈ U ∧ S = univ) ∧
      (∀ (B δ : ℝ), 0 ≤ B → δ ∈ Ico 0 1 → ∀ χ : DistKind, ConditionH 0 1 Λ U 1 1 B δ χ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        ∃ y_star u_star, IsBolzaMin t 1 Λ b U S g x y_star u_star) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        infBolza t 1 Λ b U S g x = ((Real.sqrt (max (x.ofLp 0) 0) : ℝ) : EReal)) ∧
      ¬ LocallyLipschitzOn (Ico (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))))
        (fun p ↦ (infBolza p.1 1 Λ b U S g p.2).toReal) := by
  intro Λ b U S g
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ EReal.coe_ne_bot _
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (measurable_coe_real_ereal.comp
      ((continuous_norm.pow 2).comp continuous_snd.snd).measurable)
  have hU : IsControlCone U := by
    rw [isControlCone_iff]
    intro u hu r hr
    change 0 ≤ r * u.ofLp 0
    exact mul_nonneg hr.le hu
  have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U :=
    show (0 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 from le_rfl
  have hlg : HasLinearGrowthBelow 0 1 Λ U 1 1 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, zero_le_one, Eventually.of_forall fun _ _ u _ ↦ ?_⟩
    exact EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg u])
  have hbnd : ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ (y u : EuclideanSpace ℝ (Fin 1)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M :=
    fun C _ ↦ ⟨C ^ 2, sq_nonneg C, fun _ _ y u hyu ↦ by
      have huC : ‖u‖ ≤ C := by linarith [norm_nonneg y]
      rw [EReal.toReal_coe, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg u) huC 2⟩
  have hmin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      IsBolzaMin t 1 Λ b U S g x (fun _ ↦ x) (fun _ ↦ 0) := by
    intro t ht x
    have hy_w11 : MemW11 t 1 (fun _ : ℝ ↦ x) := by
      rw [memW11_iff]
      refine ⟨(LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
      simp only [deriv_const']; exact MemLp.zero
    have hcost0 : bolzaCost t 1 Λ g (fun _ ↦ x) (fun _ ↦ 0) = g x := by
      rw [bolzaCost_def]
      have hfun : (fun s ↦ Λ s x (0 : EuclideanSpace ℝ (Fin 1))) = fun _ ↦ ((0 : ℝ) : EReal) := by
        ext s; dsimp only [Λ]; simp
      rw [hfun, erealSetIntegral_coe_eq_integral integrableOn_zero]
      simp
    have hadm0 : IsBolzaAdmissible t 1 Λ b U S g x (fun _ ↦ x) (fun _ ↦ 0) := by
      rw [isBolzaAdmissible_iff]
      refine ⟨hy_w11, measurable_const.aemeasurable,
        Eventually.of_forall fun _ ↦ by simp [deriv_const', b], rfl,
        Eventually.of_forall fun _ ↦ h0U, fun _ _ ↦ mem_univ _, ?_⟩
      rw [hcost0]; exact EReal.coe_lt_top _
    rw [isBolzaMin_iff]
    refine ⟨hadm0, fun y u hadm ↦ ?_⟩
    rw [hcost0, bolzaCost_def]
    have hadm' := (isBolzaAdmissible_iff ..).mp hadm
    have hnonneg : ∀ s, (0 : EReal) ≤ Λ s (y s) (u s) :=
      fun s ↦ EReal.coe_nonneg.mpr (sq_nonneg _)
    have hneg_lt : ∫⁻ s in Icc t 1, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ := by
      have h0 : (fun s ↦ (-Λ s (y s) (u s)).toENNReal) = fun _ ↦ 0 := by
        ext s; apply EReal.toENNReal_of_nonpos
        simpa using EReal.neg_le_neg_iff.mpr (hnonneg s)
      rw [h0, lintegral_zero]; exact ENNReal.zero_lt_top
    have hint_ge0 : (0 : EReal) ≤ erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t 1 := by
      have hmono := erealSetIntegral_mono_ae (Eventually.of_forall hnonneg) (by simp) hneg_lt
      have hz : erealSetIntegral (fun _ ↦ (0 : EReal)) t 1 = 0 := by
        rw [show (fun _ : ℝ ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
          erealSetIntegral_coe_eq_integral integrableOn_zero]
        simp
      rwa [hz] at hmono
    let y₀ : ℝ → ℝ := fin1Equiv ∘ y
    have hy0_w11 := memW11_comp_linearIsometryEquiv fin1Equiv hadm'.1
    have hy0_deriv : ∀ᵐ s ∂volume.restrict (Icc t 1), 0 ≤ deriv y₀ s := by
      filter_upwards [hadm'.2.2.1, hadm'.2.2.2.2.1] with s hdy huU
      dsimp only [y₀]
      rw [deriv_comp_linearIsometryEquiv fin1Equiv y s, hdy]
      dsimp only [b]
      exact huU
    have hy0_diff : (y 1).ofLp 0 - x.ofLp 0 = ∫ s in Icc t 1, deriv y₀ s ∂volume := by
      have hsub := ((memW11_iff ..).mp hy0_w11).1.integral_deriv_eq_sub
      rw [intervalIntegral.integral_of_le ht.2, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hsub
      dsimp only [y₀]
      rw [hsub]
      change (y 1).ofLp 0 - x.ofLp 0 = (y 1).ofLp 0 - (y t).ofLp 0
      rw [hadm'.2.2.2.1]
    have hy1_ge : x.ofLp 0 ≤ (y 1).ofLp 0 := by
      have hint_nonneg : 0 ≤ ∫ s in Icc t 1, deriv y₀ s ∂volume :=
        setIntegral_nonneg_ae measurableSet_Icc
          ((ae_restrict_iff' measurableSet_Icc).mp hy0_deriv)
      linarith
    have hg_le : g x ≤ g (y 1) := EReal.coe_le_coe_iff.mpr
      (Real.sqrt_le_sqrt (max_le_max_right 0 hy1_ge))
    simpa using add_le_add hint_ge0 hg_le
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      infBolza t 1 Λ b U S g x = ((Real.sqrt (max (x.ofLp 0) 0) : ℝ) : EReal) :=
    fun t ht x ↦ by
      have hcost : bolzaCost t 1 Λ g (fun _ ↦ x) (fun _ ↦ 0) = g x := by
        rw [bolzaCost_def]
        have hfun : (fun s ↦ Λ s x (0 : EuclideanSpace ℝ (Fin 1))) = fun _ ↦ ((0 : ℝ) : EReal) :=
          by ext s; dsimp only [Λ]; simp
        rw [hfun, erealSetIntegral_coe_eq_integral integrableOn_zero]
        simp
      exact (hmin t ht x).bolzaCost_eq_infBolza.symm.trans hcost
  refine ⟨basicAssumptions_const_b hnb hmeas ContinuousLinearMap.norm_id_le hU h0U
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_lt_top _) hlg
      (fun _ _ ↦ by dsimp only [Λ]; simp),
    fun _ _ _ _ ↦ EReal.coe_lt_top _, hbnd,
    fun _ ↦ EReal.coe_lt_top _, ?_,
    ⟨0, fun z ↦ EReal.coe_le_coe_iff.mpr (Real.sqrt_nonneg _)⟩, ⟨h0U, rfl⟩,
    fun B δ _ _ χ ↦ conditionH_sq_norm U B δ χ,
    fun t ht x ↦ ⟨fun _ ↦ x, fun _ ↦ 0, hmin t ht x⟩, hval, ?_⟩
  · intro z₀
    refine ⟨1, zero_lt_one, Real.sqrt (|z₀.ofLp 0| + 1), Real.sqrt_nonneg _, fun z hz ↦ ?_⟩
    have hdist : |z.ofLp 0 - z₀.ofLp 0| < 1 := by
      have h1 : ‖z - z₀‖ < 1 := Metric.mem_ball.mp hz
      rwa [← abs_fin1Equiv (z - z₀)] at h1
    have hz_le : z.ofLp 0 ≤ |z₀.ofLp 0| + 1 := by
      linarith [(abs_lt.mp hdist).2, le_abs_self (z₀.ofLp 0)]
    rw [EReal.toReal_coe, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (max_le hz_le (by positivity))
  · intro hLip
    have h0_mem : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈
        Ico (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) :=
      ⟨⟨le_rfl, zero_lt_one⟩, mem_univ _⟩
    obtain ⟨K, t, ht, hKt⟩ := hLip h0_mem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
    set h : ℝ := min (δ / 2) (1 / ((K : ℝ) + 1) ^ 2)
    have hh_pos : 0 < h := lt_min (half_pos hδ) (by positivity)
    have hh_lt_δ : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hh_le_inv : h ≤ 1 / ((K : ℝ) + 1) ^ 2 := min_le_right _ _
    set x_h : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm h
    have hx_norm : ‖x_h‖ = h := by rw [norm_fin1Equiv_symm, abs_of_pos hh_pos]
    have hp0_mem : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) ∈ t :=
      hball ⟨Metric.mem_ball_self hδ, h0_mem⟩
    have hp1_mem : ((0 : ℝ), x_h) ∈ t := by
      refine hball ⟨?_, ⟨⟨le_rfl, zero_lt_one⟩, mem_univ _⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero, dist_zero_right,
        hx_norm, max_eq_right hh_pos.le]
      exact hh_lt_δ
    have hdist_le := hKt.dist_le_mul ((0 : ℝ), x_h) hp1_mem
      ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) hp0_mem
    have hf1 : (infBolza 0 1 Λ b U S g x_h).toReal = Real.sqrt h := by
      rw [hval 0 ⟨le_rfl, zero_le_one⟩ x_h, EReal.toReal_coe]
      have hx0 : x_h.ofLp 0 = h := rfl
      rw [hx0, max_eq_left hh_pos.le]
    have hf0 : (infBolza 0 1 Λ b U S g 0).toReal = 0 := by
      rw [hval 0 ⟨le_rfl, zero_le_one⟩ 0, EReal.toReal_coe]
      simp
    have hp_dist : dist ((0 : ℝ), x_h) ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) = h := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero, dist_zero_right, hx_norm,
        max_eq_right hh_pos.le]
    rw [hf1, hf0, hp_dist, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg h)] at hdist_le
    have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
    have hsqrt_le : Real.sqrt h ≤ 1 / ((K : ℝ) + 1) := by
      have h1 := Real.sqrt_le_sqrt hh_le_inv
      rwa [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), ← one_div] at h1
    have hmul1 : Real.sqrt h ≤ ((K : ℝ) * Real.sqrt h) * Real.sqrt h := by
      calc Real.sqrt h ≤ (K : ℝ) * h := hdist_le
        _ = (K : ℝ) * (Real.sqrt h * Real.sqrt h) := by rw [Real.mul_self_sqrt hh_pos.le]
        _ = ((K : ℝ) * Real.sqrt h) * Real.sqrt h := by ring
    have hge1 : 1 ≤ (K : ℝ) * Real.sqrt h := (le_mul_iff_one_le_left hsqrt_pos).mp hmul1
    have hlt1 : (K : ℝ) * Real.sqrt h < 1 := by
      have hK_le := mul_le_mul_of_nonneg_left hsqrt_le K.coe_nonneg
      have hfrac : (K : ℝ) * (1 / ((K : ℝ) + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      exact hK_le.trans_lt hfrac
    linarith

end Errata4Coro51Case2

end Papers.arxiv_2201_06158

end

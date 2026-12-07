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
standard Lean axioms documenting the five statement discrepancies in P. Bettiol and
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
* `Papers.arxiv_2201_06158.errata_uniform_boundedness_extended_requires_domainPropagation`:
  extended-real piecewise-linear Lagrangian in dimension $1$ satisfying `BasicAssumptions`,
  `IsStarShapedDom`, literal `(H_B^\delta(\chi))` (`ConditionHLiteral`) for every $\chi$, lower
  semicontinuity `(a)`, open radial sections `(b)`, and `(c)` $\mathrm{dist}_\chi > 0$ a.e.
  along a sequence of global minimizers at $(0, 0)$ with running cost $\le 110$, whose controls
  have $L^\infty$ norms $100 + k \to \infty$.

## Source correspondence

* Section 3.3, Definition 3.6 (second bullet): `errata_def36_wellInside_control_radial_vs_ball`.
* Section 4, Theorem 4.1 (extended-valued case without domain propagation):
  `errata_uniform_boundedness_extended_requires_domainPropagation`.
* Section 4, Remark 4.3 (first bullet): `errata_remark43_b_not_implies_c_control`.
* Section 4, Corollary 4.5 (Case 1): `errata_coro45_case1_requires_g_bddBelow`.
* Section 5, Corollary 5.1 (under Case 2): `errata_coro51_case2_not_locally_lipschitz`.

## Formalization notes

* Section 2.2, Condition `(S)` & Section 4, Theorem 4.1 (extended-valued case): literal
  Condition `(S)` without local time-domain propagation (`ConditionHLiteral`) is insufficient
  for extended-valued Theorem 4.1
  (`errata_uniform_boundedness_extended_requires_domainPropagation`).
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
  simp only [deriv]
  exact congrArg (fun φ ↦ φ 1) (L.toContinuousLinearEquiv.comp_fderiv (f := y) (x := s))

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
    (let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → EReal :=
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
      ¬ WellInsideDom 0 1 Λ .control A) := by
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
    (let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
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
        ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ 0 1 .control (s, y_star s, u_star s))) := by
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
    (let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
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
        ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ‖u_c c s‖ ≤ νbar) := by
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
    (let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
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
      (∀ (B δ : ℝ), δ ∈ Ico 0 1 → ∀ χ : DistKind, ConditionH 0 1 Λ U 1 1 B δ χ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        ∃ y_star u_star, IsBolzaMin t 1 Λ b U S g x y_star u_star) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
        infBolza t 1 Λ b U S g x = ((Real.sqrt (max (x.ofLp 0) 0) : ℝ) : EReal)) ∧
      ¬ LocallyLipschitzOn (Ico (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))))
        (fun p ↦ (infBolza p.1 1 Λ b U S g p.2).toReal)) := by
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
          erealSetIntegral_coe_eq_integral integrableOn_zero]; simp
      rwa [hz] at hmono
    let y₀ : ℝ → ℝ := fin1Equiv ∘ y
    have hy0_w11 := memW11_comp_linearIsometryEquiv fin1Equiv hadm'.1
    have hy0_deriv : ∀ᵐ s ∂volume.restrict (Icc t 1), 0 ≤ deriv y₀ s := by
      filter_upwards [hadm'.2.2.1, hadm'.2.2.2.2.1] with s hdy huU
      dsimp only [y₀, b]; rw [deriv_comp_linearIsometryEquiv fin1Equiv y s, hdy]; exact huU
    have hy0_diff : (y 1).ofLp 0 - x.ofLp 0 = ∫ s in Icc t 1, deriv y₀ s ∂volume := by
      have hsub := ((memW11_iff ..).mp hy0_w11).1.integral_deriv_eq_sub
      rw [intervalIntegral.integral_of_le ht.2, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hsub
      dsimp only [y₀]; rw [hsub]; change (y 1).ofLp 0 - x.ofLp 0 = (y 1).ofLp 0 - (y t).ofLp 0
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
    fun B δ _ χ ↦ conditionH_sq_norm U B δ χ,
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
      rw [hval 0 ⟨le_rfl, zero_le_one⟩ 0, EReal.toReal_coe]; simp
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

section Errata5Theorem41LiteralS

private lemma abs_clamp_sub_le (a b s₁ s₂ : ℝ) :
    |min (max s₁ a) b - min (max s₂ a) b| ≤ |s₁ - s₂| := by
  have hmin : ∀ x y c : ℝ, |min x c - min y c| ≤ |x - y| := fun x y c ↦ by
    rw [abs_le]; simp only [min_def]; constructor <;> split_ifs <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hmax : ∀ x y c : ℝ, |max x c - max y c| ≤ |x - y| := fun x y c ↦ by
    rw [abs_le]; simp only [max_def]; constructor <;> split_ifs <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  exact (hmin _ _ b).trans (hmax s₁ s₂ a)

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that
extended-valued Theorem 4.1 (`uniform_boundedness_extended`) fails when domain-propagating
Condition `(S)` is replaced by literal Condition `(S)` (`ConditionHLiteral`): the Lagrangian
satisfies `BasicAssumptions`, `IsStarShapedDom`, `ConditionHLiteral` for all $\chi \in
\{\mathrm{euclid}, \mathrm{control}, \mathrm{infty}\}$ at $B = 110, \delta = 0$, lower
semicontinuity `(a)`, and open radial sections `(b)`, while admitting a sequence of global
minimizers $(y_k, u_k)$ at $(0, 0)$ with running cost $100.8 \le 110$ and a.e. well-inside controls
`(c)` for all $\chi$, yet $\mathrm{ess\ sup} \|u_k\| = 100 + k \to \infty$. -/
theorem errata_uniform_boundedness_extended_requires_domainPropagation :
    (let Λ₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u ↦ if ‖u‖ < 100 then 11 * ‖u‖ else 10 * ‖u‖ - 2
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun s _ u ↦ if s ≤ 1 / 10 ∨ ‖u‖ < 1 then (Λ₀ u : EReal) else ⊤
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun y ↦ ((10 * max (1000 - y.ofLp 0) 0 : ℝ) : EReal)
    let y_k : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun k s ↦
      let L : ℝ := 1 / (10 * (k : ℝ))
      WithLp.toLp 2 fun _ ↦
        (100 + (k : ℝ)) * min (max s 0) L + 100 * min (max (s - L) 0) (1 / 10 - L)
    let u_k : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun k s ↦
      let L : ℝ := 1 / (10 * (k : ℝ))
      WithLp.toLp 2 fun _ ↦ if s ≤ L then 100 + (k : ℝ) else if s ≤ 1 / 10 then 100 else 0
    BasicAssumptions 0 1 Λ b univ univ g 1 9 0 ∧
      IsStarShapedDom 0 1 Λ ∧
      (∀ χ : DistKind, ConditionHLiteral 0 1 Λ univ 9 0 110 0 χ) ∧
      ¬ ConditionS 0 1 Λ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        LowerSemicontinuousWithinAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Λ q.1 y q.2)
          (Icc 0 1 ×ˢ univ) (s, u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) ∧
      (∀ k : ℕ, 1 ≤ k →
        IsBolzaMin 0 1 Λ b univ univ g 0 (y_k k) (u_k k) ∧
        erealSetIntegral (fun s ↦ Λ s (y_k k s) (u_k k s)) 0 1 ≤ (110 : EReal) ∧
        ∀ χ : DistKind, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
          ∃ ρ_s > 0, ENNReal.ofReal ρ_s ≤ distChi Λ 0 1 χ (s, y_k k s, u_k k s)) ∧
      ¬ ∃ νbar : ℝ, 0 < νbar ∧
        ∀ k : ℕ, 1 ≤ k → ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ‖u_k k s‖ ≤ νbar) := by
  intro Λ₀ Λ b g y_k u_k
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ by
    dsimp only [Λ]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
  have hΛ₀_meas : Measurable Λ₀ :=
    Measurable.ite (measurableSet_Iio.preimage continuous_norm.measurable)
      (measurable_const.mul continuous_norm.measurable)
      ((measurable_const.mul continuous_norm.measurable).sub measurable_const)
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (Measurable.ite
      ((measurableSet_Iic.preimage continuous_fst.measurable).union
        (measurableSet_Iio.preimage (continuous_norm.comp continuous_snd.snd).measurable))
      (measurable_coe_real_ereal.comp (hΛ₀_meas.comp continuous_snd.snd.measurable))
      measurable_const)
  have hU : IsControlCone (univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    (isControlCone_iff _).mpr fun _ _ _ _ ↦ mem_univ _
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 9 0 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨by norm_num, le_rfl, Eventually.of_forall fun _ _ u _ ↦ ?_⟩
    dsimp only [Λ]; split_ifs
    · refine EReal.coe_le_coe_iff.mpr ?_; dsimp only [Λ₀]
      split_ifs with hu <;> [nlinarith [norm_nonneg u]; linarith [not_lt.mp hu]]
    · rw [sub_zero]; exact le_top
  have hb_ass : BasicAssumptions 0 1 Λ b univ univ g 1 9 0 := by
    rw [basicAssumptions_iff]
    refine ⟨zero_lt_one, hnb, hmeas, measurable_const, zero_le_one,
      fun y ↦ ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg y]),
      ⟨0, mem_univ _⟩, hU, fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩, hlg,
      fun t _ x _ ↦ ⟨fun _ ↦ x, fun _ ↦ 0, ?_⟩⟩
    rw [isBolzaAdmissible_iff, memW11_iff]
    have h0_val : ∀ s, Λ s x (0 : EuclideanSpace ℝ (Fin 1)) = (0 : EReal) := fun s ↦ by
      have h0lt : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < 1 := by simp
      dsimp only [Λ, Λ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h0lt) h]; simp
    refine ⟨⟨(LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval,
        by simp only [deriv_const']; exact MemLp.zero⟩, measurable_const.aemeasurable,
      Eventually.of_forall fun _ ↦ by simp [deriv_const', b], rfl,
      Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
    dsimp only [g]
    rw [bolzaCost_def, show (fun s ↦ Λ s x (0 : EuclideanSpace ℝ (Fin 1))) =
        fun _ ↦ ((0 : ℝ) : EReal) from funext h0_val,
      erealSetIntegral_coe_eq_integral integrableOn_zero, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  have hstar : IsStarShapedDom 0 1 Λ := by
    rw [isStarShapedDom_iff]; refine Eventually.of_forall fun s y u hfin r hr hr1 ↦ ?_
    have hcond : s ≤ 1 / 10 ∨ ‖u‖ < 1 := by
      by_contra hnot; dsimp only [Λ] at hfin
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hfin; exact (lt_irrefl ⊤) hfin
    have hcond_r : s ≤ 1 / 10 ∨ ‖r • u‖ < 1 := hcond.imp id fun hu ↦ by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u) hr1) hu
    dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_r h]; exact EReal.coe_lt_top _
  have hSlit : ConditionSLiteralWitness 0 1 Λ 0 0 (fun _ ↦ 0) 1 := by
    rw [conditionSLiteralWitness_iff]
    refine ⟨le_rfl, le_rfl, zero_lt_one, integrableOn_zero,
      Eventually.of_forall fun s s₁ _ s₂ _ y u hfin₁ hfin₂ ↦ ?_⟩
    have h1 : Λ s₁ y u = (Λ₀ u : EReal) := by
      dsimp only [Λ] at hfin₁ ⊢; split_ifs at hfin₁ ⊢ <;> [rfl; exact absurd hfin₁ (lt_irrefl ⊤)]
    have h2 : Λ s₂ y u = (Λ₀ u : EReal) := by
      dsimp only [Λ] at hfin₂ ⊢; split_ifs at hfin₂ ⊢ <;> [rfl; exact absurd hfin₂ (lt_irrefl ⊤)]
    rw [h1, h2]; simp
  have hrad_sub_high : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)),
      101 ≤ ‖u‖ → Λ s y u < ⊤ → ∀ p ∈ radialMuSubdiff Λ s y u, p = -2 := by
    intro s _ y u hu hfin p hp
    have hs_le : s ≤ 1 / 10 := by
      by_contra hnot; dsimp only [Λ] at hfin
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hnot, by linarith⟩)] at hfin
      exact (lt_irrefl ⊤) hfin
    rw [mem_radialMuSubdiff_iff] at hp
    have hμ_eval : ∀ μ : ℝ, 0 < μ → μ ≤ ‖u‖ / 100 →
        Λ s y (μ⁻¹ • u) * (μ : EReal) = ((10 * ‖u‖ - 2 * μ : ℝ) : EReal) := by
      intro μ hμ_pos hμ_le
      have hnorm_ge100 : ¬ ‖μ⁻¹ • u‖ < 100 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le), inv_mul_eq_div, not_lt]
        exact (le_div_iff₀ hμ_pos).mpr (by linarith [(le_div_iff₀ (by norm_num)).mp hμ_le])
      dsimp only [Λ, Λ₀]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hs_le) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnorm_ge100, ← EReal.coe_mul,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
      congr 1; field_simp [hμ_pos.ne']
    have h1 := hμ_eval 1 zero_lt_one (by linarith)
    simp only [inv_one, one_smul, EReal.coe_one, mul_one] at h1
    have h_low := hp.2.2 (1 / 2) (by norm_num); have h_high := hp.2.2 (101 / 100) (by norm_num)
    rw [h1, hμ_eval (1 / 2) (by norm_num) (by linarith), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h_low
    rw [h1, hμ_eval (101 / 100) (by norm_num) (by linarith), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h_high
    linarith
  have hrad_sub_low : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)),
      ‖u‖ < 50 → Λ s y u < ⊤ → ∀ p ∈ radialMuSubdiff Λ s y u, p = 0 := by
    intro s _ y u hu hfin p hp; rw [mem_radialMuSubdiff_iff] at hp
    by_cases hu0 : u = 0
    · subst hu0
      have h0_val : ∀ μ : ℝ, 0 < μ →
          Λ s y (μ⁻¹ • (0 : EuclideanSpace ℝ (Fin 1))) * (μ : EReal) = 0 := fun μ _ ↦ by
        simp only [smul_zero]; dsimp only [Λ, Λ₀]
        have hlt1 : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < 1 := by simp
        have hlt100 : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < 100 := by simp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hlt1) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt100 h]; simp
      have h1 := h0_val 1 zero_lt_one; simp only [inv_one, one_smul, EReal.coe_one, mul_one] at h1
      have hle2 := hp.2.2 2 (by norm_num); have hle_half := hp.2.2 (1 / 2) (by norm_num)
      rw [h1, h0_val 2 (by norm_num), zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle2
      rw [h1, h0_val (1 / 2) (by norm_num), zero_add, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at hle_half
      linarith
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hΛ_val : Λ s y u = ((11 * ‖u‖ : ℝ) : EReal) := by
        dsimp only [Λ] at hfin ⊢; split_ifs at hfin ⊢
        · dsimp only [Λ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : ‖u‖ < 100) h]
        · exact absurd hfin (lt_irrefl ⊤)
      have hμ_ge : ∀ μ : ℝ, ‖u‖ / 100 < μ → (s ≤ 1 / 10 ∨ ‖μ⁻¹ • u‖ < 1) →
          Λ s y (μ⁻¹ • u) * (μ : EReal) = ((11 * ‖u‖ : ℝ) : EReal) := by
        intro μ hμ_gt hdom; have hμ_pos : 0 < μ := lt_trans (by positivity) hμ_gt
        have hlt100 : ‖μ⁻¹ • u‖ < 100 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le), inv_mul_eq_div]
          exact (div_lt_iff₀ hμ_pos).mpr (by linarith [(div_lt_iff₀ (by norm_num)).mp hμ_gt])
        dsimp only [Λ, Λ₀]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hdom h, ite_eq_left_iff.mpr fun h ↦ absurd hlt100 h,
          ← EReal.coe_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
        congr 1; field_simp [hμ_pos.ne']
      by_cases hs_le : s ≤ 1 / 10
      · have h_zero : p = 0 := by
          have h2 := hp.2.2 2 (by norm_num); have hhalf := hp.2.2 (3 / 4) (by norm_num)
          rw [hΛ_val, hμ_ge 2 (by linarith) (Or.inl hs_le), ← EReal.coe_add,
            EReal.coe_le_coe_iff] at h2
          rw [hΛ_val, hμ_ge (3 / 4) (by linarith) (Or.inl hs_le), ← EReal.coe_add,
            EReal.coe_le_coe_iff] at hhalf
          linarith
        subst h_zero; exfalso; set μ₀ : ℝ := ‖u‖ / 100
        have hμ₀_pos : 0 < μ₀ := by positivity
        have hμ₀_norm : ‖μ₀⁻¹ • u‖ = 100 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₀_pos.le), inv_mul_eq_div]
          dsimp only [μ₀]; field_simp [hu_pos.ne']
        have hμ₀_eval : Λ s y (μ₀⁻¹ • u) * (μ₀ : EReal) = ((9.98 * ‖u‖ : ℝ) : EReal) := by
          dsimp only [Λ, Λ₀]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hs_le) h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hμ₀_norm]; norm_num),
            hμ₀_norm, ← EReal.coe_mul]
          congr 1; dsimp only [μ₀]; ring
        have hbot := hp.2.2 μ₀ hμ₀_pos
        rw [hΛ_val, hμ₀_eval, mul_zero, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff] at hbot
        linarith
      · have hu_lt1 : ‖u‖ < 1 := by
          by_contra hnot; dsimp only [Λ] at hfin
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hs_le, hnot⟩)] at hfin
          exact (lt_irrefl ⊤) hfin
        set μ₁ : ℝ := (1 + ‖u‖) / 2
        have hμ₁_gt_u : ‖u‖ < μ₁ := by dsimp only [μ₁]; linarith
        have hμ₁_lt_1 : μ₁ < 1 := by dsimp only [μ₁]; linarith
        have hμ₁_pos : 0 < μ₁ := lt_trans hu_pos hμ₁_gt_u
        have hμ₁_dom : ‖μ₁⁻¹ • u‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₁_pos.le), inv_mul_eq_div]
          exact (div_lt_one hμ₁_pos).mpr hμ₁_gt_u
        have h2_dom : ‖(2 : ℝ)⁻¹ • u‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_eq_div]; linarith
        have h2 := hp.2.2 2 (by norm_num); have h1_sub := hp.2.2 μ₁ hμ₁_pos
        rw [hΛ_val, hμ_ge 2 (by linarith) (Or.inr h2_dom), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h2
        rw [hΛ_val, hμ_ge μ₁ (by linarith) (Or.inr hμ₁_dom), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1_sub
        have : p * (μ₁ - 1) ≤ 0 := by linarith
        nlinarith [show p ≤ 0 by linarith]
  have hHLit : ∀ χ : DistKind, ConditionHLiteral 0 1 Λ univ 9 0 110 0 χ := fun χ ↦ by
    rw [conditionHLiteral_iff]
    refine ⟨0, 0, fun _ ↦ 0, 1, (conditionHLiteralWitness_iff ..).mpr ⟨hSlit, fun K _ ↦ ?_⟩⟩
    refine ⟨101, by norm_num, 50, by rw [cParam_def]; norm_num, fun ρ _ ↦ ?_⟩
    have hhigh : sSup (highPValues 0 1 Λ univ K 101) ≤ (-2 : EReal) := sSup_le fun q hq ↦ by
      rw [mem_highPValues_iff] at hq; rcases hq with ⟨s, hs, y, _, u, _, hu, hfin, p, hp, rfl⟩
      rw [hrad_sub_high s hs y u hu hfin p hp]; exact le_rfl
    have hlow : (0 : EReal) ≤ sInf (lowPValues 0 1 Λ univ χ K 50 ρ) := le_sInf fun q hq ↦ by
      rw [mem_lowPValues_iff] at hq; rcases hq with ⟨s, hs, y, _, u, _, hu, hfin, _, p, hp, rfl⟩
      rw [hrad_sub_low s hs y u hu hfin p hp]; exact le_rfl
    rw [phiParam_autonomous, EReal.coe_zero, add_zero]
    exact (hhigh.trans_lt (by norm_num : (-2 : EReal) < 0)).trans_le hlow
  have hnotS : ¬ ConditionS 0 1 Λ := by
    rintro hS; rw [conditionS_iff] at hS; rcases hS with ⟨κ, A, γ, ε_star, hSw⟩
    rw [conditionSWitness_iff] at hSw; have hε : 0 < ε_star := hSw.2.2.1
    set δ : ℝ := min (1 / 10) (ε_star / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_tenth : δ ≤ 1 / 10 := min_le_left _ _
    have hδ_eps : δ ≤ ε_star / 2 := min_le_right _ _
    have hae_sub : ∀ᵐ s ∂volume.restrict (Icc (1 / 10 - δ) (1 / 10)),
        ∀ s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1,
        ∀ s₂ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1,
        ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ → Λ s₁ y u < ⊤ ∧ Λ s₂ y u < ⊤ ∧
          |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤
            (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * |s₂ - s₁| :=
      ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc (by linarith [hδ_tenth]) (by norm_num)) hSw.2.2.2.2
    have hex : ∃ s ∈ Icc (1 / 10 - δ) (1 / 10),
        ∀ s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1,
        ∀ s₂ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1,
        ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ → Λ s₁ y u < ⊤ ∧ Λ s₂ y u < ⊤ ∧
          |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤
            (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * |s₂ - s₁| := by
      by_contra hnone
      have hae_false : ∀ᵐ s ∂volume.restrict (Icc (1 / 10 - δ) (1 / 10)), False := by
        filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with s hs hsmem
        exact hnone ⟨s, hsmem, hs⟩
      rw [ae_iff] at hae_false
      simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
      exact (by rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith :
        0 < volume (Icc (1 / 10 - δ) (1 / 10))).ne' hae_false
    rcases hex with ⟨s, hsmem, hs_prop⟩
    have hs₁_mem : 1 / 10 + δ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1 :=
      ⟨⟨by linarith [hsmem.2, hδ_pos, hε], by linarith [hsmem.1, hδ_eps]⟩,
        ⟨by linarith [hδ_pos], by linarith [hδ_tenth]⟩⟩
    set u₃ : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm 3
    have hu₃_norm : ‖u₃‖ = 3 := by rw [norm_fin1Equiv_symm]; norm_num
    have hfin_s : Λ s 0 u₃ < ⊤ := by
      dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hsmem.2) h]
      exact EReal.coe_lt_top _
    have hfin_s₁ := (hs_prop (1 / 10 + δ) hs₁_mem (1 / 10 + δ) hs₁_mem 0 u₃ hfin_s).1
    dsimp only [Λ] at hfin_s₁
    rw [ite_eq_right_iff.mpr fun hcond ↦ hcond.elim (fun hle ↦ by linarith [hδ_pos])
      (fun hlt ↦ by linarith [hu₃_norm])] at hfin_s₁
    exact (lt_irrefl ⊤) hfin_s₁
  have hlsc_of_cont : ∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ} {u₀ : EuclideanSpace ℝ (Fin 1)},
      ContinuousAt f u₀ → ∀ c : EReal, c < (f u₀ : EReal) →
        ∀ᶠ u in 𝓝 u₀, c < (f u : EReal) := by
    intro f u₀ hf c hc; cases c with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hc (not_lt_of_ge le_top)
    | coe r =>
      filter_upwards [hf.preimage_mem_nhds (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hc))] with u hu
      exact EReal.coe_lt_coe_iff.mpr hu
  have hlsc_Λ₀ : LowerSemicontinuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ (Λ₀ u : EReal)) := by
    intro u₀ c hc; dsimp only at hc ⊢
    by_cases hu_lt : ‖u₀‖ < 100
    · refine hlsc_of_cont ((by fun_prop :
          Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ 11 * ‖u‖)).continuousAt.congr ?_) c hc
      filter_upwards [(isOpen_Iio.preimage continuous_norm).mem_nhds hu_lt] with u hu
      change ‖u‖ < 100 at hu; dsimp only [Λ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    · by_cases hu_gt : 100 < ‖u₀‖
      · refine hlsc_of_cont ((by fun_prop :
            Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ 10 * ‖u‖ - 2)).continuousAt.congr
          ?_) c hc
        filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hu_gt] with u hu
        change 100 < ‖u‖ at hu; dsimp only [Λ₀]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu.le)]
      · have hu_eq : ‖u₀‖ = 100 := le_antisymm (not_lt.mp hu_gt) (not_lt.mp hu_lt)
        have hΛ₀_eq : Λ₀ u₀ = 998 := by
          dsimp only [Λ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_lt, hu_eq]; norm_num
        rw [hΛ₀_eq] at hc
        filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
        have hdist : ‖u - u₀‖ < 1 := Metric.mem_ball.mp hu
        have hu_ge : 99 < ‖u‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub u₀ u 0
          simp only [sub_zero] at this; rw [norm_sub_rev u₀ u] at this; linarith
        refine hc.trans_le (EReal.coe_le_coe_iff.mpr ?_)
        dsimp only [Λ₀]; split_ifs with h100 <;> [linarith; linarith [not_lt.mp h100]]
  have ha_lsc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
      LowerSemicontinuousWithinAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Λ q.1 y q.2)
        (Icc 0 1 ×ˢ univ) (s, u) := by
    intro s _ y u hfin c hc
    have hΛ_eq : Λ s y u = (Λ₀ u : EReal) := by
      dsimp only [Λ] at hfin ⊢; split_ifs at hfin ⊢ <;> [rfl; exact absurd hfin (lt_irrefl ⊤)]
    dsimp only at hc ⊢; rw [hΛ_eq] at hc
    filter_upwards [nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (hlsc_Λ₀ u c hc))] with q hq
    exact hq.trans_le (by dsimp only [Λ]; split_ifs <;> [exact le_rfl; exact le_top])
  have hb_open : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
      IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} := by
    intro s _ y u _
    by_cases hs_le : s ≤ 1 / 10
    · have hset : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} = Ioi 0 := by
        ext r; simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
        intro _; dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hs_le) h]
        exact EReal.coe_lt_top _
      rw [hset]; exact isOpen_Ioi
    · have hset : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} =
          Ioi 0 ∩ (fun r : ℝ ↦ ‖r • u‖) ⁻¹' Iio 1 := by
        ext r; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_preimage, mem_Iio]
        refine and_congr_right fun _ ↦ ?_; dsimp only [Λ]
        constructor
        · intro hr; by_contra hnot
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hs_le, hnot⟩)] at hr
          exact (lt_irrefl ⊤) hr
        · intro hr; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hr) h]
          exact EReal.coe_lt_top _
      rw [hset]
      exact isOpen_Ioi.inter (isOpen_Iio.preimage ((continuous_id.smul continuous_const).norm))
  refine ⟨hb_ass, hstar, hHLit, hnotS, ha_lsc, hb_open, ?_, ?_⟩
  · intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    set L : ℝ := 1 / (10 * (k : ℝ))
    have hL_pos : 0 < L := by positivity
    have hL_le : L ≤ 1 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hk))
    let y₀ : ℝ → ℝ := fun s ↦
      (100 + (k : ℝ)) * min (max s 0) L + 100 * min (max (s - L) 0) (1 / 10 - L)
    let u₀ : ℝ → ℝ := fun s ↦
      if s ≤ L then 100 + (k : ℝ) else if s ≤ 1 / 10 then 100 else 0
    have hy₀_eq_y : y_k k = fin1Equiv.symm ∘ y₀ := rfl
    have hu₀_eq_u : u_k k = fin1Equiv.symm ∘ u₀ := rfl
    have hy₀_lip : LipschitzWith (Real.toNNReal (200 + (k : ℝ))) y₀ := by
      rw [lipschitzWith_iff_dist_le_mul]; intro s₁ s₂
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have h1 := abs_clamp_sub_le 0 L s₁ s₂
      have h2 : |min (max (s₁ - L) 0) (1 / 10 - L) - min (max (s₂ - L) 0) (1 / 10 - L)| ≤
          |s₁ - s₂| := by
        simpa [sub_sub_sub_cancel_right] using abs_clamp_sub_le 0 (1 / 10 - L) (s₁ - L) (s₂ - L)
      have hsub : y₀ s₁ - y₀ s₂ = (100 + (k : ℝ)) * (min (max s₁ 0) L - min (max s₂ 0) L) +
          100 * (min (max (s₁ - L) 0) (1 / 10 - L) - min (max (s₂ - L) 0) (1 / 10 - L)) := by
        dsimp only [y₀]; ring
      rw [hsub]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 100 + k by positivity),
        abs_of_pos (show (0 : ℝ) < 100 by norm_num)]
      linarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 100 + k by positivity),
        mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 100)]
    have hae_deriv_y0 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt y₀ (u₀ s) s := by
      have hnull : (({0, L, 1 / 10, 1} : Set ℝ)ᶜ) ∈ ae (volume.restrict (Icc (0 : ℝ) 1)) := by
        rw [mem_ae_iff, compl_compl]
        exact measure_mono_null (fun _ hx ↦ hx) (Set.Finite.measure_zero (by simp) _)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with s hsI hs_ne
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs_ne
      rcases hs_ne with ⟨hs0, hsL, hs10, hs1⟩
      rcases lt_or_gt_of_ne hsL with hltL | hgtL
      · have hs_mem : s ∈ Ioo 0 L := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), hltL⟩
        have hu₀s : u₀ s = 100 + (k : ℝ) := by
          dsimp only [u₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_mem.2.le h]
        have hd : HasDerivAt (fun τ ↦ (100 + (k : ℝ)) * τ) (100 + (k : ℝ)) s := by
          simpa using (hasDerivAt_id s).const_mul (100 + (k : ℝ))
        rw [hu₀s]; refine hd.congr_of_eventuallyEq
          (Eventually.mono (Ioo_mem_nhds hs_mem.1 hs_mem.2) fun τ hτ ↦ ?_)
        dsimp only [y₀]
        rw [max_eq_left hτ.1.le, min_eq_left hτ.2.le, max_eq_right (sub_nonpos.mpr hτ.2.le),
          min_eq_left (by linarith [hL_le]), mul_zero, add_zero]
      · rcases lt_or_gt_of_ne hs10 with hlt10 | hgt10
        · have hs_mem : s ∈ Ioo L (1 / 10) := ⟨hgtL, hlt10⟩
          have hu₀s : u₀ s = 100 := by
            dsimp only [u₀]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_mem.1),
              ite_eq_left_iff.mpr fun h ↦ absurd hs_mem.2.le h]
          have hd : HasDerivAt (fun τ ↦ (100 + (k : ℝ)) * L + 100 * (τ - L)) 100 s := by
            simpa using (((hasDerivAt_id s).sub_const L).const_mul (100 : ℝ)).const_add
              ((100 + (k : ℝ)) * L)
          rw [hu₀s]; refine hd.congr_of_eventuallyEq
            (Eventually.mono (Ioo_mem_nhds hs_mem.1 hs_mem.2) fun τ hτ ↦ ?_)
          dsimp only [y₀]
          rw [max_eq_left (hL_pos.le.trans hτ.1.le), min_eq_right hτ.1.le,
            max_eq_left (sub_nonneg.mpr hτ.1.le), min_eq_left (by linarith [hτ.2])]
        · have hs_mem : s ∈ Ioo (1 / 10) 1 := ⟨hgt10, lt_of_le_of_ne hsI.2 hs1⟩
          have hu₀s : u₀ s = 0 := by
            dsimp only [u₀]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hL_le.trans_lt hs_mem.1)),
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_mem.1)]
          rw [hu₀s]
          refine (hasDerivAt_const s
              ((100 + (k : ℝ)) * L + 100 * (1 / 10 - L))).congr_of_eventuallyEq
            (Eventually.mono (Ioo_mem_nhds hs_mem.1 hs_mem.2) fun τ hτ ↦ ?_)
          dsimp only [y₀]
          rw [max_eq_left (by linarith [hτ.1]), min_eq_right (hL_le.trans hτ.1.le),
            max_eq_left (by linarith [hL_le, hτ.1]), min_eq_right (by linarith [hτ.1])]
    have hae_deriv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), deriv (y_k k) s = u_k k s := by
      filter_upwards [hae_deriv_y0] with s hs; rw [hy₀_eq_y, hu₀_eq_u]
      let Lmap := fin1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
      exact (Lmap.hasFDerivAt.comp_hasDerivAt s hs).deriv
    have hu_aem : AEMeasurable (u_k k) (volume.restrict (Icc (0 : ℝ) 1)) := by
      rw [hu₀_eq_u]
      exact (fin1Equiv.symm.continuous.measurable.comp (Measurable.ite measurableSet_Iic
        measurable_const (Measurable.ite measurableSet_Iic measurable_const
        measurable_const))).aemeasurable
    have hu₀_bd : ∀ s, |u₀ s| ≤ 100 + (k : ℝ) := fun s ↦ by
      dsimp only [u₀]; split_ifs
      · rw [abs_of_pos (by positivity)]
      · rw [abs_of_pos (by norm_num)]; linarith
      · rw [abs_zero]; positivity
    have hyk_w11 : MemW11 0 1 (y_k k) := by
      rw [memW11_iff]
      refine ⟨(hy₀_eq_y ▸ fin1Equiv.symm.lipschitzWith.comp hy₀_lip)
        |>.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
      have hu_bd : ∀ s, ‖u_k k s‖ ≤ 100 + (k : ℝ) := fun s ↦ by
        rw [hu₀_eq_u]; dsimp only [Function.comp_apply]; rw [norm_fin1Equiv_symm]; exact hu₀_bd s
      have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
      exact (MemLp.of_bound hu_aem.aestronglyMeasurable (100 + (k : ℝ))
        (Eventually.of_forall hu_bd)).ae_eq (Filter.EventuallyEq.symm hae_deriv)
    have hyk_0 : y_k k 0 = 0 := by
      rw [hy₀_eq_y]; dsimp only [Function.comp_apply, y₀]
      rw [max_self, min_eq_left hL_pos.le, max_eq_right (by linarith),
        min_eq_left (by linarith [hL_le])]; simp
    have hy₀_1 : y₀ 1 = 101 / 10 := by
      dsimp only [y₀]
      rw [max_eq_left zero_le_one, min_eq_right (hL_le.trans (by norm_num)),
        max_eq_left (by linarith [hL_le]), min_eq_right (by linarith [hL_le])]
      have hLk : (k : ℝ) * L = 1 / 10 := by dsimp only [L]; field_simp [hk_pos.ne']
      linarith
    have hΛ_uk_eq : (fun s ↦ Λ s (y_k k s) (u_k k s)) =
        fun s ↦ ((10 * u₀ s - (if s ≤ 1 / 10 then 2 else 0) : ℝ) : EReal) := by
      ext s; have hu_eq : u_k k s = fin1Equiv.symm (u₀ s) := rfl
      rw [hu_eq]; dsimp only [Λ, Λ₀]
      have hnorm_u : ‖fin1Equiv.symm (u₀ s)‖ = |u₀ s| := norm_fin1Equiv_symm _
      by_cases hs10 : s ≤ 1 / 10
      · have hu_ge100 : ¬ ‖fin1Equiv.symm (u₀ s)‖ < 100 := by
          rw [hnorm_u]; dsimp only [u₀]
          split_ifs <;> [rw [abs_of_pos (by positivity)];
            rw [abs_of_pos (by norm_num)]] <;> linarith
        have hu_pos_u0 : 0 ≤ u₀ s := by dsimp only [u₀]; split_ifs <;> linarith
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hs10) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hu_ge100,
          hnorm_u, abs_of_nonneg hu_pos_u0, ite_eq_left_iff.mpr fun h ↦ absurd hs10 h]
      · have hu0_val : u₀ s = 0 := by
          dsimp only [u₀]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hL_le.trans_lt (not_le.mp hs10))),
            ite_eq_right_iff.mpr fun h ↦ absurd h hs10]
        have hu_lt1 : ‖fin1Equiv.symm (u₀ s)‖ < 1 := by simp [hu0_val]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hu_lt1) h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : ‖fin1Equiv.symm (u₀ s)‖ < 100) h,
          hnorm_u, hu0_val, ite_eq_right_iff.mpr fun h ↦ absurd h hs10]; simp
    have hint_u₀ : IntegrableOn u₀ (Icc (0 : ℝ) 1) volume := by
      have hm : Measurable u₀ := Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic measurable_const measurable_const)
      refine (integrableOn_const (C := 100 + (k : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hm.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs]; exact hu₀_bd s
    have hint_u₀_val : ∫ s in Icc (0 : ℝ) 1, u₀ s ∂volume = 101 / 10 := by
      have hsub := ((memW11_iff ..).mp
        (memW11_comp_linearIsometryEquiv fin1Equiv hyk_w11)).1.integral_deriv_eq_sub
      rw [show (fin1Equiv ∘ y_k k) 0 = 0 by simp [hyk_0],
        show (fin1Equiv ∘ y_k k) 1 = 101 / 10 by simp [hy₀_eq_y, hy₀_1], sub_zero,
        intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        at hsub
      rw [← hsub]; refine setIntegral_congr_ae measurableSet_Icc ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hae_deriv_y0
      filter_upwards [hae_deriv_y0] with s hs hsI; exact (hs hsI).deriv.symm
    have hint_ind : IntegrableOn (fun s : ℝ ↦ if s ≤ 1 / 10 then (2 : ℝ) else 0)
        (Icc (0 : ℝ) 1) volume :=
      (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hint_ind_val :
        ∫ s in Icc (0 : ℝ) 1, (if s ≤ 1 / 10 then (2 : ℝ) else 0) ∂volume = 1 / 5 := by
      have heq : Set.indicator (Iic (1 / 10 : ℝ)) (fun _ : ℝ ↦ (2 : ℝ)) =
          fun s ↦ if s ≤ 1 / 10 then (2 : ℝ) else 0 := funext fun _ ↦ by simp [Set.indicator_apply]
      rw [← heq, setIntegral_indicator measurableSet_Iic,
        show (Icc (0 : ℝ) 1 ∩ Iic (1 / 10 : ℝ)) = Icc 0 (1 / 10) from by
          ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩,
        setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    have hint_run : erealSetIntegral (fun s ↦ Λ s (y_k k s) (u_k k s)) 0 1 =
        ((100.8 : ℝ) : EReal) := by
      let f : ℝ → ℝ := fun s ↦ 10 * u₀ s - (if s ≤ 1 / 10 then 2 else 0)
      have hint_f : IntegrableOn f (Icc (0 : ℝ) 1) volume := (hint_u₀.const_mul 10).sub hint_ind
      rw [hΛ_uk_eq, erealSetIntegral_coe_eq_integral hint_f]; dsimp only [f]
      rw [integral_sub (hint_u₀.const_mul 10) hint_ind, integral_const_mul, hint_u₀_val,
        hint_ind_val]; congr 1; norm_num
    have hcost_k : bolzaCost 0 1 Λ g (y_k k) (u_k k) = ((9999.8 : ℝ) : EReal) := by
      rw [bolzaCost_def, hint_run]; dsimp only [g]
      rw [show (y_k k 1).ofLp 0 = 101 / 10 from hy₀_1, ← EReal.coe_add]; congr 1; norm_num
    have hadm_k : IsBolzaAdmissible 0 1 Λ b univ univ g 0 (y_k k) (u_k k) := by
      rw [isBolzaAdmissible_iff]
      refine ⟨hyk_w11, hu_aem, Eventually.mono hae_deriv fun s hs ↦ by simp [hs, b],
        hyk_0, Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _,
        by rw [hcost_k]; exact EReal.coe_lt_top _⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isBolzaMin_iff]; refine ⟨hadm_k, fun y u hadm ↦ ?_⟩; rw [hcost_k]
      have hadm' := (isBolzaAdmissible_iff ..).mp hadm
      by_cases hcost_top : bolzaCost 0 1 Λ g y u = ⊤
      · rw [hcost_top]; exact le_top
      have hint_lt : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) 0 1 < ⊤ := by
        rw [bolzaCost_def] at hcost_top; by_contra! htop
        rw [top_le_iff.mp htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hcost_top
        exact hcost_top rfl
      have hneg_lt : ∫⁻ s in Icc (0 : ℝ) 1, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ := by
        have h0 : (fun s ↦ (-Λ s (y s) (u s)).toENNReal) = fun _ ↦ 0 := funext fun s ↦ by
          apply EReal.toENNReal_of_nonpos
          have hnn : (0 : EReal) ≤ Λ s (y s) (u s) := by
            dsimp only [Λ]; split_ifs
            · refine EReal.coe_nonneg.mpr ?_; dsimp only [Λ₀]
              split_ifs with hu <;> [positivity; linarith [not_lt.mp hu]]
            · exact le_top
          simpa using EReal.neg_le_neg_iff.mpr hnn
        rw [h0, lintegral_zero]; exact ENNReal.zero_lt_top
      obtain ⟨hfin_ae, hint_real, hrun_eq⟩ := erealSetIntegral_lt_top_implies_integrableOn
        (aeMeasurable_comp_pair hmeas hadm'.1.continuousOn hadm'.2.1)
        (Eventually.of_forall fun s ↦ hnb s (y s) (u s)) hneg_lt hint_lt
      let v₀ : ℝ → ℝ := fin1Equiv ∘ u; let z₀ : ℝ → ℝ := fin1Equiv ∘ y
      have hv₀_int : IntegrableOn v₀ (Icc (0 : ℝ) 1) volume := by
        refine (hint_real.add (integrableOn_const (C := (1 : ℝ))
          (hs := measure_Icc_lt_top.ne))).mono'
          (fin1Equiv.continuous.measurable.comp_aemeasurable hadm'.2.1).aestronglyMeasurable ?_
        filter_upwards [hfin_ae] with s hs_fin
        have hΛ_ge : 9 * ‖u s‖ ≤ (Λ s (y s) (u s)).toReal := by
          by_cases hdom : s ≤ 1 / 10 ∨ ‖u s‖ < 1
          · dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hdom h, EReal.toReal_coe]
            dsimp only [Λ₀]
            split_ifs with hu100 <;> [nlinarith [norm_nonneg (u s)]; linarith [not_lt.mp hu100]]
          · dsimp only [Λ] at hs_fin; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdom] at hs_fin
            exact absurd hs_fin (lt_irrefl ⊤)
        rw [Real.norm_eq_abs]; change |fin1Equiv (u s)| ≤ (Λ s (y s) (u s)).toReal + 1
        rw [abs_fin1Equiv (u s)]; linarith [norm_nonneg (u s)]
      have hz₀_deriv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), deriv z₀ s = v₀ s := by
        filter_upwards [hadm'.2.2.1] with s hs
        dsimp only [z₀, v₀]; rw [deriv_comp_linearIsometryEquiv fin1Equiv y s, hs]; simp [b]
      have hz₀_1 : z₀ 1 = ∫ s in Icc (0 : ℝ) 1, v₀ s ∂volume := by
        have hsub := ((memW11_iff ..).mp
          (memW11_comp_linearIsometryEquiv fin1Equiv hadm'.1)).1.integral_deriv_eq_sub
        rw [show (fin1Equiv ∘ y) 0 = 0 by simp [hadm'.2.2.2.1], sub_zero,
          intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
          at hsub
        dsimp only [z₀, v₀]; rw [← hsub]; refine setIntegral_congr_ae measurableSet_Icc ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hz₀_deriv
        filter_upwards [hz₀_deriv] with s hs hsI; exact hs hsI
      have hpw_lb : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
          10 * v₀ s - (if s ≤ 1 / 10 then (2 : ℝ) else 0) ≤ (Λ s (y s) (u s)).toReal := by
        filter_upwards [hfin_ae] with s hs_fin
        have hv_le_norm : v₀ s ≤ ‖u s‖ := by
          dsimp only [v₀]; rw [Function.comp_apply, ← abs_fin1Equiv (u s)]; exact le_abs_self _
        by_cases hdom : s ≤ 1 / 10 ∨ ‖u s‖ < 1
        · dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hdom h, EReal.toReal_coe]
          dsimp only [Λ₀]; split_ifs with hs10 hu100 hu100'
          · linarith [norm_nonneg (u s)]
          · linarith
          · linarith [norm_nonneg (u s)]
          · exact absurd (hdom.resolve_left hs10) (not_lt.mpr (by linarith [not_lt.mp hu100']))
        · dsimp only [Λ] at hs_fin; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdom] at hs_fin
          exact absurd hs_fin (lt_irrefl ⊤)
      have hint_lb := setIntegral_mono_ae_restrict ((hv₀_int.const_mul 10).sub hint_ind) hint_real
        hpw_lb
      dsimp only [Pi.sub_apply] at hint_lb
      rw [integral_sub (hv₀_int.const_mul 10) hint_ind, integral_const_mul, ← hz₀_1,
        hint_ind_val] at hint_lb
      have hrun_coe : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) 0 1 =
          ((∫ s in Icc (0 : ℝ) 1, (Λ s (y s) (u s)).toReal ∂volume : ℝ) : EReal) := by
        rw [← hrun_eq, EReal.coe_toReal hint_lt.ne (erealSetIntegral_ne_bot hneg_lt)]
      rw [bolzaCost_def, hrun_coe]; dsimp only [g]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      change 9999.8 ≤
        (∫ s in Icc (0 : ℝ) 1, (Λ s (y s) (u s)).toReal ∂volume) + 10 * max (1000 - z₀ 1) 0
      linarith [le_max_left (1000 - z₀ 1) 0]
    · rw [hint_run]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · intro χ
      have h_euclid_le : ∀ ω, distChi Λ 0 1 .euclid ω ≤ distChi Λ 0 1 χ ω := fun ω ↦ by
        cases χ
        · exact le_rfl
        · exact distChi_euclid_le_control Λ 0 1 ω
        · exact (distChi_euclid_le_control Λ 0 1 ω).trans (distChi_control_le_infty Λ 0 1 ω)
      have hnull : (({0, 1 / 10, 1} : Set ℝ)ᶜ) ∈ ae (volume.restrict (Icc (0 : ℝ) 1)) := by
        rw [mem_ae_iff, compl_compl]
        exact measure_mono_null (fun _ hx ↦ hx) (Set.Finite.measure_zero (by simp) _)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hnull] with s hsI hs_ne
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs_ne
      rcases hs_ne with ⟨hs0, hs10, hs1⟩
      rcases lt_or_gt_of_ne hs10 with hs_lt10 | hs_gt10
      · set ρ : ℝ := min s (1 / 10 - s)
        have hρ_pos : 0 < ρ := lt_min (lt_of_le_of_ne hsI.1 (Ne.symm hs0)) (by linarith)
        refine ⟨ρ, hρ_pos, (le_distChi_euclid_iff.mpr fun ω' hω' hdist ↦ ?_).trans (h_euclid_le _)⟩
        have hds : |s - ω'.1| < ρ := by
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_le_sqrt (by
            linarith [sq_nonneg ‖y_k k s - ω'.2.1‖, sq_nonneg ‖u_k k s - ω'.2.2‖])).trans_lt
            hdist
        have hω'10 : ω'.1 ≤ 1 / 10 := by linarith [(abs_lt.mp hds).1, min_le_right s (1 / 10 - s)]
        refine (mem_domLambda_iff ..).mpr ⟨hω', ?_⟩
        dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hω'10) h]
        exact EReal.coe_lt_top _
      · set ρ : ℝ := min (min (s - 1 / 10) (1 - s)) 1
        have hρ_pos : 0 < ρ :=
          lt_min (lt_min (by linarith) (by linarith [lt_of_le_of_ne hsI.2 hs1])) zero_lt_one
        have hu_zero : u_k k s = 0 := by
          rw [hu₀_eq_u]; dsimp only [Function.comp_apply, u₀]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hL_le.trans_lt hs_gt10)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_gt10)]; simp
        refine ⟨ρ, hρ_pos, (le_distChi_euclid_iff.mpr fun ω' hω' hdist ↦ ?_).trans (h_euclid_le _)⟩
        have hdu : ‖u_k k s - ω'.2.2‖ < ρ := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact (Real.sqrt_le_sqrt (by
            linarith [sq_nonneg (s - ω'.1), sq_nonneg (‖y_k k s - ω'.2.1‖)])).trans_lt hdist
        rw [hu_zero, zero_sub, norm_neg] at hdu
        refine (mem_domLambda_iff ..).mpr ⟨hω', ?_⟩
        dsimp only [Λ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (hdu.trans_le (min_le_right _ _))) h]
        exact EReal.coe_lt_top _
  · rintro ⟨νbar, _, hk_bd⟩
    set k : ℕ := Nat.ceil νbar + 1; have hk1 : 1 ≤ k := by omega
    have hk_gt : νbar < 100 + (k : ℝ) := by
      have h1 := Nat.le_ceil νbar; have h2 : (k : ℝ) = (Nat.ceil νbar : ℝ) + 1 := by simp [k]
      linarith
    set L : ℝ := 1 / (10 * (k : ℝ)); have hL_pos : 0 < L := by positivity
    have hL_le1 : L ≤ 1 := div_le_one_of_le₀
      (by nlinarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk1]) (by positivity)
    have hae_false : ∀ᵐ s ∂volume.restrict (Icc 0 L), False := by
      filter_upwards
        [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hL_le1) (hk_bd k hk1),
        ae_restrict_mem measurableSet_Icc] with s hs_bd hsI
      have hnorm : ‖u_k k s‖ = 100 + (k : ℝ) := by
        change ‖fin1Equiv.symm (if s ≤ L then 100 + (k : ℝ) else
          if s ≤ 1 / 10 then 100 else 0)‖ = 100 + (k : ℝ)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsI.2 h, norm_fin1Equiv_symm,
          abs_of_pos (by positivity)]
      linarith
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
    exact (by rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith :
      0 < volume (Icc (0 : ℝ) L)).ne' hae_false

end Errata5Theorem41LiteralS

end Papers.arxiv_2201_06158
end

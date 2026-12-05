module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v1), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05276.Defs
public import Papers.arxiv_2203_05276.PANOC
public import Papers.arxiv_2203_05276.Preliminaries
public import Papers.arxiv_2203_05276.Stationarity
import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse

/-!
# Concrete Examples, Intended-Domain Witnesses, and Feasibility Counterexample

Concrete examples, non-degenerate intended-domain joint-consistency witnesses, and the feasibility
counterexample for De Marchi–Jia–Kanzow–Mehlitz (`arXiv:2203.05276v1`), proved entirely under
standard Lean axioms:

1. **Example 3.5 (`ex:counterex`)**: a one-dimensional lower semicontinuous problem whose global
   maximizer `0` is neither M-stationary nor AM-stationary, yet is the limit of an exact
   `ε_k = 0` Algorithm 1 sequence converging non-attentively (`x^k = μ_k = 2^{1-k} → 0`).
2. **Nonsmooth Rosenbrock with either-or constraints (`eq:rosenbrock`)**: two-dimensional
   nonconvex nonsmooth test problem with unique global minimizer `(0, 0)`, connected nonconvex
   feasible set, full standing assumptions, and AM-stationarity at `(0, 0)`.
3. **Intended-domain joint-consistency witnesses**: non-degenerate joint witnesses verifying that
   all hypotheses of the ALM convergence theorems (`thm_AMstationary`, `prop_alm_bounded_case2`,
   `prop_feasP`) hold on the actual 2D Rosenbrock + either-or problem, and all hypotheses of
   `prop_panoc_of_bounded` hold on a strictly decreasing non-constant nonsmooth composite trajectory
   `z^k = 1 + 2^{-k} → 1` with nonzero smooth gradient at the limit.
4. **Errata Counterexample 1 (`lem:ALM:bounded` Case 1)**: a one-dimensional problem satisfying
   every standing assumption with an exact Algorithm 1 sequence whose penalty parameter is constant
   `μ_k = 1` and whose iterates converge to `0 ∉ dom q`, demonstrating that the extra domain
   assumption `x* ∈ effDomain g` is necessary for feasibility in Case 1.

## Main declarations

- **Example 3.5**: `ex35F`, `ex35G`, `ex35C`, `ex35D`, `ex35Mu`, `ex35X`, `ex35S`, `ex35YHat`,
  `ex35Y`, `ex35Eps`, `ex35_standing_assumptions`, `ex35_isFeasible_zero`, `ex35_isGlobalMaxOn`,
  `ex35_innerLimitingSubdiff_zero`, `ex35_innerLimitingNormalCone_D_zero`,
  `ex35_not_isMStationary_zero`, `ex35_not_isAMStationary_zero`, `ex35_isALMIterateSeq`,
  `ex35_tendsto_zero`, `ex35_not_attentiveTendsto`.
- **Nonsmooth Rosenbrock + either-or**: `rosenbrockF`, `rosenbrockG`, `rosenbrockC`,
  `eitherOrSet`, `rosenbrock_feasible_iff`, `rosenbrock_unique_global_minimizer`,
  `rosenbrock_feasibleSet_not_convex`, `rosenbrock_feasibleSet_isConnected`,
  `rosenbrock_standing_assumptions`, `rosenbrock_isAMStationary_zero`.
- **Intended-domain witnesses**: `alm_intended_domain_witness`, `panocWitnessPhi`,
  `panocWitnessPsi`, `panocWitnessZ`, `panocWitnessZBar`, `panocWitnessD`, `panocWitnessGamma`,
  `panocWitnessTau`, `panoc_intended_domain_witness`.
- **Errata Counterexample 1**: `err1F`, `err1G`, `err1C`, `err1D`, `err1X`, `err1Zero`, `err1One`,
  `err1_standing_assumptions`, `err1_isALMIterateSeq`, `err1_mu_bddBelow`, `err1_tendsto_zero`,
  `err1_not_isFeasible_zero`.

## Source correspondence

Anchored to `arXiv:2203.05276v1`:

- `ex:counterex` (`TeX/Text/ALM/Convergence.tex:155-196`): `ex35_*`.
- `eq:rosenbrock` (`TeX/Text/NumericalRes/rosenbrock.tex:3-36`): `rosenbrock_*`, `eitherOrSet`.
- `lem:ALM:bounded` Case 1 (`TeX/Text/ALM/Convergence.tex:28-57`): `err1_*`.

## Formalization Notes

Proposition 3.3 Case 1 (`lem:ALM:bounded`, `TeX/Text/ALM/Convergence.tex:28-57`) proves
`c(x*) ∈ D` and `s^k →_K c(x*)` when `{μ_k}` is bounded away from zero, but omits checking
`x* ∈ dom q` as required by `def:feasible`. Section 4 below (`err1_*`) constructs a concrete
counterexample satisfying all standing assumptions and Algorithm 1 conditions with `μ_k = 1`,
`x^k = 2 / (2k + 3) → 0`, and `0 ∉ dom q`. See `README.md#formalization-notes`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_05276

/-! ### Private Calculus and Variational Helpers -/

section PrivateHelpers

private lemma locallyLipschitz_const {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (c : F) : LocallyLipschitz (fun _ : E ↦ c) :=
  fun x ↦ (LipschitzWith.const c).locallyLipschitzAt x

private lemma locallyLipschitz_gradient_of_contDiff_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) : LocallyLipschitz (gradient f) := by
  have hgrad_eq : gradient f = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := by
    ext x
    have hgrad : HasGradientAt f ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
      exact (hf.differentiable (by decide) x).hasFDerivAt
    exact hgrad.gradient
  rw [hgrad_eq]
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  intro x
  exact ((InnerProductSpace.toDual ℝ E).symm.lipschitzWith.locallyLipschitzAt
    (fderiv ℝ f x)).comp hf'.contDiffAt.locallyLipschitzAt

private lemma isHighOrderProxBounded_two_of_bddBelow {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} {c : ℝ} (hc : ∀ y : E, (c : EReal) ≤ φ y) : IsHighOrderProxBounded φ 2 := by
  rw [isHighOrderProxBounded_iff_pos_threshold,
    highOrderProxThreshold_eq_top_of_bddBelow (by norm_num : (0 : ℝ) < 2) hc]
  exact ENNReal.zero_lt_top

private lemma zero_mem_innerLimitingSubdiff_of_isLocalMin {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {x : H} (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hmin : IsLocalMin φ x) :
    (0 : H) ∈ innerLimitingSubdiff φ x := by
  rw [mem_innerLimitingSubdiff_iff, map_zero]
  exact zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

end PrivateHelpers

/-! ### 1. Example 3.5 (`ex:counterex`, `Convergence.tex:155-196`) -/

section Example35

/-- Smooth objective `f(x) = 0` of Example 3.5 (`ex:counterex`). -/
def ex35F (_ : ℝ) : ℝ := 0

theorem ex35F_def : ex35F = fun _ : ℝ ↦ (0 : ℝ) := by rfl
@[simp] theorem ex35F_apply (x : ℝ) : ex35F x = 0 := by rfl

/-- Discontinuous lower semicontinuous objective `g(x) = x` (`x ≤ 0`), `1 - x` (`x > 0`)
of Example 3.5 (`ex:counterex`). -/
noncomputable def ex35G (x : ℝ) : EReal :=
  if x ≤ 0 then (x : EReal) else ((1 - x : ℝ) : EReal)

theorem ex35G_def :
    ex35G = fun x : ℝ ↦ if x ≤ 0 then (x : EReal) else ((1 - x : ℝ) : EReal) := by rfl

theorem ex35G_apply (x : ℝ) :
    ex35G x = if x ≤ 0 then (x : EReal) else ((1 - x : ℝ) : EReal) := by rfl

/-- Constraint map `c(x) = x` of Example 3.5 (`ex:counterex`). -/
def ex35C (x : ℝ) : ℝ := x

theorem ex35C_def : ex35C = fun x : ℝ ↦ x := by rfl
@[simp] theorem ex35C_apply (x : ℝ) : ex35C x = x := by rfl

/-- Constraint set `D = (-∞, 0]` of Example 3.5 (`ex:counterex`). -/
def ex35D : Set ℝ := Set.Iic 0

theorem ex35D_def : ex35D = Set.Iic (0 : ℝ) := by rfl
@[simp] theorem mem_ex35D_iff {y : ℝ} : y ∈ ex35D ↔ y ≤ 0 := by rfl

/-- Penalty parameter sequence `μ_0 = 1`, `μ_{k+1} = 2^{-k}` of Example 3.5 (`ex:counterex`). -/
noncomputable def ex35Mu : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 : ℝ)⁻¹ ^ k

theorem ex35Mu_def :
    ex35Mu = fun k : ℕ ↦ match k with | 0 => (1 : ℝ) | j + 1 => (2 : ℝ)⁻¹ ^ j := by
  funext k; cases k <;> rfl

@[simp] theorem ex35Mu_zero : ex35Mu 0 = 1 := by rfl
@[simp] theorem ex35Mu_succ (k : ℕ) : ex35Mu (k + 1) = (2 : ℝ)⁻¹ ^ k := by rfl

/-- Primal iterate sequence `x^k = μ_k` of Example 3.5 (`ex:counterex`). -/
noncomputable def ex35X : ℕ → ℝ := ex35Mu

theorem ex35X_def : ex35X = ex35Mu := by rfl
@[simp] theorem ex35X_apply (k : ℕ) : ex35X k = ex35Mu k := by rfl

/-- Slack iterate sequence `s^k = 0` of Example 3.5 (`ex:counterex`). -/
def ex35S (_ : ℕ) : ℝ := 0

theorem ex35S_def : ex35S = fun _ : ℕ ↦ (0 : ℝ) := by rfl
@[simp] theorem ex35S_apply (k : ℕ) : ex35S k = 0 := by rfl

/-- Safeguarded multiplier sequence `ŷ^k = 0` of Example 3.5 (`ex:counterex`). -/
def ex35YHat (_ : ℕ) : ℝ := 0

theorem ex35YHat_def : ex35YHat = fun _ : ℕ ↦ (0 : ℝ) := by rfl
@[simp] theorem ex35YHat_apply (k : ℕ) : ex35YHat k = 0 := by rfl

/-- Dual multiplier sequence `y^k = 1` of Example 3.5 (`ex:counterex`). -/
def ex35Y (_ : ℕ) : ℝ := 1

theorem ex35Y_def : ex35Y = fun _ : ℕ ↦ (1 : ℝ) := by rfl
@[simp] theorem ex35Y_apply (k : ℕ) : ex35Y k = 1 := by rfl

/-- Subproblem tolerance sequence `ε_k = 0` of Example 3.5 (`ex:counterex`). -/
def ex35Eps (_ : ℕ) : ℝ := 0

theorem ex35Eps_def : ex35Eps = fun _ : ℕ ↦ (0 : ℝ) := by rfl
@[simp] theorem ex35Eps_apply (k : ℕ) : ex35Eps k = 0 := by rfl

private lemma ex35G_of_nonpos {x : ℝ} (hx : x ≤ 0) : ex35G x = (x : EReal) := by
  simp only [ex35G_apply, hx, ↓reduceIte]

private lemma ex35G_of_pos {x : ℝ} (hx : 0 < x) : ex35G x = ((1 - x : ℝ) : EReal) := by
  simp only [ex35G_apply, not_le_of_gt hx, ↓reduceIte]

private lemma ex35G_zero : ex35G 0 = (0 : EReal) := by
  rw [ex35G_of_nonpos le_rfl, EReal.coe_zero]

private lemma ex35_compositeObj_eq : compositeObj ex35F ex35G = ex35G := by
  ext x; simp only [compositeObj_apply, ex35F_apply, EReal.coe_zero, zero_add]

private lemma ex35Mu_pos (k : ℕ) : 0 < ex35Mu k := by
  cases k with
  | zero => norm_num [ex35Mu_zero]
  | succ j => rw [ex35Mu_succ]; positivity

private lemma fderiv_ex35C_adjoint (x y : ℝ) : (fderiv ℝ ex35C x).adjoint y = y := by
  have hfd : fderiv ℝ ex35C x = ContinuousLinearMap.id ℝ ℝ := by
    rw [ex35C_def]; exact (hasFDerivAt_id x).fderiv
  rw [hfd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

private lemma ex35G_innerFrechetSubdiff_of_neg {x v : ℝ} (hx : x < 0)
    (hv : v ∈ innerFrechetSubdiff ex35G x) : v = 1 := by
  rcases (mem_frechetSubdiff_iff_exists_pos.mp (mem_innerFrechetSubdiff_iff.mp hv)) with
    ⟨_, _, hle⟩
  have hgx_tr : (ex35G x).toReal = x := by rw [ex35G_of_nonpos hx.le, EReal.toReal_coe]
  suffices h : ∀ ε > (0 : ℝ), |v - 1| ≤ ε by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by linarith [h ε hε]) (abs_nonneg _)))
  intro ε hε
  rcases hle ε hε with ⟨δ, hδ, hball⟩
  set t : ℝ := min (δ / 2) ((-x) / 2)
  have ht : 0 < t := lt_min (half_pos hδ) (half_pos (neg_pos.mpr hx))
  have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hball (x + t) (by
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht]; exact ht_lt)
  have h2 := hball (x - t) (by
    rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_pos ht]; exact ht_lt)
  rw [hgx_tr, ex35G_of_nonpos (by linarith [min_le_right (δ / 2) ((-x) / 2)]),
    EReal.coe_le_coe_iff] at h1
  rw [hgx_tr, ex35G_of_nonpos (by linarith), EReal.coe_le_coe_iff] at h2
  simp only [add_sub_cancel_left, sub_sub_cancel_left, innerSL_apply_apply, RCLike.inner_apply,
    conj_trivial, Real.norm_eq_abs, abs_of_pos ht, abs_neg] at h1 h2
  rw [abs_le]; constructor <;> nlinarith

private lemma ex35G_innerFrechetSubdiff_zero_iff {v : ℝ} :
    v ∈ innerFrechetSubdiff ex35G 0 ↔ 1 ≤ v := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_exists_pos, ex35G_zero]
  constructor
  · rintro ⟨_, _, hle⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases hle ε hε with ⟨δ, hδ, hball⟩
    set t : ℝ := δ / 2
    have ht : 0 < t := half_pos hδ
    have h1 := hball (-t) (by
      rw [sub_zero, norm_neg, Real.norm_eq_abs, abs_of_pos ht]; exact half_lt_self hδ)
    rw [ex35G_of_nonpos (neg_nonpos.mpr ht.le), EReal.toReal_zero, zero_add,
      EReal.coe_le_coe_iff] at h1
    simp only [sub_zero, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, norm_neg,
      Real.norm_eq_abs, abs_of_pos ht] at h1
    nlinarith
  · intro hv
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun ε hε ↦ ⟨1 / (v + 1), by positivity, ?_⟩⟩
    intro y hy
    rw [sub_zero, Real.norm_eq_abs] at hy
    rw [EReal.toReal_zero, zero_add, sub_zero, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs]
    have hnn : 0 ≤ ε * |y| := mul_nonneg hε.le (abs_nonneg y)
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [ex35G_of_nonpos hy0, EReal.coe_le_coe_iff]; nlinarith
    · rw [ex35G_of_pos hy0, EReal.coe_le_coe_iff]
      rw [abs_of_pos hy0] at hy
      have := (lt_div_iff₀' (by linarith : (0 : ℝ) < v + 1)).mp hy
      linarith

private lemma ex35G_neg_one_mem_innerLimitingSubdiff_of_pos {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ∈ innerLimitingSubdiff ex35G x := by
  have heq : ex35G =ᶠ[𝓝 x] (fun y : ℝ ↦ ((1 - y : ℝ) : EReal)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact ex35G_of_pos hy
  have hc1 : ContDiffAt ℝ 1 (fun y : ℝ ↦ (1 : ℝ) - y) x :=
    (contDiff_const.sub contDiff_id).contDiffAt
  rw [innerLimitingSubdiff_congr_nhds heq, mem_innerLimitingSubdiff_iff,
    limitingSubdiff_coe_eq_singleton_of_contDiffAt hc1, mem_singleton_iff]
  have hfd : HasFDerivAt (fun y : ℝ ↦ (1 : ℝ) - y) (innerSL ℝ (-1 : ℝ)) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_id x)).congr_fderiv ?_
    ext; simp [innerSL_apply_apply]
  rw [hfd.fderiv]

private lemma ex35G_eventually_nonpos_of_toReal_tendsto {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0))
    (hval : Tendsto (fun k ↦ (ex35G (u k)).toReal) atTop (𝓝 (ex35G 0).toReal)) :
    ∀ᶠ k in atTop, u k ≤ 0 := by
  have hlt_half : ∀ᶠ k in atTop, (ex35G (u k)).toReal < 1 / 2 := by
    rw [ex35G_zero, EReal.toReal_zero] at hval
    exact hval.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hu_half : ∀ᶠ k in atTop, u k < 1 / 2 :=
    hu.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt_half, hu_half] with k hk1 hk2
  by_contra hpos
  push Not at hpos
  rw [ex35G_of_pos hpos, EReal.toReal_coe] at hk1
  linarith

private lemma ex35G_innerLimitingSubdiff_subset_Ici_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    innerLimitingSubdiff ex35G x ⊆ Set.Ici (1 : ℝ) := by
  intro v hv
  rcases lt_or_eq_of_le hx with hlt | rfl
  · have heq : ex35G =ᶠ[𝓝 x] (fun y : ℝ ↦ ((id y : ℝ) : EReal)) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy; exact ex35G_of_nonpos hy.le
    rw [innerLimitingSubdiff_congr_nhds heq, mem_innerLimitingSubdiff_iff,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiff_id.contDiffAt,
      mem_singleton_iff] at hv
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hv
    rw [innerSL_apply_apply, (hasFDerivAt_id x).fderiv, ContinuousLinearMap.id_apply,
      RCLike.inner_apply, conj_trivial, one_mul] at h1
    exact h1.ge
  · rw [mem_innerLimitingSubdiff_iff_exists_seq] at hv
    rcases hv with ⟨_, _, u, d, hd, hu, hval, hdl⟩
    have hev : ∀ᶠ n in atTop, (1 : ℝ) ≤ d n := by
      filter_upwards [ex35G_eventually_nonpos_of_toReal_tendsto hu hval] with n hn
      rcases lt_or_eq_of_le hn with hnlt | hneq
      · exact (ex35G_innerFrechetSubdiff_of_neg hnlt (hd n)).ge
      · exact ex35G_innerFrechetSubdiff_zero_iff.mp (hneq ▸ hd n)
    exact ge_of_tendsto hdl hev

private lemma ex35D_innerFrechetNormalCone_subset_Ici (y : ℝ) :
    innerFrechetNormalCone ex35D y ⊆ Set.Ici (0 : ℝ) := by
  intro v hv
  rcases mem_innerFrechetNormalCone_iff_exists_pos.mp hv with ⟨hyD, hle⟩
  rw [mem_ex35D_iff] at hyD
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases hle ε hε with ⟨δ, hδ, hball⟩
  set t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have h1 := hball (y - t) (by rw [mem_ex35D_iff]; linarith) (by
    rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_pos ht]; exact half_lt_self hδ)
  simp only [sub_sub_cancel_left, RCLike.inner_apply, conj_trivial, norm_neg, Real.norm_eq_abs,
    abs_of_pos ht] at h1
  nlinarith

private lemma ex35D_innerLimitingNormalCone_subset_Ici (y : ℝ) :
    innerLimitingNormalCone ex35D y ⊆ Set.Ici (0 : ℝ) := by
  intro v hv
  rcases mem_innerLimitingNormalCone_iff_exists_seq.mp hv with ⟨u, w, _, _, hwl, hfr⟩
  exact ge_of_tendsto hwl (Eventually.of_forall fun n ↦
    ex35D_innerFrechetNormalCone_subset_Ici (u n) (hfr n))

/-- Example 3.5 (`ex:counterex`) satisfies all standing assumptions (`ass:P`). -/
theorem ex35_standing_assumptions :
    ContDiff ℝ 1 ex35F ∧ LocallyLipschitz (gradient ex35F) ∧
      ContDiff ℝ 1 ex35C ∧ LocallyLipschitz (fderiv ℝ ex35C) ∧
      IsProperPotential ex35G ∧ LowerSemicontinuous ex35G ∧
      IsHighOrderProxBounded ex35G 2 ∧ IsClosed ex35D := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex35F_def]; exact contDiff_const
  · rw [ex35F_def, gradient_fun_const']; exact locallyLipschitz_const 0
  · rw [ex35C_def]; exact contDiff_id
  · have hfd : fderiv ℝ ex35C = fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ := by
      ext x; rw [ex35C_def]; exact congrArg (· (1 : ℝ)) (hasFDerivAt_id (𝕜 := ℝ) x).fderiv
    rw [hfd]; exact locallyLipschitz_const _
  · rw [isProperPotential_iff]
    refine ⟨fun x ↦ ?_, 0, by rw [ex35G_zero]; exact EReal.coe_ne_top 0⟩
    rw [ex35G_apply]; split_ifs <;> exact EReal.coe_ne_bot _
  · intro x a ha
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have heq : ex35G =ᶠ[𝓝 x] (fun y : ℝ ↦ (y : EReal)) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy; exact ex35G_of_nonpos hy.le
      have hha : a < (x : EReal) := by rwa [ex35G_of_nonpos hlt.le] at ha
      filter_upwards [heq, (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.eventually
        (isOpen_Ioi.mem_nhds hha)] with y hy1 hy2
      change a < ex35G y; exact hy1.symm ▸ hy2
    · rw [ex35G_zero] at ha
      induction a with
      | bot =>
        refine Eventually.of_forall fun y ↦ ?_
        change (⊥ : EReal) < ex35G y
        rw [ex35G_apply]; split_ifs <;> exact EReal.bot_lt_coe _
      | top => exact False.elim (not_top_lt ha)
      | coe r =>
        have hr : r < 0 := EReal.coe_lt_coe_iff.mp ha
        set δ : ℝ := min (-r) (1 / 2)
        have hδ : 0 < δ := lt_min (neg_pos.mpr hr) (by norm_num)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
        change (r : EReal) < ex35G y
        rcases le_or_gt y 0 with hy0 | hy0
        · rw [ex35G_of_nonpos hy0, EReal.coe_lt_coe_iff]; linarith [min_le_left (-r) (1 / 2)]
        · rw [ex35G_of_pos hy0, EReal.coe_lt_coe_iff]; linarith [min_le_right (-r) (1 / 2)]
    · have heq : ex35G =ᶠ[𝓝 x] (fun y : ℝ ↦ ((1 - y : ℝ) : EReal)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy; exact ex35G_of_pos hy
      have hha : a < ((1 - x : ℝ) : EReal) := by rwa [ex35G_of_pos hgt] at ha
      filter_upwards [heq,
        (EReal.continuous_coe_iff.mpr (continuous_const.sub continuous_id)).continuousAt.eventually
          (isOpen_Ioi.mem_nhds hha)] with y hy1 hy2
      change a < ex35G y; exact hy1.symm ▸ hy2
  · rw [isHighOrderProxBounded_iff_exists_rpow_lower_bound (by norm_num : (1 : ℝ) < 2)]
    refine ⟨1, zero_le_one, -1, fun y ↦ ?_⟩
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, one_mul, ex35G_apply]
    split_ifs <;> rw [EReal.coe_le_coe_iff] <;> nlinarith
  · rw [ex35D_def]; exact isClosed_Iic

/-- `0` is feasible for Example 3.5 (`ex:counterex`). -/
theorem ex35_isFeasible_zero : IsFeasible ex35F ex35G ex35C ex35D 0 := by
  rw [isFeasible_iff, mem_effDomain_iff, ex35G_zero, ex35C_apply, mem_ex35D_iff]
  exact ⟨⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩, le_rfl⟩

/-- `0` is the global maximizer of Example 3.5 (`ex:counterex`) over its feasible set. -/
theorem ex35_isGlobalMaxOn :
    ∀ x : ℝ, IsFeasible ex35F ex35G ex35C ex35D x →
      compositeObj ex35F ex35G x ≤ compositeObj ex35F ex35G 0 := by
  intro x hx
  have hx0 : x ≤ 0 := mem_ex35D_iff.mp (isFeasible_iff.mp hx).2
  rw [ex35_compositeObj_eq, ex35G_of_nonpos hx0, ex35G_zero, ← EReal.coe_zero,
    EReal.coe_le_coe_iff]
  exact hx0

/-- Exact limiting subdifferential `∂g(0) = [1, ∞)` in Example 3.5 (`ex:counterex`). -/
theorem ex35_innerLimitingSubdiff_zero : innerLimitingSubdiff ex35G 0 = Set.Ici (1 : ℝ) :=
  Subset.antisymm (ex35G_innerLimitingSubdiff_subset_Ici_of_nonpos le_rfl) fun _ hv ↦
    innerFrechetSubdiff_subset_innerLimitingSubdiff ex35G 0
      (ex35G_innerFrechetSubdiff_zero_iff.mpr hv)

/-- Exact limiting normal cone `N_D^{lim}(0) = [0, ∞)` in Example 3.5 (`ex:counterex`). -/
theorem ex35_innerLimitingNormalCone_D_zero :
    innerLimitingNormalCone ex35D 0 = Set.Ici (0 : ℝ) := by
  refine Subset.antisymm (ex35D_innerLimitingNormalCone_subset_Ici 0) fun v hv ↦ ?_
  refine innerFrechetNormalCone_subset_innerLimitingNormalCone ex35D 0 ?_
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨mem_ex35D_iff.mpr le_rfl, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
  rw [mem_ex35D_iff] at hy
  simp only [sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hy hv, mul_nonneg hε.le (abs_nonneg y)]

/-- `0` is not an M-stationary point of Example 3.5 (`ex:counterex`). -/
theorem ex35_not_isMStationary_zero : ¬ IsMStationary ex35F ex35G ex35C ex35D 0 := by
  intro hM
  rcases (isMStationary_iff.mp hM).2 with ⟨y, hsub, hnorm⟩
  rw [ex35_compositeObj_eq, fderiv_ex35C_adjoint, ex35_innerLimitingSubdiff_zero] at hsub
  rw [ex35C_apply, ex35_innerLimitingNormalCone_D_zero] at hnorm
  have h1 : (1 : ℝ) ≤ -y := hsub
  have h2 : (0 : ℝ) ≤ y := hnorm
  linarith

/-- `0` is not an AM-stationary point of Example 3.5 (`ex:counterex`). -/
theorem ex35_not_isAMStationary_zero : ¬ IsAMStationary ex35F ex35G ex35C ex35D 0 := by
  intro hAM
  rcases (isAMStationary_iff.mp hAM).2 with ⟨xk, ηk, yk, ζk, hatt, hη, _, hcond⟩
  rw [ex35_compositeObj_eq, attentiveTendsto_iff_toReal] at hatt
  have hev_nonpos := ex35G_eventually_nonpos_of_toReal_tendsto hatt.2.1 hatt.2.2.2
  have hev_η : ∀ᶠ k in atTop, ηk k < 1 := hη.eventually (isOpen_Iio.mem_nhds zero_lt_one)
  rcases (hev_nonpos.and hev_η).exists with ⟨k, hxk, hηk⟩
  rcases hcond k with ⟨hsub, hnorm⟩
  rw [ex35_compositeObj_eq, fderiv_ex35C_adjoint] at hsub
  have h1 : (1 : ℝ) ≤ -(yk k) + ηk k :=
    ex35G_innerLimitingSubdiff_subset_Ici_of_nonpos hxk hsub
  have h2 : (0 : ℝ) ≤ yk k := ex35D_innerLimitingNormalCone_subset_Ici _ hnorm
  linarith

/-- The explicit sequences `x^k = μ_k = 2^{1-k}` (`k ≥ 1`), `s^k = ŷ^k = ε_k = 0`, `y^k = 1`
satisfy Algorithm 1 (`IsALMIterateSeq`) for Example 3.5 (`ex:counterex`). -/
theorem ex35_isALMIterateSeq :
    IsALMIterateSeq ex35F ex35G ex35C ex35D 1 (1 / 4) (1 / 2) {0}
      ex35X ex35S ex35YHat ex35Y ex35Mu ex35Eps := by
  have ⟨hf_c1, _, hc_c1, _, _, _, _, hD_cl⟩ := ex35_standing_assumptions
  rw [isALMIterateSeq_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, singleton_nonempty 0,
    Bornology.isBounded_singleton, rfl, ex35Mu_pos, fun _ ↦ rfl, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun k ↦ ?_, fun k ↦ ?_, by norm_num, fun k ↦ ?_⟩
  · rw [ex35Eps_apply, isEpsStationary_zero_iff, isStationary_iff,
      mem_innerLimitingSubdiff_augLagSlack_iff hf_c1 hc_c1 hD_cl (ex35Mu_pos k).ne']
    have hμk := ex35Mu_pos k
    change (0 : ℝ) - (ex35Mu k)⁻¹ • (fderiv ℝ ex35C (ex35X k)).adjoint
        (ex35C (ex35X k) + ex35Mu k • ex35YHat k - ex35S k) ∈
        innerLimitingSubdiff (compositeObj ex35F ex35G) (ex35X k) ∧
      (0 : ℝ) + (ex35Mu k)⁻¹ • (ex35C (ex35X k) + ex35Mu k • ex35YHat k - ex35S k) ∈
        innerLimitingNormalCone ex35D (ex35S k)
    rw [ex35_compositeObj_eq, fderiv_ex35C_adjoint, ex35C_apply, ex35X_apply, ex35YHat_apply,
      ex35S_apply, smul_zero, add_zero, sub_zero, smul_eq_mul, inv_mul_cancel₀ hμk.ne', zero_sub,
      zero_add, ex35_innerLimitingNormalCone_D_zero]
    exact ⟨ex35G_neg_one_mem_innerLimitingSubdiff_of_pos hμk, zero_le_one⟩
  · have hμk := ex35Mu_pos k
    rw [ex35Y_apply, ex35YHat_apply, ex35C_apply, ex35X_apply, ex35S_apply, zero_add, sub_zero,
      smul_eq_mul, inv_mul_cancel₀ hμk.ne']
  · simp only [ex35C_apply, ex35X_apply, ex35S_apply, sub_zero, Real.norm_eq_abs]
    cases k with
    | zero => simp only [ex35Mu_zero, ex35Mu_succ, pow_zero, pow_one, abs_one]; norm_num
    | succ j =>
      simp only [ex35Mu_succ]
      have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
      have hp1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
      rw [abs_of_pos hp, abs_of_pos hp1]
      split_ifs with hle
      · exfalso; rw [pow_succ] at hle; linarith
      · rw [pow_succ]; linarith

/-- The primal iterates `ex35X` converge to `0`. -/
theorem ex35_tendsto_zero : Tendsto ex35X atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hpow.congr fun k ↦ by simp only [ex35X_apply, ex35Mu_succ]

/-- The primal iterates `ex35X` do not converge `q`-attentively to `0` (`ex:counterex`). -/
theorem ex35_not_attentiveTendsto : ¬ AttentiveTendsto (compositeObj ex35F ex35G) ex35X 0 := by
  intro hatt
  rw [ex35_compositeObj_eq, attentiveTendsto_iff_toReal] at hatt
  have htr_lim : Tendsto (fun k ↦ (ex35G (ex35X k)).toReal) atTop (𝓝 (1 : ℝ)) := by
    have hsub : Tendsto (fun k ↦ (1 : ℝ) - ex35X k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ex35_tendsto_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [ex35X_apply, ex35G_of_pos (ex35Mu_pos k), EReal.toReal_coe]
  have h0 : (ex35G 0).toReal = 0 := by rw [ex35G_zero, EReal.toReal_zero]
  have heq := tendsto_nhds_unique htr_lim (h0 ▸ hatt.2.2.2)
  norm_num at heq

end Example35

/-! ### 2. Nonsmooth Rosenbrock with Either-Or Constraints (`eq:rosenbrock`) -/

section RosenbrockEitherOr

/-- Smooth Rosenbrock-like objective `f(x₁, x₂) = 10 (x₂ + 1 - (x₁ + 1)²)²` (`eq:rosenbrock`). -/
def rosenbrockF (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  10 * (p.snd + 1 - (p.fst + 1) ^ 2) ^ 2

theorem rosenbrockF_def :
    rosenbrockF = fun p : WithLp 2 (ℝ × ℝ) ↦ 10 * (p.snd + 1 - (p.fst + 1) ^ 2) ^ 2 := by rfl

@[simp] theorem rosenbrockF_apply (p : WithLp 2 (ℝ × ℝ)) :
    rosenbrockF p = 10 * (p.snd + 1 - (p.fst + 1) ^ 2) ^ 2 := by rfl

/-- Nonsmooth objective `g(x₁, x₂) = |x₁|` (`eq:rosenbrock`). -/
noncomputable def rosenbrockG (p : WithLp 2 (ℝ × ℝ)) : EReal :=
  ((|p.fst| : ℝ) : EReal)

theorem rosenbrockG_def :
    rosenbrockG = fun p : WithLp 2 (ℝ × ℝ) ↦ ((|p.fst| : ℝ) : EReal) := by rfl

@[simp] theorem rosenbrockG_apply (p : WithLp 2 (ℝ × ℝ)) :
    rosenbrockG p = ((|p.fst| : ℝ) : EReal) := by rfl

/-- Linear constraint map `c(x₁, x₂) = (-x₁ - x₂, -x₁ + x₂)` (`eq:rosenbrock`). -/
def rosenbrockC (p : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (-p.fst - p.snd, -p.fst + p.snd)

theorem rosenbrockC_def :
    rosenbrockC = fun p : WithLp 2 (ℝ × ℝ) ↦ WithLp.toLp 2 (-p.fst - p.snd, -p.fst + p.snd) := by
  rfl

@[simp] theorem rosenbrockC_apply (p : WithLp 2 (ℝ × ℝ)) :
    rosenbrockC p = WithLp.toLp 2 (-p.fst - p.snd, -p.fst + p.snd) := by rfl

/-- Nonconvex either-or constraint set `D_eo = {(a, b) | 0 ≤ a ∨ 0 ≤ b}` (`eq:rosenbrock`). -/
def eitherOrSet : Set (WithLp 2 (ℝ × ℝ)) :=
  {q | 0 ≤ q.fst ∨ 0 ≤ q.snd}

theorem eitherOrSet_def :
    eitherOrSet = {q : WithLp 2 (ℝ × ℝ) | 0 ≤ q.fst ∨ 0 ≤ q.snd} := by rfl

@[simp] theorem mem_eitherOrSet_iff {q : WithLp 2 (ℝ × ℝ)} :
    q ∈ eitherOrSet ↔ 0 ≤ q.fst ∨ 0 ≤ q.snd := by rfl

/-- Explicit feasible-set characterization `x₂ ≤ -x₁ ∨ x₂ ≥ x₁` for `eq:rosenbrock`. -/
theorem rosenbrock_feasible_iff {p : WithLp 2 (ℝ × ℝ)} :
    IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p ↔
      p.snd ≤ -p.fst ∨ p.snd ≥ p.fst := by
  rw [isFeasible_iff, mem_effDomain_iff, rosenbrockG_apply, rosenbrockC_apply, mem_eitherOrSet_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, and_self, true_and]
  change 0 ≤ -p.fst - p.snd ∨ 0 ≤ -p.fst + p.snd ↔ p.snd ≤ -p.fst ∨ p.snd ≥ p.fst
  constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)

/-- `0 = (0, 0)` is the unique global minimizer of the nonsmooth Rosenbrock either-or problem
(`eq:rosenbrock`). -/
theorem rosenbrock_unique_global_minimizer :
    IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet 0 ∧
      (∀ p, IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p →
        compositeObj rosenbrockF rosenbrockG 0 ≤ compositeObj rosenbrockF rosenbrockG p) ∧
      (∀ p, IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p →
        compositeObj rosenbrockF rosenbrockG p = compositeObj rosenbrockF rosenbrockG 0 →
        p = 0) := by
  have hval0 : compositeObj rosenbrockF rosenbrockG 0 = (0 : EReal) := by
    rw [compositeObj_apply, rosenbrockF_apply, rosenbrockG_apply]
    have h1 : (0 : WithLp 2 (ℝ × ℝ)).fst = 0 := rfl
    have h2 : (0 : WithLp 2 (ℝ × ℝ)).snd = 0 := rfl
    rw [h1, h2, ← EReal.coe_add]
    norm_num
  refine ⟨?_, fun p _ ↦ ?_, fun p _ heq ↦ ?_⟩
  · rw [rosenbrock_feasible_iff]; left; change (0 : ℝ) ≤ -(0 : ℝ); norm_num
  · rw [hval0, compositeObj_apply, rosenbrockF_apply, rosenbrockG_apply, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity
  · rw [hval0, compositeObj_apply, rosenbrockF_apply, rosenbrockG_apply, ← EReal.coe_add,
      EReal.coe_eq_zero] at heq
    have hf_nn : 0 ≤ 10 * (p.snd + 1 - (p.fst + 1) ^ 2) ^ 2 := by positivity
    have hg_nn : 0 ≤ |p.fst| := abs_nonneg p.fst
    have hp1 : p.fst = 0 := abs_eq_zero.mp (by linarith)
    have hf0 : 10 * (p.snd + 1 - (p.fst + 1) ^ 2) ^ 2 = 0 := by linarith
    rw [hp1] at hf0
    have hp2 : p.snd = 0 := sq_eq_zero_iff.mp (by nlinarith : p.snd ^ 2 = 0)
    exact WithLp.ofLp_injective 2 (Prod.ext hp1 hp2)

/-- The feasible set of `eq:rosenbrock` is nonconvex (`rosenbrock.tex:15`). -/
theorem rosenbrock_feasibleSet_not_convex :
    ¬ Convex ℝ {p | IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p} := by
  intro hconv
  let p₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, -1)
  let p₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  have hp₁ : p₁ ∈ {p | IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p} := by
    rw [mem_ofPred_eq, rosenbrock_feasible_iff]; left; change (-1 : ℝ) ≤ -(1 : ℝ); norm_num
  have hp₂ : p₂ ∈ {p | IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p} := by
    rw [mem_ofPred_eq, rosenbrock_feasible_iff]; right; change (1 : ℝ) ≥ (1 : ℝ); norm_num
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [mem_ofPred_eq, rosenbrock_feasible_iff] at hmid
  change (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 ≤ -((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1) ∨
      (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 ≥ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 at hmid
  rcases hmid with h | h <;> linarith

/-- The feasible set of `eq:rosenbrock` is connected (`rosenbrock.tex:15`). -/
theorem rosenbrock_feasibleSet_isConnected :
    IsConnected {p | IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p} := by
  let S₁ : Set (WithLp 2 (ℝ × ℝ)) := {p | p.snd ≤ -p.fst}
  let S₂ : Set (WithLp 2 (ℝ × ℝ)) := {p | p.fst ≤ p.snd}
  have heq : {p | IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p} = S₁ ∪ S₂ := by
    ext p; simp only [mem_ofPred_eq, mem_union, rosenbrock_feasible_iff, ge_iff_le, S₁, S₂]
  have hconv₁ : Convex ℝ S₁ := fun x hx y hy a b ha hb _ ↦ by
    change a * x.snd + b * y.snd ≤ -(a * x.fst + b * y.fst)
    have hx' : x.snd ≤ -x.fst := hx
    have hy' : y.snd ≤ -y.fst := hy
    nlinarith
  have hconv₂ : Convex ℝ S₂ := fun x hx y hy a b ha hb _ ↦ by
    change a * x.fst + b * y.fst ≤ a * x.snd + b * y.snd
    have hx' : x.fst ≤ x.snd := hx
    have hy' : y.fst ≤ y.snd := hy
    nlinarith
  have h0₁ : (0 : WithLp 2 (ℝ × ℝ)) ∈ S₁ := by change (0 : ℝ) ≤ -(0 : ℝ); norm_num
  have h0₂ : (0 : WithLp 2 (ℝ × ℝ)) ∈ S₂ := by change (0 : ℝ) ≤ (0 : ℝ); norm_num
  rw [heq]
  exact ⟨⟨0, Or.inl h0₁⟩, hconv₁.isPreconnected.union 0 h0₁ h0₂ hconv₂.isPreconnected⟩

private lemma rosenbrockF_contDiff_two : ContDiff ℝ 2 rosenbrockF := by
  let pFst : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let pSnd : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have heq : rosenbrockF =
      fun p : WithLp 2 (ℝ × ℝ) ↦ (10 : ℝ) * (pSnd p + 1 - (pFst p + 1) ^ 2) ^ 2 := by
    ext p; rfl
  rw [heq]
  exact contDiff_const.mul
    (((pSnd.contDiff.add contDiff_const).sub ((pFst.contDiff.add contDiff_const).pow 2)).pow 2)

private lemma rosenbrockC_eq_clm :
    ∃ L : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ), rosenbrockC = fun p ↦ L p := by
  let pFst : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let pSnd : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let eInv : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
  refine ⟨eInv.comp ((-pFst - pSnd).prod (-pFst + pSnd)), ?_⟩
  ext p; rfl

/-- The nonsmooth Rosenbrock either-or problem (`eq:rosenbrock`) satisfies all standing
assumptions (`ass:P`). -/
theorem rosenbrock_standing_assumptions :
    ContDiff ℝ 1 rosenbrockF ∧ LocallyLipschitz (gradient rosenbrockF) ∧
      ContDiff ℝ 1 rosenbrockC ∧ LocallyLipschitz (fderiv ℝ rosenbrockC) ∧
      IsProperPotential rosenbrockG ∧ LowerSemicontinuous rosenbrockG ∧
      IsHighOrderProxBounded rosenbrockG 2 ∧ IsClosed eitherOrSet := by
  rcases rosenbrockC_eq_clm with ⟨L, hL⟩
  refine ⟨rosenbrockF_contDiff_two.of_le (by norm_num),
    locallyLipschitz_gradient_of_contDiff_two rosenbrockF_contDiff_two,
    hL.symm ▸ L.contDiff, ?_, ?_, ?_, ?_, ?_⟩
  · have hfd : fderiv ℝ rosenbrockC = fun _ ↦ L := by
      ext p v; rw [hL, L.hasFDerivAt.fderiv]
    rw [hfd]; exact locallyLipschitz_const L
  · rw [isProperPotential_iff]
    exact ⟨fun p ↦ by rw [rosenbrockG_apply]; exact EReal.coe_ne_bot _,
      0, by rw [rosenbrockG_apply]; exact EReal.coe_ne_top _⟩
  · have hcont : Continuous rosenbrockG := by
      rw [rosenbrockG_def]
      exact (EReal.continuous_coe_iff.mpr continuous_id).comp (WithLp.continuous_fst 2 ℝ ℝ).abs
    exact hcont.lowerSemicontinuous
  · exact isHighOrderProxBounded_two_of_bddBelow (c := 0) fun p ↦ by
      rw [rosenbrockG_apply, EReal.coe_le_coe_iff]; exact abs_nonneg _
  · have heq : eitherOrSet =
        {q : WithLp 2 (ℝ × ℝ) | (0 : ℝ) ≤ q.fst} ∪ {q : WithLp 2 (ℝ × ℝ) | (0 : ℝ) ≤ q.snd} := by
      ext q; rfl
    rw [heq]
    exact (isClosed_le continuous_const (WithLp.continuous_fst 2 ℝ ℝ)).union
      (isClosed_le continuous_const (WithLp.continuous_snd 2 ℝ ℝ))

/-- `0` is an AM-stationary point of `eq:rosenbrock`, via Proposition 2.5
(`isAMStationary_of_isLocalMinimizer`). -/
theorem rosenbrock_isAMStationary_zero :
    IsAMStationary rosenbrockF rosenbrockG rosenbrockC eitherOrSet 0 := by
  have ⟨hf_c1, _, hc_c1, _, hg_prop, hg_lsc, _, hD_cl⟩ := rosenbrock_standing_assumptions
  have ⟨hfeas0, hmin0, _⟩ := rosenbrock_unique_global_minimizer
  refine isAMStationary_of_isLocalMinimizer hf_c1 hc_c1 hg_prop hg_lsc hD_cl ?_
  rw [isLocalMinimizer_iff]
  exact ⟨hfeas0, (isMinOn_iff.mpr hmin0).isLocalMinOn⟩

end RosenbrockEitherOr

/-! ### 3. Intended-Domain Joint-Consistency Witnesses (ALM and PANOC+) -/

section IntendedDomainWitnesses

/-- Joint non-vacuity witness on the actual nonconvex nonsmooth 2D Rosenbrock + either-or problem
(`eq:rosenbrock`), showing that all standing assumptions, non-degeneracy properties (nonconvex
feasible set and nonzero smooth gradient), and all hypotheses of the ALM convergence results
(`thm_AMstationary`, `prop_alm_bounded_case1`, `prop_alm_bounded_case2`, `prop_feasP`) hold
simultaneously. -/
theorem alm_intended_domain_witness :
    (ContDiff ℝ 1 rosenbrockF ∧ LocallyLipschitz (gradient rosenbrockF) ∧
      ContDiff ℝ 1 rosenbrockC ∧ LocallyLipschitz (fderiv ℝ rosenbrockC) ∧
      IsProperPotential rosenbrockG ∧ LowerSemicontinuous rosenbrockG ∧
      IsHighOrderProxBounded rosenbrockG 2 ∧ IsClosed eitherOrSet) ∧
      ¬ Convex ℝ {p | IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet p} ∧
      gradient rosenbrockF (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) ≠ 0 ∧
      IsALMIterateSeq rosenbrockF rosenbrockG rosenbrockC eitherOrSet 1 (1 / 2) (1 / 2) {0}
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ∧
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) ∧
      (∃ M : ℝ, ∀ _ : ℕ, (0 : ℝ) ≤ M) ∧
      (∃ μ_min > (0 : ℝ), ∀ _ : ℕ, μ_min ≤ (1 : ℝ)) ∧
      (∃ B : ℝ, ∀ _ : ℕ,
        augLagSlack rosenbrockF rosenbrockG rosenbrockC eitherOrSet 1 0
          (WithLp.toLp 2 (0, 0)) ≤ (B : EReal)) ∧
      IsFeasible rosenbrockF rosenbrockG rosenbrockC eitherOrSet 0 ∧
      StrictMono (id : ℕ → ℕ) ∧
      AttentiveTendsto (compositeObj rosenbrockF rosenbrockG)
        ((fun _ : ℕ ↦ (0 : WithLp 2 (ℝ × ℝ))) ∘ id) 0 ∧
      Tendsto ((fun _ : ℕ ↦ (0 : WithLp 2 (ℝ × ℝ))) ∘ id) atTop (𝓝 (rosenbrockC 0)) := by
  have hstand := rosenbrock_standing_assumptions
  have hfeas0 := rosenbrock_unique_global_minimizer.1
  have hc0 : rosenbrockC 0 = 0 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change -(0 : ℝ) - 0 = 0; norm_num
    · change -(0 : ℝ) + 0 = 0; norm_num
  have h0D : (0 : WithLp 2 (ℝ × ℝ)) ∈ eitherOrSet := by
    rw [mem_eitherOrSet_iff]; left; change (0 : ℝ) ≤ 0; norm_num
  have hgrad_ne : gradient rosenbrockF (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) ≠ 0 := by
    intro h0
    let p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
    have hdiff : DifferentiableAt ℝ rosenbrockF p₀ := hstand.1.differentiable one_ne_zero p₀
    have hdiff' : HasFDerivAt rosenbrockF (fderiv ℝ rosenbrockF p₀) (p₀ + (0 : ℝ) • p₀) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ p₀ + t • p₀) p₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p₀).const_add p₀
    have hcomp := hdiff'.comp_hasDerivAt 0 hline
    have hfun : (rosenbrockF ∘ fun t : ℝ ↦ p₀ + t • p₀) = fun t : ℝ ↦ 10 * (t + 1) ^ 2 := by
      ext t; simp only [Function.comp_apply, rosenbrockF_apply]
      change 10 * ((1 + t * 1) + 1 - ((0 + t * 0) + 1) ^ 2) ^ 2 = 10 * (t + 1) ^ 2; ring
    have hexpl : HasDerivAt (fun t : ℝ ↦ 10 * (t + 1) ^ 2) 20 0 := by
      have h1 := (((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).pow 2).const_mul (10 : ℝ)
      norm_num at h1; exact h1
    have hderiv_eq : fderiv ℝ rosenbrockF p₀ p₀ = 20 := (hfun ▸ hcomp).unique hexpl
    have hinner : fderiv ℝ rosenbrockF p₀ p₀ = ⟪gradient rosenbrockF p₀, p₀⟫ := by
      rw [hdiff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    rw [hinner, h0, inner_zero_left] at hderiv_eq
    norm_num at hderiv_eq
  have hlag0 : augLagSlack rosenbrockF rosenbrockG rosenbrockC eitherOrSet 1 0
      (WithLp.toLp 2 (0, 0)) = (0 : EReal) := by
    rw [augLagSlack_apply, compositeObj_apply, rosenbrockF_apply, rosenbrockG_apply]
    change (((10 * ((0 : ℝ) + 1 - (0 + 1) ^ 2) ^ 2 : ℝ) : EReal) + ((|(0 : ℝ)| : ℝ) : EReal)) +
      charIndicator eitherOrSet 0 +
      ((⟪(0 : WithLp 2 (ℝ × ℝ)), rosenbrockC 0 - 0⟫ +
        (1 / (2 * 1)) * ‖rosenbrockC 0 - 0‖ ^ 2 : ℝ) : EReal) = (0 : EReal)
    rw [charIndicator_of_mem h0D, hc0, sub_self, inner_zero_left, norm_zero, ← EReal.coe_add,
      add_zero, ← EReal.coe_add]
    norm_num
  have hlag_nn : ∀ p : WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)),
      (0 : EReal) ≤ augLagSlack rosenbrockF rosenbrockG rosenbrockC eitherOrSet 1 0 p := fun p ↦ by
    rw [augLagSlack_apply, compositeObj_apply, rosenbrockF_apply, rosenbrockG_apply,
      inner_zero_left, zero_add]
    have h1 : (0 : EReal) ≤
        ((10 * (p.fst.snd + 1 - (p.fst.fst + 1) ^ 2) ^ 2 : ℝ) : EReal) +
          ((|p.fst.fst| : ℝ) : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
    have h2 : (0 : EReal) ≤ charIndicator eitherOrSet p.snd := by
      by_cases hmem : p.snd ∈ eitherOrSet
      · rw [charIndicator_of_mem hmem]
      · rw [charIndicator_of_notMem hmem]; exact le_top
    have h3 : (0 : EReal) ≤ (((1 / (2 * 1)) * ‖rosenbrockC p.fst - p.snd‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
    exact add_nonneg (add_nonneg h1 h2) h3
  have hstat0 : IsEpsStationary (augLagSlack rosenbrockF rosenbrockG rosenbrockC eitherOrSet 1 0) 0
      (WithLp.toLp 2 (0, 0)) := by
    rw [isEpsStationary_zero_iff, isStationary_iff]
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin
      (hlag0.symm ▸ EReal.coe_ne_bot 0) (hlag0.symm ▸ EReal.coe_ne_top 0)
      (Eventually.of_forall fun p ↦ hlag0.symm ▸ hlag_nn p)
  refine ⟨hstand, rosenbrock_feasibleSet_not_convex, hgrad_ne, ?_, tendsto_const_nhds,
    ⟨0, fun _ ↦ le_rfl⟩, ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ hlag0.le⟩, hfeas0,
    strictMono_id, ?_, ?_⟩
  · rw [isALMIterateSeq_iff]
    refine ⟨zero_lt_one, by norm_num, by norm_num, singleton_nonempty 0,
      Bornology.isBounded_singleton, rfl, fun _ ↦ zero_lt_one, fun _ ↦ rfl, fun _ ↦ le_rfl,
      fun _ ↦ h0D, fun _ ↦ hstat0, fun _ ↦ by rw [hc0, sub_self, smul_zero, add_zero], rfl,
      fun _ ↦ by simp only [hc0, sub_self, norm_zero, mul_zero, le_rfl, ↓reduceIte]⟩
  · rw [attentiveTendsto_iff]
    exact ⟨(isFeasible_def _ _ _ _ _ ▸ hfeas0).1, tendsto_const_nhds, tendsto_const_nhds⟩
  · rw [hc0]; exact tendsto_const_nhds

/-- Smooth quadratic objective `φ(z) = (1 / 2) (z - 2)²` for the PANOC+ witness. -/
noncomputable def panocWitnessPhi (z : ℝ) : ℝ :=
  (1 / 2) * (z - 2) ^ 2

theorem panocWitnessPhi_def :
    panocWitnessPhi = fun z : ℝ ↦ (1 / 2) * (z - 2) ^ 2 := by rfl

theorem panocWitnessPhi_apply (z : ℝ) :
    panocWitnessPhi z = (1 / 2) * (z - 2) ^ 2 := by rfl

/-- Nonsmooth proper lsc objective `ψ(z) = |z|` for the PANOC+ witness. -/
noncomputable def panocWitnessPsi (z : ℝ) : EReal :=
  ((|z| : ℝ) : EReal)

theorem panocWitnessPsi_def : panocWitnessPsi = fun z : ℝ ↦ ((|z| : ℝ) : EReal) := by rfl
@[simp] theorem panocWitnessPsi_apply (z : ℝ) : panocWitnessPsi z = ((|z| : ℝ) : EReal) := by rfl

/-- Strictly decreasing geometric iterate sequence `z^k = 1 + 2^{-k}` for the PANOC+ witness. -/
noncomputable def panocWitnessZ (k : ℕ) : ℝ := 1 + (2 : ℝ)⁻¹ ^ k

theorem panocWitnessZ_def : panocWitnessZ = fun k : ℕ ↦ 1 + (2 : ℝ)⁻¹ ^ k := by rfl
@[simp] theorem panocWitnessZ_apply (k : ℕ) : panocWitnessZ k = 1 + (2 : ℝ)⁻¹ ^ k := by rfl

/-- Proximal-gradient iterate sequence `z̄^k = 1 + 2^{-(k+1)}` for the PANOC+ witness. -/
noncomputable def panocWitnessZBar (k : ℕ) : ℝ := 1 + (2 : ℝ)⁻¹ ^ (k + 1)

theorem panocWitnessZBar_def : panocWitnessZBar = fun k : ℕ ↦ 1 + (2 : ℝ)⁻¹ ^ (k + 1) := by rfl
@[simp] theorem panocWitnessZBar_apply (k : ℕ) :
    panocWitnessZBar k = 1 + (2 : ℝ)⁻¹ ^ (k + 1) := by rfl

/-- Search direction sequence `d^0 = 0`, `d^{k+1} = -2^{-(k+1)} = z̄^k - z^k` for the PANOC+
witness. -/
noncomputable def panocWitnessD : ℕ → ℝ
  | 0 => 0
  | k + 1 => -((2 : ℝ)⁻¹ ^ (k + 1))

theorem panocWitnessD_def :
    panocWitnessD = fun k : ℕ ↦ match k with | 0 => (0 : ℝ) | j + 1 => -((2 : ℝ)⁻¹ ^ (j + 1)) := by
  funext k; cases k <;> rfl

@[simp] theorem panocWitnessD_zero : panocWitnessD 0 = 0 := by rfl
@[simp] theorem panocWitnessD_succ (k : ℕ) :
    panocWitnessD (k + 1) = -((2 : ℝ)⁻¹ ^ (k + 1)) := by rfl

/-- Constant proximal stepsize `γ_k = 1 / 2` for the PANOC+ witness. -/
noncomputable def panocWitnessGamma (_ : ℕ) : ℝ := 1 / 2

theorem panocWitnessGamma_def : panocWitnessGamma = fun _ : ℕ ↦ (1 / 2 : ℝ) := by rfl
theorem panocWitnessGamma_apply (k : ℕ) : panocWitnessGamma k = 1 / 2 := by rfl

/-- Unit line-search stepsize `τ_k = 1` for the PANOC+ witness. -/
def panocWitnessTau (_ : ℕ) : ℝ := 1

theorem panocWitnessTau_def : panocWitnessTau = fun _ : ℕ ↦ (1 : ℝ) := by rfl
@[simp] theorem panocWitnessTau_apply (k : ℕ) : panocWitnessTau k = 1 := by rfl

private lemma gradient_panocWitnessPhi (z : ℝ) : gradient panocWitnessPhi z = z - 2 := by
  have hderiv : HasDerivAt panocWitnessPhi (z - 2) z := by
    have h1 := (((hasDerivAt_id z).sub_const (2 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)
    have hfun : (fun y : ℝ ↦ (1 / 2 : ℝ) * ((fun x : ℝ ↦ id x - 2) ^ 2) y) = panocWitnessPhi := by
      ext y; simp only [Pi.pow_apply, id_eq, panocWitnessPhi_apply]
    have hval : (1 / 2 : ℝ) * ((2 : ℕ) * (id z - 2) ^ (2 - 1) * 1) = z - 2 := by
      simp only [id_eq]; norm_num; ring
    simpa only [hfun, hval] using h1
  have hgrad : HasGradientAt panocWitnessPhi (z - 2) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hderiv.hasFDerivAt.congr_fderiv ?_
    ext
    simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

private lemma panocWitness_mem_proxGradMap (k : ℕ) :
    panocWitnessZBar k ∈
      proxGradMap panocWitnessPhi panocWitnessPsi (panocWitnessGamma k) (panocWitnessZ k) := by
  rw [mem_proxGradMap_iff, panocWitnessGamma_apply, gradient_panocWitnessPhi]
  set u : ℝ := panocWitnessZ k - (1 / 2 : ℝ) • (panocWitnessZ k - 2)
  have hu_eq : u = panocWitnessZBar k + 1 / 2 := by
    dsimp only [u]; rw [panocWitnessZ_apply, panocWitnessZBar_apply, smul_eq_mul, pow_succ]; ring
  have hbar_pos : 0 < panocWitnessZBar k := by rw [panocWitnessZBar_apply]; positivity
  refine mem_highOrderProxOp_of_isMinOn
    (by
      rw [highOrderProxObj_apply, panocWitnessPsi_apply, ← EReal.coe_add]
      exact EReal.coe_ne_bot _)
    (by
      rw [highOrderProxObj_apply, panocWitnessPsi_apply, ← EReal.coe_add]
      exact EReal.coe_ne_top _)
    (isMinOn_univ_iff.mpr fun w ↦ ?_)
  rw [highOrderProxObj_apply, highOrderProxObj_apply, panocWitnessPsi_apply, panocWitnessPsi_apply,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.rpow_two, Real.rpow_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, abs_of_pos hbar_pos, hu_eq]
  have hdiv : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hdiv, div_one, div_one]
  nlinarith [le_abs_self w, sq_nonneg (panocWitnessZBar k - w)]

/-- Joint non-vacuity witness for `prop_panoc_of_bounded` on a genuine non-constant, strictly
decreasing nonsmooth composite trajectory `z^k = 1 + 2^{-k} → 1` with nonzero smooth gradient
`∇φ(1) = -1` at the stationary limit. -/
theorem panoc_intended_domain_witness :
    ContDiff ℝ 1 panocWitnessPhi ∧
      LocallyLipschitz (gradient panocWitnessPhi) ∧
      IsProperPotential panocWitnessPsi ∧
      LowerSemicontinuous panocWitnessPsi ∧
      (∃ M : ℝ, ∀ w : ℝ, (M : EReal) ≤ compositeObj panocWitnessPhi panocWitnessPsi w) ∧
      IsPanocPlusSeq panocWitnessPhi panocWitnessPsi (1 / 2) 1 (1 / 2) (1 / 2)
        panocWitnessZ panocWitnessZBar panocWitnessD panocWitnessGamma panocWitnessTau ∧
      Bornology.IsBounded (Set.range panocWitnessZ) ∧
      StrictAnti panocWitnessZ ∧
      StrictMono (id : ℕ → ℕ) ∧
      Tendsto (panocWitnessZ ∘ id) atTop (𝓝 1) ∧
      gradient panocWitnessPhi 1 ≠ 0 ∧
      IsStationary (compositeObj panocWitnessPhi panocWitnessPsi) 1 ∧
      Tendsto (panocWitnessZBar ∘ id) atTop (𝓝 1) ∧
      AttentiveTendsto (compositeObj panocWitnessPhi panocWitnessPsi)
        (panocWitnessZBar ∘ id) 1 := by
  have hφ_c2 : ContDiff ℝ 2 panocWitnessPhi := by
    rw [panocWitnessPhi_def]; exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hφ_c1 : ContDiff ℝ 1 panocWitnessPhi := hφ_c2.of_le (by norm_num)
  have hφ_lip : LocallyLipschitz (gradient panocWitnessPhi) :=
    locallyLipschitz_gradient_of_contDiff_two hφ_c2
  have hψ_prop : IsProperPotential panocWitnessPsi := by
    rw [isProperPotential_iff]
    exact ⟨fun z ↦ by rw [panocWitnessPsi_apply]; exact EReal.coe_ne_bot _,
      0, by rw [panocWitnessPsi_apply]; exact EReal.coe_ne_top _⟩
  have hψ_lsc : LowerSemicontinuous panocWitnessPsi := by
    have hcont : Continuous panocWitnessPsi := by
      rw [panocWitnessPsi_def]
      exact (EReal.continuous_coe_iff.mpr continuous_id).comp continuous_abs
    exact hcont.lowerSemicontinuous
  have hinf : ∃ M : ℝ, ∀ w : ℝ, (M : EReal) ≤ compositeObj panocWitnessPhi panocWitnessPsi w :=
    ⟨0, fun w ↦ by
      rw [compositeObj_apply, panocWitnessPhi_apply, panocWitnessPsi_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      positivity⟩
  have hthresh : ENNReal.ofReal (1 / 2 : ℝ) < highOrderProxThreshold panocWitnessPsi 2 := by
    rw [highOrderProxThreshold_eq_top_of_bddBelow (by norm_num : (0 : ℝ) < 2) (c := 0) fun y ↦ by
      rw [panocWitnessPsi_apply, EReal.coe_le_coe_iff]; exact abs_nonneg y]
    exact ENNReal.ofReal_lt_top
  have hseq : IsPanocPlusSeq panocWitnessPhi panocWitnessPsi (1 / 2) 1 (1 / 2) (1 / 2)
      panocWitnessZ panocWitnessZBar panocWitnessD panocWitnessGamma panocWitnessTau := by
    rw [isPanocPlusSeq_iff]
    refine ⟨by norm_num, hthresh, zero_le_one, by norm_num, by norm_num,
      fun _ ↦ by rw [panocWitnessGamma_apply]; norm_num,
      by rw [panocWitnessGamma_apply], Or.inl (panocWitnessGamma_apply 0),
      fun _ ↦ Or.inl (by rw [panocWitnessGamma_apply, panocWitnessGamma_apply]),
      fun k ↦ ?_, fun _ ↦ by rw [panocWitnessTau_apply]; exact ⟨zero_lt_one, le_rfl⟩,
      fun k ↦ ?_, panocWitness_mem_proxGradMap, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [panocWitnessD_succ, panocWitnessZBar_apply, panocWitnessZ_apply, one_mul,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have heq : (1 + (2 : ℝ)⁻¹ ^ (k + 1)) - (1 + (2 : ℝ)⁻¹ ^ k) = -((2 : ℝ)⁻¹ ^ (k + 1)) := by
        rw [pow_succ]; ring
      rw [heq]
    · rw [panocWitnessTau_apply, panocWitnessZ_apply, panocWitnessZBar_apply, panocWitnessZ_apply,
        panocWitnessD_succ, sub_self, zero_smul, zero_add, one_smul, pow_succ]
      ring
    · rw [panocGammaDescent_iff, panocWitnessPhi_apply, panocWitnessPhi_apply,
        gradient_panocWitnessPhi, panocWitnessGamma_apply, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      have hfac : (1 / 2 : ℝ) / (2 * (1 / 2)) = 1 / 2 := by norm_num
      rw [hfac]
      have hid : (1 / 2 : ℝ) * (panocWitnessZBar k - 2) ^ 2 =
          (1 / 2) * (panocWitnessZ k - 2) ^ 2 + (panocWitnessZBar k - panocWitnessZ k) *
            (panocWitnessZ k - 2) + (1 / 2) * (panocWitnessZBar k - panocWitnessZ k) ^ 2 := by
        ring
      linarith
    · have hγpos : (0 : ℝ) < panocWitnessGamma k := by rw [panocWitnessGamma_apply]; norm_num
      have hγpos1 : (0 : ℝ) < panocWitnessGamma (k + 1) := by rw [panocWitnessGamma_apply]; norm_num
      have hfbe_k := toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap hγpos
        (panocWitness_mem_proxGradMap k)
      have hzk1 : panocWitnessZ (k + 1) = panocWitnessZBar k := by
        rw [panocWitnessZ_apply, panocWitnessZBar_apply]
      have hfbe_next_le : forwardBackwardEnvelope panocWitnessPhi panocWitnessPsi
            (panocWitnessGamma (k + 1)) (panocWitnessZ (k + 1)) ≤
          compositeObj panocWitnessPhi panocWitnessPsi (panocWitnessZBar k) := by
        rw [hzk1, compositeObj_apply]
        have h1 := forwardBackwardEnvelope_le panocWitnessPhi panocWitnessPsi
          (panocWitnessGamma (k + 1)) (panocWitnessZBar k) (panocWitnessZBar k)
        rwa [sub_self, inner_zero_right, norm_zero, zero_pow (by norm_num), zero_div,
          add_zero, add_zero] at h1
      have hfbe_next_fin := mem_effDomain_iff.mp
        (forwardBackwardEnvelope_mem_effDomain_of_mem_proxGradMap hγpos1
          (panocWitness_mem_proxGradMap (k + 1)))
      have hcomp_tr : (compositeObj panocWitnessPhi panocWitnessPsi (panocWitnessZBar k)).toReal =
          panocWitnessPhi (panocWitnessZBar k) + (panocWitnessPsi (panocWitnessZBar k)).toReal := by
        rw [compositeObj_apply, panocWitnessPsi_apply, ← EReal.coe_add, EReal.toReal_coe,
          EReal.toReal_coe]
      have hcomp_ne_top :
          compositeObj panocWitnessPhi panocWitnessPsi (panocWitnessZBar k) ≠ ⊤ := by
        rw [compositeObj_apply, panocWitnessPsi_apply, ← EReal.coe_add]; exact EReal.coe_ne_top _
      have hle_toReal := EReal.toReal_le_toReal hfbe_next_le hfbe_next_fin.1 hcomp_ne_top
      rw [hcomp_tr, panocWitnessPhi_apply, panocWitnessGamma_apply] at hle_toReal
      rw [hfbe_k, panocWitnessPhi_apply, gradient_panocWitnessPhi, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, sq_abs]
      simp only [panocWitnessGamma_apply]
      have hid : (1 / 2 : ℝ) * (panocWitnessZBar k - 2) ^ 2 =
          (1 / 2) * (panocWitnessZ k - 2) ^ 2 + (panocWitnessZBar k - panocWitnessZ k) *
            (panocWitnessZ k - 2) + (1 / 2) * (panocWitnessZBar k - panocWitnessZ k) ^ 2 := by
        ring
      nlinarith [sq_nonneg (panocWitnessZBar k - panocWitnessZ k)]
  have hbdd : Bornology.IsBounded (Set.range panocWitnessZ) := by
    refine (isCompact_Icc (a := (1 : ℝ)) (b := 2)).isBounded.subset ?_
    rintro _ ⟨k, rfl⟩
    rw [mem_Icc, panocWitnessZ_apply]
    have hp_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    have hp_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hanti : StrictAnti panocWitnessZ := strictAnti_nat_of_succ_lt fun k ↦ by
    rw [panocWitnessZ_apply, panocWitnessZ_apply, pow_succ]
    have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    linarith
  have hlim : Tendsto (panocWitnessZ ∘ id) atTop (𝓝 (1 : ℝ)) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [add_zero, Function.comp_def, id_eq, panocWitnessZ_apply] using
      tendsto_const_nhds.add hpow
  have hgrad1 : gradient panocWitnessPhi 1 ≠ 0 := by rw [gradient_panocWitnessPhi]; norm_num
  have hconv := prop_panoc_of_bounded hφ_c1 hφ_lip hψ_prop hψ_lsc hinf hseq hbdd strictMono_id hlim
  exact ⟨hφ_c1, hφ_lip, hψ_prop, hψ_lsc, hinf, hseq, hbdd, hanti, strictMono_id, hlim, hgrad1,
    hconv.1, hconv.2.1, hconv.2.2.1⟩

end IntendedDomainWitnesses

/-! ### 4. Errata Counterexample 1 (`lem:ALM:bounded` Case 1, `Convergence.tex:28-57`) -/

section ErrataCounterexample1

/-- Smooth objective `f(x) = 0` of Errata Counterexample 1. -/
def err1F (_ : ℝ) : ℝ := 0

theorem err1F_def : err1F = fun _ : ℝ ↦ (0 : ℝ) := by rfl
@[simp] theorem err1F_apply (x : ℝ) : err1F x = 0 := by rfl

/-- Staircase lower semicontinuous objective `g(x) = ⌈1/x⌉` (`x > 0`), `∞` (`x ≤ 0`) of Errata
Counterexample 1. -/
noncomputable def err1G (x : ℝ) : EReal :=
  if 0 < x then ((Nat.ceil (1 / x) : ℕ) : EReal) else ⊤

theorem err1G_def :
    err1G = fun x : ℝ ↦ if 0 < x then ((Nat.ceil (1 / x) : ℕ) : EReal) else ⊤ := by rfl

theorem err1G_apply (x : ℝ) :
    err1G x = if 0 < x then ((Nat.ceil (1 / x) : ℕ) : EReal) else ⊤ := by rfl

/-- Constraint map `c(x) = 0` of Errata Counterexample 1. -/
def err1C (_ : ℝ) : ℝ := 0

theorem err1C_def : err1C = fun _ : ℝ ↦ (0 : ℝ) := by rfl
@[simp] theorem err1C_apply (x : ℝ) : err1C x = 0 := by rfl

/-- Constraint set `D = {0}` of Errata Counterexample 1. -/
def err1D : Set ℝ := {0}

theorem err1D_def : err1D = ({0} : Set ℝ) := by rfl
@[simp] theorem mem_err1D_iff {y : ℝ} : y ∈ err1D ↔ y = 0 := by rfl

/-- Primal iterate sequence `x^k = 2 / (2k + 3)` of Errata Counterexample 1. -/
noncomputable def err1X (k : ℕ) : ℝ := 2 / (2 * (k : ℝ) + 3)

theorem err1X_def : err1X = fun k : ℕ ↦ 2 / (2 * (k : ℝ) + 3) := by rfl
@[simp] theorem err1X_apply (k : ℕ) : err1X k = 2 / (2 * (k : ℝ) + 3) := by rfl

/-- Constant zero sequence used for `s^k`, `ŷ^k`, `y^k`, and `ε_k` in Errata Counterexample 1. -/
def err1Zero (_ : ℕ) : ℝ := 0

theorem err1Zero_def : err1Zero = fun _ : ℕ ↦ (0 : ℝ) := by rfl
@[simp] theorem err1Zero_apply (k : ℕ) : err1Zero k = 0 := by rfl

/-- Constant unit penalty sequence `μ_k = 1` of Errata Counterexample 1. -/
def err1One (_ : ℕ) : ℝ := 1

theorem err1One_def : err1One = fun _ : ℕ ↦ (1 : ℝ) := by rfl
@[simp] theorem err1One_apply (k : ℕ) : err1One k = 1 := by rfl

private lemma err1G_of_pos {x : ℝ} (hx : 0 < x) :
    err1G x = ((Nat.ceil (1 / x) : ℕ) : EReal) := by
  simp only [err1G_apply, hx, ↓reduceIte]

private lemma err1G_of_nonpos {x : ℝ} (hx : x ≤ 0) : err1G x = ⊤ := by
  simp only [err1G_apply, not_lt_of_ge hx, ↓reduceIte]

/-- Errata Counterexample 1 satisfies all standing assumptions (`ass:P`). -/
theorem err1_standing_assumptions :
    ContDiff ℝ 1 err1F ∧ LocallyLipschitz (gradient err1F) ∧
      ContDiff ℝ 1 err1C ∧ LocallyLipschitz (fderiv ℝ err1C) ∧
      IsProperPotential err1G ∧ LowerSemicontinuous err1G ∧
      IsHighOrderProxBounded err1G 2 ∧ IsClosed err1D := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [err1F_def]; exact contDiff_const
  · rw [err1F_def, gradient_fun_const']; exact locallyLipschitz_const 0
  · rw [err1C_def]; exact contDiff_const
  · have hfd : fderiv ℝ err1C = fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ) := by
      ext x; rw [err1C_def]
      exact congrArg (· (1 : ℝ)) (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv
    rw [hfd]; exact locallyLipschitz_const 0
  · rw [isProperPotential_iff]
    refine ⟨fun x ↦ ?_, 1, by rw [err1G_of_pos zero_lt_one]; exact EReal.coe_ne_top _⟩
    rw [err1G_apply]; split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  · intro x a ha
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      change a < err1G y
      rw [err1G_of_nonpos hy.le]
      rwa [err1G_of_nonpos hlt.le] at ha
    · rw [err1G_of_nonpos le_rfl] at ha
      induction a with
      | bot =>
        refine Eventually.of_forall fun y ↦ ?_
        change (⊥ : EReal) < err1G y
        rw [err1G_apply]; split_ifs
        · exact EReal.bot_lt_coe _
        · exact bot_lt_top
      | top => exact False.elim (lt_irrefl ⊤ ha)
      | coe r =>
        obtain ⟨N, hN⟩ := exists_nat_gt r
        have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
        filter_upwards [isOpen_Iio.mem_nhds hpos] with y hy
        change (r : EReal) < err1G y
        rcases le_or_gt y 0 with hy0 | hy0
        · rw [err1G_of_nonpos hy0]; exact EReal.coe_lt_top r
        · rw [err1G_of_pos hy0]
          have hinv : (N : ℝ) + 1 < 1 / y := by
            rw [lt_div_iff₀ hy0]
            have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mp hy
            linarith
          have hr_lt : r < (Nat.ceil (1 / y) : ℝ) := by
            linarith [hinv.trans_le (Nat.le_ceil (1 / y))]
          exact_mod_cast hr_lt
    · rw [err1G_of_pos hgt] at ha
      set n : ℕ := Nat.ceil (1 / x)
      have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
      have hn1_le : 1 ≤ n := Nat.succ_le_of_lt hn_pos
      have hev_le : ∀ᶠ y in 𝓝 x, ((n : ℕ) : EReal) ≤ err1G y := by
        rcases eq_or_lt_of_le hn1_le with hn1 | hn2
        · filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
          have hy0 : 0 < y := hy
          rw [err1G_of_pos hy0, ← hn1]
          have h1 : 1 ≤ Nat.ceil (1 / y) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
          exact_mod_cast h1
        · have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith
          have hnm1_lt : (n : ℝ) - 1 < 1 / x := by
            by_contra hge
            push Not at hge
            have hle : n ≤ n - 1 := by
              have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub hn1_le, Nat.cast_one]
              rw [← hcast] at hge
              exact Nat.ceil_le.mpr hge
            omega
          have hx_lt : x < 1 / ((n : ℝ) - 1) := by
            rw [lt_div_iff₀ hnm1_pos]; have := (lt_div_iff₀ hgt).mp hnm1_lt; linarith
          filter_upwards [Ioo_mem_nhds hgt hx_lt] with y hy
          rw [err1G_of_pos hy.1]
          have hinv : (n : ℝ) - 1 < 1 / y := by
            rw [lt_div_iff₀ hy.1]; have := (lt_div_iff₀ hnm1_pos).mp hy.2; linarith
          have hceil_gt : ((n - 1 : ℕ) : ℝ) < (Nat.ceil (1 / y) : ℝ) := by
            rw [Nat.cast_sub hn1_le, Nat.cast_one]
            exact hinv.trans_le (Nat.le_ceil (1 / y))
          have hnat_lt : n - 1 < Nat.ceil (1 / y) := by exact_mod_cast hceil_gt
          have hnat_le : n ≤ Nat.ceil (1 / y) := by omega
          exact_mod_cast hnat_le
      exact hev_le.mono fun y hy ↦ ha.trans_le hy
  · refine isHighOrderProxBounded_two_of_bddBelow (c := 0) fun y ↦ ?_
    rw [err1G_apply]; split_ifs
    · exact_mod_cast (Nat.zero_le _)
    · exact le_top
  · rw [err1D_def]; exact isClosed_singleton

/-- The sequence `x^k = 2 / (2k + 3)`, `s^k = ŷ^k = y^k = ε_k = 0`, `μ_k = 1` satisfies
Algorithm 1 (`IsALMIterateSeq`) for Errata Counterexample 1. -/
theorem err1_isALMIterateSeq :
    IsALMIterateSeq err1F err1G err1C err1D 1 (1 / 2) (1 / 2) {0}
      err1X err1Zero err1Zero err1Zero err1One err1Zero := by
  have ⟨hf_c1, _, hc_c1, _, _, _, _, hD_cl⟩ := err1_standing_assumptions
  rw [isALMIterateSeq_iff]
  refine ⟨zero_lt_one, by norm_num, by norm_num, singleton_nonempty 0,
    Bornology.isBounded_singleton, rfl, fun _ ↦ zero_lt_one, fun _ ↦ rfl, fun _ ↦ le_rfl,
    fun _ ↦ rfl, fun k ↦ ?_,
    fun _ ↦ by
      simp only [err1Zero_apply, err1One_apply, err1C_apply, sub_self, smul_zero, add_zero],
    rfl, fun _ ↦ by simp only [err1C_apply, err1Zero_apply, err1One_apply, sub_self, norm_zero,
      mul_zero, le_rfl, ↓reduceIte]⟩
  rw [err1Zero_apply, err1One_apply, isEpsStationary_zero_iff, isStationary_iff,
    mem_innerLimitingSubdiff_augLagSlack_iff hf_c1 hc_c1 hD_cl one_ne_zero]
  have hcomp : compositeObj err1F err1G = err1G := by
    ext x; simp only [compositeObj_apply, err1F_apply, EReal.coe_zero, zero_add]
  have hfd : fderiv ℝ err1C (err1X k) = 0 := by
    rw [err1C_def]; exact (hasFDerivAt_const (0 : ℝ) (err1X k)).fderiv
  change (0 : ℝ) - (1 : ℝ)⁻¹ • (fderiv ℝ err1C (err1X k)).adjoint
      (err1C (err1X k) + (1 : ℝ) • err1Zero k - err1Zero k) ∈
      innerLimitingSubdiff (compositeObj err1F err1G) (err1X k) ∧
    (0 : ℝ) + (1 : ℝ)⁻¹ • (err1C (err1X k) + (1 : ℝ) • err1Zero k - err1Zero k) ∈
      innerLimitingNormalCone err1D (err1Zero k)
  rw [hcomp, hfd, map_zero, err1C_apply, err1Zero_apply, smul_zero, add_zero, sub_zero,
    zero_apply, smul_zero, sub_self, zero_add, err1D_def, innerLimitingNormalCone_singleton_self]
  refine ⟨?_, trivial⟩
  have hlo : (1 : ℝ) / ((k : ℝ) + 2) < err1X k := by
    rw [err1X_apply, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hhi : err1X k < (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [err1X_apply, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hev_eq : ∀ᶠ y in 𝓝 (err1X k), err1G y = ((k + 2 : ℕ) : EReal) := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
    have hy_pos : 0 < y := lt_trans (by positivity) hy.1
    rw [err1G_of_pos hy_pos]
    have hgt : ((k + 1 : ℕ) : ℝ) < 1 / y := by
      push_cast; rw [lt_div_iff₀ hy_pos]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hy.2; linarith
    have hle : 1 / y ≤ ((k + 2 : ℕ) : ℝ) := by
      push_cast; rw [div_le_iff₀ hy_pos]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mp hy.1; linarith
    have hceil_eq : Nat.ceil (1 / y) = k + 2 := by
      refine le_antisymm (Nat.ceil_le.mpr hle) ?_
      have hlt_nat : k + 1 < Nat.ceil (1 / y) := by
        exact_mod_cast hgt.trans_le (Nat.le_ceil (1 / y))
      omega
    rw [hceil_eq]
  have hx_val : err1G (err1X k) = ((k + 2 : ℕ) : EReal) := hev_eq.self_of_nhds
  exact zero_mem_innerLimitingSubdiff_of_isLocalMin
    (hx_val.symm ▸ EReal.coe_ne_bot _) (hx_val.symm ▸ EReal.coe_ne_top _)
    (hev_eq.mono fun y hy ↦ by rw [hy, hx_val])

/-- The penalty sequence `err1One` is bounded away from zero by `1`. -/
theorem err1_mu_bddBelow : ∀ k : ℕ, (1 : ℝ) ≤ err1One k := fun _ ↦ le_rfl

/-- The primal iterates `err1X k = 2 / (2k + 3)` converge to `0`. -/
theorem err1_tendsto_zero : Tendsto err1X atTop (𝓝 0) := by
  have hub : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  refine squeeze_zero (fun k ↦ by rw [err1X_apply]; positivity) (fun k ↦ ?_) hub
  rw [err1X_apply, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The limit point `0` is not feasible for Errata Counterexample 1, refuting the verbatim
feasibility claim of Proposition 3.3 (`lem:ALM:bounded`) Case 1 without `x* ∈ effDomain g`. -/
theorem err1_not_isFeasible_zero : ¬ IsFeasible err1F err1G err1C err1D 0 := by
  intro hfeas
  have htop := (mem_effDomain_iff.mp (isFeasible_iff.mp hfeas).1).2
  rw [err1G_of_nonpos le_rfl] at htop
  exact htop rfl

end ErrataCounterexample1

end Papers.arxiv_2203_05276

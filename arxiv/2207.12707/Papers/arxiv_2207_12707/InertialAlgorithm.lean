module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12707.Defs
public import PaperLib.Optimization.FirstOrder.InertialOpial
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.WeakConvergence
public import TauCeti.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Topology.Algebra.Module.WeakSpace
public import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Inertial Multiobjective Gradient Algorithm and Weak Convergence

This module formalizes Section 5 of Sonntag and Peitz, deriving the inertial multiobjective
gradient algorithm from the implicit discretization of the constant-damping inertial system and
establishing energy dissipation, sublevel-set invariance, square-summability of step norms, and
weak convergence to Pareto critical (and weakly Pareto optimal) points on real Hilbert spaces
under standard Lean axioms.

## Main results

* `Papers.arxiv_2207_12707.implicit_inertial_step_iff`,
  `existsUnique_implicit_inertial_step`, `IsInertialMOGSeq.implicit_step_eq_zero`: equivalence
  between the unscaled and scaled implicit projection discretizations and the explicit metric
  projection / simplex quadratic-program update.
* `Papers.arxiv_2207_12707.inner_gradient_inertial_step_le_sub_secondDiff`,
  `inner_gradient_inertial_step_le`: preparatory directional-derivative step estimate.
* `Papers.arxiv_2207_12707.discreteInertialEnergy_succ_sub_le`,
  `antitone_discreteInertialEnergy_of_hasLipschitzGradOn`, `antitone_discreteInertialEnergy`:
  quantitative decrease and monotonicity of the discrete Lyapunov energy `E_{i,k}`.
* `Papers.arxiv_2207_12707.apply_inertial_le_init`,
  `isBounded_range_of_isBounded_componentSublevelSet`: sublevel-set invariance and iterate
  boundedness from boundedness of one component sublevel set.
* `Papers.arxiv_2207_12707.discreteInertialEnergy_tendsto_and_summable`: convergence of the
  discrete energies and objective values and square-summability of step differences.
* `Papers.arxiv_2207_12707.opial_exists_mem_and_tendsto_toWeakSpace`,
  `isParetoCritical_of_tendsto_toWeakSpace_of_tendsto_gradHull_zero`,
  `tendsto_toWeakSpace_paretoCritical_of_isInertialMOGSeq`,
  `tendsto_toWeakSpace_paretoCritical_inertialSeq`: discrete Opial bridge, convex gradient-hull
  demiclosedness, and weak convergence of the inertial multiobjective gradient method to a Pareto
  critical and weakly Pareto optimal point.

## Source correspondence

* Section 5, Equations `\eqref{eq:proj_rel_imog}`,
  `\eqref{eq:inertial_update}`, and `\eqref{eq:QOP_intertial}`, Lemma 5.1, Proposition 5.2,
  Corollary 5.3, Proposition 5.4, Lemma 5.5, and
  Theorem 5.6 in `paper_arXiv.tex` (`arXiv:2207.12707v1`).
-/

public section

namespace Papers.arxiv_2207_12707

open Filter Set
open scoped Pointwise InnerProductSpace Topology

section OpialBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Discrete Opial weak convergence criterion on a real Hilbert space: if `S` is nonempty,
`‖x k - z‖` converges for every `z ∈ S`, and every sequential weak cluster point of `x` belongs
to `S`, then `x` converges weakly to an element of `S`. -/
theorem opial_exists_mem_and_tendsto_toWeakSpace {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃ x_inf ∈ S, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) := by
  obtain ⟨x_inf, ⟨hx_mem, hx_tendsto⟩, -⟩ :=
    PaperLib.MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_norm_sub hS hlim hcluster
  exact ⟨x_inf, hx_mem, hx_tendsto⟩

end OpialBridge

section PrivateHelpers

private lemma isClosed_add_singleton_local {H : Type*} [NormedAddCommGroup H] {C : Set H}
    (hcl : IsClosed C) (ξ : H) :
    IsClosed (C + {ξ}) := by
  have heq : C + ({ξ} : Set H) = (fun y : H ↦ y - ξ) ⁻¹' C := by
    ext y; simp only [Set.add_singleton, Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy ↦ ⟨y - ξ, hy, sub_add_cancel y ξ⟩⟩
  exact heq ▸ hcl.preimage (continuous_id.sub continuous_const)

private lemma isClosed_smul_gradHull {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Finite ι] (J : H → ι → ℝ) (c : ℝ) (x : H) :
    IsClosed (c • gradHull J x) :=
  ((isCompact_gradHull J x).image (continuous_const.smul continuous_id)).isClosed

private lemma bddBelow_image_of_hasLipschitzGradOn {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : H → ι → ℝ} {L : ℝ} {B : Set H}
    (hB_bdd : Bornology.IsBounded B) (hB_conv : Convex ℝ B) {b₀ : H} (hb₀ : b₀ ∈ B)
    (hLip : HasLipschitzGradOn L B J) (i : ι) :
    BddBelow ((fun y ↦ J y i) '' B) := by
  rcases hasLipschitzGradOn_iff.mp hLip with ⟨hL0, hdiff, hgrad_lip⟩
  obtain ⟨R, hBR⟩ := hB_bdd.subset_closedBall b₀
  set R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  set f : H → ℝ := fun y ↦ J y i
  set M : ℝ := ‖gradient f b₀‖ + L * R'
  have hy_dist : ∀ z ∈ B, ‖z - b₀‖ ≤ R' := fun z hz ↦ by
    have hzR : dist z b₀ ≤ R := hBR hz
    rw [dist_eq_norm] at hzR
    exact hzR.trans (le_max_left R 0)
  have hfderiv_le : ∀ z ∈ B, ‖fderiv ℝ f z‖ ≤ M := fun z hz ↦ by
    have hgrad : HasGradientAt f (gradient f z) z := (hdiff i z).hasGradientAt
    rw [hgrad.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map]
    have hsub := hgrad_lip i z hz b₀ hb₀
    have hmul : L * ‖z - b₀‖ ≤ L * R' := mul_le_mul_of_nonneg_left (hy_dist z hz) hL0
    calc ‖gradient f z‖ ≤ ‖gradient f b₀‖ + ‖gradient f z - gradient f b₀‖ :=
          norm_le_insert' (gradient f z) (gradient f b₀)
      _ ≤ ‖gradient f b₀‖ + L * R' := by linarith
  refine ⟨f b₀ - M * R', ?_⟩
  rintro _ ⟨y, hyB, rfl⟩
  have hmvt : ‖f y - f b₀‖ ≤ M * ‖y - b₀‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff i z) hfderiv_le hB_conv hb₀ hyB
  have hM0 : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg hL0 hR'0)
  have hprod : M * ‖y - b₀‖ ≤ M * R' := mul_le_mul_of_nonneg_left (hy_dist y hyB) hM0
  have hsub_le : f b₀ - f y ≤ ‖f y - f b₀‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact le_abs_self (f b₀ - f y)
  linarith

private lemma tendsto_finset_sum_local {α ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma weak_cluster_le_of_convex_differentiable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {x : ℕ → H} {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : H} {c : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hlim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 c)) :
    f z ≤ c := by
  have hwlsc : LowerSemicontinuous (fun u : WeakSpace ℝ H ↦ f ((toWeakSpace ℝ H).symm u)) :=
    QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm (𝕜 := ℝ) hf_conv.quasiconvexOn
      hf_diff.continuous.lowerSemicontinuous
  by_contra hgt
  push Not at hgt
  set r : ℝ := (c + f z) / 2
  have hcr : c < r := by simp only [r]; linarith
  have hrf : r < f ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H z)) := by
    rw [LinearEquiv.symm_apply_apply]
    simp only [r]
    linarith
  have hev1 : ∀ᶠ n in atTop, r < f (x (φ n)) := by
    have hopen := hwlsc.isOpen_preimage r
    have hmem : toWeakSpace ℝ H z ∈ {u : WeakSpace ℝ H | r < f ((toWeakSpace ℝ H).symm u)} := hrf
    filter_upwards [hw (hopen.mem_nhds hmem)] with n hn
    change r < f ((toWeakSpace ℝ H).symm (toWeakSpace ℝ H (x (φ n)))) at hn
    rwa [LinearEquiv.symm_apply_apply] at hn
  have hev2 : ∀ᶠ n in atTop, f (x (φ n)) < r :=
    (hlim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hcr)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  exact lt_irrefl r (hn1.trans hn2)

end PrivateHelpers

/-! ### Implicit discretization equivalence and QP characterization -/

section ImplicitDiscretization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Finite ι] [Nonempty ι]

/-- Positive step scaling equivalence for the implicit projection discretization of `(IMOG')`. -/
theorem implicit_inertial_step_scaled_iff (J : H → ι → ℝ) (α : ℝ) {h : ℝ} (hh : 0 < h)
    (x_prev x_k x_next : H) :
    (α / h) • (x_next - x_k) +
        Optimization.metricProj
          (gradHull J x_k + {(1 / h ^ 2) • (x_next - 2 • x_k + x_prev)}) 0 = 0 ↔
      (α * h) • (x_next - x_k) +
        Optimization.metricProj
          (h ^ 2 • gradHull J x_k + {x_next - 2 • x_k + x_prev}) 0 = 0 := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh
  have hh2_ne : h ^ 2 ≠ 0 := hh2_pos.ne'
  set C : Set H := gradHull J x_k
  set d : H := x_next - 2 • x_k + x_prev
  set d' : H := (1 / h ^ 2) • d
  have hd'_mul : h ^ 2 • d' = d := by
    simp only [d']
    rw [smul_smul, mul_one_div_cancel hh2_ne, one_smul]
  have hne : C.Nonempty := nonempty_gradHull J x_k
  have hcl : IsClosed C := isClosed_gradHull J x_k
  have hconv : Convex ℝ C := convex_gradHull J x_k
  have hne_s : (h ^ 2 • C).Nonempty := hne.smul_set
  have hcl_s : IsClosed (h ^ 2 • C) := isClosed_smul_gradHull J (h ^ 2) x_k
  have hconv_s : Convex ℝ (h ^ 2 • C) := hconv.smul (h ^ 2)
  have hproj : Optimization.metricProj (h ^ 2 • C + {d}) 0 =
      h ^ 2 • Optimization.metricProj (C + {d'}) 0 := by
    rw [metricProj_add_singleton hne_s hcl_s hconv_s d 0,
      metricProj_add_singleton hne hcl hconv d' 0, zero_sub, zero_sub]
    have hd_eq : -d = h ^ 2 • -d' := by rw [smul_neg, hd'_mul]
    rw [hd_eq, metricProj_smul hne hcl hconv hh2_pos (-d'), smul_add, hd'_mul]
  have hterm : (α * h) • (x_next - x_k) = h ^ 2 • ((α / h) • (x_next - x_k)) := by
    rw [smul_smul]
    congr 1
    field_simp [hh_ne]
  rw [hproj, hterm, ← smul_add, smul_eq_zero_iff_right hh2_ne]

/-- Resolution of the scaled implicit projection equation via Lemma A.2 into the explicit shifted
metric-projection update. -/
theorem implicit_inertial_step_scaled_iff_eq_sub_metricProj (J : H → ι → ℝ) {α h : ℝ}
    (hα : 0 < α) (hh : 0 < h) (x_prev x_k x_next : H) :
    (α * h) • (x_next - x_k) +
        Optimization.metricProj
          (h ^ 2 • gradHull J x_k + {x_next - 2 • x_k + x_prev}) 0 = 0 ↔
      x_next = x_k - (1 / (1 + α * h)) •
        Optimization.metricProj (h ^ 2 • gradHull J x_k - {x_k - x_prev}) 0 := by
  have ha : 0 < α * h := mul_pos hα hh
  have ha1_ne : 1 + α * h ≠ 0 := by linarith
  set C' : Set H := h ^ 2 • gradHull J x_k
  have hne : C'.Nonempty := (nonempty_gradHull J x_k).smul_set
  have hcl : IsClosed C' := isClosed_smul_gradHull J (h ^ 2) x_k
  have hconv : Convex ℝ C' := (convex_gradHull J x_k).smul (h ^ 2)
  set C'' : Set H := C' + {-2 • x_k + x_prev}
  have hne'' : C''.Nonempty := hne.add (Set.singleton_nonempty _)
  have hcl'' : IsClosed C'' := isClosed_add_singleton_local hcl (-2 • x_k + x_prev)
  have hconv'' : Convex ℝ C'' := hconv.add (convex_singleton _)
  have hset_eq : C' + {x_next - 2 • x_k + x_prev} = C'' + {x_next} := by
    ext y
    simp only [C'', Set.add_singleton, Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z + (-2 • x_k + x_prev), ⟨z, hz, rfl⟩, by module⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by module⟩
  have hlhs_eq :
      (α * h) • (x_next - x_k) +
          Optimization.metricProj (C' + {x_next - 2 • x_k + x_prev}) 0 = 0 ↔
        -(α * h) • (x_next + -x_k) = Optimization.metricProj (C'' + {x_next}) 0 := by
    rw [hset_eq, add_comm ((α * h) • (x_next - x_k)), add_eq_zero_iff_eq_neg, ← neg_smul,
      sub_eq_add_neg, eq_comm]
  rw [hlhs_eq,
    neg_smul_add_eq_metricProj_add_singleton_zero_iff hne'' hcl'' hconv'' ha (-x_k) x_next]
  have hproj_shift : Optimization.metricProj C'' (-x_k) =
      -x_k + Optimization.metricProj (C' - {x_k - x_prev}) 0 := by
    rw [metricProj_add_singleton hne hcl hconv (-2 • x_k + x_prev) (-x_k),
      metricProj_sub_singleton hne hcl hconv (x_k - x_prev) 0, zero_add]
    have harg : -x_k - (-2 • x_k + x_prev) = x_k - x_prev := by module
    rw [harg]
    module
  rw [hproj_shift]
  have hsimp :
      -((1 / (1 + α * h)) • (-x_k + Optimization.metricProj (C' - {x_k - x_prev}) 0) +
          (α * h / (1 + α * h)) • -x_k) =
        x_k - (1 / (1 + α * h)) • Optimization.metricProj (C' - {x_k - x_prev}) 0 := by
    rw [smul_add, smul_neg, smul_neg]
    have hcomb : (1 / (1 + α * h)) • x_k + (α * h / (1 + α * h)) • x_k = x_k := by
      rw [← add_smul]
      have h1 : 1 / (1 + α * h) + α * h / (1 + α * h) = 1 := by field_simp [ha1_ne]
      rw [h1, one_smul]
    calc -(-((1 / (1 + α * h)) • x_k) +
            (1 / (1 + α * h)) • Optimization.metricProj (C' - {x_k - x_prev}) 0 +
            -((α * h / (1 + α * h)) • x_k))
        = ((1 / (1 + α * h)) • x_k + (α * h / (1 + α * h)) • x_k) -
            (1 / (1 + α * h)) • Optimization.metricProj (C' - {x_k - x_prev}) 0 := by abel
      _ = x_k - (1 / (1 + α * h)) • Optimization.metricProj (C' - {x_k - x_prev}) 0 := by
          rw [hcomb]
  rw [hsimp]

/-- Complete equivalence between both implicit discretization equations of `(IMOG')` and the
explicit metric-projection step formula. -/
theorem implicit_inertial_step_iff (J : H → ι → ℝ) {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (x_prev x_k x_next : H) :
    ((α / h) • (x_next - x_k) +
        Optimization.metricProj
          (gradHull J x_k + {(1 / h ^ 2) • (x_next - 2 • x_k + x_prev)}) 0 = 0 ↔
      (α * h) • (x_next - x_k) +
        Optimization.metricProj
          (h ^ 2 • gradHull J x_k + {x_next - 2 • x_k + x_prev}) 0 = 0) ∧
    ((α / h) • (x_next - x_k) +
        Optimization.metricProj
          (gradHull J x_k + {(1 / h ^ 2) • (x_next - 2 • x_k + x_prev)}) 0 = 0 ↔
      x_next = x_k - (1 / (1 + α * h)) •
        Optimization.metricProj (h ^ 2 • gradHull J x_k - {x_k - x_prev}) 0) := by
  have h12 := implicit_inertial_step_scaled_iff J α hh x_prev x_k x_next
  have h23 := implicit_inertial_step_scaled_iff_eq_sub_metricProj J hα hh x_prev x_k x_next
  exact ⟨h12, h12.trans h23⟩

/-- Unique solvability of the implicit projection discretization step for `x_{k+1}`. -/
theorem existsUnique_implicit_inertial_step (J : H → ι → ℝ) {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (x_prev x_k : H) :
    ∃! x_next : H, (α / h) • (x_next - x_k) +
      Optimization.metricProj
        (gradHull J x_k + {(1 / h ^ 2) • (x_next - 2 • x_k + x_prev)}) 0 = 0 := by
  simp_rw [(implicit_inertial_step_iff J hα hh x_prev x_k _).2]
  exact existsUnique_eq

end ImplicitDiscretization

section InertialAnalysis

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype ι] [Nonempty ι]

/-- Function-level uniqueness: every `IsInertialMOGSeq` trajectory equals `inertialSeq`. -/
theorem IsInertialMOGSeq.eq_inertialSeq_fun {J : H → ι → ℝ} {α h : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ) :
    x = inertialSeq J α h (x 0) :=
  funext hx.eq_inertialSeq

/-- Every `IsInertialMOGSeq` sequence satisfies both implicit discretization projection identities
for `k ≥ 1`. -/
theorem IsInertialMOGSeq.implicit_step_eq_zero {J : H → ι → ℝ} {α h : ℝ} (hα : 0 < α)
    (hh : 0 < h) {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ) {k : ℕ}
    (hk : 1 ≤ k) :
    (α / h) • (x (k + 1) - x k) +
        Optimization.metricProj
          (gradHull J (x k) + {(1 / h ^ 2) • (x (k + 1) - 2 • x k + x (k - 1))}) 0 = 0 ∧
      (α * h) • (x (k + 1) - x k) +
        Optimization.metricProj
          (h ^ 2 • gradHull J (x k) + {x (k + 1) - 2 • x k + x (k - 1)}) 0 = 0 := by
  have hstep := hx.step_eq_sub_metricProj hk
  have h2 := (implicit_inertial_step_scaled_iff_eq_sub_metricProj J hα hh
    (x (k - 1)) (x k) (x (k + 1))).mpr hstep
  have h1 := (implicit_inertial_step_scaled_iff J α hh (x (k - 1)) (x k) (x (k + 1))).mpr h2
  exact ⟨h1, h2⟩

/-! ### Lemma 5.1: Preparatory directional-derivative step estimate -/

/-- Sharpened form of Lemma 5.1 retaining the negative second-difference damping term
`-(1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2`. -/
theorem inner_gradient_inertial_step_le_sub_secondDiff {J : H → ι → ℝ} {α h : ℝ} (hα : 0 < α)
    (hh : 0 < h) {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ) {k : ℕ}
    (hk : 1 ≤ k) (i : ι) :
    ⟪gradient (fun y ↦ J y i) (x k), x (k + 1) - x k⟫_ℝ ≤
      -(α / h) * ‖x (k + 1) - x k‖ ^ 2 +
        (1 / (2 * h ^ 2)) * (‖x k - x (k - 1)‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2) -
        (1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 := by
  have hproj_eq : Optimization.metricProj
      (h ^ 2 • gradHull J (x k) + {x (k + 1) - 2 • x k + x (k - 1)}) 0 =
      -((α * h) • (x (k + 1) - x k)) :=
    eq_neg_of_add_eq_zero_right (hx.implicit_step_eq_zero hα hh hk).2
  set C' : Set H := h ^ 2 • gradHull J (x k)
  set d2 : H := x (k + 1) - 2 • x k + x (k - 1)
  set Ω : Set H := C' + {d2}
  have hne : Ω.Nonempty :=
    ((nonempty_gradHull J (x k)).smul_set).add (Set.singleton_nonempty d2)
  have hcl : IsClosed Ω :=
    isClosed_add_singleton_local (isClosed_smul_gradHull J (h ^ 2) (x k)) d2
  have hconv : Convex ℝ Ω :=
    ((convex_gradHull J (x k)).smul (h ^ 2)).add (convex_singleton d2)
  set g_i : H := gradient (fun y ↦ J y i) (x k)
  have hy_mem : h ^ 2 • g_i + d2 ∈ Ω :=
    Set.add_mem_add (Set.smul_mem_smul_set (gradient_mem_gradHull J (x k) i)) rfl
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hcl hconv 0 hy_mem
  rw [hproj_eq, sub_neg_eq_add, zero_add, sub_neg_eq_add, real_inner_smul_left] at hvi
  have ha : 0 < α * h := mul_pos hα hh
  have hvi' : ⟪x (k + 1) - x k,
      h ^ 2 • g_i + d2 + (α * h) • (x (k + 1) - x k)⟫_ℝ ≤ 0 :=
    nonpos_of_mul_nonpos_right hvi ha
  set u : H := x (k + 1) - x k
  set v : H := x k - x (k - 1)
  have hd2_eq : d2 = u - v := by simp only [d2, u, v]; module
  rw [hd2_eq, inner_add_right, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g_i u] at hvi'
  have hpol : 2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
    have hns := norm_sub_sq_real u v
    linarith
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh
  have hh_ne : h ≠ 0 := hh.ne'
  have hmul : h ^ 2 * ⟪g_i, u⟫_ℝ ≤
      -(α * h) * ‖u‖ ^ 2 + (1 / 2) * (‖v‖ ^ 2 - ‖u‖ ^ 2) - (1 / 2) * ‖u - v‖ ^ 2 := by
    linarith
  have hdiv := (le_div_iff₀ hh2_pos).mpr
    (show ⟪g_i, u⟫_ℝ * h ^ 2 ≤
      -(α * h) * ‖u‖ ^ 2 + (1 / 2) * (‖v‖ ^ 2 - ‖u‖ ^ 2) - (1 / 2) * ‖u - v‖ ^ 2 by
      linarith)
  rw [← hd2_eq] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hh_ne]

/-- Lemma 5.1: upper bound on `⟪∇J_i(x^k), x^{k+1} - x^k⟫` along any inertial multiobjective
gradient sequence. -/
theorem inner_gradient_inertial_step_le {J : H → ι → ℝ} {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ) {k : ℕ} (hk : 1 ≤ k)
    (i : ι) :
    ⟪gradient (fun y ↦ J y i) (x k), x (k + 1) - x k⟫_ℝ ≤
      -(α / h) * ‖x (k + 1) - x k‖ ^ 2 +
        (1 / (2 * h ^ 2)) * (‖x k - x (k - 1)‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2) := by
  have hsharp := inner_gradient_inertial_step_le_sub_secondDiff hα hh hx hk i
  have hnonneg : 0 ≤ (1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 := by positivity
  linarith

omit [Fintype ι] in
/-- Specialization of Lemma 5.1 directly to `inertialSeq J α h x₀`. -/
theorem inner_gradient_inertialSeq_step_le [Finite ι] (J : H → ι → ℝ) {α h : ℝ} (hα : 0 < α)
    (hh : 0 < h) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) (i : ι) :
    ⟪gradient (fun y ↦ J y i) (inertialSeq J α h x₀ k),
        inertialSeq J α h x₀ (k + 1) - inertialSeq J α h x₀ k⟫_ℝ ≤
      -(α / h) * ‖inertialSeq J α h x₀ (k + 1) - inertialSeq J α h x₀ k‖ ^ 2 +
        (1 / (2 * h ^ 2)) *
          (‖inertialSeq J α h x₀ k - inertialSeq J α h x₀ (k - 1)‖ ^ 2 -
            ‖inertialSeq J α h x₀ (k + 1) - inertialSeq J α h x₀ k‖ ^ 2) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_isInertialMOGSeq_inertialSeq J α h x₀
  exact inner_gradient_inertial_step_le hα hh hθ hk i

/-! ### Proposition 5.2 and Corollary 5.3: Discrete energy dissipation and sublevel invariance -/

/-- Quantitative one-step energy dissipation inequality on any convex set `B` containing the
iterates on which `J` has `L`-Lipschitz gradients. -/
theorem discreteInertialEnergy_succ_sub_le {J : H → ι → ℝ} {α h L : ℝ} (hα : 0 < α) (hh : 0 < h)
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ) {B : Set H}
    (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B) (hLip : HasLipschitzGradOn L B J) {k : ℕ}
    (hk : 1 ≤ k) (i : ι) :
    discreteInertialEnergy J h i x (k + 1) - discreteInertialEnergy J h i x k ≤
      (L / 2 - α / h) * ‖x (k + 1) - x k‖ ^ 2 -
        (1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 := by
  simp only [discreteInertialEnergy_apply, Nat.add_sub_cancel]
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq hB_conv (hxB k) (hxB (k + 1)) i
  have hstep := inner_gradient_inertial_step_le_sub_secondDiff hα hh hx hk i
  linarith

/-- Proposition 5.2 (convex-set form): when `L * h < 2 * α` and `J` has `L`-Lipschitz gradients on
a convex set `B` containing all iterates, each energy sequence `E_{i,k}` is monotonically
decreasing on `ℕ`. -/
theorem antitone_discreteInertialEnergy_of_hasLipschitzGradOn {J : H → ι → ℝ} {α h L : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ) {B : Set H} (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B)
    (hLip : HasLipschitzGradOn L B J) (i : ι) :
    Antitone (discreteInertialEnergy J h i x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx01 : x 0 = x 1 := (isInertialMOGSeq_iff.mp hx).1
    simp [discreteInertialEnergy_apply, ← hx01]
  · have hdec := discreteInertialEnergy_succ_sub_le hα hh hx hB_conv hxB hLip hk i
    have hcoeff_neg : L / 2 - α / h < 0 := by
      have hdiv : L / 2 < α / h := by
        rw [div_lt_div_iff₀ zero_lt_two hh]
        linarith
      linarith
    have h1 : (L / 2 - α / h) * ‖x (k + 1) - x k‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_neg.le (sq_nonneg _)
    have h2 : 0 ≤ (1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 := by positivity
    linarith

/-- Quantitative one-step energy dissipation under global `L`-Lipschitz gradients. -/
theorem discreteInertialEnergy_succ_sub_le_of_hasLipschitzGrad {J : H → ι → ℝ}
    {g : ι → H → H} {α h L : ℝ} (hα : 0 < α) (hh : 0 < h) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) {k : ℕ} (hk : 1 ≤ k)
    (i : ι) :
    discreteInertialEnergy J h i x (k + 1) - discreteInertialEnergy J h i x k ≤
      (L / 2 - α / h) * ‖x (k + 1) - x k‖ ^ 2 -
        (1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 :=
  discreteInertialEnergy_succ_sub_le hα hh hx convex_univ (fun _ ↦ trivial)
    (hasLipschitzGradOn_of_hasLipschitzGrad hLip Set.univ) hk i

/-- Proposition 5.2 (global Lipschitz gradient form): for `L * h < 2 * α` and globally
`L`-Lipschitz coordinate gradients, `discreteInertialEnergy J h i x` is antitone. -/
theorem antitone_discreteInertialEnergy {J : H → ι → ℝ} {g : ι → H → H} {α h L : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (i : ι) :
    Antitone (discreteInertialEnergy J h i x) :=
  antitone_discreteInertialEnergy_of_hasLipschitzGradOn hα hh hLh hx convex_univ
    (fun _ ↦ trivial) (hasLipschitzGradOn_of_hasLipschitzGrad hLip Set.univ) i

omit [Fintype ι] in
/-- Monotonicity of `discreteInertialEnergy` specialized to `inertialSeq J α h x₀`. -/
theorem antitone_discreteInertialEnergy_inertialSeq [Finite ι] {J : H → ι → ℝ} {g : ι → H → H}
    {α h L : ℝ} (hα : 0 < α) (hh : 0 < h) (hLh : L * h < 2 * α) (x₀ : H)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (i : ι) :
    Antitone (discreteInertialEnergy J h i (inertialSeq J α h x₀)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_isInertialMOGSeq_inertialSeq J α h x₀
  exact antitone_discreteInertialEnergy hα hh hLh hθ hLip i

/-- Sublevel-set invariance on a convex set `B` containing the iterates: `J (x k) i ≤ J (x 0) i`
and `x k ∈ objSublevelSet J (x 0)` for all `k : ℕ` and `i : ι`. -/
theorem apply_inertial_le_init_of_hasLipschitzGradOn {J : H → ι → ℝ} {α h L : ℝ} (hα : 0 < α)
    (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ) {B : Set H} (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B)
    (hLip : HasLipschitzGradOn L B J) (k : ℕ) (i : ι) :
    J (x k) i ≤ J (x 0) i := by
  have hanti := antitone_discreteInertialEnergy_of_hasLipschitzGradOn hα hh hLh hx hB_conv hxB
    hLip i (Nat.zero_le k)
  simp only [discreteInertialEnergy_apply, Nat.zero_sub, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hanti
  have hnn : 0 ≤ (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2 := by positivity
  linarith

/-- Joint sublevel-set membership `x k ∈ objSublevelSet J (x 0)` under convex-set Lipschitz
gradient regularity. -/
theorem mem_objSublevelSet_of_hasLipschitzGradOn {J : H → ι → ℝ} {α h L : ℝ} (hα : 0 < α)
    (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ) {B : Set H} (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B)
    (hLip : HasLipschitzGradOn L B J) (k : ℕ) :
    x k ∈ objSublevelSet J (x 0) :=
  mem_objSublevelSet_iff.mpr (apply_inertial_le_init_of_hasLipschitzGradOn hα hh hLh hx hB_conv
    hxB hLip k)

/-- Corollary 5.3: under globally `L`-Lipschitz coordinate gradients and `L * h < 2 * α`, every
iterate satisfies `J (x k) i ≤ J (x 0) i` and `x k ∈ objSublevelSet J (x 0)`. -/
theorem apply_inertial_le_init {J : H → ι → ℝ} {g : ι → H → H} {α h L : ℝ} (hα : 0 < α)
    (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (k : ℕ) (i : ι) :
    J (x k) i ≤ J (x 0) i :=
  apply_inertial_le_init_of_hasLipschitzGradOn hα hh hLh hx convex_univ (fun _ ↦ trivial)
    (hasLipschitzGradOn_of_hasLipschitzGrad hLip Set.univ) k i

omit [Fintype ι] in
/-- Joint sublevel-set membership for `inertialSeq J α h x₀` under Corollary 5.3's hypotheses. -/
theorem mem_objSublevelSet_inertialSeq [Finite ι] {J : H → ι → ℝ} {g : ι → H → H} {α h L : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hLh : L * h < 2 * α) (x₀ : H)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (k : ℕ) :
    inertialSeq J α h x₀ k ∈ objSublevelSet J x₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_isInertialMOGSeq_inertialSeq J α h x₀
  refine mem_objSublevelSet_iff.mpr fun i ↦ ?_
  have hle := apply_inertial_le_init hα hh hLh hθ hLip k i
  rwa [inertialSeq_zero] at hle

/-- Level-set boundedness consequence of Corollary 5.3: if the initial sublevel set
`componentSublevelSet J i₀ (J (x 0) i₀)` of one component objective is bounded, then the iterate
sequence `x` is bounded. -/
theorem isBounded_range_of_isBounded_componentSublevelSet {J : H → ι → ℝ} {g : ι → H → H}
    {α h L : ℝ} (hα : 0 < α) (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) {i₀ : ι}
    (hbdd : Bornology.IsBounded (componentSublevelSet J i₀ (J (x 0) i₀))) :
    Bornology.IsBounded (Set.range x) := by
  refine hbdd.subset ?_
  rintro _ ⟨k, rfl⟩
  exact mem_componentSublevelSet_iff.mpr (apply_inertial_le_init hα hh hLh hx hLip k i₀)

/-! ### Proposition 5.4: Asymptotic energy convergence and square-summable step norms -/

/-- Proposition 5.4(i): for `L * h < 2 * α` and `L`-Lipschitz gradients on a bounded convex set
`B` containing all iterates, every energy sequence `discreteInertialEnergy J h i x` converges to a
finite real limit. -/
theorem exists_tendsto_discreteInertialEnergy {J : H → ι → ℝ} {α h L : ℝ} (hα : 0 < α)
    (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ) {B : Set H} (hB_bdd : Bornology.IsBounded B)
    (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B) (hLip : HasLipschitzGradOn L B J) (i : ι) :
    ∃ E_inf : ℝ, Tendsto (discreteInertialEnergy J h i x) atTop (𝓝 E_inf) := by
  have hanti := antitone_discreteInertialEnergy_of_hasLipschitzGradOn hα hh hLh hx hB_conv hxB
    hLip i
  obtain ⟨m, hm⟩ := bddBelow_image_of_hasLipschitzGradOn hB_bdd hB_conv (hxB 0) hLip i
  have hbdd_E : BddBelow (Set.range (discreteInertialEnergy J h i x)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [discreteInertialEnergy_apply]
    have hJk : m ≤ J (x k) i := hm ⟨x k, hxB k, rfl⟩
    have hnn : 0 ≤ (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2 := by positivity
    linarith
  exact ⟨⨅ k, discreteInertialEnergy J h i x k, tendsto_atTop_ciInf hanti hbdd_E⟩

/-- Proposition 5.4(ii): square-summability `∑_k ‖x (k + 1) - x k‖ ^ 2 < ∞` of consecutive step
differences. -/
theorem summable_norm_inertial_step_sq {J : H → ι → ℝ} {α h L : ℝ} (hα : 0 < α) (hh : 0 < h)
    (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ)
    {B : Set H} (hB_bdd : Bornology.IsBounded B) (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B)
    (hLip : HasLipschitzGradOn L B J) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨E_inf, hE_lim⟩ :=
    exists_tendsto_discreteInertialEnergy hα hh hLh hx hB_bdd hB_conv hxB hLip i₀
  have hanti := antitone_discreteInertialEnergy_of_hasLipschitzGradOn hα hh hLh hx hB_conv hxB
    hLip i₀
  have hE_ge : ∀ N : ℕ, E_inf ≤ discreteInertialEnergy J h i₀ x N := fun N ↦
    le_of_tendsto hE_lim (eventually_atTop.mpr ⟨N, fun n hn ↦ hanti hn⟩)
  set c : ℝ := α / h - L / 2
  have hc_pos : 0 < c := by
    have hdiv : L / 2 < α / h := by
      rw [div_lt_div_iff₀ zero_lt_two hh]
      linarith
    simp only [c]
    linarith
  have hstep_bound : ∀ k : ℕ, c * ‖x (k + 1) - x k‖ ^ 2 ≤
      discreteInertialEnergy J h i₀ x k - discreteInertialEnergy J h i₀ x (k + 1) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hx01 : x 0 = x 1 := (isInertialMOGSeq_iff.mp hx).1
      simp [discreteInertialEnergy_apply, ← hx01]
    · have hdec := discreteInertialEnergy_succ_sub_le hα hh hx hB_conv hxB hLip hk i₀
      have hnn : 0 ≤ (1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 := by positivity
      simp only [c]
      linarith
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c :=
    (discreteInertialEnergy J h i₀ x 0 - E_inf) / c) fun N ↦ ?_
  rw [le_div_iff₀ hc_pos, mul_comm, Finset.mul_sum]
  calc ∑ k ∈ Finset.range N, c * ‖x (k + 1) - x k‖ ^ 2
      ≤ ∑ k ∈ Finset.range N,
          (discreteInertialEnergy J h i₀ x k - discreteInertialEnergy J h i₀ x (k + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hstep_bound k
    _ = discreteInertialEnergy J h i₀ x 0 - discreteInertialEnergy J h i₀ x N :=
        Finset.sum_range_sub' (discreteInertialEnergy J h i₀ x) N
    _ ≤ discreteInertialEnergy J h i₀ x 0 - E_inf := by linarith [hE_ge N]

/-- Proposition 5.4 (parts i, ii, and iii): joint convergence of the discrete energies `E_{i,k}`
and objective sequences `J (x k) i` to the same finite limit `E_inf i`, together with
square-summability of consecutive step differences. -/
theorem discreteInertialEnergy_tendsto_and_summable {J : H → ι → ℝ} {α h L : ℝ} (hα : 0 < α)
    (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ) {B : Set H} (hB_bdd : Bornology.IsBounded B)
    (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B) (hLip : HasLipschitzGradOn L B J) :
    ∃ E_inf : ι → ℝ,
      (∀ i, Tendsto (discreteInertialEnergy J h i x) atTop (𝓝 (E_inf i))) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
      (∀ i, Tendsto (fun k ↦ J (x k) i) atTop (𝓝 (E_inf i))) := by
  have hsum := summable_norm_inertial_step_sq hα hh hLh hx hB_bdd hB_conv hxB hLip
  obtain ⟨E_inf, hE⟩ := Classical.axiomOfChoice fun i : ι ↦
    exists_tendsto_discreteInertialEnergy hα hh hLh hx hB_bdd hB_conv hxB hLip i
  have hstep_zero : Tendsto (fun k ↦ ‖x k - x (k - 1)‖ ^ 2) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa using hsum.tendsto_atTop_zero
  refine ⟨E_inf, hE, hsum, fun i ↦ ?_⟩
  have hsub := (hE i).sub (hstep_zero.const_mul (1 / (2 * h ^ 2)))
  rw [mul_zero, sub_zero] at hsub
  refine hsub.congr fun k ↦ ?_
  simp [discreteInertialEnergy_apply]

/-! ### Demiclosedness of `gradHull` and Theorem 5.6: Weak convergence to Pareto criticality -/

/-- Discrete convex gradient-hull demiclosedness (Lemma 4.3 applied to sequences): if each `J · i`
is convex and differentiable on `H`, `x k` converges weakly to `x_inf`, and a sequence `g k` with
eventually `g k ∈ gradHull J (x k)` converges strongly to `0`, then `0 ∈ gradHull J x_inf`, so
`x_inf` is both Pareto critical and weakly Pareto optimal. -/
theorem isParetoCritical_of_tendsto_toWeakSpace_of_tendsto_gradHull_zero {J : H → ι → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i)) {x g : ℕ → H} {x_inf : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)))
    (hg_mem : ∀ᶠ k in atTop, g k ∈ gradHull J (x k)) (hg_zero : Tendsto g atTop (𝓝 0)) :
    (0 : H) ∈ gradHull J x_inf ∧ Multiobjective.IsParetoCritical J x_inf ∧
      Multiobjective.IsWeaklyEfficient Set.univ J x_inf := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg_mem
  have hchoice : ∀ n : ℕ, ∃ w ∈ unitSimplex ι,
      g (n + N) = ∑ i, w i • gradient (fun y ↦ J y i) (x (n + N)) := fun n ↦
    mem_gradHull_iff_simplex.mp (hN (n + N) (Nat.le_add_left N n))
  obtain ⟨w_seq, hw_seq⟩ := Classical.axiomOfChoice hchoice
  obtain ⟨w_inf, hw_inf_mem, φ, hφ, hw_tendsto⟩ :=
    (isCompact_unitSimplex ι).tendsto_subseq fun n ↦ (hw_seq n).1
  rcases mem_unitSimplex_iff.mp hw_inf_mem with ⟨hw_inf_nn, hw_inf_sum⟩
  have hbdd_x : Bornology.IsBounded (Set.range x) := hx.isBounded_range_of_toWeakSpace
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd_x
  set idx : ℕ → ℕ := fun n ↦ φ n + N
  have hidx_atTop : Tendsto idx atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_add_right (φ n) N) hφ.tendsto_atTop
  have hx_sub : Tendsto (fun n ↦ toWeakSpace ℝ H (x (idx n))) atTop
      (𝓝 (toWeakSpace ℝ H x_inf)) := hx.comp hidx_atTop
  have hg_sub : Tendsto (fun n ↦ g (idx n)) atTop (𝓝 0) := hg_zero.comp hidx_atTop
  have hmin : ∀ y : H, Multiobjective.weightedObj w_inf J x_inf ≤
      Multiobjective.weightedObj w_inf J y := fun y ↦ by
    have hineq : ∀ n : ℕ,
        (∑ i, w_seq (φ n) i * J x_inf i) +
          (∑ i, w_seq (φ n) i * ⟪gradient (fun z ↦ J z i) x_inf, x (idx n) - x_inf⟫_ℝ) +
          ⟪g (idx n), y - x (idx n)⟫_ℝ ≤
        ∑ i, w_seq (φ n) i * J y i := fun n ↦ by
      have hg_eq : g (idx n) = ∑ i, w_seq (φ n) i • gradient (fun z ↦ J z i) (x (idx n)) :=
        (hw_seq (φ n)).2
      rw [hg_eq, sum_inner]
      simp_rw [real_inner_smul_left]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw_nn : 0 ≤ w_seq (φ n) i := (mem_unitSimplex_iff.mp (hw_seq (φ n)).1).1 i
      have hc1 := (hconv i).inner_gradient_sub_le (hdiff i x_inf) (x (idx n))
      have hc2 := (hconv i).inner_gradient_sub_le (hdiff i (x (idx n))) y
      have hsum_i : J x_inf i + ⟪gradient (fun z ↦ J z i) x_inf, x (idx n) - x_inf⟫_ℝ +
          ⟪gradient (fun z ↦ J z i) (x (idx n)), y - x (idx n)⟫_ℝ ≤ J y i := by linarith
      calc w_seq (φ n) i * J x_inf i +
              w_seq (φ n) i * ⟪gradient (fun z ↦ J z i) x_inf, x (idx n) - x_inf⟫_ℝ +
              w_seq (φ n) i * ⟪gradient (fun z ↦ J z i) (x (idx n)), y - x (idx n)⟫_ℝ
          = w_seq (φ n) i *
              (J x_inf i + ⟪gradient (fun z ↦ J z i) x_inf, x (idx n) - x_inf⟫_ℝ +
                ⟪gradient (fun z ↦ J z i) (x (idx n)), y - x (idx n)⟫_ℝ) := by ring
        _ ≤ w_seq (φ n) i * J y i := mul_le_mul_of_nonneg_left hsum_i hw_nn
    have hw_coord : ∀ i : ι, Tendsto (fun n ↦ w_seq (φ n) i) atTop (𝓝 (w_inf i)) := fun i ↦
      (continuous_apply i).continuousAt.tendsto.comp hw_tendsto
    have hlim_xinf : Tendsto (fun n ↦ ∑ i, w_seq (φ n) i * J x_inf i) atTop
        (𝓝 (Multiobjective.weightedObj w_inf J x_inf)) := by
      rw [Multiobjective.weightedObj_apply]
      exact tendsto_finset_sum_local Finset.univ fun i _ ↦ (hw_coord i).mul_const (J x_inf i)
    have hlim_y : Tendsto (fun n ↦ ∑ i, w_seq (φ n) i * J y i) atTop
        (𝓝 (Multiobjective.weightedObj w_inf J y)) := by
      rw [Multiobjective.weightedObj_apply]
      exact tendsto_finset_sum_local Finset.univ fun i _ ↦ (hw_coord i).mul_const (J y i)
    have hlim_weak : Tendsto
        (fun n ↦ ∑ i, w_seq (φ n) i * ⟪gradient (fun z ↦ J z i) x_inf, x (idx n) - x_inf⟫_ℝ)
        atTop (𝓝 0) := by
      suffices h : Tendsto
          (fun n ↦ ∑ i : ι, w_seq (φ n) i *
            ⟪gradient (fun z ↦ J z i) x_inf, x (idx n) - x_inf⟫_ℝ)
          atTop (𝓝 (∑ _i : ι, w_inf _i * 0)) by
        simpa using h
      refine tendsto_finset_sum_local Finset.univ fun i _ ↦ (hw_coord i).mul ?_
      set L_i : StrongDual ℝ H :=
        (InnerProductSpace.toDual ℝ H (gradient (fun z ↦ J z i) x_inf) : H →L[ℝ] ℝ)
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_sub L_i).sub_const
        (L_i x_inf)
      rw [sub_self] at heval
      refine heval.congr fun n ↦ ?_
      simp [L_i, inner_sub_right]
    have hlim_strong : Tendsto (fun n ↦ ⟪g (idx n), y - x (idx n)⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        ((hg_sub.norm.mul_const (‖y‖ + max R 0)).trans_eq (by simp))
      have hx_le : ‖x (idx n)‖ ≤ max R 0 :=
        (hR (x (idx n)) (Set.mem_range_self _)).trans (le_max_left R 0)
      have hyx_le : ‖y - x (idx n)‖ ≤ ‖y‖ + max R 0 :=
        (norm_sub_le y (x (idx n))).trans (by linarith)
      calc ‖⟪g (idx n), y - x (idx n)⟫_ℝ‖
          ≤ ‖g (idx n)‖ * ‖y - x (idx n)‖ := norm_inner_le_norm _ _
        _ ≤ ‖g (idx n)‖ * (‖y‖ + max R 0) :=
            mul_le_mul_of_nonneg_left hyx_le (norm_nonneg _)
    have hlim_lhs := (hlim_xinf.add hlim_weak).add hlim_strong
    rw [add_zero, add_zero] at hlim_lhs
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_y (Filter.Eventually.of_forall hineq)
  have hcrit : Multiobjective.IsParetoCritical J x_inf :=
    Multiobjective.isParetoCritical_of_isLocalMin_weightedObj hw_inf_nn hw_inf_sum
      (fun i ↦ hdiff i x_inf) (Filter.Eventually.of_forall hmin)
  have hweak : Multiobjective.IsWeaklyEfficient Set.univ J x_inf := by
    have heq := (paretoSet_subset_weakParetoSet_and_eq_paretoCriticalSet hconv hdiff).2
    have hmem : x_inf ∈ Multiobjective.paretoCriticalSet J :=
      Multiobjective.mem_paretoCriticalSet_iff.mpr hcrit
    exact Multiobjective.mem_weakParetoSet_iff.mp (heq.symm ▸ hmem)
  exact ⟨zero_mem_gradHull_iff_isParetoCritical.mpr hcrit, hcrit, hweak⟩

/-- Theorem 5.6: for convex objectives whose gradients are `L`-Lipschitz on a bounded convex set
`B` containing all iterates of an inertial multiobjective gradient sequence with `0 < α`, `0 < h`,
and `L * h < 2 * α`, the sequence converges weakly to a Pareto critical (and weakly Pareto
optimal) point. -/
theorem tendsto_toWeakSpace_paretoCritical_of_isInertialMOGSeq {J : H → ι → ℝ} {α h L : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) (hα : 0 < α) (hh : 0 < h)
    (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ)
    {B : Set H} (hB_bdd : Bornology.IsBounded B) (hB_conv : Convex ℝ B) (hxB : ∀ k, x k ∈ B)
    (hLip : HasLipschitzGradOn L B J) :
    ∃ x_inf : H, Multiobjective.IsParetoCritical J x_inf ∧
      Multiobjective.IsWeaklyEfficient Set.univ J x_inf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) := by
  have hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i) := (hasLipschitzGradOn_iff.mp hLip).2.1
  obtain ⟨E_inf, hE_lim, hsum_step, hJ_lim⟩ :=
    discreteInertialEnergy_tendsto_and_summable hα hh hLh hx hB_bdd hB_conv hxB hLip
  have hanti : ∀ i, Antitone (discreteInertialEnergy J h i x) :=
    antitone_discreteInertialEnergy_of_hasLipschitzGradOn hα hh hLh hx hB_conv hxB hLip
  have hE_ge : ∀ i k, E_inf i ≤ discreteInertialEnergy J h i x k := fun i k ↦
    le_of_tendsto (hE_lim i) (eventually_atTop.mpr ⟨k, fun n hn ↦ hanti i hn⟩)
  set S : Set H := {z : H | ∀ i, J z i ≤ E_inf i}
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S :=
    fun φ hφ z hw i ↦
      weak_cluster_le_of_convex_differentiable (hconv i) (hdiff i) hφ hw (hJ_lim i)
  have hbdd_x : Bornology.IsBounded (Set.range x) :=
    hB_bdd.subset (Set.range_subset_iff.mpr hxB)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd_x
  obtain ⟨z₀, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
  have hS_ne : S.Nonempty := ⟨z₀, hcluster φ₀ hφ₀ z₀ hlim₀⟩
  have hsum_prev : Summable (fun k ↦ ‖x k - x (k - 1)‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simpa using hsum_step
  set a : ℝ := 1 / (1 + α * h)
  have ha_pos : 0 < 1 + α * h := by nlinarith [mul_pos hα hh]
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := (div_lt_one ha_pos).mpr (by linarith [mul_pos hα hh])
  set δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 + a * ‖x k - x (k - 1)‖ ^ 2
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ by simp only [δ]; positivity
  have hδ_sum : Summable δ := (hsum_step.mul_left (1 / 2)).add (hsum_prev.mul_left a)
  have hnorm_lim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l) := fun z hz ↦ by
    set h_seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
    have hh_nn : ∀ k, 0 ≤ h_seq k := fun k ↦ by simp only [h_seq]; positivity
    have hh_rec : ∀ k ≥ 1, h_seq (k + 1) - h_seq k ≤ a * (h_seq k - h_seq (k - 1)) + δ k :=
        fun k hk ↦ by
      rcases (isInertialMOGSeq_iff.mp hx).2 k hk with ⟨hθ_mem, -, hstep_eq⟩
      rcases mem_unitSimplex_iff.mp hθ_mem with ⟨hθ_nn, hθ_sum⟩
      set g_k : H := ∑ i, θ k i • gradient (fun y ↦ J y i) (x k)
      have hdiff_fwd : h_seq (k + 1) - h_seq k =
          ⟪x (k + 1) - x k, x k - z⟫_ℝ + (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 := by
        simp only [h_seq]
        have hsplit : x (k + 1) - z = (x (k + 1) - x k) + (x k - z) := by abel
        rw [hsplit, norm_add_sq_real]
        ring
      have hdiff_bwd : ⟪x k - x (k - 1), x k - z⟫_ℝ =
          (h_seq k - h_seq (k - 1)) + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 := by
        have hsplit : x (k - 1) - z = (x k - z) - (x k - x (k - 1)) := by abel
        have hns := norm_sub_sq_real (x k - z) (x k - x (k - 1))
        rw [← hsplit, real_inner_comm (x k - x (k - 1)) (x k - z)] at hns
        simp only [h_seq]
        linarith
      have hstep_sub : x (k + 1) - x k =
          a • (x k - x (k - 1)) - (h ^ 2 * a) • g_k := by
        have hdiv_eq : h ^ 2 / (1 + α * h) = h ^ 2 * a := by simp [a, div_eq_mul_inv]
        rw [hstep_eq, hdiv_eq]
        simp only [a, g_k]
        abel
      have hinner_step : ⟪x (k + 1) - x k, x k - z⟫_ℝ =
          a * ⟪x k - x (k - 1), x k - z⟫_ℝ + (h ^ 2 * a) * ⟪g_k, z - x k⟫_ℝ := by
        rw [hstep_sub, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        have hneg : ⟪g_k, x k - z⟫_ℝ = -⟪g_k, z - x k⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        rw [hneg]
        ring
      have hg_bound : ⟪g_k, z - x k⟫_ℝ ≤ (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2 := by
        simp only [g_k, sum_inner, real_inner_smul_left]
        calc ∑ i, θ k i * ⟪gradient (fun y ↦ J y i) (x k), z - x k⟫_ℝ
            ≤ ∑ i, θ k i * ((1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ_nn i)
              have hcvx := (hconv i).inner_gradient_sub_le (hdiff i (x k)) z
              have hz_le : J z i ≤ discreteInertialEnergy J h i x k :=
                (hz i).trans (hE_ge i k)
              simp only [discreteInertialEnergy_apply] at hz_le
              linarith
          _ = (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2 := by
              rw [← Finset.sum_mul, hθ_sum, one_mul]
      have hh_ne : h ≠ 0 := hh.ne'
      have hscaled_bound : (h ^ 2 * a) * ⟪g_k, z - x k⟫_ℝ ≤
          (a / 2) * ‖x k - x (k - 1)‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hg_bound (mul_nonneg (sq_nonneg h) ha0)
        refine h1.trans_eq ?_
        field_simp [hh_ne]
      rw [hdiff_fwd, hinner_step, hdiff_bwd]
      simp only [δ]
      linarith
    obtain ⟨l, hl⟩ := Optimization.exists_tendsto_of_nonneg_of_sub_le_mul_sub_add_summable
      hh_nn ha0 ha1 hδ_nn hδ_sum hh_rec
    refine ⟨Real.sqrt (2 * l), ?_⟩
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp (hl.const_mul 2)
    refine hsqrt.congr fun k ↦ ?_
    simp only [Function.comp_apply, h_seq]
    have hmul : 2 * (1 / 2 * ‖x k - z‖ ^ 2) = ‖x k - z‖ ^ 2 := by ring
    rw [hmul, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨x_inf, -, hx_weak⟩ := opial_exists_mem_and_tendsto_toWeakSpace hS_ne hnorm_lim hcluster
  set g : ℕ → H := fun k ↦ ∑ i, θ k i • gradient (fun y ↦ J y i) (x k)
  have hg_mem : ∀ᶠ k in atTop, g k ∈ gradHull J (x k) := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    exact mem_gradHull_iff_simplex.mpr ⟨θ k, ((isInertialMOGSeq_iff.mp hx).2 k hk).1, rfl⟩
  have hstep_vec_zero : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq := hsum_step.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
    rw [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hh2_ne : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
    have ha_ne : 1 + α * h ≠ 0 := ha_pos.ne'
    have hlin : Tendsto
        (fun n ↦ -((1 + α * h) / h ^ 2) • (x (n + 2) - x (n + 1)) +
          (1 / h ^ 2) • (x (n + 1) - x n))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ x (n + 2) - x (n + 1)) atTop (𝓝 0) :=
        hstep_vec_zero.comp (tendsto_add_atTop_nat 1)
      have h12 := (h1.const_smul (-((1 + α * h) / h ^ 2))).add
        (hstep_vec_zero.const_smul (1 / h ^ 2))
      rw [smul_zero, smul_zero, add_zero] at h12
      exact h12
    refine hlin.congr fun n ↦ ?_
    have hstep_eq := ((isInertialMOGSeq_iff.mp hx).2 (n + 1) (by omega)).2.2
    simp only [Nat.add_sub_cancel] at hstep_eq
    have hsolve : (h ^ 2 / (1 + α * h)) • g (n + 1) =
        -(x (n + 2) - x (n + 1)) + (1 / (1 + α * h)) • (x (n + 1) - x n) := by
      simp only [g]
      rw [hstep_eq]
      abel
    calc -((1 + α * h) / h ^ 2) • (x (n + 2) - x (n + 1)) +
            (1 / h ^ 2) • (x (n + 1) - x n)
        = ((1 + α * h) / h ^ 2) •
            (-(x (n + 2) - x (n + 1)) + (1 / (1 + α * h)) • (x (n + 1) - x n)) := by
          rw [smul_add, smul_neg, neg_smul, smul_smul]
          congr 2
          field_simp [hh2_ne, ha_ne]
      _ = ((1 + α * h) / h ^ 2) • ((h ^ 2 / (1 + α * h)) • g (n + 1)) := by rw [← hsolve]
      _ = g (n + 1) := by
          rw [smul_smul]
          have h1 : (1 + α * h) / h ^ 2 * (h ^ 2 / (1 + α * h)) = 1 := by
            field_simp [hh2_ne, ha_ne]
          rw [h1, one_smul]
  obtain ⟨-, hcrit, hweak⟩ := isParetoCritical_of_tendsto_toWeakSpace_of_tendsto_gradHull_zero
    hconv hdiff hx_weak hg_mem hg_zero
  exact ⟨x_inf, hcrit, hweak, hx_weak⟩

/-- Specialization of Theorem 5.6 directly to the canonical sequence `inertialSeq J α h x₀`. -/
theorem tendsto_toWeakSpace_paretoCritical_inertialSeq {J : H → ι → ℝ} {α h L : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) (hα : 0 < α) (hh : 0 < h)
    (hLh : L * h < 2 * α) (x₀ : H) {B : Set H} (hB_bdd : Bornology.IsBounded B)
    (hB_conv : Convex ℝ B) (hxB : ∀ k, inertialSeq J α h x₀ k ∈ B)
    (hLip : HasLipschitzGradOn L B J) :
    ∃ x_inf : H, Multiobjective.IsParetoCritical J x_inf ∧
      Multiobjective.IsWeaklyEfficient Set.univ J x_inf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (inertialSeq J α h x₀ k)) atTop
        (𝓝 (toWeakSpace ℝ H x_inf)) := by
  obtain ⟨θ, hθ⟩ := exists_isInertialMOGSeq_inertialSeq J α h x₀
  exact tendsto_toWeakSpace_paretoCritical_of_isInertialMOGSeq hconv hα hh hLh hθ hB_bdd hB_conv
    hxB hLip

/-- Global Lipschitz + bounded component sublevel set corollary of Theorem 5.6: when each `J · i`
is convex with globally `L`-Lipschitz gradient, `L * h < 2 * α`, and one initial sublevel set
`componentSublevelSet J i₀ (J (x 0) i₀)` is bounded, the sequence converges weakly to a Pareto
critical and weakly Pareto optimal point. -/
theorem tendsto_toWeakSpace_paretoCritical_of_isBounded_componentSublevelSet {J : H → ι → ℝ}
    {g : ι → H → H} {α h L : ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hα : 0 < α) (hh : 0 < h) (hLh : L * h < 2 * α) {x : ℕ → H} {θ : ℕ → ι → ℝ}
    (hx : IsInertialMOGSeq J α h x θ)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) {i₀ : ι}
    (hbdd : Bornology.IsBounded (componentSublevelSet J i₀ (J (x 0) i₀))) :
    ∃ x_inf : H, Multiobjective.IsParetoCritical J x_inf ∧
      Multiobjective.IsWeaklyEfficient Set.univ J x_inf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) := by
  have hrange_bdd := isBounded_range_of_isBounded_componentSublevelSet hα hh hLh hx hLip hbdd
  obtain ⟨R, hR⟩ := hrange_bdd.subset_closedBall (0 : H)
  exact tendsto_toWeakSpace_paretoCritical_of_isInertialMOGSeq hconv hα hh hLh hx
    Metric.isBounded_closedBall (convex_closedBall 0 R) (fun k ↦ hR (Set.mem_range_self k))
    (hasLipschitzGradOn_of_hasLipschitzGrad hLip (Metric.closedBall 0 R))

/-- Global Lipschitz + bounded component sublevel set corollary of Theorem 5.6 specialized to
`inertialSeq J α h x₀`. -/
theorem tendsto_toWeakSpace_paretoCritical_inertialSeq_of_isBounded_componentSublevelSet
    {J : H → ι → ℝ} {g : ι → H → H} {α h L : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) (hα : 0 < α) (hh : 0 < h)
    (hLh : L * h < 2 * α) (x₀ : H)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) {i₀ : ι}
    (hbdd : Bornology.IsBounded (componentSublevelSet J i₀ (J x₀ i₀))) :
    ∃ x_inf : H, Multiobjective.IsParetoCritical J x_inf ∧
      Multiobjective.IsWeaklyEfficient Set.univ J x_inf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (inertialSeq J α h x₀ k)) atTop
        (𝓝 (toWeakSpace ℝ H x_inf)) := by
  obtain ⟨θ, hθ⟩ := exists_isInertialMOGSeq_inertialSeq J α h x₀
  rw [← inertialSeq_zero J α h x₀] at hbdd
  exact tendsto_toWeakSpace_paretoCritical_of_isBounded_componentSublevelSet hconv hα hh hLh hθ
    hLip hbdd

end InertialAnalysis

end Papers.arxiv_2207_12707

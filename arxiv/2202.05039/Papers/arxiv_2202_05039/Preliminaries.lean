module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence and uniqueness of
solutions to Bogomol'nyi equations on graphs", arXiv:2202.05039v2,
https://arxiv.org/abs/2202.05039v2.
Original paper copyright (c) 2022 Yuanyang Hu (with template notice Korean Mathematical Society),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author or copyright holders is implied.
See README.md.
-/

public import Papers.arxiv_2202_05039.Defs

/-!
# Preliminary Analytic Results on Finite Weighted Graphs

Precompactness of the discrete Sobolev space $W^{1,2}(V)$, discrete maximum principles and
invertibility of shifted Laplacians $\Delta - K$, the uniform Poincaré inequality on zero-mean
functions, solvability and uniqueness up to a constant for the discrete Poisson equation
$-\Delta u = f$, and existence of the vortex-canceling Poisson background $u_0$ for Yuanyang Hu,
*Existence and uniqueness of solutions to Bogomol'nyi equations on graphs* (`arXiv:2202.05039`).

## Main declarations

- **Precompactness of $W^{1,2}(V)$**: `Papers.arxiv_2202_05039.isCompact_closedBall_sobolevW12`,
  `Papers.arxiv_2202_05039.isCompact_closure_of_isBounded_sobolevW12`,
  `Papers.arxiv_2202_05039.exists_tendsto_subseq_of_isBounded_sobolevW12`,
  `Papers.arxiv_2202_05039.exists_tendsto_subseq_of_norm_le_sobolevW12`,
  `Papers.arxiv_2202_05039.tendsto_apply_of_tendsto_sobolevW12`.
- **Discrete maximum principle and shifted Laplacian**:
  `Papers.arxiv_2202_05039.nonpos_of_measureLaplacian_sub_pos_fn_nonneg`,
  `Papers.arxiv_2202_05039.nonpos_of_measureLaplacian_sub_mul_nonneg`,
  `Papers.arxiv_2202_05039.nonneg_of_measureLaplacian_sub_pos_fn_nonpos`,
  `Papers.arxiv_2202_05039.nonneg_of_measureLaplacian_sub_mul_nonpos`,
  `Papers.arxiv_2202_05039.eq_zero_of_measureLaplacian_sub_pos_fn_eq_zero`,
  `Papers.arxiv_2202_05039.eq_zero_of_measureLaplacian_sub_mul_eq_zero`,
  `Papers.arxiv_2202_05039.shiftedLaplacianLinearMap`,
  `Papers.arxiv_2202_05039.shiftedLaplacianLinearEquiv`,
  `Papers.arxiv_2202_05039.measureLaplacian_sub_mul_shiftedLaplacianLinearEquiv_symm`.
- **Uniform Poincaré inequality**: `Papers.arxiv_2202_05039.exists_poincare_const`.
- **Discrete Poisson equation and vortex background**:
  `Papers.arxiv_2202_05039.exists_const_sub_of_neg_measureLaplacian_eq`,
  `Papers.arxiv_2202_05039.neg_measureLaplacian_eq_iff_exists_const_sub`,
  `Papers.arxiv_2202_05039.exists_const_sub_of_measureLaplacian_eq`,
  `Papers.arxiv_2202_05039.measureLaplacian_eq_iff_exists_const_sub`,
  `Papers.arxiv_2202_05039.existsUnique_zero_mean_neg_measureLaplacian_eq`,
  `Papers.arxiv_2202_05039.exists_neg_measureLaplacian_eq_iff`,
  `Papers.arxiv_2202_05039.exists_measureLaplacian_eq_iff`,
  `Papers.arxiv_2202_05039.existsUnique_zero_mean_measureLaplacian_eq`,
  `Papers.arxiv_2202_05039.exists_poissonBackground`.

## Source correspondence

Corresponds to Section 2 and the opening Poisson reduction of Section 3 in
`BKMStouairxiv.tex`:
- Lemma 2.1: `Papers.arxiv_2202_05039.isCompact_closedBall_sobolevW12`,
  `Papers.arxiv_2202_05039.isCompact_closure_of_isBounded_sobolevW12`,
  `Papers.arxiv_2202_05039.exists_tendsto_subseq_of_isBounded_sobolevW12`,
  `Papers.arxiv_2202_05039.exists_tendsto_subseq_of_norm_le_sobolevW12`,
  `Papers.arxiv_2202_05039.tendsto_apply_of_tendsto_sobolevW12`.
- Lemma 2.2: `Papers.arxiv_2202_05039.nonpos_of_measureLaplacian_sub_mul_nonneg`,
  `Papers.arxiv_2202_05039.nonpos_of_measureLaplacian_sub_pos_fn_nonneg`,
  `Papers.arxiv_2202_05039.nonneg_of_measureLaplacian_sub_mul_nonpos`,
  `Papers.arxiv_2202_05039.eq_zero_of_measureLaplacian_sub_mul_eq_zero`,
  `Papers.arxiv_2202_05039.eq_zero_of_measureLaplacian_sub_pos_fn_eq_zero`,
  `Papers.arxiv_2202_05039.shiftedLaplacianLinearMap`,
  `Papers.arxiv_2202_05039.shiftedLaplacianLinearEquiv`.
- Lemma 2.3: `Papers.arxiv_2202_05039.exists_poincare_const`.
- Eq. (6) & Lemma 2.4: `Papers.arxiv_2202_05039.exists_neg_measureLaplacian_eq_iff`,
  `Papers.arxiv_2202_05039.exists_measureLaplacian_eq_iff`,
  `Papers.arxiv_2202_05039.exists_const_sub_of_neg_measureLaplacian_eq`,
  `Papers.arxiv_2202_05039.neg_measureLaplacian_eq_iff_exists_const_sub`,
  `Papers.arxiv_2202_05039.exists_const_sub_of_measureLaplacian_eq`,
  `Papers.arxiv_2202_05039.existsUnique_zero_mean_neg_measureLaplacian_eq`,
  `Papers.arxiv_2202_05039.exists_poissonBackground`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05039
open SimpleGraph

/-! ### Precompactness of the Discrete Sobolev Space $W^{1,2}(V)$ -/

section SobolevPrecompactness

variable {V : Type*} {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ} {μ : V → ℝ}
  {hw : IsEdgeWeight G w} {hμ : ∀ x, 0 < μ x}

/-- Every closed metric ball in the discrete Sobolev space `SobolevW12 G w μ hw hμ` on a finite
weighted graph is compact. -/
theorem isCompact_closedBall_sobolevW12 (u₀ : SobolevW12 G w μ hw hμ) (R : ℝ) :
    IsCompact (Metric.closedBall u₀ R) :=
  isCompact_closedBall u₀ R

/-- Every bounded subset of `SobolevW12 G w μ hw hμ` has compact closure. -/
theorem isCompact_closure_of_isBounded_sobolevW12 {s : Set (SobolevW12 G w μ hw hμ)}
    (hs : Bornology.IsBounded s) : IsCompact (closure s) :=
  hs.isCompact_closure

/-- Every bounded sequence in `SobolevW12 G w μ hw hμ` admits a subsequence converging in the
$W^{1,2}$ norm. -/
theorem exists_tendsto_subseq_of_isBounded_sobolevW12 {u : ℕ → SobolevW12 G w μ hw hμ}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ v : SobolevW12 G w μ hw hμ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds v) := by
  obtain ⟨v, _, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isBounded_sobolevW12 hbdd).tendsto_subseq fun j ↦
      subset_closure (Set.mem_range_self j)
  exact ⟨v, φ, hφ, hlim⟩

/-- Every sequence in `SobolevW12 G w μ hw hμ` uniformly bounded in norm by $M$ admits a
subsequence converging in the $W^{1,2}$ norm. -/
theorem exists_tendsto_subseq_of_norm_le_sobolevW12 {u : ℕ → SobolevW12 G w μ hw hμ} {M : ℝ}
    (hM : ∀ j, ‖u j‖ ≤ M) :
    ∃ v : SobolevW12 G w μ hw hμ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds v) :=
  exists_tendsto_subseq_of_isBounded_sobolevW12
    (isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩)

/-- Convergence in `SobolevW12 G w μ hw hμ` along a filter implies pointwise convergence at every
vertex $x \in V$. -/
theorem tendsto_apply_of_tendsto_sobolevW12 {ι : Type*} {l : Filter ι}
    {u : ι → SobolevW12 G w μ hw hμ} {v : SobolevW12 G w μ hw hμ}
    (hu : Filter.Tendsto u l (nhds v)) (x : V) :
    Filter.Tendsto (fun j ↦ u j x) l (nhds (v x)) := by
  simpa only [Function.comp_def, sobolevW12EvalCLM_apply] using
    ((sobolevW12EvalCLM x).continuous.tendsto v).comp hu

end SobolevPrecompactness

/-! ### Discrete Maximum Principle and Shifted Laplacian -/

section MaximumPrinciple

variable {V : Type*} [Fintype V]

/-- Variable-potential discrete maximum principle: if $q(x) > 0$ and $(\Delta u)(x) - q(x) u(x) \ge
0$ at every vertex $x \in V$ of a finite weighted graph, then $u(x) \le 0$ for all $x \in V$. -/
theorem nonpos_of_measureLaplacian_sub_pos_fn_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {q : V → ℝ} (hq : ∀ x, 0 < q x)
    {u : V → ℝ} (hu : ∀ x : V, 0 ≤ measureLaplacian G w μ u x - q x * u x) :
    ∀ x : V, u x ≤ 0 := by
  intro x
  obtain ⟨x₀, _, hmax⟩ := Finset.exists_max_image Finset.univ u ⟨x, Finset.mem_univ x⟩
  have hlap : measureLaplacian G w μ u x₀ ≤ 0 :=
    measureLaplacian_nonpos_of_forall_le G (fun a b ↦ hw.nonneg b a) (hμ x₀)
      (fun y ↦ hmax y (Finset.mem_univ y))
  have hqu : q x₀ * u x₀ ≤ 0 := by linarith [hu x₀]
  have hx₀ : u x₀ ≤ 0 := nonpos_of_mul_nonpos_right hqu (hq x₀)
  exact (hmax x (Finset.mem_univ x)).trans hx₀

/-- Constant-potential discrete maximum principle: for $K > 0$, if $(\Delta - K) u(x) \ge 0$ for all
$x \in V$ on a finite weighted graph, then $u(x) \le 0$ for all $x \in V$. -/
theorem nonpos_of_measureLaplacian_sub_mul_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {K : ℝ} (hK : 0 < K)
    {u : V → ℝ} (hu : ∀ x : V, 0 ≤ measureLaplacian G w μ u x - K * u x) :
    ∀ x : V, u x ≤ 0 :=
  nonpos_of_measureLaplacian_sub_pos_fn_nonneg hw hμ (fun _ ↦ hK) hu

/-- Variable-potential discrete minimum principle: if $q(x) > 0$ and $(\Delta u)(x) - q(x) u(x) \le
0$ for all $x \in V$, then $u(x) \ge 0$ for all $x \in V$. -/
theorem nonneg_of_measureLaplacian_sub_pos_fn_nonpos {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {q : V → ℝ} (hq : ∀ x, 0 < q x)
    {u : V → ℝ} (hu : ∀ x : V, measureLaplacian G w μ u x - q x * u x ≤ 0) :
    ∀ x : V, 0 ≤ u x := by
  have hneg : ∀ x : V, (-u) x ≤ 0 := by
    refine nonpos_of_measureLaplacian_sub_pos_fn_nonneg hw hμ hq fun x ↦ ?_
    have hlap := congrFun (measureLaplacian_neg G w μ u) x
    simp only [Pi.neg_apply] at hlap ⊢
    linarith [hu x]
  exact fun x ↦ neg_nonpos.mp (hneg x)

/-- Constant-potential discrete minimum principle: for $K > 0$, if $(\Delta - K) u(x) \le 0$ for all
$x \in V$, then $u(x) \ge 0$ for all $x \in V$. -/
theorem nonneg_of_measureLaplacian_sub_mul_nonpos {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {K : ℝ} (hK : 0 < K)
    {u : V → ℝ} (hu : ∀ x : V, measureLaplacian G w μ u x - K * u x ≤ 0) :
    ∀ x : V, 0 ≤ u x :=
  nonneg_of_measureLaplacian_sub_pos_fn_nonpos hw hμ (fun _ ↦ hK) hu

/-- Trivial kernel of $\Delta - q$ for a strictly positive potential $q : V \to \mathbb{R}$: if
$(\Delta u)(x) - q(x) u(x) = 0$ for all $x \in V$, then $u = 0$. -/
theorem eq_zero_of_measureLaplacian_sub_pos_fn_eq_zero {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {q : V → ℝ} (hq : ∀ x, 0 < q x)
    {u : V → ℝ} (hu : ∀ x : V, measureLaplacian G w μ u x - q x * u x = 0) :
    u = 0 := by
  ext x
  exact le_antisymm
    (nonpos_of_measureLaplacian_sub_pos_fn_nonneg hw hμ hq (fun y ↦ (hu y).ge) x)
    (nonneg_of_measureLaplacian_sub_pos_fn_nonpos hw hμ hq (fun y ↦ (hu y).le) x)

/-- Trivial kernel of the shifted Laplacian $\Delta - K$ for $K > 0$: if $(\Delta - K) u(x) = 0$ for
all $x \in V$, then $u = 0$. -/
theorem eq_zero_of_measureLaplacian_sub_mul_eq_zero {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {K : ℝ} (hK : 0 < K)
    {u : V → ℝ} (hu : ∀ x : V, measureLaplacian G w μ u x - K * u x = 0) :
    u = 0 :=
  eq_zero_of_measureLaplacian_sub_pos_fn_eq_zero hw hμ (fun _ ↦ hK) hu

/-- The shifted $\mu$-weighted Laplacian $\Delta - K$ as a real-linear endomorphism of $V \to
\mathbb{R}$. -/
noncomputable def shiftedLaplacianLinearMap (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)
    (K : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u x := measureLaplacian G w μ u x - K * u x
  map_add' u v := by
    ext x
    have h := congrFun (measureLaplacian_add G w μ u v) x
    simp only [Pi.add_apply] at h ⊢
    linarith
  map_smul' c u := by
    ext x
    have h := congrFun (measureLaplacian_smul G w μ c u) x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h ⊢
    linarith

lemma shiftedLaplacianLinearMap_def (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (K : ℝ)
    (u : V → ℝ) (x : V) :
    shiftedLaplacianLinearMap G w μ K u x = measureLaplacian G w μ u x - K * u x := rfl

@[simp, grind =] lemma shiftedLaplacianLinearMap_apply (G : SimpleGraph V) (w : V → V → ℝ)
    (μ : V → ℝ) (K : ℝ) (u : V → ℝ) (x : V) :
    shiftedLaplacianLinearMap G w μ K u x = measureLaplacian G w μ u x - K * u x := rfl

/-- For $K > 0$, the shifted Laplacian $\Delta - K : (V \to \mathbb{R}) \to (V \to \mathbb{R})$ is a
linear equivalence on a finite weighted graph. -/
noncomputable def shiftedLaplacianLinearEquiv (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {K : ℝ} (hK : 0 < K) :
    (V → ℝ) ≃ₗ[ℝ] (V → ℝ) :=
  have hinj : Function.Injective (shiftedLaplacianLinearMap G w μ K) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    exact eq_zero_of_measureLaplacian_sub_mul_eq_zero hw hμ hK fun x ↦ by
      simpa only [shiftedLaplacianLinearMap_apply, Pi.zero_apply] using congrFun hu x
  LinearEquiv.ofBijective (shiftedLaplacianLinearMap G w μ K)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma shiftedLaplacianLinearEquiv_def (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {K : ℝ} (hK : 0 < K) (u : V → ℝ) (x : V) :
    shiftedLaplacianLinearEquiv G hw hμ hK u x = measureLaplacian G w μ u x - K * u x := rfl

@[simp, grind =] lemma shiftedLaplacianLinearEquiv_apply (G : SimpleGraph V) {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {K : ℝ} (hK : 0 < K)
    (u : V → ℝ) (x : V) :
    shiftedLaplacianLinearEquiv G hw hμ hK u x = measureLaplacian G w μ u x - K * u x := rfl

/-- Applying $\Delta - K$ to `(shiftedLaplacianLinearEquiv G hw hμ hK).symm f` recovers $f$
pointwise at every vertex $x \in V$. -/
@[simp, grind =] theorem measureLaplacian_sub_mul_shiftedLaplacianLinearEquiv_symm
    (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    {K : ℝ} (hK : 0 < K) (f : V → ℝ) (x : V) :
    measureLaplacian G w μ ((shiftedLaplacianLinearEquiv G hw hμ hK).symm f) x -
      K * (shiftedLaplacianLinearEquiv G hw hμ hK).symm f x = f x := by
  simpa only [shiftedLaplacianLinearEquiv_apply] using
    congrFun ((shiftedLaplacianLinearEquiv G hw hμ hK).apply_symm_apply f) x

end MaximumPrinciple

/-! ### Uniform Poincaré Inequality on Zero-Mean Functions -/

section PoincareInequality

variable {V : Type*} [Fintype V]

/-- Uniform Poincaré inequality on a connected finite weighted graph: there exists a constant
$C > 0$ such that $\int_V u^2 \, d\mu \le C \int_V |\nabla u|^2 \, d\mu$ for every $u : V \to
\mathbb{R}$ satisfying $\int_V u \, d\mu = 0$. -/
theorem exists_poincare_const {G : SimpleGraph V} (hG : G.Connected) {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) :
    ∃ C > 0, ∀ u : V → ℝ, measureIntegral μ u = 0 →
      measureIntegral μ (fun x ↦ (u x) ^ 2) ≤
        C * measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2) := by
  let H₀ : Submodule ℝ (MeasureL2 μ hμ) :=
    { carrier := {u | measureIntegral μ u = 0}
      zero_mem' := measureIntegral_zero μ
      add_mem' {u v} hu hv := by
        change measureIntegral μ ((u : V → ℝ) + (v : V → ℝ)) = 0
        rw [measureIntegral_add, hu, hv, add_zero]
      smul_mem' c {u} hu := by
        change measureIntegral μ (c • (u : V → ℝ)) = 0
        rw [measureIntegral_smul, hu, mul_zero] }
  by_cases htriv : ∀ u : H₀, u = 0
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    have hu0 : (⟨⟨u⟩, hu⟩ : H₀) = 0 := htriv ⟨⟨u⟩, hu⟩
    have hfun : u = 0 := by
      ext x
      exact congrArg (fun v : H₀ ↦ (v.1 : MeasureL2 μ hμ) x) hu0
    subst hfun
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_mul]
    rw [show (fun _ : V ↦ (0 : ℝ)) = 0 from rfl, measureIntegral_zero]
    exact measureIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦ sq_nonneg _
  · push Not at htriv
    obtain ⟨w₀, hw₀⟩ := htriv
    have hproper : ProperSpace H₀ := FiniteDimensional.proper_real H₀
    let S : Set H₀ := Metric.sphere 0 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨‖w₀‖⁻¹ • w₀, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
    let L : MeasureL2 μ hμ →ₗ[ℝ] SobolevW12 G w μ hw hμ :=
      (sobolevW12LinearEquivFun G w μ hw hμ).symm.toLinearMap.comp
        (measureL2LinearEquivFun μ hμ).toLinearMap
    let E : H₀ → ℝ := fun u ↦ measureIntegral μ (fun x ↦ (gradLength G w μ u.1 x) ^ 2)
    have hE_eq : ∀ u : H₀, E u = ‖L u.1‖ ^ 2 - ‖u.1‖ ^ 2 := fun u ↦ by
      have hcoe : ((L u.1 : SobolevW12 G w μ hw hμ) : V → ℝ) = (u.1 : V → ℝ) := rfl
      have hnorm := sobolevW12_norm_sq_eq (L u.1)
      rw [hcoe] at hnorm
      have hadd : measureIntegral μ (fun x ↦ (gradLength G w μ u.1 x) ^ 2 + (u.1 x) ^ 2) =
          E u + ‖u.1‖ ^ 2 := by
        rw [measureL2_norm_sq_eq u.1]
        exact measureIntegral_add μ (fun x ↦ (gradLength G w μ u.1 x) ^ 2) (fun x ↦ (u.1 x) ^ 2)
      linarith
    have hE_cont : Continuous E := by
      rw [funext hE_eq]
      exact ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).norm.pow 2).sub
        (continuous_subtype_val.norm.pow 2)
    obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
      (isCompact_sphere (0 : H₀) 1).exists_isMinOn hS_nonempty hE_cont.continuousOn
    have hv₀_pos : 0 < E v₀ := by
      have hnonneg : 0 ≤ E v₀ :=
        measureIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦ sq_nonneg _
      refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
      obtain ⟨c, hc⟩ :=
        (measureIntegral_gradLength_sq_eq_zero_iff_exists_const hG hw hμ v₀.1).mp h0.symm
      have hv₀_int : measureIntegral μ v₀.1 = 0 := v₀.2
      rw [funext hc, measureIntegral_const] at hv₀_int
      have hne : Nonempty V := hG.nonempty
      have hc0 : c = 0 := (mul_eq_zero.mp hv₀_int).resolve_right (measureVol_pos hμ).ne'
      have hv₀_zero : v₀ = 0 := by
        ext x
        rw [hc x, hc0]
        rfl
      rw [hv₀_zero] at hv₀S
      simp only [Metric.mem_sphere, dist_self, zero_ne_one] at hv₀S
    refine ⟨(E v₀)⁻¹, inv_pos.mpr hv₀_pos, fun u hu ↦ ?_⟩
    let u₀ : H₀ := ⟨⟨u⟩, hu⟩
    by_cases hu₀ : u₀ = 0
    · have hfun : u = 0 := by
        ext x
        exact congrArg (fun v : H₀ ↦ (v.1 : MeasureL2 μ hμ) x) hu₀
      subst hfun
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [show (fun _ : V ↦ (0 : ℝ)) = 0 from rfl, measureIntegral_zero]
      exact mul_nonneg (inv_nonneg.mpr hv₀_pos.le)
        (measureIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦ sq_nonneg _)
    · have hr_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
      have hu₁S : ‖u₀‖⁻¹ • u₀ ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_norm, inv_mul_cancel₀ hr_pos.ne']
      have hmin : E v₀ ≤ E (‖u₀‖⁻¹ • u₀) := hv₀_min hu₁S
      have hscale : E (‖u₀‖⁻¹ • u₀) = (‖u₀‖ ^ 2)⁻¹ * E u₀ := by
        have hcoe : (((‖u₀‖⁻¹ • u₀).1 : MeasureL2 μ hμ) : V → ℝ) = ‖u₀‖⁻¹ • u := rfl
        change measureIntegral μ
            (fun x ↦ (gradLength G w μ (((‖u₀‖⁻¹ • u₀).1 : MeasureL2 μ hμ)) x) ^ 2) =
          (‖u₀‖ ^ 2)⁻¹ * measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2)
        rw [hcoe, measureIntegral_gradLength_sq_eq_gradForm_self hw hμ,
          measureIntegral_gradLength_sq_eq_gradForm_self hw hμ,
          gradForm_smul_left, gradForm_smul_right, measureIntegral_smul, measureIntegral_smul]
        ring
      rw [hscale] at hmin
      have hmul : ‖u₀‖ ^ 2 * E v₀ ≤ E u₀ := by
        have h1 := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖u₀‖)
        rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_mul] at h1
      have hdiv : ‖u₀‖ ^ 2 ≤ (E v₀)⁻¹ * E u₀ := by
        have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hv₀_pos.le)
        have h3 : (E v₀)⁻¹ * (‖u₀‖ ^ 2 * E v₀) = ‖u₀‖ ^ 2 := by
          calc (E v₀)⁻¹ * (‖u₀‖ ^ 2 * E v₀) = ‖u₀‖ ^ 2 * ((E v₀)⁻¹ * E v₀) := by ring
            _ = ‖u₀‖ ^ 2 := by rw [inv_mul_cancel₀ hv₀_pos.ne', mul_one]
        rwa [h3] at h2
      have hnorm_u₀ : ‖u₀‖ ^ 2 = measureIntegral μ (fun x ↦ (u x) ^ 2) :=
        measureL2_norm_sq_eq u₀.1
      rwa [hnorm_u₀] at hdiv

end PoincareInequality

/-! ### Solvability and Uniqueness for the Discrete Poisson Equation -/

section PoissonEquation

variable {V : Type*} [Fintype V]

/-- On a connected finite weighted graph, any two solutions $u_1, u_2$ to $-\Delta u = f$ differ by
a constant. -/
theorem exists_const_sub_of_neg_measureLaplacian_eq {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {u₁ u₂ f : V → ℝ}
    (hu₁ : ∀ x : V, -measureLaplacian G w μ u₁ x = f x)
    (hu₂ : ∀ x : V, -measureLaplacian G w μ u₂ x = f x) :
    ∃ c : ℝ, ∀ x : V, u₁ x - u₂ x = c := by
  refine (measureLaplacian_eq_zero_iff_exists_const hG hw hμ (u₁ - u₂)).mp ?_
  ext x
  have hsub := congrFun (measureLaplacian_sub G w μ u₁ u₂) x
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
  linarith [hu₁ x, hu₂ x]

/-- On a connected finite weighted graph, $-\Delta u_1 = -\Delta u_2$ pointwise if and only if
$u_1 - u_2$ is constant. -/
theorem neg_measureLaplacian_eq_iff_exists_const_sub {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₁ u₂ : V → ℝ) :
    (∀ x : V, -measureLaplacian G w μ u₁ x = -measureLaplacian G w μ u₂ x) ↔
      ∃ c : ℝ, ∀ x : V, u₁ x - u₂ x = c := by
  refine ⟨fun h ↦ exists_const_sub_of_neg_measureLaplacian_eq hG hw hμ h (fun _ ↦ rfl), ?_⟩
  rintro ⟨c, hc⟩ x
  have hu₁ : u₁ = fun y ↦ u₂ y + c := funext fun y ↦ by linarith [hc y]
  rw [hu₁, measureLaplacian_add_const]

/-- On a connected finite weighted graph, any two solutions $u_1, u_2$ to $\Delta u = g$ differ by a
constant. -/
theorem exists_const_sub_of_measureLaplacian_eq {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {u₁ u₂ g : V → ℝ}
    (hu₁ : ∀ x : V, measureLaplacian G w μ u₁ x = g x)
    (hu₂ : ∀ x : V, measureLaplacian G w μ u₂ x = g x) :
    ∃ c : ℝ, ∀ x : V, u₁ x - u₂ x = c :=
  exists_const_sub_of_neg_measureLaplacian_eq hG hw hμ (f := -g)
    (fun x ↦ by simp [hu₁ x]) (fun x ↦ by simp [hu₂ x])

/-- On a connected finite weighted graph, $\Delta u_1 = \Delta u_2$ pointwise if and only if
$u_1 - u_2$ is constant. -/
theorem measureLaplacian_eq_iff_exists_const_sub {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₁ u₂ : V → ℝ) :
    (∀ x : V, measureLaplacian G w μ u₁ x = measureLaplacian G w μ u₂ x) ↔
      ∃ c : ℝ, ∀ x : V, u₁ x - u₂ x = c := by
  simpa only [neg_inj] using neg_measureLaplacian_eq_iff_exists_const_sub hG hw hμ u₁ u₂

/-- On a connected finite weighted graph, for every zero-mean right-hand side $f : V \to \mathbb{R}$
with $\int_V f \, d\mu = 0$, there exists a unique zero-mean solution $u : V \to \mathbb{R}$ to
$-\Delta u = f$. -/
theorem existsUnique_zero_mean_neg_measureLaplacian_eq {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {f : V → ℝ}
    (hf : measureIntegral μ f = 0) :
    ∃! u : V → ℝ, measureIntegral μ u = 0 ∧ ∀ x : V, -measureLaplacian G w μ u x = f x := by
  let Z : Submodule ℝ (V → ℝ) :=
    { carrier := {u | measureIntegral μ u = 0}
      zero_mem' := measureIntegral_zero μ
      add_mem' {u v} hu hv := by
        change measureIntegral μ (u + v) = 0
        rw [measureIntegral_add, hu, hv, add_zero]
      smul_mem' c {u} hu := by
        change measureIntegral μ (c • u) = 0
        rw [measureIntegral_smul, hu, mul_zero] }
  let T : Z →ₗ[ℝ] Z :=
    { toFun u := ⟨-measureLaplacian G w μ u.1, by
        change measureIntegral μ (-measureLaplacian G w μ u.1) = 0
        rw [measureIntegral_neg, measureIntegral_measureLaplacian_eq_zero hw hμ, neg_zero]⟩
      map_add' u v := by
        ext x
        have h := congrFun (measureLaplacian_add G w μ u.1 v.1) x
        simp only [Submodule.coe_add, Pi.neg_apply, Pi.add_apply] at h ⊢
        linarith
      map_smul' c u := by
        ext x
        have h := congrFun (measureLaplacian_smul G w μ c u.1) x
        simp only [SetLike.val_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] at h ⊢
        linarith }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hlap0 : measureLaplacian G w μ u.1 = 0 := by
      ext x
      have hx := congrFun (congrArg Subtype.val hu) x
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Submodule.coe_zero,
        Pi.zero_apply, neg_eq_zero] at hx
      exact hx
    obtain ⟨c, hc⟩ := (measureLaplacian_eq_zero_iff_exists_const hG hw hμ u.1).mp hlap0
    have hint : measureIntegral μ u.1 = 0 := u.2
    rw [funext hc, measureIntegral_const] at hint
    have hne : Nonempty V := hG.nonempty
    have hc0 : c = 0 := (mul_eq_zero.mp hint).resolve_right (measureVol_pos hμ).ne'
    ext x
    rw [hc x, hc0, Submodule.coe_zero, Pi.zero_apply]
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨u₀, hu₀⟩ := hsurj ⟨f, hf⟩
  refine ⟨u₀.1, ⟨u₀.2, fun x ↦ congrFun (congrArg Subtype.val hu₀) x⟩, ?_⟩
  rintro u ⟨hu_int, hu_eq⟩
  have hTu : T ⟨u, hu_int⟩ = ⟨f, hf⟩ := by
    ext x
    exact hu_eq x
  exact congrArg Subtype.val (hinj (hTu.trans hu₀.symm))

/-- On a connected finite weighted graph, $-\Delta u = f$ admits a solution $u : V \to \mathbb{R}$
if and only if $\int_V f \, d\mu = 0$. -/
theorem exists_neg_measureLaplacian_eq_iff {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (f : V → ℝ) :
    (∃ u : V → ℝ, ∀ x : V, -measureLaplacian G w μ u x = f x) ↔ measureIntegral μ f = 0 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨u, hu⟩
    rw [← funext hu, ← Pi.neg_def, measureIntegral_neg,
      measureIntegral_measureLaplacian_eq_zero hw hμ, neg_zero]
  · obtain ⟨u, ⟨_, hu⟩, _⟩ := existsUnique_zero_mean_neg_measureLaplacian_eq hG hw hμ hf
    exact ⟨u, hu⟩

/-- On a connected finite weighted graph, $\Delta u = g$ admits a solution $u : V \to \mathbb{R}$ if
and only if $\int_V g \, d\mu = 0$. -/
theorem exists_measureLaplacian_eq_iff {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (g : V → ℝ) :
    (∃ u : V → ℝ, ∀ x : V, measureLaplacian G w μ u x = g x) ↔ measureIntegral μ g = 0 := by
  rw [← neg_eq_zero, ← measureIntegral_neg, ← exists_neg_measureLaplacian_eq_iff hG hw hμ (-g)]
  simp only [Pi.neg_apply, neg_inj]

/-- On a connected finite weighted graph, for every zero-mean right-hand side $g : V \to \mathbb{R}$
with $\int_V g \, d\mu = 0$, there exists a unique zero-mean solution $u : V \to \mathbb{R}$ to
$\Delta u = g$. -/
theorem existsUnique_zero_mean_measureLaplacian_eq {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {g : V → ℝ}
    (hg : measureIntegral μ g = 0) :
    ∃! u : V → ℝ, measureIntegral μ u = 0 ∧ ∀ x : V, measureLaplacian G w μ u x = g x := by
  have hneg : measureIntegral μ (-g) = 0 := by rw [measureIntegral_neg, hg, neg_zero]
  obtain ⟨u, ⟨hu_int, hu_eq⟩, hu_uniq⟩ :=
    existsUnique_zero_mean_neg_measureLaplacian_eq hG hw hμ hneg
  refine ⟨u, ⟨hu_int, fun x ↦ neg_inj.mp (hu_eq x)⟩, ?_⟩
  rintro v ⟨hv_int, hv_eq⟩
  exact hu_uniq v ⟨hv_int, fun x ↦ neg_inj.mpr (hv_eq x)⟩

/-- Existence of a Poisson background function $u_0 : V \to \mathbb{R}$ solving
$\Delta u_0 = -4\pi \left(\sum_{s=1}^k n_s\right) f + 4\pi \sum_{s=1}^k n_s \delta_{z_s}$ whenever
$G$ is a connected finite weighted graph and $\int_V f \, d\mu = 1$. -/
theorem exists_poissonBackground {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {f : V → ℝ}
    (hf : measureIntegral μ f = 1) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) :
    ∃ u₀ : V → ℝ, ∀ x : V, measureLaplacian G w μ u₀ x =
      -4 * Real.pi * (∑ s : Fin k, (n s : ℝ)) * f x + vortexSource μ z n x := by
  refine (exists_measureLaplacian_eq_iff hG hw hμ _).mpr ?_
  have hsplit :
      (fun x ↦ -4 * Real.pi * (∑ s : Fin k, (n s : ℝ)) * f x + vortexSource μ z n x) =
        (fun x ↦ (-4 * Real.pi * ∑ s : Fin k, (n s : ℝ)) * f x) + vortexSource μ z n := rfl
  rw [hsplit, measureIntegral_add, measureIntegral_const_mul, hf,
    measureIntegral_vortexSource hμ z n]
  ring

end PoissonEquation

end Papers.arxiv_2202_05039

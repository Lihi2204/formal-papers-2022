module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.MonotonicityConvergenceIBV
public import Papers.arxiv_2208_06637.ExampleGraph
public import Papers.arxiv_2208_06637.StrongMaximumPrinciples

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Logistic Parabolic and Elliptic Initial-Boundary Value Applications (`arxiv-2208.06637`)

Applications of the monotone iterative method, strong maximum principles, and long-time
convergence theory to discrete logistic reaction-diffusion models
$u_t - \Delta_\Omega u = u(a - b u)$ on finite connected weighted graphs $G = (V, E)$ with
subgraph domains $\Omega \subseteq V$ under homogeneous Dirichlet or Neumann boundary conditions,
together with the concrete five-vertex example dynamics, formalized under standard Lean axioms.

## Main declarations

- **Dirichlet logistic problem**:
  `dirichlet_logistic_global_exists_unique`,
  `dirichlet_logistic_elliptic_le_div`,
  `dirichlet_logistic_elliptic_unique_pos`,
  `dirichlet_logistic_elliptic_exists_unique_pos`,
  `dirichlet_logistic_elliptic_no_pos_of_le`,
  `dirichlet_logistic_tendsto_pos`,
  `dirichlet_logistic_tendsto_zero`,
  `dirichlet_logistic_dichotomy`.
- **Neumann logistic problem**:
  `neumann_logistic_global_convergence`.
- **Concrete five-vertex example dynamics**:
  `example_dirichlet_logistic_extinction`,
  `example_dirichlet_logistic_establishment`.

## Source correspondence

Section 5.2.1 (Theorem `\label{51}` at L1669–1770 and the unlabelled Neumann logistic theorem at
L1780–1803) and the dynamical conclusions of Example `\label{61}` (L1980–2031) of
`sx1f.tex`.

## Formalization Notes

In Theorem `\label{51}` (`sx1f.tex`, L1669–1679), the existence of a unique positive equilibrium
$u_s$ of `\eqref{2p}` is stated unconditionally before splitting on $a > \lambda_1$ versus
$a \le \lambda_1$. In fact, as proved in `dirichlet_logistic_elliptic_no_pos_of_le`, no positive
equilibrium exists when $a \le \lambda_1$; the dichotomy `dirichlet_logistic_dichotomy` places the
existence of the unique positive equilibrium $u_s$ under the sharp threshold $a > \lambda_1$.
-/

public section

namespace Papers.arxiv_2208_06637

open SimpleGraph

/-! ### Private Helpers for Logistic Nonlinearity, Comparison, Positivity, and Shifts -/

section Helpers

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

private lemma logistic_lipschitz {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (σ ω_hi : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r₁ ∈ Set.Icc σ ω_hi, ∀ r₂ ∈ Set.Icc σ ω_hi,
      |r₁ * (a - b * r₁) - r₂ * (a - b * r₂)| ≤ M * |r₁ - r₂| := by
  refine ⟨a + 2 * b * (|σ| + |ω_hi|) + 1, by positivity, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  have hr₁_abs : |r₁| ≤ |σ| + |ω_hi| := abs_le.mpr
    ⟨by linarith [hr₁.1, neg_abs_le σ, abs_nonneg ω_hi],
      by linarith [hr₁.2, le_abs_self ω_hi, abs_nonneg σ]⟩
  have hr₂_abs : |r₂| ≤ |σ| + |ω_hi| := abs_le.mpr
    ⟨by linarith [hr₂.1, neg_abs_le σ, abs_nonneg ω_hi],
      by linarith [hr₂.2, le_abs_self ω_hi, abs_nonneg σ]⟩
  have hfac : r₁ * (a - b * r₁) - r₂ * (a - b * r₂) = (a - b * (r₁ + r₂)) * (r₁ - r₂) := by ring
  have hcoeff : |a - b * (r₁ + r₂)| ≤ a + 2 * b * (|σ| + |ω_hi|) + 1 := by
    have h1 : |a - b * (r₁ + r₂)| ≤ |a| + |b * (r₁ + r₂)| := abs_sub _ _
    have h2 : |b * (r₁ + r₂)| = b * |r₁ + r₂| := by rw [abs_mul, abs_of_pos hb]
    have h3 : |r₁ + r₂| ≤ |r₁| + |r₂| := abs_add_le r₁ r₂
    rw [abs_of_pos ha] at h1
    nlinarith
  rw [hfac, abs_mul]
  exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

private lemma continuous_logistic (a b : ℝ) : Continuous (fun r : ℝ ↦ r * (a - b * r)) :=
  continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id))

private lemma continuous_logistic_snd (a b : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ p.2 * (a - b * p.2)) :=
  (continuous_logistic a b).comp continuous_snd

private lemma logistic_ibv_global_le_of_init_le
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ψ₁ ψ₂ : V → ℝ}
    {u u' v v' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) ψ₁ u u')
    (hv : IsGlobalParabolicIBVSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) ψ₂ v v')
    (hle : ∀ x ∈ Ω, ψ₁ x ≤ ψ₂ x) :
    ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u x t ≤ v x t := by
  intro x hx t ht
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have huT := hu.toFinite T
  have hvT := hv.toFinite T
  obtain ⟨σ, ω_hi, hv_bnd, hu_bnd⟩ :=
    exists_parabolic_bounds hvT.1.isParabolicC0 huT.1.isParabolicC0
  obtain ⟨M, hM, hMlip⟩ := logistic_lipschitz ha hb σ ω_hi
  have hu_low : IsParabolicIBVLowerSol G Ω ω μ bc T (fun _ _ r ↦ r * (a - b * r))
      (fun _ _ ↦ 0) ψ₂ u u' :=
    ⟨huT.1, huT.2.1, fun y hy τ hτ ↦ (huT.2.2.1 y hy τ hτ).le,
      fun z hz τ hτ ↦ (huT.2.2.2.1 z hz τ hτ).le,
      fun y hy ↦ (huT.2.2.2.2 y hy).le.trans (hle y hy)⟩
  exact (parabolic_ibv_ordering hG hΩ hT hvT.isUpperSol hu_low hv_bnd hu_bnd
    ⟨M, hM, fun _ _ _ _ r₁ hr₁ r₂ hr₂ ↦ hMlip r₁ hr₁ r₂ hr₂⟩).1 x hx t ⟨ht, le_max_left t 1⟩

private lemma logistic_ibv_global_unique
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u₀ : V → ℝ}
    {u u' v v' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) u₀ u u')
    (hv : IsGlobalParabolicIBVSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) u₀
      v v') :
    ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → v x t = u x t := fun x hx t ht ↦
  le_antisymm
    (logistic_ibv_global_le_of_init_le hG hΩ ha hb hv hu (fun _ _ ↦ le_rfl) x hx t ht)
    (logistic_ibv_global_le_of_init_le hG hΩ ha hb hu hv (fun _ _ ↦ le_rfl) x hx t ht)

private lemma logistic_ibv_global_exists_bounded
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u₀ : V → ℝ}
    (hu0_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicIBVSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) u₀ u u' ∧
      ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧ u x t ≤ max (a / b) (Ω.sup' hΩ.nonempty u₀) := by
  let M : ℝ := max (a / b) (Ω.sup' hΩ.nonempty u₀)
  have hM_ge_div : a / b ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos ha hb) hM_ge_div
  have hM_mul : a ≤ b * M := (div_le_iff₀' hb).mp hM_ge_div
  have hup : IsGlobalParabolicIBVUpperSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r))
      (fun _ _ ↦ 0) u₀ (fun _ _ ↦ M) 0 := by
    refine ⟨isParabolicC1_const (fun _ ↦ M), isParabolicC0_const (fun _ ↦ M),
      fun x _ _ _ ↦ ?_, fun z _ _ _ ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Pi.zero_apply, laplacianOmega_const, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hM_pos.le (sub_nonpos.mpr hM_mul)
    · cases bc
      · simpa using hM_pos.le
      · simp
    · exact (Finset.le_sup' u₀ hx).trans (le_max_right _ _)
  have hlow : IsGlobalParabolicIBVLowerSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r))
      (fun _ _ ↦ 0) u₀ 0 0 := by
    refine ⟨isParabolicC1_zero, isParabolicC0_zero, fun x _ _ _ ↦ ?_, fun z _ _ _ ↦ ?_,
      fun x hx ↦ hu0_nn x hx⟩
    · simp only [Pi.zero_apply, zero_mul]
      change 0 - laplacianOmega G Ω ω μ 0 x ≤ 0
      simp
    · change boundaryOp bc Ω ω μ 0 z ≤ 0
      simp
  obtain ⟨L, hL, hLlip⟩ := logistic_lipschitz ha hb 0 M
  obtain ⟨u, u', hsol, hbnd, _⟩ := parabolic_ibv_global_exists_unique_of_bounds hG hΩ hup hlow
    isParabolicC0_zero (η_low := 0) (η_up := M)
    (fun _ _ _ _ ↦ ⟨hM_pos.le, le_rfl⟩)
    (fun _ _ _ _ ↦ ⟨le_rfl, hM_pos.le⟩)
    (fun _ _ ↦ (continuous_logistic_snd a b).continuousOn)
    (fun _ _ ↦ ⟨L, hL, fun _ _ _ _ r₁ hr₁ r₂ hr₂ ↦ hLlip r₁ hr₁ r₂ hr₂⟩)
  exact ⟨u, u', hsol, hbnd⟩

private lemma logistic_ibv_strong_pos
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {bc : BoundaryCondition} {a b : ℝ} {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ bc (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) u₀ u u')
    (hu0_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) (hu0_pos : ∃ x ∈ Ω, 0 < u₀ x) :
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → 0 < u x t) ∧
      (bc = .neumann → ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 < t → 0 < u x t) := by
  have hT_pos : ∀ {T : ℝ}, 0 < T →
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t) ∧
        (bc = .neumann → ∀ x ∈ subgraphClosure G Ω, ∀ t ∈ Set.Ioc 0 T, 0 < u x t) := by
    intro T hT
    have huT := hu.toFinite T
    obtain ⟨σ, ω_hi, hubnd, _⟩ :=
      exists_parabolic_bounds huT.1.isParabolicC0 huT.1.isParabolicC0
    refine parabolic_ibv_strong_max_principle hG hΩ hT (bc := bc)
      (k := fun x t ↦ b * u x t - a)
      (huT.1.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self) huT.2.1
      (fun x hx t ht ↦ by linarith [huT.2.2.1 x hx t ht])
      (fun z hz t ht ↦ (huT.2.2.2.1 z hz t ht).ge)
      (fun x hx ↦ by rw [huT.2.2.2.2 x hx]; exact hu0_nn x hx)
      (by
        obtain ⟨x₀, hx₀, hpos⟩ := hu0_pos
        exact ⟨x₀, hx₀, by rw [huT.2.2.2.2 x₀ hx₀]; exact hpos⟩)
      ⟨|b| * (|σ| + |ω_hi|) + |a|, fun x hx t ht ↦ ?_⟩
    have hmem := hubnd x hx t (Set.Ioc_subset_Icc_self ht)
    have hu_abs : |u x t| ≤ |σ| + |ω_hi| := abs_le.mpr
      ⟨by linarith [hmem.1, neg_abs_le σ, abs_nonneg ω_hi],
        by linarith [hmem.2, le_abs_self ω_hi, abs_nonneg σ]⟩
    calc |b * u x t - a| ≤ |b * u x t| + |a| := abs_sub _ _
      _ = |b| * |u x t| + |a| := by rw [abs_mul]
      _ ≤ |b| * (|σ| + |ω_hi|) + |a| :=
        add_le_add (mul_le_mul_of_nonneg_left hu_abs (abs_nonneg b)) le_rfl
  exact ⟨fun x hx t ht ↦ (hT_pos ht).1 x hx t ⟨ht, le_rfl⟩,
    fun hbc x hx t ht ↦ (hT_pos ht).2 hbc x hx t ⟨ht, le_rfl⟩⟩

private lemma globalParabolicIBVSol_shift {bc : BoundaryCondition} {f : V → ℝ → ℝ} {g : V → ℝ}
    {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) u₀ u u')
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    IsGlobalParabolicIBVSol G Ω ω μ bc (fun x _ r ↦ f x r) (fun z _ ↦ g z) (fun x ↦ u x T₀)
      (fun x t ↦ u x (t + T₀)) (fun x t ↦ u' x (t + T₀)) := by
  have hmaps : Set.MapsTo (fun r : ℝ ↦ r + T₀) (Set.Ici 0) (Set.Ici 0) :=
    fun r hr ↦ add_nonneg hr hT₀
  refine ⟨⟨fun x hx t ht ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_,
    fun x hx t ht ↦ hu.2.2.1 x hx (t + T₀) (by linarith),
    fun z hz t ht ↦ hu.2.2.2.1 z hz (t + T₀) (by linarith),
    fun x _ ↦ by simp⟩
  · have hadd : HasDerivWithinAt (fun r : ℝ ↦ r + T₀) 1 (Set.Ici 0) t :=
      (hasDerivWithinAt_id t (Set.Ici 0)).add_const T₀
    have hd : HasDerivWithinAt (fun r : ℝ ↦ u x (r + T₀)) (u' x (t + T₀) * 1) (Set.Ici 0) t :=
      (hu.1.hasDerivWithinAt hx (hmaps ht)).comp t hadd hmaps
    rwa [mul_one] at hd
  · exact (hu.1.continuousOn_deriv hx).comp (continuousOn_id.add continuousOn_const) hmaps
  · exact (hu.2.1 x hx).comp (continuousOn_id.add continuousOn_const) hmaps

private lemma tendsto_of_shift_atTop {h : ℝ → ℝ} {L : ℝ} (T₀ : ℝ)
    (hh : Filter.Tendsto (fun t ↦ h (t + T₀)) Filter.atTop (nhds L)) :
    Filter.Tendsto h Filter.atTop (nhds L) :=
  (hh.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (-T₀) Filter.tendsto_id)).congr
    fun t ↦ by simp

private lemma tendsto_sup'_abs_sub_zero (hΩ : IsSubgraphDomain G Ω)
    {u : V → ℝ → ℝ} {S : V → ℝ}
    (htend : ∀ x ∈ subgraphClosure G Ω, Filter.Tendsto (u x) Filter.atTop (nhds (S x))) :
    Filter.Tendsto
      (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|))
      Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpt : ∀ x : V, x ∈ subgraphClosure G Ω →
      ∃ Tx : ℝ, ∀ t : ℝ, Tx ≤ t → |u x t - S x| < ε := fun x hx ↦ by
    obtain ⟨Tx, hTx⟩ := Metric.tendsto_atTop.mp (htend x hx) ε hε
    exact ⟨Tx, fun t ht ↦ by simpa [Real.dist_eq] using hTx t ht⟩
  let T_of : V → ℝ := fun x ↦ if hx : x ∈ subgraphClosure G Ω then (hpt x hx).choose else 0
  refine ⟨(subgraphClosure G Ω).sup' hΩ.closure_nonempty T_of, fun t ht ↦ ?_⟩
  have hnn : 0 ≤ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|) := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    exact (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |u x t - S x|) hx₀)
  have hlt : (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - S x|) < ε :=
    (Finset.sup'_lt_iff hΩ.closure_nonempty).mpr fun x hx ↦ by
      have hTx : (hpt x hx).choose ≤ t := by
        have hle := (Finset.le_sup' T_of hx).trans ht
        simpa only [T_of, hx, ↓reduceDIte] using hle
      exact (hpt x hx).choose_spec t hTx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hlt

private lemma dirichlet_logistic_eigenvec_subsol
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩ < a) :
    let φ₁ := dirichletEigenvec G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      IsEllipticBVPLowerSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 (δ • φ₁) ∧
      ∀ x ∈ subgraphClosure G Ω, (δ • φ₁) x ≤ a / b := by
  let i₀ : Fin Ω.card := ⟨0, hΩ.nonempty.card_pos⟩
  let lam₁ : ℝ := dirichletEigenvalue G Ω ω μ i₀
  let φ₁ : V → ℝ := dirichletEigenvec G Ω ω μ i₀
  have hφ_pos : ∀ x ∈ Ω, 0 < φ₁ x := fun _ hx ↦
    dirichletEigenvec_zero_pos hG hΩ hΩ.nonempty.card_pos hx
  let Mφ : ℝ := Ω.sup' hΩ.nonempty φ₁
  have hMφ_pos : 0 < Mφ := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    exact (hφ_pos x₀ hx₀).trans_le (Finset.le_sup' φ₁ hx₀)
  refine ⟨min ((a - lam₁) / (b * Mφ)) (a / (b * Mφ)),
    lt_min (div_pos (sub_pos.mpr hlam) (mul_pos hb hMφ_pos))
      (div_pos ha (mul_pos hb hMφ_pos)), fun δ hδ hδ_le ↦ ?_⟩
  have hδ₁ : δ * (b * Mφ) ≤ a - lam₁ :=
    (le_div_iff₀ (mul_pos hb hMφ_pos)).mp (hδ_le.trans (min_le_left _ _))
  have hδ₂ : δ * (b * Mφ) ≤ a :=
    (le_div_iff₀ (mul_pos hb hMφ_pos)).mp (hδ_le.trans (min_le_right _ _))
  refine ⟨⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hle_M : φ₁ x ≤ Mφ := Finset.le_sup' φ₁ hx
    have hmul_le : b * (δ * φ₁ x) ≤ a - lam₁ := by nlinarith [mul_pos hb hδ]
    have hpos_x : 0 < δ * φ₁ x := mul_pos hδ (hφ_pos x hx)
    rw [laplacianOmega_smul, ← mul_neg, laplacianOmega_dirichletEigenvec hG i₀ hx]
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith
  · simp only [boundaryOp_dirichlet, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [dirichletEigenvec_boundary_zero G Ω ω μ i₀ hz, mul_zero]
  · rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
    · have hle_M : dirichletEigenvec G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩ x ≤ Mφ :=
        Finset.le_sup' φ₁ hxΩ
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [le_div_iff₀ hb]
      nlinarith [mul_pos hb hδ]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [dirichletEigenvec_boundary_zero G Ω ω μ i₀ hz, mul_zero]
      exact (div_pos ha hb).le

private lemma dirichlet_logistic_const_div_supersol
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsEllipticBVPUpperSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 (fun _ ↦ a / b) := by
  refine ⟨fun x _ ↦ ?_, fun z _ ↦ ?_⟩
  · dsimp only
    rw [laplacianOmega_const, neg_zero, mul_div_cancel₀ a hb.ne', sub_self, mul_zero]
  · simp [(div_pos ha hb).le]

private lemma dirichlet_logistic_elliptic_eq_of_le
    (hG : IsWeightedGraph G ω μ) {a b : ℝ} (hb : 0 < b) {v u_max : V → ℝ}
    (hv : IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v)
    (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hu : IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 u_max)
    (hle : ∀ x ∈ subgraphClosure G Ω, v x ≤ u_max x) :
    ∀ x ∈ subgraphClosure G Ω, v x = u_max x := by
  have hsymm := graphIntegral_mul_laplacianOmega_symm_of_boundary hG Ω .dirichlet
    (u := v) (v := u_max) (fun z hz ↦ hv.2 z hz) (fun z hz ↦ hu.2 z hz)
  have hlhs : graphIntegral μ Ω (fun x ↦ v x * laplacianOmega G Ω ω μ u_max x) =
      graphIntegral μ Ω (fun x ↦ -(v x * u_max x * (a - b * u_max x))) :=
    graphIntegral_congr fun x hx ↦ by
      have h := hu.1 x hx
      have hlap : laplacianOmega G Ω ω μ u_max x = -(u_max x * (a - b * u_max x)) := by linarith
      rw [hlap]; ring
  have hrhs : graphIntegral μ Ω (fun x ↦ u_max x * laplacianOmega G Ω ω μ v x) =
      graphIntegral μ Ω (fun x ↦ -(u_max x * v x * (a - b * v x))) :=
    graphIntegral_congr fun x hx ↦ by
      have h := hv.1 x hx
      have hlap : laplacianOmega G Ω ω μ v x = -(v x * (a - b * v x)) := by linarith
      rw [hlap]; ring
  rw [hlhs, hrhs] at hsymm
  have hdiff : graphIntegral μ Ω (fun x ↦ b * v x * u_max x * (u_max x - v x)) = 0 := by
    have heq : (fun x ↦ b * v x * u_max x * (u_max x - v x)) =
        (fun x ↦ -(v x * u_max x * (a - b * u_max x))) -
          (fun x ↦ -(u_max x * v x * (a - b * v x))) := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [heq, graphIntegral_sub, hsymm, sub_self]
  have hnn : ∀ x ∈ Ω, 0 ≤ b * v x * u_max x * (u_max x - v x) := fun x hx ↦ by
    have hvx : 0 < v x := hv_pos x hx
    have hle_x : v x ≤ u_max x := hle x (subset_subgraphClosure G Ω hx)
    exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hvx.le) (hvx.le.trans hle_x))
      (sub_nonneg.mpr hle_x)
  have hzero := (graphIntegral_eq_zero_iff (fun x _ ↦ hG.mu_pos x) hnn).mp hdiff
  intro x hx
  rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
  · have hvx : 0 < v x := hv_pos x hxΩ
    have hux : 0 < u_max x := hvx.trans_le (hle x hx)
    have hmul0 := hzero x hxΩ
    have hpos : 0 < b * v x * u_max x := mul_pos (mul_pos hb hvx) hux
    have hsub0 : u_max x - v x = 0 := (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
    linarith
  · have hvz : v x = 0 := hv.2 x hz
    have huz : u_max x = 0 := hu.2 x hz
    rw [hvz, huz]

end Helpers

/-! ### 1. Dirichlet Logistic Problem -/

section DirichletLogistic

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- Global existence, boundedness, strict interior positivity, and global uniqueness for the
Dirichlet logistic parabolic initial-boundary value problem $u_t - \Delta_\Omega u = u(a - b u)$
on $\Omega \times (0, \infty)$ with homogeneous Dirichlet boundary data and nonnegative,
non-identically-zero initial datum $u_0$. -/
theorem dirichlet_logistic_global_exists_unique
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u₀ : V → ℝ}
    (hu0_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) (hu0_pos : ∃ x ∈ Ω, 0 < u₀ x) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicIBVSol G Ω ω μ .dirichlet (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0)
        u₀ u u' ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧ u x t ≤ max (a / b) (Ω.sup' hΩ.nonempty u₀)) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → 0 < u x t) ∧
      ∀ v v' : V → ℝ → ℝ,
        IsGlobalParabolicIBVSol G Ω ω μ .dirichlet (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0)
          u₀ v v' →
        ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → v x t = u x t := by
  obtain ⟨u, u', hsol, hbnd⟩ := logistic_ibv_global_exists_bounded hG hΩ .dirichlet ha hb hu0_nn
  exact ⟨u, u', hsol, hbnd, (logistic_ibv_strong_pos hG hΩ hsol hu0_nn hu0_pos).1,
    fun _ _ hv ↦ logistic_ibv_global_unique hG hΩ ha hb hsol hv⟩

/-- Upper bound for positive Dirichlet logistic equilibria: every solution of
$-\Delta_\Omega v = v(a - b v)$ on $\Omega$ with $v = 0$ on $\partial\Omega$ and $v > 0$ on
$\Omega$ satisfies $v \le a / b$ on $\bar{\Omega}$. -/
theorem dirichlet_logistic_elliptic_le_div
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v : V → ℝ}
    (hv : IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v)
    (hv_pos : ∀ x ∈ Ω, 0 < v x) :
    ∀ x ∈ subgraphClosure G Ω, v x ≤ a / b := by
  let w : V → ℝ := (fun _ ↦ a / b) - v
  have hw_nn : ∀ x ∈ subgraphClosure G Ω, 0 ≤ w x :=
    elliptic_bvp_weak_max_principle hG hΩ (bc := .dirichlet) (u := w) (b := 0)
      (c := fun x ↦ b * v x) (fun _ _ ↦ le_rfl) (fun x hx ↦ mul_pos hb (hv_pos x hx))
      (fun x hx ↦ by
        have hlap : -laplacianOmega G Ω ω μ w x = -(v x * (a - b * v x)) := by
          rw [laplacianOmega_sub, laplacianOmega_const, zero_sub, neg_neg]
          linarith [hv.1 x hx]
        have hmul : b * v x * w x = v x * (a - b * v x) := by
          dsimp only [w]; simp only [Pi.sub_apply]
          have hbne : b ≠ 0 := hb.ne'
          field_simp
        rw [hlap, gradDot_zero_left, hmul]
        linarith)
      (fun z hz ↦ by
        have hvz : v z = 0 := hv.2 z hz
        simp only [boundaryOp_dirichlet, w, Pi.sub_apply, hvz, sub_zero]
        exact (div_pos ha hb).le)
  exact fun x hx ↦ sub_nonneg.mp (hw_nn x hx)

/-- Uniqueness of positive equilibria for the Dirichlet logistic elliptic problem: any two
solutions of $-\Delta_\Omega v = v(a - b v)$ in $\Omega$ with $v = 0$ on $\partial\Omega$ and
$v > 0$ in $\Omega$ agree on $\bar{\Omega}$. -/
theorem dirichlet_logistic_elliptic_unique_pos
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v₁ v₂ : V → ℝ}
    (hv₁ : IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v₁)
    (hv₁_pos : ∀ x ∈ Ω, 0 < v₁ x)
    (hv₂ : IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v₂)
    (hv₂_pos : ∀ x ∈ Ω, 0 < v₂ x) :
    ∀ x ∈ subgraphClosure G Ω, v₁ x = v₂ x := by
  have hlow0 : IsEllipticBVPLowerSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 0 :=
    ⟨fun x _ ↦ by simp, fun z _ ↦ by simp⟩
  have hup : IsEllipticBVPUpperSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0
      (fun _ ↦ a / b) := dirichlet_logistic_const_div_supersol ha hb
  obtain ⟨L, hL, hLlip⟩ := logistic_lipschitz ha hb
    ((subgraphClosure G Ω).inf' hΩ.closure_nonempty (0 : V → ℝ))
    ((subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun _ ↦ a / b))
  obtain ⟨_, _, _, u_max, _, _, _, _, _, _, _, _, _, _, humax_sol, humax_max⟩ :=
    elliptic_bvp_monotone_method_lipschitz hG hΩ .dirichlet hL hup hlow0
      (fun _ _ ↦ (div_pos ha hb).le) (fun _ _ r₁ hr₁ r₂ hr₂ ↦ hLlip r₁ hr₁ r₂ hr₂)
  have hbound : ∀ {v : V → ℝ},
      IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v →
      (∀ x ∈ Ω, 0 < v x) → ∀ x ∈ subgraphClosure G Ω, (0 : V → ℝ) x ≤ v x ∧ v x ≤ a / b := by
    intro v hv hv_pos x hx
    refine ⟨?_, dirichlet_logistic_elliptic_le_div hG hΩ ha hb hv hv_pos x hx⟩
    rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
    · exact (hv_pos x hxΩ).le
    · have hvz : v x = 0 := hv.2 x hz
      simp [hvz]
  have hv₁_eq := dirichlet_logistic_elliptic_eq_of_le hG hb hv₁ hv₁_pos humax_sol
    (fun x hx ↦ (humax_max v₁ hv₁ (hbound hv₁ hv₁_pos) x hx).2)
  have hv₂_eq := dirichlet_logistic_elliptic_eq_of_le hG hb hv₂ hv₂_pos humax_sol
    (fun x hx ↦ (humax_max v₂ hv₂ (hbound hv₂ hv₂_pos) x hx).2)
  exact fun x hx ↦ (hv₁_eq x hx).trans (hv₂_eq x hx).symm

/-- Existence and uniqueness of a positive equilibrium for the Dirichlet logistic elliptic problem
in the supercritical regime $\lambda_1 < a$. -/
theorem dirichlet_logistic_elliptic_exists_unique_pos
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩ < a) :
    ∃ u_s : V → ℝ,
      IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 u_s ∧
      (∀ x ∈ Ω, 0 < u_s x) ∧
      (∀ x ∈ subgraphClosure G Ω, u_s x ≤ a / b) ∧
      ∀ v : V → ℝ,
        IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v →
        (∀ x ∈ Ω, 0 < v x) → ∀ x ∈ subgraphClosure G Ω, v x = u_s x := by
  let i₀ : Fin Ω.card := ⟨0, hΩ.nonempty.card_pos⟩
  let φ₁ : V → ℝ := dirichletEigenvec G Ω ω μ i₀
  obtain ⟨δ₀, hδ₀, hsub_all⟩ := dirichlet_logistic_eigenvec_subsol hG hΩ ha hb hlam
  obtain ⟨hlow, hle⟩ := hsub_all δ₀ hδ₀ le_rfl
  have hup := dirichlet_logistic_const_div_supersol (G := G) (Ω := Ω) (ω := ω) (μ := μ) ha hb
  obtain ⟨L, hL, hLlip⟩ := logistic_lipschitz ha hb
    ((subgraphClosure G Ω).inf' hΩ.closure_nonempty (δ₀ • φ₁))
    ((subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun _ ↦ a / b))
  obtain ⟨_, u_up_seq, _, u_max, _, _, _, _, _, _, hsand, _, htend_max, _, humax_sol, _⟩ :=
    elliptic_bvp_monotone_method_lipschitz hG hΩ .dirichlet hL hup hlow hle
      (fun _ _ r₁ hr₁ r₂ hr₂ ↦ hLlip r₁ hr₁ r₂ hr₂)
  have hge_low : ∀ x ∈ subgraphClosure G Ω, (δ₀ • φ₁) x ≤ u_max x := fun x hx ↦
    ge_of_tendsto (htend_max x hx)
      (Filter.Eventually.of_forall fun m ↦ (hsand m x hx).1.trans (hsand m x hx).2.1)
  have hle_up : ∀ x ∈ subgraphClosure G Ω, u_max x ≤ a / b := fun x hx ↦
    le_of_tendsto (htend_max x hx) (Filter.Eventually.of_forall fun m ↦ (hsand m x hx).2.2)
  have hpos : ∀ x ∈ Ω, 0 < u_max x := fun x hx ↦ by
    have hφ : 0 < φ₁ x := dirichletEigenvec_zero_pos hG hΩ hΩ.nonempty.card_pos hx
    exact (mul_pos hδ₀ hφ).trans_le (hge_low x (subset_subgraphClosure G Ω hx))
  exact ⟨u_max, humax_sol, hpos, hle_up,
    fun v hv hv_pos ↦ dirichlet_logistic_elliptic_unique_pos hG hΩ ha hb hv hv_pos humax_sol hpos⟩

/-- Nonexistence of positive equilibria for the Dirichlet logistic elliptic problem when
$a \le \lambda_1$. -/
theorem dirichlet_logistic_elliptic_no_pos_of_le
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (hb : 0 < b)
    (hlam : a ≤ dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩) :
    ¬∃ v : V → ℝ,
      IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v ∧
      ∀ x ∈ Ω, 0 < v x := by
  rintro ⟨v, hv, hv_pos⟩
  let i₀ : Fin Ω.card := ⟨0, hΩ.nonempty.card_pos⟩
  let lam₁ : ℝ := dirichletEigenvalue G Ω ω μ i₀
  let φ₁ : V → ℝ := dirichletEigenvec G Ω ω μ i₀
  have hsymm := graphIntegral_mul_laplacianOmega_symm_of_boundary hG Ω .dirichlet
    (u := φ₁) (v := v)
    (fun z hz ↦ dirichletEigenvec_boundary_zero G Ω ω μ i₀ hz)
    (fun z hz ↦ hv.2 z hz)
  have hlhs : graphIntegral μ Ω (fun x ↦ φ₁ x * laplacianOmega G Ω ω μ v x) =
      graphIntegral μ Ω (fun x ↦ -(φ₁ x * v x * (a - b * v x))) :=
    graphIntegral_congr fun x hx ↦ by
      have h := hv.1 x hx
      have hlap : laplacianOmega G Ω ω μ v x = -(v x * (a - b * v x)) := by linarith
      rw [hlap]; ring
  have hrhs : graphIntegral μ Ω (fun x ↦ v x * laplacianOmega G Ω ω μ φ₁ x) =
      graphIntegral μ Ω (fun x ↦ -(lam₁ * φ₁ x * v x)) :=
    graphIntegral_congr fun x hx ↦ by
      have h := laplacianOmega_dirichletEigenvec hG i₀ hx
      have hlap : laplacianOmega G Ω ω μ φ₁ x = -(lam₁ * φ₁ x) := by linarith
      rw [hlap]; ring
  rw [hlhs, hrhs] at hsymm
  have hsum0 :
      graphIntegral μ Ω (fun x ↦ (lam₁ - a) * (φ₁ x * v x) + b * (φ₁ x * v x * v x)) = 0 := by
    have heq : (fun x ↦ (lam₁ - a) * (φ₁ x * v x) + b * (φ₁ x * v x * v x)) =
        (fun x ↦ -(φ₁ x * v x * (a - b * v x))) - (fun x ↦ -(lam₁ * φ₁ x * v x)) := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [heq, graphIntegral_sub, hsymm, sub_self]
  have hpos_int :
      0 < graphIntegral μ Ω (fun x ↦ (lam₁ - a) * (φ₁ x * v x) + b * (φ₁ x * v x * v x)) := by
    rw [graphIntegral_def]
    refine Finset.sum_pos (fun x hx ↦ ?_) hΩ.nonempty
    have hφ : 0 < φ₁ x := dirichletEigenvec_zero_pos hG hΩ hΩ.nonempty.card_pos hx
    have hvx : 0 < v x := hv_pos x hx
    have hterm1 : 0 ≤ (lam₁ - a) * (φ₁ x * v x) :=
      mul_nonneg (sub_nonneg.mpr hlam) (mul_pos hφ hvx).le
    have hterm2 : 0 < b * (φ₁ x * v x * v x) := mul_pos hb (mul_pos (mul_pos hφ hvx) hvx)
    exact mul_pos (hG.mu_pos x) (by linarith)
  linarith

/-- Uniform convergence of global solutions of the Dirichlet logistic parabolic problem to the
unique positive steady state $u_s$ in the supercritical regime $\lambda_1 < a$. -/
theorem dirichlet_logistic_tendsto_pos
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩ < a)
    {u₀ : V → ℝ} (hu0_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) (hu0_pos : ∃ x ∈ Ω, 0 < u₀ x)
    {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ .dirichlet (fun _ _ r ↦ r * (a - b * r))
      (fun _ _ ↦ 0) u₀ u u')
    {u_s : V → ℝ}
    (hus : IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 u_s)
    (hus_pos : ∀ x ∈ Ω, 0 < u_s x) :
    Filter.Tendsto
      (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - u_s x|))
      Filter.atTop (nhds 0) := by
  let i₀ : Fin Ω.card := ⟨0, hΩ.nonempty.card_pos⟩
  let φ₁ : V → ℝ := dirichletEigenvec G Ω ω μ i₀
  have hφ_pos : ∀ x ∈ Ω, 0 < φ₁ x := fun _ hx ↦
    dirichletEigenvec_zero_pos hG hΩ hΩ.nonempty.card_pos hx
  have hu1_pos : ∀ x ∈ Ω, 0 < u x 1 := fun x hx ↦
    (logistic_ibv_strong_pos hG hΩ hu hu0_nn hu0_pos).1 x hx 1 zero_lt_one
  have hus_le_div : ∀ x ∈ subgraphClosure G Ω, u_s x ≤ a / b :=
    dirichlet_logistic_elliptic_le_div hG hΩ ha hb hus hus_pos
  have hus_nn : ∀ x ∈ subgraphClosure G Ω, 0 ≤ u_s x := fun x hx ↦ by
    rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
    · exact (hus_pos x hxΩ).le
    · have huz : u_s x = 0 := hus.2 x hz
      simp [huz]
  -- Choose `ε > 0` small enough that `ε • φ₁` is a lower solution with `ε • φ₁ ≤ u(·, 1)`
  obtain ⟨δ₀, hδ₀, hsub_all⟩ := dirichlet_logistic_eigenvec_subsol hG hΩ ha hb hlam
  let m₁ : ℝ := Ω.inf' hΩ.nonempty (fun x ↦ u x 1)
  have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff hΩ.nonempty).mpr hu1_pos
  let Mφ : ℝ := Ω.sup' hΩ.nonempty φ₁
  have hMφ_pos : 0 < Mφ := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    exact (hφ_pos x₀ hx₀).trans_le (Finset.le_sup' φ₁ hx₀)
  let ε : ℝ := min δ₀ (m₁ / Mφ)
  have hε_pos : 0 < ε := lt_min hδ₀ (div_pos hm₁_pos hMφ_pos)
  obtain ⟨hε_sub, hε_le_div⟩ := hsub_all ε hε_pos (min_le_left _ _)
  have hε_le_u1 : ∀ x ∈ Ω, (ε • φ₁) x ≤ u x 1 := fun x hx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : ε * φ₁ x ≤ (m₁ / Mφ) * Mφ :=
      mul_le_mul (min_le_right _ _) (Finset.le_sup' φ₁ hx) (hφ_pos x hx).le
        (div_pos hm₁_pos hMφ_pos).le
    rw [div_mul_cancel₀ _ hMφ_pos.ne'] at h1
    exact h1.trans (Finset.inf'_le (fun y ↦ u y 1) hx)
  -- Choose `k ≥ 1` large enough that `u(·, 1) ≤ k • u_s` on `Ω`
  let m_s : ℝ := Ω.inf' hΩ.nonempty u_s
  have hms_pos : 0 < m_s := (Finset.lt_inf'_iff hΩ.nonempty).mpr hus_pos
  let M₁ : ℝ := Ω.sup' hΩ.nonempty (fun x ↦ u x 1)
  let k : ℝ := max 1 (M₁ / m_s)
  have hk_ge_one : 1 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk_ge_one
  have hu1_le_k : ∀ x ∈ Ω, u x 1 ≤ (k • u_s) x := fun x hx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : M₁ ≤ k * m_s := by
      have hdiv : M₁ / m_s ≤ k := le_max_right _ _
      exact (div_le_iff₀ hms_pos).mp hdiv
    exact (Finset.le_sup' (fun y ↦ u y 1) hx).trans
      (h1.trans (mul_le_mul_of_nonneg_left (Finset.inf'_le u_s hx) hk_pos.le))
  have hk_sup :
      IsEllipticBVPUpperSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 (k • u_s) := by
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · rw [laplacianOmega_smul, ← mul_neg, hus.1 x hx]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hux := hus_pos x hx
      nlinarith [mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hk_ge_one)) (sq_nonneg (u_s x))]
    · have huz : u_s z = 0 := hus.2 z hz
      simp [Pi.smul_apply, huz]
  -- Construct monotone nondecreasing solution `u₁` starting from `ε • φ₁`
  have hu₁_low : IsGlobalParabolicIBVLowerSol G Ω ω μ .dirichlet
      (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) (ε • φ₁) (fun x _ ↦ (ε • φ₁) x) 0 :=
    ⟨isParabolicC1_const _, isParabolicC0_const _,
      fun x hx _ _ ↦ by simpa only [Pi.zero_apply, zero_sub] using hε_sub.1 x hx,
      fun z hz _ _ ↦ hε_sub.2 z hz, fun _ _ ↦ le_rfl⟩
  have hdiv_sup := dirichlet_logistic_const_div_supersol (G := G) (Ω := Ω) (ω := ω) (μ := μ) ha hb
  have hu₁_up : IsGlobalParabolicIBVUpperSol G Ω ω μ .dirichlet
      (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) (ε • φ₁) (fun _ _ ↦ a / b) 0 :=
    ⟨isParabolicC1_const _, isParabolicC0_const _,
      fun x hx _ _ ↦ by simpa only [Pi.zero_apply, zero_sub] using hdiv_sup.1 x hx,
      fun z hz _ _ ↦ hdiv_sup.2 z hz,
      fun x hx ↦ hε_le_div x (subset_subgraphClosure G Ω hx)⟩
  obtain ⟨L₁, hL₁, hL₁lip⟩ := logistic_lipschitz ha hb 0 (a / b)
  obtain ⟨u₁, u₁', hu₁_sol, hu₁_sand, _⟩ := parabolic_ibv_global_exists_unique_of_bounds hG hΩ
    hu₁_up hu₁_low isParabolicC0_zero (η_low := 0) (η_up := a / b)
    (fun _ _ _ _ ↦ ⟨(div_pos ha hb).le, le_rfl⟩)
    (fun x hx _ _ ↦ ⟨by
      rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
      · exact (mul_pos hε_pos (hφ_pos x hxΩ)).le
      · simp [φ₁, dirichletEigenvec_boundary_zero G Ω ω μ i₀ hz],
      hε_le_div x hx⟩)
    (fun _ _ ↦ (continuous_logistic_snd a b).continuousOn)
    (fun _ _ ↦ ⟨L₁, hL₁, fun _ _ _ _ r₁ hr₁ r₂ hr₂ ↦ hL₁lip r₁ hr₁ r₂ hr₂⟩)
  have hu₁_bnd : ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → u₁ x t ∈ Set.Icc 0 (a / b) :=
    fun x hx t ht ↦ ⟨by
      have hnn : 0 ≤ (ε • φ₁) x := by
        rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
        · exact (mul_pos hε_pos (hφ_pos x hxΩ)).le
        · simp [φ₁, dirichletEigenvec_boundary_zero G Ω ω μ i₀ hz]
      exact hnn.trans (hu₁_sand x hx t ht).1, (hu₁_sand x hx t ht).2⟩
  have hu₁_mono := parabolic_ibv_monotone_of_subsol hG hΩ hu₁_sol hε_sub
    (fun x hx t ht ↦ hu₁_bnd x (subset_subgraphClosure G Ω hx) t ht)
    ⟨L₁, hL₁, fun _ _ r₁ hr₁ r₂ hr₂ ↦ hL₁lip r₁ hr₁ r₂ hr₂⟩
  obtain ⟨S₁, hS₁_sol, _, hS₁_tend, _⟩ := parabolic_ibv_tendsto_of_monotone hG hΩ hu₁_sol hu₁_bnd
    (fun _ _ ↦ (continuous_logistic a b).continuousOn) hu₁_mono
  have hS₁_pos : ∀ x ∈ Ω, 0 < S₁ x := fun x hx ↦
    (mul_pos hε_pos (hφ_pos x hx)).trans_le <|
      ge_of_tendsto (hS₁_tend x (subset_subgraphClosure G Ω hx))
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦
          (hu₁_sand x (subset_subgraphClosure G Ω hx) t ht).1⟩)
  have hS₁_eq : ∀ x ∈ subgraphClosure G Ω, S₁ x = u_s x :=
    dirichlet_logistic_elliptic_unique_pos hG hΩ ha hb hS₁_sol hS₁_pos hus hus_pos
  -- Construct antitone solution `u₂` starting from `k • u_s`
  have hu₂_low : IsGlobalParabolicIBVLowerSol G Ω ω μ .dirichlet
      (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) (k • u_s) (fun x _ ↦ u_s x) 0 :=
    ⟨isParabolicC1_const _, isParabolicC0_const _,
      fun x hx _ _ ↦ by simpa only [Pi.zero_apply, zero_sub] using (hus.1 x hx).le,
      fun z hz _ _ ↦ (hus.2 z hz).le,
      fun x hx ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        nlinarith [hus_pos x hx]⟩
  have hu₂_up : IsGlobalParabolicIBVUpperSol G Ω ω μ .dirichlet
      (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0) (k • u_s) (fun x _ ↦ (k • u_s) x) 0 :=
    ⟨isParabolicC1_const _, isParabolicC0_const _,
      fun x hx _ _ ↦ by simpa only [Pi.zero_apply, zero_sub] using hk_sup.1 x hx,
      fun z hz _ _ ↦ hk_sup.2 z hz, fun _ _ ↦ le_rfl⟩
  obtain ⟨L₂, hL₂, hL₂lip⟩ := logistic_lipschitz ha hb 0 (k * (a / b))
  obtain ⟨u₂, u₂', hu₂_sol, hu₂_sand, _⟩ := parabolic_ibv_global_exists_unique_of_bounds hG hΩ
    hu₂_up hu₂_low isParabolicC0_zero (η_low := 0) (η_up := k * (a / b))
    (fun x hx _ _ ↦ ⟨mul_nonneg hk_pos.le (hus_nn x hx),
      mul_le_mul_of_nonneg_left (hus_le_div x hx) hk_pos.le⟩)
    (fun x hx _ _ ↦ ⟨hus_nn x hx,
      (hus_le_div x hx).trans (le_mul_of_one_le_left (div_pos ha hb).le hk_ge_one)⟩)
    (fun _ _ ↦ (continuous_logistic_snd a b).continuousOn)
    (fun _ _ ↦ ⟨L₂, hL₂, fun _ _ _ _ r₁ hr₁ r₂ hr₂ ↦ hL₂lip r₁ hr₁ r₂ hr₂⟩)
  have hu₂_bnd : ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t →
      u₂ x t ∈ Set.Icc 0 (k * (a / b)) := fun x hx t ht ↦
    ⟨(hus_nn x hx).trans (hu₂_sand x hx t ht).1,
      (hu₂_sand x hx t ht).2.trans (mul_le_mul_of_nonneg_left (hus_le_div x hx) hk_pos.le)⟩
  have hu₂_anti := parabolic_ibv_antitone_of_supersol hG hΩ hu₂_sol hk_sup
    (fun x hx t ht ↦ hu₂_bnd x (subset_subgraphClosure G Ω hx) t ht)
    ⟨L₂, hL₂, fun _ _ r₁ hr₁ r₂ hr₂ ↦ hL₂lip r₁ hr₁ r₂ hr₂⟩
  obtain ⟨S₂, hS₂_sol, _, hS₂_tend, _⟩ := parabolic_ibv_tendsto_of_antitone hG hΩ hu₂_sol hu₂_bnd
    (fun _ _ ↦ (continuous_logistic a b).continuousOn) hu₂_anti
  have hS₂_pos : ∀ x ∈ Ω, 0 < S₂ x := fun x hx ↦
    (hus_pos x hx).trans_le <|
      ge_of_tendsto (hS₂_tend x (subset_subgraphClosure G Ω hx))
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦
          (hu₂_sand x (subset_subgraphClosure G Ω hx) t ht).1⟩)
  have hS₂_eq : ∀ x ∈ subgraphClosure G Ω, S₂ x = u_s x :=
    dirichlet_logistic_elliptic_unique_pos hG hΩ ha hb hS₂_sol hS₂_pos hus hus_pos
  -- Sandwich the shifted solution `u(·, t + 1)` between `u₁` and `u₂` and squeeze
  have hv_sol := globalParabolicIBVSol_shift hu zero_le_one
  have hle_left := logistic_ibv_global_le_of_init_le hG hΩ ha hb hu₁_sol hv_sol hε_le_u1
  have hle_right := logistic_ibv_global_le_of_init_le hG hΩ ha hb hv_sol hu₂_sol hu1_le_k
  refine tendsto_sup'_abs_sub_zero hΩ fun x hx ↦ tendsto_of_shift_atTop 1 ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hS₁_eq x hx ▸ hS₁_tend x hx) (hS₂_eq x hx ▸ hS₂_tend x hx)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hle_left x hx t ht⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hle_right x hx t ht⟩)

/-- Uniform convergence to zero (extinction) for global solutions of the Dirichlet logistic
parabolic problem in the subcritical and critical regime $a \le \lambda_1$. -/
theorem dirichlet_logistic_tendsto_zero
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (hb : 0 < b)
    (hlam : a ≤ dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩)
    {u₀ : V → ℝ} (hu0_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) (hu0_pos : ∃ x ∈ Ω, 0 < u₀ x)
    {u u' : V → ℝ → ℝ}
    (hu : IsGlobalParabolicIBVSol G Ω ω μ .dirichlet (fun _ _ r ↦ r * (a - b * r))
      (fun _ _ ↦ 0) u₀ u u') :
    Filter.Tendsto
      (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t|))
      Filter.atTop (nhds 0) := by
  let i₀ : Fin Ω.card := ⟨0, hΩ.nonempty.card_pos⟩
  let lam₁ : ℝ := dirichletEigenvalue G Ω ω μ i₀
  let φ₁ : V → ℝ := dirichletEigenvec G Ω ω μ i₀
  have hφ_pos : ∀ x ∈ Ω, 0 < φ₁ x := fun _ hx ↦
    dirichletEigenvec_zero_pos hG hΩ hΩ.nonempty.card_pos hx
  have hu_pos : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → 0 < u x t :=
    (logistic_ibv_strong_pos hG hΩ hu hu0_nn hu0_pos).1
  have hu_nn : ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → 0 ≤ u x t := fun x hx t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hu.2.2.2.2 x hx]; exact hu0_nn x hx
    · exact (hu_pos x hx t hpos).le
  let F : ℝ → ℝ := fun t ↦ graphIntegral μ Ω (fun x ↦ u x t * φ₁ x)
  let F' : ℝ → ℝ := fun t ↦ graphIntegral μ Ω (fun x ↦ u' x t * φ₁ x)
  let C₁ : ℝ := graphIntegral μ Ω φ₁
  have hC₁_pos : 0 < C₁ :=
    Finset.sum_pos (fun x hx ↦ mul_pos (hG.mu_pos x) (hφ_pos x hx)) hΩ.nonempty
  have hF_pos : ∀ t : ℝ, 0 ≤ t → 0 < F t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · obtain ⟨x₀, hx₀, hx₀_pos⟩ := hu0_pos
      refine Finset.sum_pos' (fun x hx ↦ mul_nonneg (hG.mu_pos x).le
        (mul_nonneg (hu_nn x hx 0 le_rfl) (hφ_pos x hx).le)) ⟨x₀, hx₀, ?_⟩
      dsimp only
      rw [hu.2.2.2.2 x₀ hx₀]
      exact mul_pos (hG.mu_pos x₀) (mul_pos hx₀_pos (hφ_pos x₀ hx₀))
    · exact Finset.sum_pos
        (fun x hx ↦ mul_pos (hG.mu_pos x) (mul_pos (hu_pos x hx t hpos) (hφ_pos x hx)))
        hΩ.nonempty
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    have hsum : ContinuousOn (∑ x ∈ Ω, fun t ↦ μ x * (u x t * φ₁ x)) (Set.Ici 0) :=
      Finset.sum_induction _ (fun g : ℝ → ℝ ↦ ContinuousOn g (Set.Ici 0))
        (fun _ _ h₁ h₂ ↦ h₁.add h₂) continuousOn_const fun x hx ↦
          continuousOn_const.mul
            ((hu.2.1 x (subset_subgraphClosure G Ω hx)).mul continuousOn_const)
    exact hsum.congr fun t _ ↦ by simp [F, graphIntegral_def, Finset.sum_apply]
  have hF_deriv : ∀ t : ℝ, 0 < t → HasDerivAt F (F' t) t := fun t ht ↦ by
    simpa only [F, F', graphIntegral_def] using
      HasDerivAt.fun_sum fun x hx ↦
        (((hu.1.hasDerivWithinAt hx ht.le).hasDerivAt (Ici_mem_nhds ht)).mul_const
          (φ₁ x)).const_mul (μ x)
  have hCS : ∀ t : ℝ, F t ^ 2 ≤ C₁ * graphIntegral μ Ω (fun x ↦ u x t ^ 2 * φ₁ x) := fun t ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Ω
      (fun x ↦ Real.sqrt (μ x * φ₁ x) * u x t) (fun x ↦ Real.sqrt (μ x * φ₁ x))
    have h1 : ∑ x ∈ Ω, Real.sqrt (μ x * φ₁ x) * u x t * Real.sqrt (μ x * φ₁ x) = F t :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hsq := Real.sq_sqrt (mul_nonneg (hG.mu_pos x).le (hφ_pos x hx).le)
        calc Real.sqrt (μ x * φ₁ x) * u x t * Real.sqrt (μ x * φ₁ x)
            = Real.sqrt (μ x * φ₁ x) ^ 2 * u x t := by ring
          _ = μ x * (u x t * φ₁ x) := by rw [hsq]; ring
    have h2 : ∑ x ∈ Ω, (Real.sqrt (μ x * φ₁ x) * u x t) ^ 2 =
        graphIntegral μ Ω (fun x ↦ u x t ^ 2 * φ₁ x) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hsq := Real.sq_sqrt (mul_nonneg (hG.mu_pos x).le (hφ_pos x hx).le)
        calc (Real.sqrt (μ x * φ₁ x) * u x t) ^ 2
            = Real.sqrt (μ x * φ₁ x) ^ 2 * u x t ^ 2 := by ring
          _ = μ x * (u x t ^ 2 * φ₁ x) := by rw [hsq]; ring
    have h3 : ∑ x ∈ Ω, Real.sqrt (μ x * φ₁ x) ^ 2 = C₁ :=
      Finset.sum_congr rfl fun x hx ↦
        Real.sq_sqrt (mul_nonneg (hG.mu_pos x).le (hφ_pos x hx).le)
    rw [h1, h2, h3, mul_comm] at h
    exact h
  have hF'_le : ∀ t : ℝ, 0 < t → F' t ≤ -(b / C₁) * F t ^ 2 := fun t ht ↦ by
    have hsymm := graphIntegral_mul_laplacianOmega_symm_of_boundary hG Ω .dirichlet
      (u := φ₁) (v := fun y ↦ u y t)
      (fun z hz ↦ dirichletEigenvec_boundary_zero G Ω ω μ i₀ hz)
      (fun z hz ↦ hu.2.2.2.1 z hz t ht)
    have hlap_eq : graphIntegral μ Ω (fun x ↦ φ₁ x * laplacianOmega G Ω ω μ (fun y ↦ u y t) x) =
        -(lam₁ * F t) := by
      rw [hsymm]
      have hcongr : graphIntegral μ Ω (fun x ↦ u x t * laplacianOmega G Ω ω μ φ₁ x) =
          graphIntegral μ Ω ((-lam₁) • (fun x ↦ u x t * φ₁ x)) :=
        graphIntegral_congr fun x hx ↦ by
          have heig := laplacianOmega_dirichletEigenvec hG i₀ hx
          have hlap : laplacianOmega G Ω ω μ φ₁ x = -(lam₁ * φ₁ x) := by linarith
          rw [hlap, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcongr, graphIntegral_smul, neg_mul]
    have hF'_eq : F' t = (a - lam₁) * F t - b * graphIntegral μ Ω (fun x ↦ u x t ^ 2 * φ₁ x) := by
      have hcongr : F' t =
          graphIntegral μ Ω ((fun x ↦ φ₁ x * laplacianOmega G Ω ω μ (fun y ↦ u y t) x) +
            (a • (fun x ↦ u x t * φ₁ x) - b • (fun x ↦ u x t ^ 2 * φ₁ x))) :=
        graphIntegral_congr fun x hx ↦ by
          have hpde := hu.2.2.1 x hx t ht
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hu'eq : u' x t =
              laplacianOmega G Ω ω μ (fun y ↦ u y t) x + u x t * (a - b * u x t) := by linarith
          rw [hu'eq]; ring
      rw [hcongr, graphIntegral_add, graphIntegral_sub, graphIntegral_smul, graphIntegral_smul,
        hlap_eq]
      ring
    have hCS_div : F t ^ 2 / C₁ ≤ graphIntegral μ Ω (fun x ↦ u x t ^ 2 * φ₁ x) :=
      (div_le_iff₀' hC₁_pos).mpr (hCS t)
    have hlin_le : (a - lam₁) * F t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam) (hF_pos t ht.le).le
    have hquad_le : b * (F t ^ 2 / C₁) ≤ b * graphIntegral μ Ω (fun x ↦ u x t ^ 2 * φ₁ x) :=
      mul_le_mul_of_nonneg_left hCS_div hb.le
    rw [hF'_eq]
    have hrew : -(b / C₁) * F t ^ 2 = -(b * (F t ^ 2 / C₁)) := by ring
    linarith
  have hF_upper : ∀ t : ℝ, 0 ≤ t → F t ≤ ((F 0)⁻¹ + (b / C₁) * t)⁻¹ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · let g : ℝ → ℝ := fun s ↦ (F s)⁻¹ - (b / C₁) * s
      let g' : ℝ → ℝ := fun s ↦ -F' s / F s ^ 2 - b / C₁
      have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
        ((hF_cont.mono Set.Icc_subset_Ici_self).inv₀ fun s hs ↦ (hF_pos s hs.1).ne').sub
          (continuousOn_const.mul continuousOn_id)
      have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (g' s) s := fun s hs ↦ by
        have hd1 : HasDerivAt (fun τ ↦ (F τ)⁻¹) (-F' s / F s ^ 2) s :=
          (hF_deriv s hs.1).inv (hF_pos s hs.1.le).ne'
        have hd2 : HasDerivAt (fun τ ↦ (b / C₁) * τ) (b / C₁) s := by
          simpa using (hasDerivAt_id s).const_mul (b / C₁)
        exact hd1.sub hd2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_pos hg_cont hg_deriv
      have hgc_nn : 0 ≤ g' c := by
        have hFsq : 0 < F c ^ 2 := sq_pos_of_pos (hF_pos c hc.1.le)
        dsimp only [g']
        rw [sub_nonneg, le_div_iff₀ hFsq]
        linarith [hF'_le c hc.1]
      have hg_le : g 0 ≤ g t := by
        have hnum : 0 ≤ (g t - g 0) / (t - 0) := hslope ▸ hgc_nn
        rw [sub_zero, le_div_iff₀ ht_pos] at hnum
        linarith
      have hinv_le : (F 0)⁻¹ + (b / C₁) * t ≤ (F t)⁻¹ := by
        dsimp only [g] at hg_le; linarith
      have hden_pos : 0 < (F 0)⁻¹ + (b / C₁) * t :=
        add_pos_of_pos_of_nonneg (inv_pos.mpr (hF_pos 0 le_rfl))
          (mul_nonneg (div_pos hb hC₁_pos).le ht)
      simpa using inv_anti₀ hden_pos hinv_le
  have hF_tend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hden_tend : Filter.Tendsto (fun t : ℝ ↦ (F 0)⁻¹ + (b / C₁) * t)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop (F 0)⁻¹
        (Filter.Tendsto.const_mul_atTop (div_pos hb hC₁_pos) Filter.tendsto_id)
    exact squeeze_zero'
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hF_pos t ht).le⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hF_upper t ht⟩)
      (tendsto_inv_atTop_zero.comp hden_tend)
  have hpt_tend : ∀ x ∈ subgraphClosure G Ω, Filter.Tendsto (u x) Filter.atTop (nhds 0) := by
    intro x hx
    rcases (mem_subgraphClosure_iff G Ω x).mp hx with hxΩ | hz
    · have hcoeff_pos : 0 < μ x * φ₁ x := mul_pos (hG.mu_pos x) (hφ_pos x hxΩ)
      refine squeeze_zero'
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hu_nn x hxΩ t ht⟩)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
        (by simpa only [mul_zero] using hF_tend.const_mul (μ x * φ₁ x)⁻¹)
      have hsingle : μ x * (u x t * φ₁ x) ≤ F t :=
        Finset.single_le_sum (f := fun y ↦ μ y * (u y t * φ₁ y))
          (fun y hy ↦ mul_nonneg (hG.mu_pos y).le (mul_nonneg (hu_nn y hy t ht) (hφ_pos y hy).le))
          hxΩ
      rw [show (μ x * φ₁ x)⁻¹ * F t = F t / (μ x * φ₁ x) by ring, le_div_iff₀ hcoeff_pos]
      linarith
    · exact tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with t ht
        exact (hu.2.2.2.1 x hz t ht).symm
  simpa only [Pi.zero_apply, sub_zero] using tendsto_sup'_abs_sub_zero hΩ (S := 0) hpt_tend

/-- Complete dynamical dichotomy for the Dirichlet logistic parabolic initial-boundary value
problem and its elliptic equilibrium problem: a unique global positive solution exists for all
$a, b > 0$; when $\lambda_1 < a$ there is a unique positive steady state $u_s$ and $u(\cdot, t)$
converges uniformly to $u_s$ on $\bar{\Omega}$; when $a \le \lambda_1$ no positive steady state
exists and $u(\cdot, t)$ converges uniformly to $0$ on $\bar{\Omega}$. -/
theorem dirichlet_logistic_dichotomy
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u₀ : V → ℝ}
    (hu0_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) (hu0_pos : ∃ x ∈ Ω, 0 < u₀ x) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicIBVSol G Ω ω μ .dirichlet (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0)
        u₀ u u' ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧ u x t ≤ max (a / b) (Ω.sup' hΩ.nonempty u₀)) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, 0 < t → 0 < u x t) ∧
      (∀ v v' : V → ℝ → ℝ,
        IsGlobalParabolicIBVSol G Ω ω μ .dirichlet (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0)
          u₀ v v' →
        ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      (dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩ < a →
        ∃ u_s : V → ℝ,
          IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 u_s ∧
          (∀ x ∈ Ω, 0 < u_s x) ∧
          (∀ x ∈ subgraphClosure G Ω, u_s x ≤ a / b) ∧
          (∀ v : V → ℝ,
            IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v →
            (∀ x ∈ Ω, 0 < v x) → ∀ x ∈ subgraphClosure G Ω, v x = u_s x) ∧
          Filter.Tendsto
            (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - u_s x|))
            Filter.atTop (nhds 0)) ∧
      (a ≤ dirichletEigenvalue G Ω ω μ ⟨0, hΩ.nonempty.card_pos⟩ →
        (¬∃ v : V → ℝ,
          IsEllipticBVPSol G Ω ω μ .dirichlet (fun _ r ↦ r * (a - b * r)) 0 v ∧
          ∀ x ∈ Ω, 0 < v x) ∧
        Filter.Tendsto
          (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t|))
          Filter.atTop (nhds 0)) := by
  obtain ⟨u, u', hsol, hbnd, hpos, huniq⟩ :=
    dirichlet_logistic_global_exists_unique hG hΩ ha hb hu0_nn hu0_pos
  refine ⟨u, u', hsol, hbnd, hpos, huniq, fun hlam ↦ ?_, fun hlam ↦ ?_⟩
  · obtain ⟨u_s, hus_sol, hus_pos, hus_le, hus_uniq⟩ :=
      dirichlet_logistic_elliptic_exists_unique_pos hG hΩ ha hb hlam
    exact ⟨u_s, hus_sol, hus_pos, hus_le, hus_uniq,
      dirichlet_logistic_tendsto_pos hG hΩ ha hb hlam hu0_nn hu0_pos hsol hus_sol hus_pos⟩
  · exact ⟨dirichlet_logistic_elliptic_no_pos_of_le hG hΩ hb hlam,
      dirichlet_logistic_tendsto_zero hG hΩ hb hlam hu0_nn hu0_pos hsol⟩

end DirichletLogistic

/-! ### 2. Neumann Logistic Problem -/

section NeumannLogistic

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

private noncomputable def logisticODE (a b Z₀ t : ℝ) : ℝ :=
  a * Z₀ / (b * Z₀ + (a - b * Z₀) * Real.exp (-a * t))

private lemma logisticODE_denom_pos {a b Z₀ t : ℝ} (ha : 0 < a) (hb : 0 < b) (hZ₀ : 0 < Z₀)
    (ht : 0 ≤ t) : 0 < b * Z₀ + (a - b * Z₀) * Real.exp (-a * t) := by
  have hexp_le : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hrew : b * Z₀ + (a - b * Z₀) * Real.exp (-a * t) =
      b * Z₀ * (1 - Real.exp (-a * t)) + a * Real.exp (-a * t) := by ring
  rw [hrew]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_pos hb hZ₀).le (sub_nonneg.mpr hexp_le))
    (mul_pos ha (Real.exp_pos _))

private lemma logisticODE_hasDerivAt {a b Z₀ t : ℝ} (ha : 0 < a) (hb : 0 < b) (hZ₀ : 0 < Z₀)
    (ht : 0 ≤ t) :
    HasDerivAt (logisticODE a b Z₀)
      (logisticODE a b Z₀ t * (a - b * logisticODE a b Z₀ t)) t := by
  let D : ℝ → ℝ := fun τ ↦ b * Z₀ + (a - b * Z₀) * Real.exp (-a * τ)
  have hD_pos : 0 < D t := logisticODE_denom_pos ha hb hZ₀ ht
  have hD_deriv : HasDerivAt D ((a - b * Z₀) * (-a * Real.exp (-a * t))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -a * τ) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-a * τ)) (Real.exp (-a * t) * (-a)) t :=
      hlin.exp
    convert (hexp.const_mul (a - b * Z₀)).const_add (b * Z₀) using 1
    ring
  have hdiv : HasDerivAt (logisticODE a b Z₀)
      ((0 * D t - a * Z₀ * ((a - b * Z₀) * (-a * Real.exp (-a * t)))) / D t ^ 2) t :=
    (hasDerivAt_const t (a * Z₀)).div hD_deriv hD_pos.ne'
  convert hdiv using 1
  change (a * Z₀ / D t) * (a - b * (a * Z₀ / D t)) = _
  have halg : ∀ d e : ℝ, d ≠ 0 → d = b * Z₀ + (a - b * Z₀) * e →
      (a * Z₀ / d) * (a - b * (a * Z₀ / d)) =
        (0 * d - a * Z₀ * ((a - b * Z₀) * (-a * e))) / d ^ 2 := by
    intro d e hd hde
    field_simp
    rw [hde]
    ring
  exact halg (D t) (Real.exp (-a * t)) hD_pos.ne' rfl

private lemma logisticODE_continuousOn {a b Z₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hZ₀ : 0 < Z₀) :
    ContinuousOn (logisticODE a b Z₀) (Set.Ici 0) :=
  continuousOn_const.div
    (continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
    fun _ ht ↦ (logisticODE_denom_pos ha hb hZ₀ ht).ne'

private lemma logisticODE_isNeumannSol {a b Z₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hZ₀ : 0 < Z₀) :
    IsGlobalParabolicIBVSol G Ω ω μ .neumann (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0)
      (fun _ ↦ Z₀) (fun _ t ↦ logisticODE a b Z₀ t)
      (fun _ t ↦ logisticODE a b Z₀ t * (a - b * logisticODE a b Z₀ t)) := by
  have hcont := logisticODE_continuousOn ha hb hZ₀
  refine ⟨⟨fun _ _ t ht ↦ (logisticODE_hasDerivAt ha hb hZ₀ ht).hasDerivWithinAt,
      fun _ _ ↦ (continuous_logistic a b).comp_continuousOn hcont⟩,
    fun _ _ ↦ hcont,
    fun x _ t _ ↦ by simp [laplacianOmega_const],
    fun z _ t _ ↦ by simp [boundaryOp_neumann, normalDeriv_const],
    fun _ _ ↦ ?_⟩
  simp only [logisticODE, mul_zero, Real.exp_zero, mul_one]
  have hden : b * Z₀ + (a - b * Z₀) = a := by ring
  rw [hden, mul_div_cancel_left₀ _ ha.ne']

private lemma logisticODE_tendsto {a b Z₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hZ₀ : 0 < Z₀) :
    Filter.Tendsto (logisticODE a b Z₀) Filter.atTop (nhds (a / b)) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id)
  have hden : Filter.Tendsto (fun t : ℝ ↦ b * Z₀ + (a - b * Z₀) * Real.exp (-a * t))
      Filter.atTop (nhds (b * Z₀)) := by
    simpa using tendsto_const_nhds.add (hexp.const_mul (a - b * Z₀))
  have hquot : Filter.Tendsto (logisticODE a b Z₀) Filter.atTop (nhds ((a * Z₀) / (b * Z₀))) :=
    tendsto_const_nhds.div hden (mul_pos hb hZ₀).ne'
  rwa [mul_div_mul_right a b hZ₀.ne'] at hquot

/-- Global existence, boundedness, uniqueness, and uniform convergence to the carrying capacity
$a / b$ on $\bar{\Omega}$ for the Neumann logistic parabolic initial-boundary value problem
$u_t - \Delta_\Omega u = u(a - b u)$ on $\Omega \times (0, \infty)$ with homogeneous Neumann
boundary condition and nonnegative, non-identically-zero initial datum $u_0$. -/
theorem neumann_logistic_global_convergence
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u₀ : V → ℝ}
    (hu0_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) (hu0_pos : ∃ x ∈ Ω, 0 < u₀ x) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicIBVSol G Ω ω μ .neumann (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0)
        u₀ u u' ∧
      (∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧ u x t ≤ max (a / b) (Ω.sup' hΩ.nonempty u₀)) ∧
      (∀ v v' : V → ℝ → ℝ,
        IsGlobalParabolicIBVSol G Ω ω μ .neumann (fun _ _ r ↦ r * (a - b * r)) (fun _ _ ↦ 0)
          u₀ v v' →
        ∀ x ∈ subgraphClosure G Ω, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      Filter.Tendsto
        (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - a / b|))
        Filter.atTop (nhds 0) := by
  obtain ⟨u, u', hsol, hbnd⟩ := logistic_ibv_global_exists_bounded hG hΩ .neumann ha hb hu0_nn
  have hpos_cl : ∀ x ∈ subgraphClosure G Ω, 0 < u x 1 := fun x hx ↦
    (logistic_ibv_strong_pos hG hΩ hsol hu0_nn hu0_pos).2 rfl x hx 1 zero_lt_one
  let m : ℝ := (subgraphClosure G Ω).inf' hΩ.closure_nonempty (fun x ↦ u x 1)
  let M₁ : ℝ := (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ u x 1)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hΩ.closure_nonempty).mpr hpos_cl
  have hM₁_pos : 0 < M₁ := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    exact (hpos_cl x₀ hx₀).trans_le (Finset.le_sup' (fun x ↦ u x 1) hx₀)
  have hv_sol := globalParabolicIBVSol_shift hsol zero_le_one
  have hZ_low := logisticODE_isNeumannSol (G := G) (Ω := Ω) (ω := ω) (μ := μ) ha hb hm_pos
  have hZ_up := logisticODE_isNeumannSol (G := G) (Ω := Ω) (ω := ω) (μ := μ) ha hb hM₁_pos
  have hle_left := logistic_ibv_global_le_of_init_le hG hΩ ha hb hZ_low hv_sol
    fun x hx ↦ Finset.inf'_le (fun y ↦ u y 1) (subset_subgraphClosure G Ω hx)
  have hle_right := logistic_ibv_global_le_of_init_le hG hΩ ha hb hv_sol hZ_up
    fun x hx ↦ Finset.le_sup' (fun y ↦ u y 1) (subset_subgraphClosure G Ω hx)
  have htend : Filter.Tendsto
      (fun t ↦ (subgraphClosure G Ω).sup' hΩ.closure_nonempty (fun x ↦ |u x t - a / b|))
      Filter.atTop (nhds 0) :=
    tendsto_sup'_abs_sub_zero hΩ (S := fun _ ↦ a / b) fun x hx ↦ tendsto_of_shift_atTop 1 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (logisticODE_tendsto ha hb hm_pos) (logisticODE_tendsto ha hb hM₁_pos)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hle_left x hx t ht⟩)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hle_right x hx t ht⟩)
  exact ⟨u, u', hsol, hbnd, fun _ _ hv ↦ logistic_ibv_global_unique hG hΩ ha hb hsol hv, htend⟩

end NeumannLogistic

/-! ### 3. Concrete Five-Vertex Example Dynamics -/

section ConcreteExample

private lemma exampleInit_sup'_eq :
    exampleOmega.sup' isSubgraphDomain_exampleOmega.nonempty exampleInit = 8 := by
  have h0 : (0 : Fin 5) ∈ exampleOmega := by simp [exampleOmega_def]
  refine le_antisymm ?_ (Finset.le_sup' exampleInit h0)
  refine Finset.sup'_le isSubgraphDomain_exampleOmega.nonempty exampleInit fun x hx ↦ ?_
  rcases (by simpa [exampleOmega_def] using hx : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
    norm_num

/-- Extinction dynamics on the concrete five-vertex weighted graph for $a = 1/10 < \lambda_1$ and
$b = 1$: no positive steady state exists and the unique global solution of the Dirichlet logistic
problem starting from `exampleInit` converges uniformly to $0$ on $\bar{\Omega}$. -/
theorem example_dirichlet_logistic_extinction :
    ∃ u u' : Fin 5 → ℝ → ℝ,
      IsGlobalParabolicIBVSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
        (fun _ _ r ↦ r * (1 / 10 - r)) (fun _ _ ↦ 0) exampleInit u u' ∧
      (∀ x ∈ subgraphClosure exampleGraph exampleOmega, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧ u x t ≤ 8) ∧
      (∀ x ∈ exampleOmega, ∀ t : ℝ, 0 < t → 0 < u x t) ∧
      (∀ v v' : Fin 5 → ℝ → ℝ,
        IsGlobalParabolicIBVSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
          (fun _ _ r ↦ r * (1 / 10 - r)) (fun _ _ ↦ 0) exampleInit v v' →
        ∀ x ∈ subgraphClosure exampleGraph exampleOmega, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      (¬∃ v : Fin 5 → ℝ,
        IsEllipticBVPSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
          (fun _ r ↦ r * (1 / 10 - r)) 0 v ∧
        ∀ x ∈ exampleOmega, 0 < v x) ∧
      Filter.Tendsto
        (fun t ↦ (subgraphClosure exampleGraph exampleOmega).sup'
          isSubgraphDomain_exampleOmega.closure_nonempty (fun x ↦ |u x t|))
        Filter.atTop (nhds 0) := by
  have hlam : (1 / 10 : ℝ) ≤
      dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
        ⟨0, isSubgraphDomain_exampleOmega.nonempty.card_pos⟩ := by
    rw [dirichletEigenvalue_example_zero]
    exact example_a_small_lt_eig1.le
  obtain ⟨u, u', hsol, hbnd, hpos, huniq, _, hext⟩ :=
    dirichlet_logistic_dichotomy isWeightedGraph_exampleGraph isSubgraphDomain_exampleOmega
      (a := 1 / 10) (b := 1) (by norm_num) one_pos
      (fun x _ ↦ exampleInit_nonneg x)
      ⟨0, by simp [exampleOmega_def], by norm_num⟩
  obtain ⟨hno, htend⟩ := hext hlam
  have hmax : max ((1 / 10 : ℝ) / 1)
      (exampleOmega.sup' isSubgraphDomain_exampleOmega.nonempty exampleInit) = 8 := by
    rw [exampleInit_sup'_eq]; norm_num
  refine ⟨u, u', ?_, fun x hx t ht ↦ ?_, hpos, fun v v' hv ↦ ?_, ?_, htend⟩
  · simpa only [one_mul] using hsol
  · simpa only [hmax] using hbnd x hx t ht
  · exact huniq v v' (by simpa only [one_mul] using hv)
  · simpa only [one_mul] using hno

/-- Establishment dynamics on the concrete five-vertex weighted graph for $a = 9/5 > \lambda_1$
and $b = 1$: a unique positive steady state $u_s$ exists and the unique global solution of the
Dirichlet logistic problem starting from `exampleInit` converges uniformly to $u_s$ on
$\bar{\Omega}$. -/
theorem example_dirichlet_logistic_establishment :
    ∃ (u u' : Fin 5 → ℝ → ℝ) (u_s : Fin 5 → ℝ),
      IsGlobalParabolicIBVSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
        (fun _ _ r ↦ r * (9 / 5 - r)) (fun _ _ ↦ 0) exampleInit u u' ∧
      (∀ x ∈ subgraphClosure exampleGraph exampleOmega, ∀ t : ℝ, 0 ≤ t →
        0 ≤ u x t ∧ u x t ≤ 8) ∧
      (∀ x ∈ exampleOmega, ∀ t : ℝ, 0 < t → 0 < u x t) ∧
      (∀ v v' : Fin 5 → ℝ → ℝ,
        IsGlobalParabolicIBVSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
          (fun _ _ r ↦ r * (9 / 5 - r)) (fun _ _ ↦ 0) exampleInit v v' →
        ∀ x ∈ subgraphClosure exampleGraph exampleOmega, ∀ t : ℝ, 0 ≤ t → v x t = u x t) ∧
      IsEllipticBVPSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
        (fun _ r ↦ r * (9 / 5 - r)) 0 u_s ∧
      (∀ x ∈ exampleOmega, 0 < u_s x) ∧
      (∀ x ∈ subgraphClosure exampleGraph exampleOmega, u_s x ≤ 9 / 5) ∧
      (∀ v : Fin 5 → ℝ,
        IsEllipticBVPSol exampleGraph exampleOmega exampleWeight exampleMeasure .dirichlet
          (fun _ r ↦ r * (9 / 5 - r)) 0 v →
        (∀ x ∈ exampleOmega, 0 < v x) →
        ∀ x ∈ subgraphClosure exampleGraph exampleOmega, v x = u_s x) ∧
      Filter.Tendsto
        (fun t ↦ (subgraphClosure exampleGraph exampleOmega).sup'
          isSubgraphDomain_exampleOmega.closure_nonempty (fun x ↦ |u x t - u_s x|))
        Filter.atTop (nhds 0) := by
  have hlam : dirichletEigenvalue exampleGraph exampleOmega exampleWeight exampleMeasure
      ⟨0, isSubgraphDomain_exampleOmega.nonempty.card_pos⟩ < (9 / 5 : ℝ) := by
    rw [dirichletEigenvalue_example_zero]
    exact example_eig1_lt_a_large
  obtain ⟨u, u', hsol, hbnd, hpos, huniq, hest, _⟩ :=
    dirichlet_logistic_dichotomy isWeightedGraph_exampleGraph isSubgraphDomain_exampleOmega
      (a := 9 / 5) (b := 1) (by norm_num) one_pos
      (fun x _ ↦ exampleInit_nonneg x)
      ⟨0, by simp [exampleOmega_def], by norm_num⟩
  obtain ⟨u_s, hus_sol, hus_pos, hus_le, hus_uniq, htend⟩ := hest hlam
  have hmax : max ((9 / 5 : ℝ) / 1)
      (exampleOmega.sup' isSubgraphDomain_exampleOmega.nonempty exampleInit) = 8 := by
    rw [exampleInit_sup'_eq]; norm_num
  refine ⟨u, u', u_s, ?_, fun x hx t ht ↦ ?_, hpos, fun v v' hv ↦ ?_, ?_, hus_pos,
    fun x hx ↦ ?_, fun v hv hv_pos ↦ ?_, htend⟩
  · simpa only [one_mul] using hsol
  · simpa only [hmax] using hbnd x hx t ht
  · exact huniq v v' (by simpa only [one_mul] using hv)
  · simpa only [one_mul] using hus_sol
  · simpa only [div_one] using hus_le x hx
  · exact hus_uniq v (by simpa only [one_mul] using hv) hv_pos

end ConcreteExample

end Papers.arxiv_2208_06637

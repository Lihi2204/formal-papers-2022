module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Carlier, Florent Renac, "Invariant
   domain preserving high-order spectral discontinuous approximations of hyperbolic systems",
   arXiv:2203.05452, https://arxiv.org/abs/2203.05452. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05452.QuasiconcaveLimiter
public import Papers.arxiv_2203_05452.RiemannSolver
public import Papers.arxiv_2203_05452.TraceQuadrature

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module

/-!
# Pseudo-Equilibrium States, High-Order IDP CFL Conditions, and Fast Iterative Solvers

Complete, `sorry`-free formalization of Sections 3.1 (normalized boundary weights and discrete
surface closure), 3.2 (global pseudo-equilibrium states and Rusanov flux balance), 3.3 (high-order
invariant-domain-preserving cell-average time-step conditions and modal CFL corollaries), 3.4
(quasiconcave cell-average lower bounds for updated face states) of Valentin Carlier and Florent
Renac, *Invariant domain preserving high-order spectral discontinuous approximations of hyperbolic
systems* (`arXiv:2203.05452`).

## Main declarations

- **Normalized boundary weights & discrete GCL**: `cellPerimeterWeight`, `normFaceWeight`,
  `normFaceWeight_pos`, `sum_normFaceWeight`, `SatisfiesSurfaceClosure`,
  `satisfiesSurfaceClosure_iff_normFaceWeight`,
  `SatisfiesSurfaceClosure.sum_smul_normalFlux_eq_zero`,
  `SatisfiesSurfaceClosure.sum_normFaceWeight_normalFlux_eq_zero`,
  `SatisfiesSurfaceClosure.sum_consistent_flux_eq_zero`,
  `SatisfiesSurfaceClosure.cellAverage_freeStream_eq`.
- **Erratum B counterexample**: `not_exists_pseudoEquilibrium_of_unbounded_waveSpeed`.
- **Global pseudo-equilibrium & dyadic sequence**: `pseudoEquilibriumState`,
  `sum_rusanovDirFlux_eq_smul_sub_pseudoEquilibriumState`,
  `rusanov_balance_iff_eq_pseudoEquilibriumState`,
  `pseudoEquilibriumState_eq_sum_riemannFanAvg`,
  `pseudoEquilibriumState_mem_of_two_mul_waveSpeed_le`,
  `exists_pseudoEquilibrium_of_ray_bounded`,
  `exists_pseudoEquilibrium_of_continuousWithinAt`,
  `exists_pseudoEquilibrium_of_continuousOn`,
  `dyadicPseudoState`, `dyadicPseudoState_eq_closed_form`, `dyadicPseudoState_mem`,
  `tendsto_dyadic_inv_sum`, `tendsto_dyadicPseudoState`.
- **High-order IDP cell-average theorem & modal CFL**: `faceIDPUpdate`,
  `cellAverage_next_eq_convex_comb`, `cellAverage_mem_invariantDomain_of_local_cfl`,
  `cellAverage_mem_invariantDomain_of_cfl`, `cellAverage_mem_invariantDomain_of_arsFlux_cfl`,
  `cellAverage_mem_invariantDomain_of_modal_cfl`.

## Source correspondence

- `main.tex`:
  - Section 3.1 (`\label{eqn:meaneqngen}`, `\label{eqn:defbordkappa}`, `\label{eqn:closesurface}`):
    `cellPerimeterWeight`, `SatisfiesSurfaceClosure`,
    `SatisfiesSurfaceClosure.sum_consistent_flux_eq_zero`,
    `SatisfiesSurfaceClosure.cellAverage_freeStream_eq`.
  - Section 3.2 (`\label{lem:bar}`, `\label{eqn:defubar}`, `\label{eqn:deflambar}`,
    `\label{eqn:expustar1}`, `\label{eqn:sumtildgamma}`, `\label{eqn:sequences}`,
    `\label{eqn:expustar}`):
    `normFaceWeight`, `sum_normFaceWeight`, `pseudoEquilibriumState`,
    `rusanov_balance_iff_eq_pseudoEquilibriumState`,
    `pseudoEquilibriumState_mem_of_two_mul_waveSpeed_le`,
    `exists_pseudoEquilibrium_of_continuousWithinAt`, `exists_pseudoEquilibrium_of_continuousOn`,
    `dyadicPseudoState`, `dyadicPseudoState_eq_closed_form`, `tendsto_dyadicPseudoState`,
    `not_exists_pseudoEquilibrium_of_unbounded_waveSpeed`.
  - Section 3.3 (`\label{thm:CFLHO}`, `\label{eqn:CFL}`, `\label{eq:convex_comb_un+1}`,
    `\label{eq:def_alpha_k}`, `\label{eqn:CFLmodal}`, `\label{eqn:qcbound}`):
    `faceIDPUpdate`, `cellAverage_next_eq_convex_comb`,
    `cellAverage_mem_invariantDomain_of_cfl`, `cellAverage_mem_invariantDomain_of_arsFlux_cfl`,
    `cellAverage_mem_invariantDomain_of_modal_cfl`,
    `cellAverage_mem_invariantDomain_of_local_cfl`.

## Formalization notes

- **Note B (Lemma 3.3 `\label{lem:bar}`, lines 524–605)**:
  Section 2 (`\label{eqn:maxwavespeed}`, `\label{eqn:Riemavg}`) imposes no continuity or local
  boundedness assumption on the maximum wave-speed functional $|\lambda|(u_L, u_R, n)$, whereas
  lines 601–605 of the proof of Lemma 3.3 assert that
  $u \mapsto \max_k |\lambda|(u, u_k^-, n_k^\kappa) + d(u, \partial B)^{-1}$ is continuous in the
  interior of $B$ and hence locally bounded near $u_0^\star = \sum_k \tilde{\gamma}_k^\kappa u_k^-$.
  Without local boundedness/continuity of $u \mapsto |\lambda|(u, u_k^-, n_k^\kappa)$ near
  $u_0^\star$, Lemma 3.3 is false even for 1D scalar linear advection $f(u) = u$ on $B = \mathbb{R}$
  (and on every compact interval $[0, 2]$) with $u^- = (0, 2)$, $u_0^\star = 1$, and a genuine
  Guermond–Popov wave-speed upper bound blowing up as $2 / |u_L - 1|$ away from $u_L = 1$
  (`not_exists_pseudoEquilibrium_of_unbounded_waveSpeed`). Conversely, the convex-fan identity
  `pseudoEquilibriumState_eq_sum_riemannFanAvg` shows that $u^\star(\lambda) \in B$ holds for all
  $\lambda \ge \max_k 2 |\lambda|(u_0^\star, u_k^-, n_k^\kappa)$ (`\lambda > 0`) on *any* convex
  invariant domain $B$ without requiring $B$ to be open or introducing $d(u, \partial B)^{-1}$, so
  `ContinuousWithinAt` of $u \mapsto |\lambda|(u, u_k^-, n_k^\kappa)$ at $u_0^\star$ within $B$
  (in particular `ContinuousOn` on $B$) suffices to restore Lemma 3.3 in full generality
  (`exists_pseudoEquilibrium_of_continuousWithinAt`, `exists_pseudoEquilibrium_of_continuousOn`).
-/

@[expose] public section

open Filter Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Topology

namespace Papers.arxiv_2203_05452

namespace NumericalAnalysis

/-! ### 1. Normalized Boundary Weights, Discrete Surface Closure, and Free-Stream Preservation -/

section BoundaryWeightsAndClosure

/-- Total cell perimeter weight $\mathcal{S}^\kappa = \sum_{k=1}^{N_f} s_k^\kappa$ of face
quadrature weights $s : \mathrm{Fin}\,N_f \to \mathbb{R}$. -/
def cellPerimeterWeight {Nf : ℕ} (s : Fin Nf → ℝ) : ℝ :=
  ∑ k : Fin Nf, s k

theorem cellPerimeterWeight_def {Nf : ℕ} (s : Fin Nf → ℝ) :
    cellPerimeterWeight s = ∑ k : Fin Nf, s k := rfl

@[simp, grind =]
theorem cellPerimeterWeight_zero {Nf : ℕ} : cellPerimeterWeight (0 : Fin Nf → ℝ) = 0 := by
  simp [cellPerimeterWeight_def]

/-- Perimeter weight of a constant face-weight family `fun _ : Fin Nf ↦ c` equals `Nf * c`. -/
theorem cellPerimeterWeight_const {Nf : ℕ} (c : ℝ) :
    cellPerimeterWeight (fun _ : Fin Nf ↦ c) = Nf * c := by
  simp [cellPerimeterWeight_def]

/-- When $N_f \ge 1$ and every face weight $s_k$ is strictly positive, `cellPerimeterWeight s > 0`.
-/
theorem cellPerimeterWeight_pos {Nf : ℕ} [NeZero Nf] {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) :
    0 < cellPerimeterWeight s :=
  Finset.sum_pos (fun k _ ↦ hs k) Finset.univ_nonempty

/-- Nonnegativity of `cellPerimeterWeight s` for nonnegative face weights. -/
theorem cellPerimeterWeight_nonneg {Nf : ℕ} {s : Fin Nf → ℝ} (hs : ∀ k, 0 ≤ s k) :
    0 ≤ cellPerimeterWeight s :=
  Finset.sum_nonneg fun k _ ↦ hs k

/-- Normalized boundary face weight $\tilde{\gamma}_k^\kappa = s_k^\kappa / \mathcal{S}^\kappa$. -/
noncomputable def normFaceWeight {Nf : ℕ} (s : Fin Nf → ℝ) (k : Fin Nf) : ℝ :=
  s k / cellPerimeterWeight s

theorem normFaceWeight_def {Nf : ℕ} (s : Fin Nf → ℝ) (k : Fin Nf) :
    normFaceWeight s k = s k / cellPerimeterWeight s := rfl

@[simp, grind =]
theorem normFaceWeight_zero {Nf : ℕ} (k : Fin Nf) :
    normFaceWeight (0 : Fin Nf → ℝ) k = 0 := by
  simp [normFaceWeight_def]

/-- Strict positivity of `normFaceWeight s k` when $N_f \ge 1$ and every $s_j > 0$. -/
theorem normFaceWeight_pos {Nf : ℕ} [NeZero Nf] {s : Fin Nf → ℝ} (hs : ∀ j, 0 < s j)
    (k : Fin Nf) : 0 < normFaceWeight s k :=
  div_pos (hs k) (cellPerimeterWeight_pos hs)

/-- Nonnegativity of `normFaceWeight s k` when every $s_j \ge 0$. -/
theorem normFaceWeight_nonneg {Nf : ℕ} {s : Fin Nf → ℝ} (hs : ∀ j, 0 ≤ s j) (k : Fin Nf) :
    0 ≤ normFaceWeight s k :=
  div_nonneg (hs k) (cellPerimeterWeight_nonneg hs)

/-- Unit-sum partition-of-unity identity $\sum_{k=1}^{N_f} \tilde{\gamma}_k^\kappa = 1$ for
strictly positive face weights on $N_f \ge 1$ faces. -/
@[simp, grind =]
theorem sum_normFaceWeight {Nf : ℕ} [NeZero Nf] {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) :
    ∑ k : Fin Nf, normFaceWeight s k = 1 := by
  simp_rw [normFaceWeight_def, ← Finset.sum_div]
  exact div_self (cellPerimeterWeight_pos hs).ne'

/-- Convex-combination closure under `normFaceWeight`: if $B \subseteq E$ is convex, $N_f \ge 1$,
$s_k > 0$, and every face state $u_k$ belongs to $B$, then $\sum_k \tilde{\gamma}_k u_k \in B$. -/
theorem sum_normFaceWeight_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {Nf : ℕ}
    [NeZero Nf] {B : Set E} (hB : Convex ℝ B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {u : Fin Nf → E} (hu : ∀ k, u k ∈ B) :
    (∑ k : Fin Nf, normFaceWeight s k • u k) ∈ B :=
  hB.sum_mem (fun k _ ↦ (normFaceWeight_pos hs k).le) (sum_normFaceWeight hs)
    fun k _ ↦ hu k

/-- Discrete geometric conservation / closed-surface condition
$\sum_{k=1}^{N_f} s_k^\kappa n_k^\kappa = 0$. -/
def SatisfiesSurfaceClosure {d Nf : ℕ} (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∑ k : Fin Nf, s k • n k = 0

@[simp, grind =]
theorem satisfiesSurfaceClosure_iff {d Nf : ℕ} (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) :
    SatisfiesSurfaceClosure s n ↔ ∑ k : Fin Nf, s k • n k = 0 := Iff.rfl

/-- Equivalence of `SatisfiesSurfaceClosure s n` with vanishing of the normalized normal sum
$\sum_k \tilde{\gamma}_k^\kappa n_k^\kappa = 0$ whenever `0 < cellPerimeterWeight s`. -/
theorem satisfiesSurfaceClosure_iff_normFaceWeight {d Nf : ℕ} {s : Fin Nf → ℝ}
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hS : 0 < cellPerimeterWeight s) :
    SatisfiesSurfaceClosure s n ↔ ∑ k : Fin Nf, normFaceWeight s k • n k = 0 := by
  rw [satisfiesSurfaceClosure_iff]
  have hfactor : (∑ k : Fin Nf, normFaceWeight s k • n k) =
      (cellPerimeterWeight s)⁻¹ • ∑ k : Fin Nf, s k • n k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [normFaceWeight_def, div_eq_inv_mul, mul_smul]
  rw [hfactor, smul_eq_zero, or_iff_right (inv_ne_zero hS.ne')]

namespace SatisfiesSurfaceClosure

/-- Coordinatewise form $\sum_k s_k n_{k,r} = 0$ of `SatisfiesSurfaceClosure`. -/
theorem sum_coord_eq_zero {d Nf : ℕ} {s : Fin Nf → ℝ} {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (r : Fin d) :
    ∑ k : Fin Nf, s k * n k r = 0 := by
  have hr := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) hcl
  simpa [PiLp.zero_apply] using hr

/-- Constant-state physical flux cancellation $\sum_k s_k (f(u) \cdot n_k) = 0$ on any closed
discrete cell contour. -/
theorem sum_smul_normalFlux_eq_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] {d Nf : ℕ}
    {s : Fin Nf → ℝ} {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (f : Fin d → E → E) (u : E) :
    ∑ k : Fin Nf, s k • normalFlux f (n k) u = 0 := by
  simp_rw [normalFlux_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← Finset.sum_smul, hcl.sum_coord_eq_zero r, zero_smul]

/-- Normalized constant-state physical flux cancellation
$\sum_k \tilde{\gamma}_k (f(u) \cdot n_k) = 0$ on any closed discrete cell contour. -/
theorem sum_normFaceWeight_normalFlux_eq_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {d Nf : ℕ} {s : Fin Nf → ℝ} {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (f : Fin d → E → E) (u : E) :
    ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) u = 0 := by
  have hfactor : (∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) u) =
      (cellPerimeterWeight s)⁻¹ • ∑ k : Fin Nf, s k • normalFlux f (n k) u := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [normFaceWeight_def, div_eq_inv_mul, mul_smul]
  rw [hfactor, hcl.sum_smul_normalFlux_eq_zero f u, smul_zero]

/-- Free-stream flux cancellation $\sum_k s_k h(u, u, n_k) = 0$ for any consistent two-point
numerical flux on $\Omega$. -/
theorem sum_consistent_flux_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {d Nf : ℕ}
    {Ω : Set E} {f : Fin d → E → E} {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    {s : Fin Nf → ℝ} {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (hcons : IsConsistentTwoPointFlux Ω f hFlux)
    {u : E} (hu : u ∈ Ω) (hn : ∀ k, ‖n k‖ = 1) :
    ∑ k : Fin Nf, s k • hFlux u u (n k) = 0 := by
  have hcongr : ∑ k : Fin Nf, s k • hFlux u u (n k) =
      ∑ k : Fin Nf, s k • normalFlux f (n k) u :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcons u hu (n k) (hn k)]
  rw [hcongr, hcl.sum_smul_normalFlux_eq_zero]

/-- Exact free-stream preservation of the forward-Euler cell-average scheme: a uniform state
$u \in \Omega$ remains unchanged over a closed discrete cell contour. -/
theorem cellAverage_freeStream_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {d Nf : ℕ}
    {Ω : Set E} {f : Fin d → E → E} {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    {s : Fin Nf → ℝ} {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (hcons : IsConsistentTwoPointFlux Ω f hFlux)
    {u : E} (hu : u ∈ Ω) (hn : ∀ k, ‖n k‖ = 1) (Δt : ℝ) :
    u - Δt • ∑ k : Fin Nf, s k • hFlux u u (n k) = u := by
  rw [hcl.sum_consistent_flux_eq_zero hcons hu hn, smul_zero, sub_zero]

end SatisfiesSurfaceClosure

end BoundaryWeightsAndClosure

/-! ### 2. Erratum B Counterexample: Failure of Unguarded Pseudo-Equilibrium Existence -/

section ErratumBCounterexample

/-- **Counterexample to Unguarded Pseudo-Equilibrium Existence**:
for 1D scalar linear advection $f(u) = u$ with two antipodal faces $n = (-1, 1)$, weights
$s = (1/2, 1/2)$, traces $u^- = (0, 2)$, and wave-speed bound
$\mathrm{waveSpeed}(u_L, u_R, n) = 1$ at $u_L = 1$ and $\max(1, 2 / |u_L - 1|)$ for $u_L \ne 1$,
every convex interval $[a, b]$ as well as $\mathbb{R}$ is a genuine Guermond–Popov invariant
domain and `SatisfiesSurfaceClosure s n` holds, yet no $(u^\star, \lambda^\star)$ with
$\lambda^\star > 0$ can satisfy both $\mathrm{waveSpeed}(u^\star, u_k^-, n_k) \le \lambda^\star$
and the Rusanov balance $\sum_k s_k h_{\lambda^\star}(u^\star, u_k^-, n_k) = 0$. -/
theorem not_exists_pseudoEquilibrium_of_unbounded_waveSpeed :
    let f : Fin 1 → ℝ → ℝ := fun _ u ↦ u
    let waveSpeed : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun uL _ _ ↦ if uL = 1 then 1 else max 1 (2 / |uL - 1|)
    let s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let n : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![-e0, e0]
    let uMinus : Fin 2 → ℝ := ![0, 2]
    IsInvariantDomain f waveSpeed univ ∧
      (∀ a b : ℝ, IsInvariantDomain f waveSpeed (Icc a b)) ∧
      (∀ k : Fin 2, 0 < s k) ∧
      (∀ k : Fin 2, ‖n k‖ = 1) ∧
      SatisfiesSurfaceClosure s n ∧
      (∀ k : Fin 2, uMinus k ∈ (univ : Set ℝ)) ∧
      ¬ ∃ (uStar lamStar : ℝ),
        0 < lamStar ∧
        (∀ k : Fin 2, waveSpeed uStar (uMinus k) (n k) ≤ lamStar) ∧
        ∑ k : Fin 2, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 := by
  intro f waveSpeed s e0 n uMinus
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have hf_eq : (fun i : Fin 1 ↦ fun u : ℝ ↦ e0 i * u) = f := by
    ext i u
    rw [Fin.eq_zero i]
    simp [e0, f, EuclideanSpace.single]
  have hws_ge_one : ∀ uL uR : ℝ, ∀ dir : EuclideanSpace ℝ (Fin 1), 1 ≤ waveSpeed uL uR dir := by
    intro uL uR dir
    dsimp only [waveSpeed]
    split_ifs
    · exact le_rfl
    · exact le_max_left 1 _
  have hinv_conv : ∀ {K : Set ℝ}, Convex ℝ K → IsInvariantDomain f waveSpeed K := by
    intro K hK
    have hbase := isInvariantDomain_linearTransport e0 hK
    rw [he0_norm] at hbase
    have hbase' : IsInvariantDomain f (fun _ _ _ ↦ (1 : ℝ)) K := by
      simpa [hf_eq] using hbase
    exact hbase'.mono_waveSpeed fun uL _ uR _ dir _ ↦ hws_ge_one uL uR dir
  have hs_pos : ∀ k : Fin 2, 0 < s k := by
    rw [Fin.forall_fin_two]; norm_num [s]
  have hn_norm : ∀ k : Fin 2, ‖n k‖ = 1 := by
    rw [Fin.forall_fin_two]
    exact ⟨by simp [n, norm_neg, he0_norm], by simp [n, he0_norm]⟩
  have hcl : SatisfiesSurfaceClosure s n := by
    rw [satisfiesSurfaceClosure_iff, Fin.sum_univ_two]
    simp only [s, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    module
  refine ⟨hinv_conv convex_univ, fun a b ↦ hinv_conv (convex_Icc a b), hs_pos, hn_norm, hcl,
    fun _ ↦ mem_univ _, ?_⟩
  rintro ⟨uStar, lamStar, hlam_pos, hbound, hbal⟩
  rw [Fin.sum_univ_two] at hbal
  simp only [s, n, uMinus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    rusanovDirFlux_def, normalFlux_neg, f, smul_eq_mul] at hbal
  rw [show normalFlux (fun _ (u : ℝ) ↦ u) e0 uStar = uStar by
      simp [e0, normalFlux_single],
    show normalFlux (fun _ (u : ℝ) ↦ u) e0 0 = 0 by
      simp [e0, normalFlux_single],
    show normalFlux (fun _ (u : ℝ) ↦ u) e0 2 = 2 by
      simp [e0, normalFlux_single]] at hbal
  have hprod : lamStar * (uStar - 1) = -1 := by linarith
  have hu_ne : uStar ≠ 1 := by
    intro hu1
    rw [hu1, sub_self, mul_zero] at hprod
    norm_num at hprod
  have hsub : uStar - 1 = -(1 / lamStar) := by
    apply mul_left_cancel₀ hlam_pos.ne'
    calc
      lamStar * (uStar - 1) = -1 := hprod
      _ = lamStar * -(1 / lamStar) := by field_simp [hlam_pos.ne']
  have habs : |uStar - 1| = 1 / lamStar := by
    rw [hsub, abs_neg, abs_of_pos (one_div_pos.mpr hlam_pos)]
  have hb0 := hbound 0
  simp only [waveSpeed, hu_ne, ↓reduceIte, habs] at hb0
  have htwo_lam : 2 * lamStar ≤ lamStar := by
    have hdiv : 2 / (1 / lamStar) = 2 * lamStar := by field_simp [hlam_pos.ne']
    rw [hdiv] at hb0
    exact (le_max_right 1 (2 * lamStar)).trans hb0
  linarith

end ErratumBCounterexample

/-! ### 3. Global Pseudo-Equilibrium State, Convex-Fan Identity, and Repaired Existence -/

section GlobalPseudoEquilibrium

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d Nf : ℕ}

/-- Global cellwise pseudo-equilibrium state
$u^\star(\lambda) = \sum_{k=1}^{N_f} \tilde{\gamma}_k^\kappa
(u_k^- - \lambda^{-1} f(u_k^-) \cdot n_k^\kappa)$. -/
noncomputable def pseudoEquilibriumState (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam : ℝ) : E :=
  ∑ k : Fin Nf, normFaceWeight s k • (uMinus k - lam⁻¹ • normalFlux f (n k) (uMinus k))

theorem pseudoEquilibriumState_def (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam : ℝ) :
    pseudoEquilibriumState f s n uMinus lam =
      ∑ k : Fin Nf,
        normFaceWeight s k • (uMinus k - lam⁻¹ • normalFlux f (n k) (uMinus k)) := rfl

@[simp, grind =]
theorem pseudoEquilibriumState_zero (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) :
    pseudoEquilibriumState f s n uMinus 0 = ∑ k : Fin Nf, normFaceWeight s k • uMinus k := by
  simp [pseudoEquilibriumState_def]

/-- Affine ray decomposition $u^\star(\lambda) = u_0^\star - \lambda^{-1} \sum_k \tilde{\gamma}_k
(f(u_k^-) \cdot n_k)$ around the boundary trace average $u_0^\star = \sum_k \tilde{\gamma}_k u_k^-$.
-/
theorem pseudoEquilibriumState_eq_sub (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam : ℝ) :
    pseudoEquilibriumState f s n uMinus lam =
      (∑ k : Fin Nf, normFaceWeight s k • uMinus k) -
        lam⁻¹ • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) := by
  rw [pseudoEquilibriumState_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_sub, smul_comm]

/-- On a closed cell contour with positive face weights, a constant trace $u_k^- \equiv u$ has
constant pseudo-equilibrium state $u^\star(\lambda) = u$ for every $\lambda \in \mathbb{R}$. -/
theorem pseudoEquilibriumState_const [NeZero Nf] (f : Fin d → E → E) {s : Fin Nf → ℝ}
    (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (u : E) (lam : ℝ) :
    pseudoEquilibriumState f s n (fun _ ↦ u) lam = u := by
  rw [pseudoEquilibriumState_eq_sub, hcl.sum_normFaceWeight_normalFlux_eq_zero, smul_zero, sub_zero,
    ← Finset.sum_smul, sum_normFaceWeight hs, one_smul]

/-- Exact linear residual identity for the Rusanov boundary sum: when $N_f \ge 1$, $s_k > 0$,
`SatisfiesSurfaceClosure s n`, and $\lambda \ne 0$,
$\sum_k s_k h_\lambda(u^\star, u_k^-, n_k) = (\mathcal{S}^\kappa \lambda / 2)
(u^\star - u^\star(\lambda))$. -/
theorem sum_rusanovDirFlux_eq_smul_sub_pseudoEquilibriumState [NeZero Nf] (f : Fin d → E → E)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (uMinus : Fin Nf → E) (uStar : E) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ∑ k : Fin Nf, s k • rusanovDirFlux f lam uStar (uMinus k) (n k) =
      (cellPerimeterWeight s * lam / 2) • (uStar - pseudoEquilibriumState f s n uMinus lam) := by
  have hS : cellPerimeterWeight s ≠ 0 := (cellPerimeterWeight_pos hs).ne'
  have hterm : ∀ k : Fin Nf,
      s k • rusanovDirFlux f lam uStar (uMinus k) (n k) =
        (2 : ℝ)⁻¹ • (s k • normalFlux f (n k) uStar) +
          (s k * lam / 2) • uStar -
          (cellPerimeterWeight s * lam / 2) •
            (normFaceWeight s k • (uMinus k - lam⁻¹ • normalFlux f (n k) (uMinus k))) := by
    intro k
    have hc1 : (cellPerimeterWeight s * lam / 2) * normFaceWeight s k = s k * lam / 2 := by
      rw [normFaceWeight_def]; field_simp [hS]
    have hc2 : (s k * lam / 2) * lam⁻¹ = s k * (2 : ℝ)⁻¹ := by field_simp [hlam]
    rw [rusanovDirFlux_def, smul_sub, smul_add, smul_smul, smul_smul, smul_sub, smul_smul,
      hc1, smul_sub, smul_smul, hc2]
    module
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hcl.sum_smul_normalFlux_eq_zero, smul_zero, zero_add, ← Finset.sum_smul,
    show (∑ k : Fin Nf, s k * lam / 2) = cellPerimeterWeight s * lam / 2 by
      rw [cellPerimeterWeight_def, Finset.sum_mul, Finset.sum_div],
    ← pseudoEquilibriumState_def, smul_sub]

/-- **Rusanov Flux Balance Equivalence**: for $N_f \ge 1$, $s_k > 0$, `SatisfiesSurfaceClosure s n`,
and $\lambda > 0$, the cellwise Rusanov balance $\sum_k s_k h_\lambda(u^\star, u_k^-, n_k) = 0$
holds if and only if $u^\star = \mathrm{pseudoEquilibriumState}\,f\,s\,n\,u^-\,\lambda$. -/
theorem rusanov_balance_iff_eq_pseudoEquilibriumState [NeZero Nf] (f : Fin d → E → E)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (uMinus : Fin Nf → E) (uStar : E) {lam : ℝ}
    (hlam : 0 < lam) :
    ∑ k : Fin Nf, s k • rusanovDirFlux f lam uStar (uMinus k) (n k) = 0 ↔
      uStar = pseudoEquilibriumState f s n uMinus lam := by
  have hcoeff : cellPerimeterWeight s * lam / 2 ≠ 0 := by
    positivity [cellPerimeterWeight_pos hs]
  rw [sum_rusanovDirFlux_eq_smul_sub_pseudoEquilibriumState f hs hcl uMinus uStar hlam.ne',
    smul_eq_zero, or_iff_right hcoeff, sub_eq_zero]

/-- **Convex Riemann-Fan Decomposition of `pseudoEquilibriumState`**: on a closed discrete cell
contour with $N_f \ge 1$ and $s_k > 0$, `pseudoEquilibriumState f s n uMinus lam` is the exact
`normFaceWeight`-convex combination of the Riemann fan averages
$\bar{u}(u_0^\star, u_k^-, n_k, \lambda^{-1})$ around $u_0^\star = \sum_i \tilde{\gamma}_i u_i^-$.
-/
theorem pseudoEquilibriumState_eq_sum_riemannFanAvg [NeZero Nf] (f : Fin d → E → E)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (uMinus : Fin Nf → E) (lam : ℝ) :
    pseudoEquilibriumState f s n uMinus lam =
      ∑ k : Fin Nf, normFaceWeight s k •
        riemannFanAvg f (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus k) (n k) lam⁻¹ := by
  let u₀ : E := ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  have hterm : ∀ k : Fin Nf,
      normFaceWeight s k • riemannFanAvg f u₀ (uMinus k) (n k) lam⁻¹ =
        (2 : ℝ)⁻¹ • (normFaceWeight s k • u₀) + (2 : ℝ)⁻¹ • (normFaceWeight s k • uMinus k) -
          lam⁻¹ • (normFaceWeight s k • normalFlux f (n k) (uMinus k)) +
          lam⁻¹ • (normFaceWeight s k • normalFlux f (n k) u₀) := fun k ↦ by
    rw [riemannFanAvg_def]; module
  change pseudoEquilibriumState f s n uMinus lam =
    ∑ k : Fin Nf, normFaceWeight s k • riemannFanAvg f u₀ (uMinus k) (n k) lam⁻¹
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [hcl.sum_normFaceWeight_normalFlux_eq_zero, smul_zero, add_zero, ← Finset.sum_smul,
    sum_normFaceWeight hs, one_smul, pseudoEquilibriumState_eq_sub]
  change u₀ - lam⁻¹ • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) =
    (2 : ℝ)⁻¹ • u₀ + (2 : ℝ)⁻¹ • u₀ -
      lam⁻¹ • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k)
  module

/-- **Openness-Free Invariant-Domain Membership of `pseudoEquilibriumState`**: over any real
module $E$ and any `IsInvariantDomain f waveSpeed B` (without requiring $B$ to be open or closed),
if $u_k^- \in B$ and $\lambda > 0$ satisfies $2\,\mathrm{waveSpeed}(u_0^\star, u_k^-, n_k)
\le \lambda$ for all $k$, then `pseudoEquilibriumState f s n uMinus lam ∈ B`. -/
theorem pseudoEquilibriumState_mem_of_two_mul_waveSpeed_le [NeZero Nf]
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    {lam : ℝ} (hlam : 0 < lam)
    (hge : ∀ k : Fin Nf,
      2 * waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus k) (n k) ≤ lam) :
    pseudoEquilibriumState f s n uMinus lam ∈ B := by
  let u₀ : E := ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  have hu₀ : u₀ ∈ B := sum_normFaceWeight_mem hB.convex hs hu
  rw [pseudoEquilibriumState_eq_sum_riemannFanAvg f hs hcl uMinus lam]
  refine sum_normFaceWeight_mem hB.convex hs fun k ↦
    hB.riemannFanAvg_mem hu₀ (hu k) (hn k) (inv_nonneg.mpr hlam.le) ?_
  have hmul := mul_le_mul_of_nonneg_left (hge k) (show (0 : ℝ) ≤ (2 * lam)⁻¹ by positivity)
  rwa [show (2 * lam)⁻¹ * (2 * waveSpeed u₀ (uMinus k) (n k)) =
      lam⁻¹ * waveSpeed u₀ (uMinus k) (n k) by field_simp [hlam.ne'],
    show (2 * lam)⁻¹ * lam = 1 / 2 by field_simp [hlam.ne']] at hmul

/-- **Algebraic Ray-Bounded Pseudo-Equilibrium Existence**: over any real module $E$, if
`IsInvariantDomain f waveSpeed B` and `waveSpeed (pseudoEquilibriumState ... lam) (uMinus k) (n k)`
is bounded above by $M$ for all $\lambda \ge L_0$ with `pseudoEquilibriumState ... lam ∈ B`, then
there exist $u^\star \in B$ and $\lambda^\star > 0$ satisfying the pseudo-equilibrium formula, wave
speed bound, and Rusanov flux balance. -/
theorem exists_pseudoEquilibrium_of_ray_bounded [NeZero Nf]
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    {L₀ M : ℝ}
    (hray : ∀ lam : ℝ, L₀ ≤ lam → pseudoEquilibriumState f s n uMinus lam ∈ B →
      ∀ k : Fin Nf, waveSpeed (pseudoEquilibriumState f s n uMinus lam) (uMinus k) (n k) ≤ M) :
    ∃ uStar ∈ B, ∃ lamStar : ℝ,
      0 < lamStar ∧
      uStar = pseudoEquilibriumState f s n uMinus lamStar ∧
      (∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamStar) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 := by
  let u₀ : E := ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  let W₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun k ↦ 2 * waveSpeed u₀ (uMinus k) (n k)
  let lamStar : ℝ := max (max 1 M) (max L₀ W₀)
  have hlam_pos : 0 < lamStar := lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 M).trans (le_max_left _ _))
  have hW₀_le : ∀ k : Fin Nf, 2 * waveSpeed u₀ (uMinus k) (n k) ≤ lamStar := fun k ↦
    (Finset.le_sup' (fun j ↦ 2 * waveSpeed u₀ (uMinus j) (n j)) (Finset.mem_univ k)).trans
      ((le_max_right L₀ W₀).trans (le_max_right _ _))
  have huStar_mem : pseudoEquilibriumState f s n uMinus lamStar ∈ B :=
    pseudoEquilibriumState_mem_of_two_mul_waveSpeed_le hB hs hn hcl hu hlam_pos hW₀_le
  have hL₀_le : L₀ ≤ lamStar := (le_max_left L₀ W₀).trans (le_max_right _ _)
  have hM_le : M ≤ lamStar := (le_max_right 1 M).trans (le_max_left _ _)
  refine ⟨pseudoEquilibriumState f s n uMinus lamStar, huStar_mem, lamStar, hlam_pos, rfl,
    fun k ↦ (hray lamStar hL₀_le huStar_mem k).trans hM_le, ?_⟩
  exact (rusanov_balance_iff_eq_pseudoEquilibriumState f hs hcl uMinus _ hlam_pos).mpr rfl

end GlobalPseudoEquilibrium

section GlobalPseudoEquilibriumTopological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d Nf : ℕ}

/-- **Pointwise Continuous Pseudo-Equilibrium Existence**:
if $B \subseteq E$ is a convex invariant domain (`IsInvariantDomain f waveSpeed B`) in a real
normed space $E$, $N_f \ge 1$, $s_k > 0$, $\lVert n_k \rVert = 1$, `SatisfiesSurfaceClosure s n`,
$u_k^- \in B$, and each $u \mapsto \mathrm{waveSpeed}(u, u_k^-, n_k)$ is continuous within $B$ at
$u_0^\star = \sum_i \tilde{\gamma}_i u_i^-$, then there exist $u^\star \in B$ and
$\lambda^\star > 0$ satisfying the pseudo-equilibrium formula, wave-speed bound, and Rusanov
flux balance. -/
theorem exists_pseudoEquilibrium_of_continuousWithinAt [NeZero Nf]
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    (hcont : ∀ k : Fin Nf,
      ContinuousWithinAt (fun u ↦ waveSpeed u (uMinus k) (n k)) B
        (∑ i : Fin Nf, normFaceWeight s i • uMinus i)) :
    ∃ uStar ∈ B, ∃ lamStar : ℝ,
      0 < lamStar ∧
      uStar = pseudoEquilibriumState f s n uMinus lamStar ∧
      (∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamStar) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 := by
  let u₀ : E := ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  let fluxSum : E := ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k)
  have htend_u : Tendsto (pseudoEquilibriumState f s n uMinus) atTop (𝓝 u₀) := by
    have heq : pseudoEquilibriumState f s n uMinus = fun lam : ℝ ↦ u₀ - lam⁻¹ • fluxSum := by
      ext lam; exact pseudoEquilibriumState_eq_sub f s n uMinus lam
    rw [heq]
    have hsmul : Tendsto (fun lam : ℝ ↦ lam⁻¹ • fluxSum) atTop (𝓝 ((0 : ℝ) • fluxSum)) :=
      tendsto_inv_atTop_zero.smul_const fluxSum
    rw [zero_smul] at hsmul
    simpa [u₀] using tendsto_const_nhds.sub hsmul
  let L_mem : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty
    fun k ↦ 2 * waveSpeed u₀ (uMinus k) (n k))
  have hev_B : ∀ᶠ lam : ℝ in atTop, pseudoEquilibriumState f s n uMinus lam ∈ B := by
    filter_upwards [Filter.eventually_ge_atTop L_mem] with lam hlam
    exact pseudoEquilibriumState_mem_of_two_mul_waveSpeed_le hB hs hn hcl hu
      (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)) fun k ↦
        (Finset.le_sup' (fun j ↦ 2 * waveSpeed u₀ (uMinus j) (n j)) (Finset.mem_univ k)).trans
          ((le_max_right _ _).trans hlam)
  have htend_within : Tendsto (pseudoEquilibriumState f s n uMinus) atTop (𝓝[B] u₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend_u, hev_B⟩
  let M : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun k ↦ waveSpeed u₀ (uMinus k) (n k)) + 1
  have hev_all : ∀ᶠ lam : ℝ in atTop, ∀ k : Fin Nf,
      waveSpeed (pseudoEquilibriumState f s n uMinus lam) (uMinus k) (n k) ≤ M := by
    rw [Filter.eventually_all]
    intro k
    have htend_k := (hcont k).tendsto.comp htend_within
    have hlt_M : waveSpeed u₀ (uMinus k) (n k) < M :=
      lt_add_of_le_of_pos
        (Finset.le_sup' (fun j ↦ waveSpeed u₀ (uMinus j) (n j)) (Finset.mem_univ k)) zero_lt_one
    filter_upwards [htend_k.eventually (gt_mem_nhds hlt_M)] with lam hlam
    exact le_of_lt hlam
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev_all
  exact exists_pseudoEquilibrium_of_ray_bounded hB hs hn hcl hu fun lam hlam _ ↦ hL₀ lam hlam

/-- **Continuous-On-Domain Pseudo-Equilibrium Existence**:
specialization of `exists_pseudoEquilibrium_of_continuousWithinAt` when each
$u \mapsto \mathrm{waveSpeed}(u, u_k^-, n_k)$ is continuous on $B$. -/
theorem exists_pseudoEquilibrium_of_continuousOn [NeZero Nf]
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    (hcont : ∀ k : Fin Nf, ContinuousOn (fun u ↦ waveSpeed u (uMinus k) (n k)) B) :
    ∃ uStar ∈ B, ∃ lamStar : ℝ,
      0 < lamStar ∧
      uStar = pseudoEquilibriumState f s n uMinus lamStar ∧
      (∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamStar) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 :=
  exists_pseudoEquilibrium_of_continuousWithinAt hB hs hn hcl hu fun k ↦
    (hcont k).continuousWithinAt (sum_normFaceWeight_mem hB.convex hs hu)

end GlobalPseudoEquilibriumTopological

/-! ### 3B. Dyadic Pseudo-Equilibrium Sequence and Cesàro–Toeplitz Limit -/

section DyadicPseudoSequence

section Algebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d Nf : ℕ}

/-- Dyadic Riemann-fan pseudo-equilibrium recurrence
$u_0^\star = \sum_k \tilde{\gamma}_k u_k^-$,
$u_{p+1}^\star = \sum_k \tilde{\gamma}_k \bar{u}(u_p^\star, u_k^-, n_k, (2 \lambda_{p+1})^{-1})$. -/
noncomputable def dyadicPseudoState (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam : ℕ → ℝ) (p : ℕ) : E :=
  Nat.rec (∑ k : Fin Nf, normFaceWeight s k • uMinus k)
    (fun q uq ↦ ∑ k : Fin Nf, normFaceWeight s k •
      riemannFanAvg f uq (uMinus k) (n k) (2 * lam (q + 1))⁻¹) p

theorem dyadicPseudoState_def (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam : ℕ → ℝ) (p : ℕ) :
    dyadicPseudoState f s n uMinus lam p =
      Nat.rec (∑ k : Fin Nf, normFaceWeight s k • uMinus k)
        (fun q uq ↦ ∑ k : Fin Nf, normFaceWeight s k •
          riemannFanAvg f uq (uMinus k) (n k) (2 * lam (q + 1))⁻¹) p := rfl

@[simp, grind =]
theorem dyadicPseudoState_zero (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam : ℕ → ℝ) :
    dyadicPseudoState f s n uMinus lam 0 = ∑ k : Fin Nf, normFaceWeight s k • uMinus k := rfl

@[simp, grind =]
theorem dyadicPseudoState_succ (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam : ℕ → ℝ) (p : ℕ) :
    dyadicPseudoState f s n uMinus lam (p + 1) =
      ∑ k : Fin Nf, normFaceWeight s k •
        riemannFanAvg f (dyadicPseudoState f s n uMinus lam p) (uMinus k) (n k)
          (2 * lam (p + 1))⁻¹ := rfl

/-- One-step affine simplification of `dyadicPseudoState` under `SatisfiesSurfaceClosure`:
$u_{p+1}^\star = \frac{1}{2} u_p^\star + \frac{1}{2} u_0^\star - (2 \lambda_{p+1})^{-1}
\sum_k \tilde{\gamma}_k (f(u_k^-) \cdot n_k)$. -/
theorem dyadicPseudoState_succ_eq [NeZero Nf] (f : Fin d → E → E) {s : Fin Nf → ℝ}
    (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (uMinus : Fin Nf → E) (lam : ℕ → ℝ) (p : ℕ) :
    dyadicPseudoState f s n uMinus lam (p + 1) =
      (2 : ℝ)⁻¹ • dyadicPseudoState f s n uMinus lam p +
        (2 : ℝ)⁻¹ • (∑ k : Fin Nf, normFaceWeight s k • uMinus k) -
        (2 * lam (p + 1))⁻¹ • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) := by
  let up := dyadicPseudoState f s n uMinus lam p
  rw [dyadicPseudoState_succ]
  have hterm : ∀ k : Fin Nf,
      normFaceWeight s k • riemannFanAvg f up (uMinus k) (n k) (2 * lam (p + 1))⁻¹ =
        (2 : ℝ)⁻¹ • (normFaceWeight s k • up) + (2 : ℝ)⁻¹ • (normFaceWeight s k • uMinus k) -
          (2 * lam (p + 1))⁻¹ • (normFaceWeight s k • normalFlux f (n k) (uMinus k)) +
          (2 * lam (p + 1))⁻¹ • (normFaceWeight s k • normalFlux f (n k) up) := fun k ↦ by
    rw [riemannFanAvg_def]; module
  change ∑ k : Fin Nf, normFaceWeight s k • riemannFanAvg f up (uMinus k) (n k)
      (2 * lam (p + 1))⁻¹ =
    (2 : ℝ)⁻¹ • up + (2 : ℝ)⁻¹ • (∑ k : Fin Nf, normFaceWeight s k • uMinus k) -
      (2 * lam (p + 1))⁻¹ • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [hcl.sum_normFaceWeight_normalFlux_eq_zero, smul_zero, add_zero, ← Finset.sum_smul,
    sum_normFaceWeight hs, one_smul]

/-- **Exact Dyadic Closed Form** of `dyadicPseudoState`:
$u_p^\star = u_0^\star - \big(\sum_{i=0}^{p-1} \frac{1}{2^{i+1} \lambda_{p-i}}\big)
\sum_k \tilde{\gamma}_k (f(u_k^-) \cdot n_k)$. -/
theorem dyadicPseudoState_eq_closed_form [NeZero Nf] (f : Fin d → E → E) {s : Fin Nf → ℝ}
    (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (uMinus : Fin Nf → E) (lam : ℕ → ℝ) (p : ℕ) :
    dyadicPseudoState f s n uMinus lam p =
      (∑ k : Fin Nf, normFaceWeight s k • uMinus k) -
        (∑ i : Fin p, 1 / ((2 : ℝ) ^ ((i : ℕ) + 1) * lam (p - (i : ℕ)))) •
          ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) := by
  induction p with
  | zero =>
    rw [dyadicPseudoState_zero, Fin.sum_univ_zero, zero_smul, sub_zero]
  | succ p ih =>
    rw [dyadicPseudoState_succ_eq f hs hcl uMinus lam p, ih, Fin.sum_univ_succ]
    have hhead : 1 / ((2 : ℝ) ^ ((0 : ℕ) + 1) * lam (p + 1 - 0)) = (2 * lam (p + 1))⁻¹ := by
      rw [zero_add, pow_one, Nat.sub_zero, one_div]
    have htail : (∑ j : Fin p,
        1 / ((2 : ℝ) ^ (((j.succ : Fin (p + 1)) : ℕ) + 1) * lam (p + 1 - (j.succ : ℕ)))) =
        (2 : ℝ)⁻¹ * ∑ j : Fin p, 1 / ((2 : ℝ) ^ ((j : ℕ) + 1) * lam (p - (j : ℕ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, Nat.succ_sub_succ_eq_sub, pow_succ']
      ring
    rw [Fin.val_zero, hhead, htail]
    module

/-- Invariant-domain preservation of every iterate `dyadicPseudoState f s n uMinus lam p` whenever
$\lambda_{q+1} > 0$ bounds `waveSpeed (u_q) (uMinus k) (n k)` for all $q < p$. -/
theorem dyadicPseudoState_mem [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B) {lam : ℕ → ℝ} {p : ℕ}
    (hlam_pos : ∀ q < p, 0 < lam (q + 1))
    (hge : ∀ q < p, ∀ k : Fin Nf,
      waveSpeed (dyadicPseudoState f s n uMinus lam q) (uMinus k) (n k) ≤ lam (q + 1)) :
    dyadicPseudoState f s n uMinus lam p ∈ B := by
  induction p with
  | zero =>
    rw [dyadicPseudoState_zero]
    exact sum_normFaceWeight_mem hB.convex hs hu
  | succ p ih =>
    have hup : dyadicPseudoState f s n uMinus lam p ∈ B :=
      ih (fun q hq ↦ hlam_pos q (Nat.lt_succ_of_lt hq))
        (fun q hq ↦ hge q (Nat.lt_succ_of_lt hq))
    have hp_pos : 0 < lam (p + 1) := hlam_pos p (Nat.lt_succ_self p)
    rw [dyadicPseudoState_succ]
    refine sum_normFaceWeight_mem hB.convex hs fun k ↦
      hB.riemannFanAvg_mem hup (hu k) (hn k) (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_left (hge p (Nat.lt_succ_self p) k)
      (show (0 : ℝ) ≤ (2 * lam (p + 1))⁻¹ by positivity)
    exact hmul.trans_eq (by field_simp [hp_pos.ne'])

end Algebraic

private lemma dyadic_sum_eq_geom_range (a : ℕ → ℝ) (p : ℕ) :
    (∑ i : Fin p, (1 / (2 : ℝ) ^ ((i : ℕ) + 1)) * a (p - (i : ℕ))) =
      ((2 : ℝ) ^ p)⁻¹ * ∑ k ∈ Finset.range p, (2 : ℝ) ^ k * a (k + 1) := by
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_).symm
  have hk_lt : (k : ℕ) < p := k.isLt
  have hrev1 : (Fin.revPerm k : ℕ) + 1 = p - (k : ℕ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hrev2 : p - (Fin.revPerm k : ℕ) = (k : ℕ) + 1 := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hpow : 1 / (2 : ℝ) ^ (p - (k : ℕ)) = ((2 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ (k : ℕ) := by
    have hsplit : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - (k : ℕ)) * (2 : ℝ) ^ (k : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
    rw [hsplit]
    field_simp
  rw [hrev1, hrev2, hpow, mul_assoc]

private lemma sum_range_two_pow_div (p : ℕ) :
    ((2 : ℝ) ^ p)⁻¹ * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) = 1 - ((2 : ℝ) ^ p)⁻¹ := by
  have hgeom : ∑ k ∈ Finset.range p, (2 : ℝ) ^ k = (2 : ℝ) ^ p - 1 := by
    have hg := geom_sum_eq (x := (2 : ℝ)) (by norm_num) p
    linarith
  rw [hgeom, mul_sub, inv_mul_cancel₀ (by positivity), mul_one]

/-- General dyadic Cesàro–Toeplitz limit: if $a_n \to L$ as $n \to \infty$, then
$\sum_{i=0}^{p-1} 2^{-(i+1)} a_{p-i} \to L$ as $p \to \infty$. -/
theorem tendsto_dyadic_cesaro {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun p : ℕ ↦ ∑ i : Fin p, (1 / (2 : ℝ) ^ ((i : ℕ) + 1)) * a (p - (i : ℕ)))
      atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ha_succ : Tendsto (fun k : ℕ ↦ a (k + 1)) atTop (𝓝 L) :=
    ha.comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_succ (ε / 2) (half_pos hε)
  let C : ℝ := ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * |a (k + 1) - L|
  have htend_tail : Tendsto (fun p : ℕ ↦ (C + |L|) * ((1 / 2 : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend_tail (ε / 2) (half_pos hε)
  refine ⟨max N N₁, fun p hp ↦ ?_⟩
  have hpN : N ≤ p := (le_max_left N N₁).trans hp
  have hpN₁ : N₁ ≤ p := (le_max_right N N₁).trans hp
  rw [Real.dist_eq, dyadic_sum_eq_geom_range]
  have hdiff : ((2 : ℝ) ^ p)⁻¹ * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * a (k + 1)) - L =
      ((2 : ℝ) ^ p)⁻¹ * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * (a (k + 1) - L)) -
        ((2 : ℝ) ^ p)⁻¹ * L := by
    have hlin : (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * (a (k + 1) - L)) =
        (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * a (k + 1)) -
          (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) * L := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hlin, mul_sub, ← mul_assoc, sum_range_two_pow_div]
    ring
  rw [hdiff]
  have hsplit_sum : ∑ k ∈ Finset.range p, (2 : ℝ) ^ k * (a (k + 1) - L) =
      (∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (a (k + 1) - L)) +
        ∑ j ∈ Finset.range (p - N), (2 : ℝ) ^ (N + j) * (a (N + j + 1) - L) := by
    conv_lhs => rw [← Nat.add_sub_of_le hpN, Finset.sum_range_add]
  have hbound_hi : |∑ j ∈ Finset.range (p - N), (2 : ℝ) ^ (N + j) * (a (N + j + 1) - L)| ≤
      (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) * (ε / 2) := by
    calc
      |∑ j ∈ Finset.range (p - N), (2 : ℝ) ^ (N + j) * (a (N + j + 1) - L)|
          ≤ ∑ j ∈ Finset.range (p - N), |(2 : ℝ) ^ (N + j) * (a (N + j + 1) - L)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (p - N), (2 : ℝ) ^ (N + j) * (ε / 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (le_of_lt (by simpa [Real.dist_eq] using hN (N + j) (Nat.le_add_right N j)))
              (by positivity)
      _ = (∑ j ∈ Finset.range (p - N), (2 : ℝ) ^ (N + j)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) * (ε / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
            conv_rhs => rw [← Nat.add_sub_of_le hpN, Finset.sum_range_add]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hbound_lo : |∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (a (k + 1) - L)| ≤ C :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_pos (by positivity)])
  have hinv_pos : (0 : ℝ) ≤ ((2 : ℝ) ^ p)⁻¹ := by positivity
  have htri : |((2 : ℝ) ^ p)⁻¹ * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * (a (k + 1) - L)) -
      ((2 : ℝ) ^ p)⁻¹ * L| ≤ (C + |L|) * ((1 / 2 : ℝ) ^ p) + ε / 2 := by
    calc
      |((2 : ℝ) ^ p)⁻¹ * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * (a (k + 1) - L)) -
          ((2 : ℝ) ^ p)⁻¹ * L|
          ≤ |((2 : ℝ) ^ p)⁻¹ * (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * (a (k + 1) - L))| +
              |((2 : ℝ) ^ p)⁻¹ * L| := abs_sub _ _
      _ = ((2 : ℝ) ^ p)⁻¹ * |∑ k ∈ Finset.range p, (2 : ℝ) ^ k * (a (k + 1) - L)| +
            ((2 : ℝ) ^ p)⁻¹ * |L| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hinv_pos]
      _ ≤ ((2 : ℝ) ^ p)⁻¹ * (C + (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) * (ε / 2)) +
            ((2 : ℝ) ^ p)⁻¹ * |L| := by
            gcongr
            rw [hsplit_sum]
            exact (abs_add_le _ _).trans (add_le_add hbound_lo hbound_hi)
      _ = (C + |L|) * ((2 : ℝ) ^ p)⁻¹ +
            (((2 : ℝ) ^ p)⁻¹ * ∑ k ∈ Finset.range p, (2 : ℝ) ^ k) * (ε / 2) := by ring
      _ ≤ (C + |L|) * ((1 / 2 : ℝ) ^ p) + 1 * (ε / 2) := by
            rw [sum_range_two_pow_div, one_div, inv_pow]
            gcongr
            linarith
      _ = (C + |L|) * ((1 / 2 : ℝ) ^ p) + ε / 2 := by ring
  have hC_nn : 0 ≤ C + |L| := add_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg L)
  have htail_lt : (C + |L|) * ((1 / 2 : ℝ) ^ p) < ε / 2 := by
    have hd := hN₁ p hpN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (by positivity))] at hd
    exact hd
  linarith

/-- Convergence of the dyadic inverse-wave-speed sum
$\sum_{i=0}^{p-1} \frac{1}{2^{i+1} \lambda_{p-i}} \to (\lambda^\star)^{-1}$ when $\lambda_n \to
\lambda^\star > 0$. -/
theorem tendsto_dyadic_inv_sum {lam : ℕ → ℝ} {lamStar : ℝ} (hpos : 0 < lamStar)
    (hlim : Tendsto lam atTop (𝓝 lamStar)) :
    Tendsto (fun p : ℕ ↦ ∑ i : Fin p, 1 / ((2 : ℝ) ^ ((i : ℕ) + 1) * lam (p - (i : ℕ))))
      atTop (𝓝 lamStar⁻¹) := by
  have hinv : Tendsto (fun n : ℕ ↦ (lam n)⁻¹) atTop (𝓝 lamStar⁻¹) := hlim.inv₀ hpos.ne'
  have hces := tendsto_dyadic_cesaro hinv
  refine hces.congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Convergence of `dyadicPseudoState f s n uMinus lam` to
`pseudoEquilibriumState f s n uMinus lamStar` when $\lambda_n \to \lambda^\star > 0$. -/
theorem tendsto_dyadicPseudoState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d Nf : ℕ} [NeZero Nf] (f : Fin d → E → E) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hcl : SatisfiesSurfaceClosure s n)
    (uMinus : Fin Nf → E) {lam : ℕ → ℝ} {lamStar : ℝ} (hpos : 0 < lamStar)
    (hlim : Tendsto lam atTop (𝓝 lamStar)) :
    Tendsto (dyadicPseudoState f s n uMinus lam) atTop
      (𝓝 (pseudoEquilibriumState f s n uMinus lamStar)) := by
  have heq : dyadicPseudoState f s n uMinus lam = fun p : ℕ ↦
      (∑ k : Fin Nf, normFaceWeight s k • uMinus k) -
        (∑ i : Fin p, 1 / ((2 : ℝ) ^ ((i : ℕ) + 1) * lam (p - (i : ℕ)))) •
          ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) := by
    ext p; exact dyadicPseudoState_eq_closed_form f hs hcl uMinus lam p
  rw [heq, pseudoEquilibriumState_eq_sub]
  exact tendsto_const_nhds.sub ((tendsto_dyadic_inv_sum hpos hlim).smul_const _)

end DyadicPseudoSequence

/-! ### 4. Main High-Order IDP Cell-Average Theorem and Modal CFL Corollary -/

section HighOrderIDPCellAverage

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d Nv Nf : ℕ}

/-- Face update state $\mathcal{U}_k^{\kappa,n} = u_k^- - \frac{\Delta t s_k^\kappa}{\beta_k^\kappa}
\big(h(u_k^-, u_k^+, n_k^\kappa) - h_{\lambda_k^\star}(u^\star_\kappa, u_k^-, n_k^\kappa)\big)$. -/
noncomputable def faceIDPUpdate (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) (Δt : ℝ) (s β : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (uStar : E)
    (lamLoc : Fin Nf → ℝ) (k : Fin Nf) : E :=
  uMinus k - (Δt * s k / β k) •
    (hFlux (uMinus k) (uPlus k) (n k) - rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k))

theorem faceIDPUpdate_def (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) (Δt : ℝ) (s β : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (uStar : E)
    (lamLoc : Fin Nf → ℝ) (k : Fin Nf) :
    faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc k =
      uMinus k - (Δt * s k / β k) •
        (hFlux (uMinus k) (uPlus k) (n k) -
          rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k)) := rfl

@[simp, grind =]
theorem faceIDPUpdate_zero_dt (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) (s β : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (uStar : E)
    (lamLoc : Fin Nf → ℝ) (k : Fin Nf) :
    faceIDPUpdate f hFlux 0 s β n uMinus uPlus uStar lamLoc k = uMinus k := by
  rw [faceIDPUpdate_def, zero_mul, zero_div, zero_smul, sub_zero]

/-- **Exact Convex-Combination Cell-Average Decomposition**:
whenever `uAvgNext = uAvg - Δt • ∑ k, s k • hFlux (uMinus k) (uPlus k) (n k)`, `uAvg` decomposes
via `uAvg = ∑ i, ν i • uVol i + ∑ k, β k • uMinus k` with `β k ≠ 0`, and the Rusanov boundary sum
vanishes (`∑ k, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) = 0`), the updated
cell average equals `∑ i, ν i • uVol i + ∑ k, β k • faceIDPUpdate ... k`. -/
theorem cellAverage_next_eq_convex_comb (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) {Δt : ℝ} {ν : Fin Nv → ℝ} {s β : Fin Nf → ℝ}
    (hβ_ne : ∀ k, β k ≠ 0) (n : Fin Nf → EuclideanSpace ℝ (Fin d))
    (uVol : Fin Nv → E) (uMinus uPlus : Fin Nf → E) {uAvg uAvgNext uStar : E}
    (lamLoc : Fin Nf → ℝ)
    (hmean : uAvgNext = uAvg - Δt • ∑ k : Fin Nf, s k • hFlux (uMinus k) (uPlus k) (n k))
    (hquad : uAvg = (∑ i : Fin Nv, ν i • uVol i) + ∑ k : Fin Nf, β k • uMinus k)
    (hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) = 0) :
    uAvgNext = (∑ i : Fin Nv, ν i • uVol i) +
      ∑ k : Fin Nf, β k • faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc k := by
  have hterm : ∀ k : Fin Nf,
      β k • faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc k =
        β k • uMinus k -
          (Δt * s k) • (hFlux (uMinus k) (uPlus k) (n k) -
            rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k)) := fun k ↦ by
    rw [faceIDPUpdate_def, smul_sub, smul_smul, mul_div_cancel₀ _ (hβ_ne k)]
  simp_rw [hterm, Finset.sum_sub_distrib, smul_sub, Finset.sum_sub_distrib, ← smul_smul,
    ← Finset.smul_sum]
  rw [hbal, smul_zero, sub_zero, hmean, hquad]
  module

/-- **Localized High-Order IDP Cell-Average Theorem**:
over any real module $E$, under `IsInvariantDomain f waveSpeed B`, `SatisfiesLeftInterfaceIDP f
waveSpeed B hFlux`, nonnegative volume weights `ν ≥ 0`, positive trace weights `β > 0` summing to
`1`, unit face normals, admissible cell and trace states in `B`, `uStar ∈ B`, positive local speeds
`lamLoc k > 0` bounding `waveSpeed uStar (uMinus k) (n k)` with localized Rusanov balance,
`0 ≤ Δt`, `0 ≤ s k`, and the localized CFL condition
`Δt * (s k / β k) * max (lamLoc k) (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2`, every updated
face state lies in `B`, `uAvgNext ∈ B`, and every quasiconcave functional `ψ` on `B` (`[NeZero Nf]`)
satisfies `cellQuasiconcaveBound ψ uVol (faceIDPUpdate ...) ≤ ψ uAvgNext`. -/
theorem cellAverage_mem_invariantDomain_of_local_cfl [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {ν : Fin Nv → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {s β : Fin Nf → ℝ} (hs : ∀ k, 0 ≤ s k) (hβ : ∀ k, 0 < β k)
    (hsum : (∑ i : Fin Nv, ν i) + ∑ k : Fin Nf, β k = 1)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    {uVol : Fin Nv → E} (huVol : ∀ i, uVol i ∈ B)
    {uMinus uPlus : Fin Nf → E} (huMinus : ∀ k, uMinus k ∈ B) (huPlus : ∀ k, uPlus k ∈ B)
    {uAvg uAvgNext uStar : E} (huStar : uStar ∈ B) {lamLoc : Fin Nf → ℝ}
    (hlam_pos : ∀ k, 0 < lamLoc k)
    (hlam_ge : ∀ k, waveSpeed uStar (uMinus k) (n k) ≤ lamLoc k)
    (hmean : uAvgNext = uAvg - Δt • ∑ k : Fin Nf, s k • hFlux (uMinus k) (uPlus k) (n k))
    (hquad : uAvg = (∑ i : Fin Nv, ν i • uVol i) + ∑ k : Fin Nf, β k • uMinus k)
    (hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) = 0)
    (hcfl : ∀ k : Fin Nf,
      Δt * (s k / β k) * max (lamLoc k) (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2) :
    (∀ k : Fin Nf, faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc k ∈ B) ∧
      uAvgNext ∈ B ∧
      ∀ ψ : E → ℝ, QuasiconcaveOn ℝ B ψ →
        cellQuasiconcaveBound ψ uVol
          (faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc) ≤ ψ uAvgNext := by
  have hface : ∀ k : Fin Nf,
      faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc k ∈ B := fun k ↦ by
    rw [faceIDPUpdate_def, show Δt * s k / β k = Δt * (s k / β k) by ring]
    exact mixed_flux_rusanov_update_mem hB hFlux_idp huStar (huMinus k) (huPlus k) (hn k)
      (hlam_pos k) (hlam_ge k) (mul_nonneg hΔt (div_nonneg (hs k) (hβ k).le)) (hcfl k)
  have hdecomp := cellAverage_next_eq_convex_comb f hFlux (fun k ↦ (hβ k).ne') n uVol
    uMinus uPlus lamLoc hmean hquad hbal
  have hcomb_mem : uAvgNext ∈ B := by
    rw [hdecomp]
    let w : Fin Nv ⊕ Fin Nf → ℝ := Sum.elim ν β
    let u : Fin Nv ⊕ Fin Nf → E :=
      Sum.elim uVol (faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc)
    have hw₀ : ∀ x ∈ (Finset.univ : Finset (Fin Nv ⊕ Fin Nf)), 0 ≤ w x := by
      rintro (i | k) _
      · exact hν i
      · exact (hβ k).le
    have hw₁ : ∑ x : Fin Nv ⊕ Fin Nf, w x = 1 := by
      simpa [w, Fintype.sum_sum_type] using hsum
    have huB : ∀ x ∈ (Finset.univ : Finset (Fin Nv ⊕ Fin Nf)), u x ∈ B := by
      rintro (i | k) _
      · exact huVol i
      · exact hface k
    have hsum_eq : ∑ x : Fin Nv ⊕ Fin Nf, w x • u x =
        (∑ i : Fin Nv, ν i • uVol i) +
          ∑ k : Fin Nf, β k • faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar lamLoc k := by
      simp [w, u, Fintype.sum_sum_type]
    rw [← hsum_eq]
    exact hB.convex.sum_mem hw₀ hw₁ huB
  refine ⟨hface, hcomb_mem, fun ψ hψ ↦ ?_⟩
  rw [hdecomp]
  exact (cellQuasiconcaveBound_le_convex_comb hψ hν (fun k ↦ (hβ k).le) hsum huVol hface).2

/-- **Main High-Order IDP Cell-Average Theorem**: specialization of
`cellAverage_mem_invariantDomain_of_local_cfl` to a global cell wave-speed bound `lamStar`. -/
theorem cellAverage_mem_invariantDomain_of_cfl [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {ν : Fin Nv → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {s β : Fin Nf → ℝ} (hs : ∀ k, 0 ≤ s k) (hβ : ∀ k, 0 < β k)
    (hsum : (∑ i : Fin Nv, ν i) + ∑ k : Fin Nf, β k = 1)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    {uVol : Fin Nv → E} (huVol : ∀ i, uVol i ∈ B)
    {uMinus uPlus : Fin Nf → E} (huMinus : ∀ k, uMinus k ∈ B) (huPlus : ∀ k, uPlus k ∈ B)
    {uAvg uAvgNext uStar : E} (huStar : uStar ∈ B) {lamStar : ℝ}
    (hlam_pos : 0 < lamStar) (hlam_ge : ∀ k, waveSpeed uStar (uMinus k) (n k) ≤ lamStar)
    (hmean : uAvgNext = uAvg - Δt • ∑ k : Fin Nf, s k • hFlux (uMinus k) (uPlus k) (n k))
    (hquad : uAvg = (∑ i : Fin Nv, ν i • uVol i) + ∑ k : Fin Nf, β k • uMinus k)
    (hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0)
    (hcfl : ∀ k : Fin Nf,
      Δt * (s k / β k) * max lamStar (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2) :
    (∀ k : Fin Nf,
        faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar (fun _ ↦ lamStar) k ∈ B) ∧
      uAvgNext ∈ B ∧
      ∀ ψ : E → ℝ, QuasiconcaveOn ℝ B ψ →
        cellQuasiconcaveBound ψ uVol
          (faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar (fun _ ↦ lamStar)) ≤ ψ uAvgNext :=
  cellAverage_mem_invariantDomain_of_local_cfl hB hFlux_idp hΔt hν hs hβ hsum hn huVol
    huMinus huPlus huStar (fun _ ↦ hlam_pos) hlam_ge hmean hquad hbal hcfl

end HighOrderIDPCellAverage

section HighOrderIDPSpecializations

/-- **IDP ARS High-Order Cell-Average Corollary**: combines `IsIDPARS.satisfiesInterfaceIDP` on a
Banach space $E$ with `cellAverage_mem_invariantDomain_of_cfl` for any `arsFlux`. -/
theorem cellAverage_mem_invariantDomain_of_arsFlux_cfl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {d Nv Nf : ℕ}
    [NeZero Nf] {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set E} {W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : IsInvariantDomain f waveSpeed B)
    (hW : IsApproxRiemannSolver B f waveSpeed W) (hidp : IsIDPARS waveSpeed B W)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {ν : Fin Nv → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {s β : Fin Nf → ℝ} (hs : ∀ k, 0 ≤ s k) (hβ : ∀ k, 0 < β k)
    (hsum : (∑ i : Fin Nv, ν i) + ∑ k : Fin Nf, β k = 1)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    {uVol : Fin Nv → E} (huVol : ∀ i, uVol i ∈ B)
    {uMinus uPlus : Fin Nf → E} (huMinus : ∀ k, uMinus k ∈ B) (huPlus : ∀ k, uPlus k ∈ B)
    {uAvg uAvgNext uStar : E} (huStar : uStar ∈ B) {lamStar : ℝ}
    (hlam_pos : 0 < lamStar) (hlam_ge : ∀ k, waveSpeed uStar (uMinus k) (n k) ≤ lamStar)
    (hmean : uAvgNext =
      uAvg - Δt • ∑ k : Fin Nf, s k • arsFlux f waveSpeed W (uMinus k) (uPlus k) (n k))
    (hquad : uAvg = (∑ i : Fin Nv, ν i • uVol i) + ∑ k : Fin Nf, β k • uMinus k)
    (hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0)
    (hcfl : ∀ k : Fin Nf,
      Δt * (s k / β k) * max lamStar (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2) :
    (∀ k : Fin Nf, faceIDPUpdate f (arsFlux f waveSpeed W) Δt s β n uMinus uPlus uStar
        (fun _ ↦ lamStar) k ∈ B) ∧
      uAvgNext ∈ B :=
  let hres := cellAverage_mem_invariantDomain_of_cfl hB
    (hidp.satisfiesInterfaceIDP hB.convex hW).1 hΔt hν hs hβ hsum hn huVol huMinus huPlus
    huStar hlam_pos hlam_ge hmean hquad hbal hcfl
  ⟨hres.1, hres.2.1⟩

/-- **Modal CFL Corollary**: combining the modal trace quadrature `modal_trace_s_div_beta_eq_sup'`
with `cellAverage_mem_invariantDomain_of_cfl`, under the modal CFL condition
`Δt * (sup_i ∑_j ∑_l s_l φ_j(x_l) φ_j(y_i)) * max lamStar (waveSpeed ...) ≤ 1 / 2`, every updated
face state and the updated cell average lie in `B` and satisfy all quasiconcave cell bounds. -/
theorem cellAverage_mem_invariantDomain_of_modal_cfl
    {E X : Type*} [AddCommGroup E] [Module ℝ E] {d Nv Np Nf : ℕ} [NeZero Nf]
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    {P : Submodule ℝ (X → ℝ)} (h1 : (1 : X → ℝ) ∈ P) (b : Module.Basis (Fin Np) ℝ P)
    {ϖ : Fin Nv → ℝ} (hϖ : ∀ i, 0 < ϖ i) (hϖ_sum : ∑ i : Fin Nv, ϖ i = 1)
    {y : Fin Nv → X}
    (hortho : ∀ i j : Fin Np,
      ∑ r : Fin Nv, ϖ r * (b i : X → ℝ) (y r) * (b j : X → ℝ) (y r) = if i = j then 1 else 0)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) (x : Fin Nf → X)
    (hNv : (Finset.univ : Finset (Fin Nv)).Nonempty)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    {uVol : Fin Nv → E} (huVol : ∀ i, uVol i ∈ B)
    {uMinus uPlus : Fin Nf → E} (huMinus : ∀ k, uMinus k ∈ B) (huPlus : ∀ k, uPlus k ∈ B)
    {uAvg uAvgNext uStar : E} (huStar : uStar ∈ B) {lamStar : ℝ}
    (hlam_pos : 0 < lamStar) (hlam_ge : ∀ k, waveSpeed uStar (uMinus k) (n k) ≤ lamStar)
    (hmean : uAvgNext = uAvg - Δt • ∑ k : Fin Nf, s k • hFlux (uMinus k) (uPlus k) (n k))
    (hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0)
    (hquad : let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
      let α := modalTraceAlpha ϖ φ s x y
      let ε := modalTraceEpsilon ϖ α
      let ν : Fin Nv → ℝ := fun i ↦ ϖ i - ε * α i
      let β : Fin Nf → ℝ := fun k ↦ ε * s k
      uAvg = (∑ i : Fin Nv, ν i • uVol i) + ∑ k : Fin Nf, β k • uMinus k)
    (hcfl : let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
      ∀ k : Fin Nf, Δt * Finset.univ.sup' hNv
        (fun i ↦ ∑ j : Fin Np, ∑ l : Fin Nf, s l * φ j (x l) * φ j (y i)) *
          max lamStar (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2) :
    let φ : Fin Np → X → ℝ := fun j z ↦ (b j : X → ℝ) z
    let α := modalTraceAlpha ϖ φ s x y
    let ε := modalTraceEpsilon ϖ α
    let β : Fin Nf → ℝ := fun k ↦ ε * s k
    (∀ k : Fin Nf,
        faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar (fun _ ↦ lamStar) k ∈ B) ∧
      uAvgNext ∈ B ∧
      ∀ ψ : E → ℝ, QuasiconcaveOn ℝ B ψ →
        cellQuasiconcaveBound ψ uVol
          (faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar (fun _ ↦ lamStar)) ≤ ψ uAvgNext := by
  have hm := modal_trace_s_div_beta_eq_sup' h1 b hϖ hϖ_sum hortho hs x hNv
  dsimp only at hm hquad hcfl ⊢
  obtain ⟨_, hν_nn, hβ_pos, hsum1, _, hs_div_β, hε_inv⟩ := hm
  refine cellAverage_mem_invariantDomain_of_cfl hB hFlux_idp hΔt hν_nn
    (fun k ↦ (hs k).le) hβ_pos hsum1 hn huVol huMinus huPlus huStar hlam_pos hlam_ge hmean hquad
    hbal fun k ↦ ?_
  rw [hs_div_β k, hε_inv]
  exact hcfl k

end HighOrderIDPSpecializations

end NumericalAnalysis

end Papers.arxiv_2203_05452

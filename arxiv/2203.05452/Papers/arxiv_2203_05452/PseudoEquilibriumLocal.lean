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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2203_05452.PseudoEquilibrium

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Fast Global and Localized Pseudo-Equilibrium Algorithms

Complete, `sorry`-free formalization of Section 3.5 (fast global pseudo-equilibrium sequence,
localized pseudo-equilibrium states, Lemma 3.5, and localized fast iterative convergence) of
Valentin Carlier and Florent Renac, *Invariant domain preserving high-order spectral discontinuous
approximations of hyperbolic systems* (`arXiv:2203.05452`),
together with a concrete non-vacuity witness for the 1D inviscid Burgers flux on a non-constant
cell trace.

## Main declarations

- **Fast global pseudo-equilibrium algorithm**: `fastInitialLambda1`, `fastTheta`,
  `one_half_mem_fastTheta_set`, `one_half_le_fastTheta`, `fastSeqLambda`, `fastSeqState`,
  `fastSeqLambda_monotone`, `fastSeqLambda_one_eq`, `pseudoEquilibriumState_mem_segment_of_le`,
  `fastSeqState_mem_segment_one`, `fastSeqState_stationary_of_lambda_eq`,
  `fastSeqState_one_mem_of_isClosed`, `tendsto_fastSeq_of_continuousOn_segment`.
- **Localized pseudo-equilibrium & Lemma 3.5**: `localPseudoEquilibriumState`,
  `localPseudoEquilibriumState_const`, `sum_rusanovDirFlux_local_eq`,
  `rusanov_local_balance_iff_eq_localPseudoEquilibriumState`,
  `localPseudoEquilibriumState_eq_convex_comb_of_le`,
  `localPseudoEquilibriumState_mem_convexHull`, `localFastSeqLambda`, `localFastSeqState`,
  `localFastSeqLambda_monotone`, `exists_localPseudoEquilibrium_of_continuousOn`,
  `tendsto_localFastSeq_of_continuousOn_convexHull`.
- **Concrete non-vacuity witness**: `burgers_pseudoEquilibrium_cfl_witness`.

## Source correspondence

- `main.tex`:
  - Section 3.5 (`\label{eqn:modifseq}`, `\label{eqn:locubar}`, `\label{eqn:loclambar}`,
    `\label{eqn:modifseq_loc}`, `\label{eqn:defustarloc}`, `\label{lem:barloc}`):
    `fastInitialLambda1`, `fastTheta`, `one_half_le_fastTheta`, `fastSeqLambda`, `fastSeqState`,
    `fastSeqState_stationary_of_lambda_eq`, `fastSeqState_one_mem_of_isClosed`,
    `tendsto_fastSeq_of_continuousOn_segment`, `localPseudoEquilibriumState`,
    `rusanov_local_balance_iff_eq_localPseudoEquilibriumState`,
    `localPseudoEquilibriumState_eq_convex_comb_of_le`,
    `exists_localPseudoEquilibrium_of_continuousOn`,
    `tendsto_localFastSeq_of_continuousOn_convexHull`.

## Formalization notes

- Inherits Note B from `PseudoEquilibrium.lean`:
  `exists_localPseudoEquilibrium_of_continuousOn` assumes continuity of
  $u \mapsto |\lambda|(u, u_k^-, n_k)$ on $B$, while `tendsto_fastSeq_of_continuousOn_segment` and
  `tendsto_localFastSeq_of_continuousOn_convexHull` assume continuity on the compact segment or
  convex hull traced by the iterates.
-/

@[expose] public section

open Filter Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Topology

namespace Papers.arxiv_2203_05452

namespace NumericalAnalysis

/-! ### 1. Fast Global Pseudo-Equilibrium Sequence -/

section FastGlobalSequence

section AlgebraicFast
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d Nf : ℕ}

/-- Initial upper wave-speed bound $\tilde{\lambda}_1 = \max_k \max(|\lambda|(u_k^-, u_k^+, n_k),
|\lambda|(u_0^\star, u_k^-, n_k))$ for the fast global pseudo-equilibrium iteration. -/
noncomputable def fastInitialLambda1 [NeZero Nf]
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) : ℝ :=
  let u₀ : E := ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    max (waveSpeed (uMinus k) (uPlus k) (n k)) (waveSpeed u₀ (uMinus k) (n k))

theorem fastInitialLambda1_def [NeZero Nf]
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) :
    fastInitialLambda1 waveSpeed s n uMinus uPlus =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        max (waveSpeed (uMinus k) (uPlus k) (n k))
          (waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus k) (n k)) := rfl

/-- Maximal admissible ray step $\vartheta = \sup \{ t \in [0, 1] \mid u_0^\star -
(t / \tilde{\lambda}_1) \sum_k \tilde{\gamma}_k (f(u_k^-) \cdot n_k) \in B \}$. -/
noncomputable def fastTheta (f : Fin d → E → E) (B : Set E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam1 : ℝ) : ℝ :=
  sSup {t ∈ Icc (0 : ℝ) 1 |
    (∑ i : Fin Nf, normFaceWeight s i • uMinus i) -
      (t / lam1) • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) ∈ B}

theorem fastTheta_def (f : Fin d → E → E) (B : Set E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lam1 : ℝ) :
    fastTheta f B s n uMinus lam1 =
      sSup {t ∈ Icc (0 : ℝ) 1 |
        (∑ i : Fin Nf, normFaceWeight s i • uMinus i) -
          (t / lam1) • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) ∈ B} := rfl

/-- **Unconditional Feasibility of $t = 1/2$ for `fastTheta`**: for *any* convex invariant
domain `IsInvariantDomain f waveSpeed B` (without requiring $B$ to be open or closed), if
$N_f \ge 1$, $s_k > 0$, $\lVert n_k \rVert = 1$, `SatisfiesSurfaceClosure s n`, $u_k^- \in B$, and
$\lambda_1 > 0$ satisfies $\mathrm{waveSpeed}(u_0^\star, u_k^-, n_k) \le \lambda_1$ for all $k$,
then $t = 1 / 2$ belongs to the feasible set of `fastTheta`, hence $1 / 2 \le \vartheta \le 1$.
-/
theorem one_half_mem_fastTheta_set [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hge : ∀ k : Fin Nf,
      waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus k) (n k) ≤ lam1) :
    (1 / 2 : ℝ) ∈ {t ∈ Icc (0 : ℝ) 1 |
      (∑ i : Fin Nf, normFaceWeight s i • uMinus i) -
        (t / lam1) • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) ∈ B} := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  have hmem := pseudoEquilibriumState_mem_of_two_mul_waveSpeed_le hB hs hn hcl hu
    (mul_pos two_pos hlam1) fun k ↦ mul_le_mul_of_nonneg_left (hge k) two_pos.le
  rw [pseudoEquilibriumState_eq_sub] at hmem
  rwa [show (1 / 2 : ℝ) / lam1 = (2 * lam1)⁻¹ by ring]

/-- Lower and upper bounds `1 / 2 ≤ fastTheta f B s n uMinus lam1 ≤ 1` under the hypotheses of
`one_half_mem_fastTheta_set`. -/
theorem one_half_le_fastTheta [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hge : ∀ k : Fin Nf,
      waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus k) (n k) ≤ lam1) :
    1 / 2 ≤ fastTheta f B s n uMinus lam1 ∧ fastTheta f B s n uMinus lam1 ≤ 1 := by
  let S := {t ∈ Icc (0 : ℝ) 1 |
    (∑ i : Fin Nf, normFaceWeight s i • uMinus i) -
      (t / lam1) • ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k) ∈ B}
  have hhalf : (1 / 2 : ℝ) ∈ S := one_half_mem_fastTheta_set hB hs hn hcl hu hlam1 hge
  have hbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  exact ⟨le_csSup hbdd hhalf, csSup_le ⟨1 / 2, hhalf⟩ fun _ ht ↦ ht.1.2⟩

/-- Fast global wave-speed sequence $\lambda_p$:
$\lambda_0 = \vartheta^{-1} \max_k |\lambda|(u_k^-, u_k^+, n_k)$ and
$\lambda_{p+1} = \max\big(\lambda_p, \vartheta^{-1} \max_k |\lambda|(u_p^\star, u_k^-, n_k)\big)$
with $u_p^\star = \mathrm{pseudoEquilibriumState}\,f\,s\,n\,u^-\,\lambda_p$ ($p \ge 1$) and
$u_0^\star = \sum_k \tilde{\gamma}_k u_k^-$. -/
noncomputable def fastSeqLambda [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E)
    (θ : ℝ) (p : ℕ) : ℝ :=
  Nat.rec
    (θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty fun k ↦ waveSpeed (uMinus k) (uPlus k) (n k))
    (fun q lq ↦
      let uq : E := if q = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
        else pseudoEquilibriumState f s n uMinus lq
      max lq (θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty fun k ↦ waveSpeed uq (uMinus k) (n k)))
    p

/-- Fast global pseudo-equilibrium state iterate $u_p^\star$ paired with `fastSeqLambda`. -/
noncomputable def fastSeqState [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E)
    (θ : ℝ) (p : ℕ) : E :=
  if p = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  else pseudoEquilibriumState f s n uMinus (fastSeqLambda f waveSpeed s n uMinus uPlus θ p)

theorem fastSeqLambda_def [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (p : ℕ) :
    fastSeqLambda f waveSpeed s n uMinus uPlus θ p =
      Nat.rec
        (θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty fun k ↦ waveSpeed (uMinus k) (uPlus k) (n k))
        (fun q lq ↦
          let uq : E := if q = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
            else pseudoEquilibriumState f s n uMinus lq
          max lq (θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty
            fun k ↦ waveSpeed uq (uMinus k) (n k))) p := rfl

theorem fastSeqState_def [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (p : ℕ) :
    fastSeqState f waveSpeed s n uMinus uPlus θ p =
      if p = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
      else pseudoEquilibriumState f s n uMinus
        (fastSeqLambda f waveSpeed s n uMinus uPlus θ p) := rfl

@[simp, grind =]
theorem fastSeqLambda_zero [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) :
    fastSeqLambda f waveSpeed s n uMinus uPlus θ 0 =
      θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty fun k ↦ waveSpeed (uMinus k) (uPlus k) (n k) :=
  rfl

@[simp, grind =]
theorem fastSeqState_zero [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) :
    fastSeqState f waveSpeed s n uMinus uPlus θ 0 =
      ∑ i : Fin Nf, normFaceWeight s i • uMinus i := rfl

@[simp, grind =]
theorem fastSeqState_succ [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (p : ℕ) :
    fastSeqState f waveSpeed s n uMinus uPlus θ (p + 1) =
      pseudoEquilibriumState f s n uMinus
        (fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1)) := rfl

/-- Step recurrence expressing `fastSeqLambda ... (p + 1)` via `fastSeqState ... p`. -/
theorem fastSeqLambda_succ [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (p : ℕ) :
    fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1) =
      max (fastSeqLambda f waveSpeed s n uMinus uPlus θ p)
        (θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty fun k ↦
          waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k) (n k)) := rfl

/-- Monotonicity of `fastSeqLambda` in `p`. -/
theorem fastSeqLambda_monotone [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) :
    Monotone (fastSeqLambda f waveSpeed s n uMinus uPlus θ) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- For `0 ≤ θ`, `fastSeqLambda` at step `1` equals `θ⁻¹ * fastInitialLambda1`. -/
theorem fastSeqLambda_one_eq [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    fastSeqLambda f waveSpeed s n uMinus uPlus θ 1 =
      θ⁻¹ * fastInitialLambda1 waveSpeed s n uMinus uPlus := by
  rw [fastSeqLambda_succ, fastSeqLambda_zero, fastSeqState_zero, fastInitialLambda1_def]
  let A : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ waveSpeed (uMinus k) (uPlus k) (n k)
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦
    waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus k) (n k)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun k ↦
      max (waveSpeed (uMinus k) (uPlus k) (n k))
        (waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus k) (n k))) =
      max A B := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k hk
      exact max_le_max (Finset.le_sup' (fun j ↦ waveSpeed (uMinus j) (uPlus j) (n j)) hk)
        (Finset.le_sup' (fun j ↦
          waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus j) (n j)) hk)
    · refine max_le (Finset.sup'_le _ _ fun k hk ↦ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
      · exact (le_max_left _ _).trans (Finset.le_sup' (fun j ↦
          max (waveSpeed (uMinus j) (uPlus j) (n j))
            (waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus j) (n j))) hk)
      · exact (le_max_right _ _).trans (Finset.le_sup' (fun j ↦
          max (waveSpeed (uMinus j) (uPlus j) (n j))
            (waveSpeed (∑ i : Fin Nf, normFaceWeight s i • uMinus i) (uMinus j) (n j))) hk)
  rw [hsup, mul_max_of_nonneg _ _ (inv_nonneg.mpr hθ)]

/-- Segment contraction property: whenever `0 < l₁ ≤ l₂`, `pseudoEquilibriumState ... l₂` lies
on the closed line segment `[u₀, pseudoEquilibriumState ... l₁]`. -/
theorem pseudoEquilibriumState_mem_segment_of_le (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hle : l₁ ≤ l₂) :
    pseudoEquilibriumState f s n uMinus l₂ ∈
      segment ℝ (∑ i : Fin Nf, normFaceWeight s i • uMinus i)
        (pseudoEquilibriumState f s n uMinus l₁) := by
  have hl₂ : 0 < l₂ := lt_of_lt_of_le hl₁ hle
  let t : ℝ := l₁ / l₂
  refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one hl₂).mpr hle), div_nonneg hl₁.le hl₂.le,
    sub_add_cancel 1 t, ?_⟩
  rw [pseudoEquilibriumState_eq_sub, pseudoEquilibriumState_eq_sub]
  have hc : t * l₁⁻¹ = l₂⁻¹ := by dsimp only [t]; field_simp [hl₁.ne', hl₂.ne']
  rw [smul_sub, smul_smul, hc]
  module

/-- When `0 < fastSeqLambda f waveSpeed s n uMinus uPlus θ 1` and $N_f \ge 1$, every iterate
`fastSeqState f waveSpeed s n uMinus uPlus θ (p + 1)` lies in
`segment ℝ u₀ (fastSeqState f waveSpeed s n uMinus uPlus θ 1)`. -/
theorem fastSeqState_mem_segment_one [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E)
    {θ : ℝ} (hl1_pos : 0 < fastSeqLambda f waveSpeed s n uMinus uPlus θ 1) (p : ℕ) :
    fastSeqState f waveSpeed s n uMinus uPlus θ (p + 1) ∈
      segment ℝ (∑ i : Fin Nf, normFaceWeight s i • uMinus i)
        (fastSeqState f waveSpeed s n uMinus uPlus θ 1) := by
  rw [fastSeqState_succ, fastSeqState_succ]
  exact pseudoEquilibriumState_mem_segment_of_le f s n uMinus hl1_pos
    (fastSeqLambda_monotone f waveSpeed s n uMinus uPlus θ (Nat.le_add_left 1 p))

/-- **Exact Finite-Step Stationarity of `fastSeqState`**: if
`fastSeqLambda ... (p + 2) = fastSeqLambda ... (p + 1)` with $N_f \ge 1$, $s_k > 0$,
`SatisfiesSurfaceClosure s n`, `0 < θ ≤ 1`, and positive speed at step `p + 1`, then
`fastSeqState ... (p + 2) = fastSeqState ... (p + 1)`, the wave-speed bound holds at step `p + 1`,
and the Rusanov balance holds at step `p + 1`. -/
theorem fastSeqState_stationary_of_lambda_eq [NeZero Nf] (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hcl : SatisfiesSurfaceClosure s n)
    (uMinus uPlus : Fin Nf → E) {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) {p : ℕ}
    (hl_pos : 0 < fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1))
    (heq : fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 2) =
      fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1)) :
    fastSeqState f waveSpeed s n uMinus uPlus θ (p + 2) =
        fastSeqState f waveSpeed s n uMinus uPlus θ (p + 1) ∧
      (∀ k : Fin Nf, waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ (p + 1))
        (uMinus k) (n k) ≤ fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1)) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux f (fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1))
        (fastSeqState f waveSpeed s n uMinus uPlus θ (p + 1)) (uMinus k) (n k) = 0 := by
  let lamP1 := fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1)
  let uP1 := fastSeqState f waveSpeed s n uMinus uPlus θ (p + 1)
  have hst : fastSeqState f waveSpeed s n uMinus uPlus θ (p + 2) = uP1 := by
    change pseudoEquilibriumState f s n uMinus
      (fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 2)) = uP1
    rw [heq]
    rfl
  have hbd : ∀ k : Fin Nf, waveSpeed uP1 (uMinus k) (n k) ≤ lamP1 := fun k ↦ by
    have hsup_le : θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ waveSpeed uP1 (uMinus j) (n j)) ≤ lamP1 := by
      have hm : max lamP1 (θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ waveSpeed uP1 (uMinus j) (n j))) = lamP1 := by
        simpa [lamP1, uP1, fastSeqLambda_succ] using heq
      exact le_of_max_le_right hm.le
    have hws_le : waveSpeed uP1 (uMinus k) (n k) ≤ θ * lamP1 := by
      have hsup_k := (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ waveSpeed uP1 (uMinus j) (n j)) (Finset.mem_univ k))
        (inv_nonneg.mpr hθ_pos.le)).trans hsup_le
      have hmul := mul_le_mul_of_nonneg_left hsup_k hθ_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul] at hmul
    exact hws_le.trans (mul_le_of_le_one_left hl_pos.le hθ_le)
  have hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f lamP1 uP1 (uMinus k) (n k) = 0 :=
    (rusanov_balance_iff_eq_pseudoEquilibriumState f hs hcl uMinus uP1 hl_pos).mpr rfl
  exact ⟨hst, hbd, hbal⟩

end AlgebraicFast

section TopologicalFast
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d Nf : ℕ}

/-- Attainment of `fastTheta`: when `B` is a closed invariant domain, $N_f \ge 1$, $s_k > 0$,
$\lVert n_k \rVert = 1$, `SatisfiesSurfaceClosure s n`, $u_k^- \in B$, and
`0 < fastInitialLambda1 waveSpeed s n uMinus uPlus`, the first iterate `fastSeqState ... 1` at
`θ = fastTheta ...` belongs to `B`. -/
theorem fastSeqState_one_mem_of_isClosed [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) (hB_closed : IsClosed B)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus uPlus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    (hlam1 : 0 < fastInitialLambda1 waveSpeed s n uMinus uPlus) :
    let lam1 := fastInitialLambda1 waveSpeed s n uMinus uPlus
    let θ := fastTheta f B s n uMinus lam1
    fastSeqState f waveSpeed s n uMinus uPlus θ 1 ∈ B := by
  intro lam1 θ
  let u₀ : E := ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  let fluxSum : E := ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | u₀ - (t / lam1) • fluxSum ∈ B}
  have hge0 : ∀ k : Fin Nf, waveSpeed u₀ (uMinus k) (n k) ≤ lam1 := fun k ↦
    (le_max_right _ _).trans (Finset.le_sup' (fun j ↦
      max (waveSpeed (uMinus j) (uPlus j) (n j)) (waveSpeed u₀ (uMinus j) (n j)))
      (Finset.mem_univ k))
  have hhalf : (1 / 2 : ℝ) ∈ S := one_half_mem_fastTheta_set hB hs hn hcl hu hlam1 hge0
  have hθ_bounds := one_half_le_fastTheta hB hs hn hcl hu hlam1 hge0
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_bounds.1
  have hS_closed : IsClosed S := by
    have hcont : Continuous fun t : ℝ ↦ u₀ - (t / lam1) • fluxSum :=
      continuous_const.sub ((continuous_id.div_const lam1).smul continuous_const)
    exact isClosed_Icc.inter (hB_closed.preimage hcont)
  have hθ_mem : θ ∈ S := hS_closed.csSup_mem ⟨1 / 2, hhalf⟩ ⟨1, fun _ ht ↦ ht.1.2⟩
  have hlam_one : fastSeqLambda f waveSpeed s n uMinus uPlus θ 1 = θ⁻¹ * lam1 :=
    fastSeqLambda_one_eq f waveSpeed s n uMinus uPlus hθ_pos.le
  rw [fastSeqState_succ, hlam_one, pseudoEquilibriumState_eq_sub,
    show (θ⁻¹ * lam1)⁻¹ = θ / lam1 by rw [mul_inv_rev, inv_inv, mul_comm, div_eq_mul_inv]]
  exact hθ_mem.2

/-- **Full Convergence Theorem for the Fast Global Sequence**:
if `B` is an invariant domain in a normed space `E`, $N_f \ge 1$, $s_k > 0$,
`SatisfiesSurfaceClosure s n`, $u_k^- \in B$, `0 < θ ≤ 1`, `0 < fastSeqLambda ... 1`,
`fastSeqState ... 1 ∈ B`, and each `u ↦ waveSpeed u (uMinus k) (n k)` is continuous on the compact
segment `segment ℝ u₀ (fastSeqState ... 1)`, then every iterate `fastSeqState ... p` lies in `B`,
`fastSeqLambda` converges monotonically to a finite limit `lamStar > 0`, `fastSeqState` converges
to `uStar = pseudoEquilibriumState ... lamStar ∈ B`, and `(uStar, lamStar)` satisfies the wave
speed bound and Rusanov flux balance. -/
theorem tendsto_fastSeq_of_continuousOn_segment [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hcl : SatisfiesSurfaceClosure s n)
    {uMinus uPlus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hl1_pos : 0 < fastSeqLambda f waveSpeed s n uMinus uPlus θ 1)
    (hu1_mem : fastSeqState f waveSpeed s n uMinus uPlus θ 1 ∈ B)
    (hcont : ∀ k : Fin Nf, ContinuousOn (fun u ↦ waveSpeed u (uMinus k) (n k))
      (segment ℝ (∑ i : Fin Nf, normFaceWeight s i • uMinus i)
        (fastSeqState f waveSpeed s n uMinus uPlus θ 1))) :
    (∀ p : ℕ, fastSeqState f waveSpeed s n uMinus uPlus θ p ∈ B) ∧
      ∃ uStar ∈ B, ∃ lamStar : ℝ,
        0 < lamStar ∧
        uStar = pseudoEquilibriumState f s n uMinus lamStar ∧
        Tendsto (fastSeqLambda f waveSpeed s n uMinus uPlus θ) atTop (𝓝 lamStar) ∧
        Tendsto (fastSeqState f waveSpeed s n uMinus uPlus θ) atTop (𝓝 uStar) ∧
        (∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamStar) ∧
        ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 := by
  let u₀ : E := ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  let u₁ : E := fastSeqState f waveSpeed s n uMinus uPlus θ 1
  let seg : Set E := segment ℝ u₀ u₁
  have hu₀_mem : u₀ ∈ B := sum_normFaceWeight_mem hB.convex hs hu
  have hseg_sub : seg ⊆ B := hB.convex.segment_subset hu₀_mem hu1_mem
  have hseg_compact : IsCompact seg := by
    change IsCompact (segment ℝ u₀ u₁)
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hu_seg : ∀ p : ℕ, fastSeqState f waveSpeed s n uMinus uPlus θ p ∈ seg := fun p ↦ by
    rcases p with _ | p
    · rw [fastSeqState_zero]; exact left_mem_segment ℝ u₀ u₁
    · exact fastSeqState_mem_segment_one f waveSpeed s n uMinus uPlus hl1_pos p
  have hu_mem : ∀ p : ℕ, fastSeqState f waveSpeed s n uMinus uPlus θ p ∈ B :=
    fun p ↦ hseg_sub (hu_seg p)
  have hseg_bdd : ∃ M : ℝ, ∀ k : Fin Nf, ∀ u ∈ seg, waveSpeed u (uMinus k) (n k) ≤ M := by
    have hex_k : ∀ k : Fin Nf, ∃ Mk : ℝ, ∀ u ∈ seg, waveSpeed u (uMinus k) (n k) ≤ Mk := by
      intro k
      obtain ⟨Mk, hMk⟩ := (hseg_compact.image_of_continuousOn (hcont k)).bddAbove
      exact ⟨Mk, fun u hu ↦ hMk ⟨u, hu, rfl⟩⟩
    choose Mk hMk using hex_k
    exact ⟨Finset.univ.sup' Finset.univ_nonempty Mk, fun k u hu ↦
      (hMk k u hu).trans (Finset.le_sup' Mk (Finset.mem_univ k))⟩
  obtain ⟨M, hM⟩ := hseg_bdd
  let L₁ := fastSeqLambda f waveSpeed s n uMinus uPlus θ 1
  have hlam_bdd : BddAbove (range (fastSeqLambda f waveSpeed s n uMinus uPlus θ)) := by
    refine ⟨max L₁ (θ⁻¹ * M), ?_⟩
    rintro _ ⟨p, rfl⟩
    induction p with
    | zero =>
      exact (fastSeqLambda_monotone f waveSpeed s n uMinus uPlus θ (Nat.zero_le 1)).trans
        (le_max_left _ _)
    | succ p ih =>
      rcases p with _ | p
      · exact le_max_left _ _
      · rw [fastSeqLambda_succ]
        refine max_le ih ?_
        refine (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun k _ ↦
          hM k _ (hu_seg (p + 1))) (inv_nonneg.mpr hθ_pos.le)).trans (le_max_right _ _)
  have hmono := fastSeqLambda_monotone f waveSpeed s n uMinus uPlus θ
  let lamStar := ⨆ p, fastSeqLambda f waveSpeed s n uMinus uPlus θ p
  have htend_lam : Tendsto (fastSeqLambda f waveSpeed s n uMinus uPlus θ) atTop (𝓝 lamStar) :=
    tendsto_atTop_ciSup hmono hlam_bdd
  have hlam_pos : 0 < lamStar := lt_of_lt_of_le hl1_pos (le_ciSup hlam_bdd 1)
  let fluxSum : E := ∑ k : Fin Nf, normFaceWeight s k • normalFlux f (n k) (uMinus k)
  let uStar : E := pseudoEquilibriumState f s n uMinus lamStar
  have htend_u : Tendsto (fastSeqState f waveSpeed s n uMinus uPlus θ) atTop (𝓝 uStar) := by
    have hev : ∀ᶠ p : ℕ in atTop,
        fastSeqState f waveSpeed s n uMinus uPlus θ p =
          u₀ - (fastSeqLambda f waveSpeed s n uMinus uPlus θ p)⁻¹ • fluxSum := by
      filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
      rw [fastSeqState_succ, pseudoEquilibriumState_eq_sub]
    rw [tendsto_congr' hev]
    change Tendsto (fun p : ℕ ↦ u₀ -
        (fastSeqLambda f waveSpeed s n uMinus uPlus θ p)⁻¹ • fluxSum) atTop (𝓝 uStar)
    have hinv := htend_lam.inv₀ hlam_pos.ne'
    have hsmul : Tendsto (fun p : ℕ ↦
        (fastSeqLambda f waveSpeed s n uMinus uPlus θ p)⁻¹ • fluxSum) atTop
        (𝓝 (lamStar⁻¹ • fluxSum)) := hinv.smul_const fluxSum
    rw [show uStar = u₀ - lamStar⁻¹ • fluxSum from
      pseudoEquilibriumState_eq_sub f s n uMinus lamStar]
    exact tendsto_const_nhds.sub hsmul
  have huStar_seg : uStar ∈ seg :=
    hseg_compact.isClosed.mem_of_tendsto htend_u (Filter.Eventually.of_forall hu_seg)
  have huStar_mem : uStar ∈ B := hseg_sub huStar_seg
  have hbd : ∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamStar := fun k ↦ by
    have hcont_k : Tendsto (fun p : ℕ ↦
        waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k) (n k))
        atTop (𝓝 (waveSpeed uStar (uMinus k) (n k))) :=
      ((hcont k).continuousWithinAt huStar_seg).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_u
          (Filter.Eventually.of_forall hu_seg))
    have hle_seq : ∀ p : ℕ,
        waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k) (n k) ≤
          fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1) := fun p ↦ by
      by_cases hnn : 0 ≤ waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p)
          (uMinus k) (n k)
      · have hk_sup : waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k) (n k) ≤
            θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦
              waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus j) (n j)) := by
          have hws_le := Finset.le_sup' (fun j ↦
            waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus j) (n j))
            (Finset.mem_univ k)
          calc
            waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k) (n k)
                = 1 * waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p)
                    (uMinus k) (n k) := (one_mul _).symm
            _ ≤ θ⁻¹ * waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p)
                    (uMinus k) (n k) :=
                  mul_le_mul_of_nonneg_right ((one_le_inv₀ hθ_pos).mpr hθ_le) hnn
            _ ≤ θ⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦
                  waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p)
                    (uMinus j) (n j)) :=
                mul_le_mul_of_nonneg_left hws_le (inv_nonneg.mpr hθ_pos.le)
        exact hk_sup.trans (le_max_right _ _)
      · have hneg : waveSpeed (fastSeqState f waveSpeed s n uMinus uPlus θ p)
            (uMinus k) (n k) ≤ 0 := le_of_not_ge hnn
        have hp_pos : 0 < fastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1) :=
          lt_of_lt_of_le hl1_pos (hmono (Nat.le_add_left 1 p))
        exact hneg.trans hp_pos.le
    exact le_of_tendsto_of_tendsto hcont_k (htend_lam.comp (tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall hle_seq)
  have hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 :=
    (rusanov_balance_iff_eq_pseudoEquilibriumState f hs hcl uMinus uStar hlam_pos).mpr rfl
  exact ⟨hu_mem, uStar, huStar_mem, lamStar, hlam_pos, rfl, htend_lam, htend_u, hbd, hbal⟩

end TopologicalFast

end FastGlobalSequence

/-! ### 2. Localized Pseudo-Equilibrium State, Convex Step, and Lemma 3.5 -/

section LocalizedPseudoEquilibrium

section AlgebraicLocal
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d Nf : ℕ}

/-- Localized cellwise pseudo-equilibrium state
$u^\star_\kappa(\lambda_\kappa) = \sum_{k=1}^{N_f} \frac{\tilde{\gamma}_k^\kappa \lambda_k}
{\sum_i \tilde{\gamma}_i^\kappa \lambda_i} \big(u_k^- - \lambda_k^{-1} f(u_k^-) \cdot
n_k^\kappa\big)$. -/
noncomputable def localPseudoEquilibriumState (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E)
    (lamLoc : Fin Nf → ℝ) : E :=
  let denom : ℝ := ∑ i : Fin Nf, normFaceWeight s i * lamLoc i
  ∑ k : Fin Nf, (normFaceWeight s k * lamLoc k / denom) •
    (uMinus k - (lamLoc k)⁻¹ • normalFlux f (n k) (uMinus k))

theorem localPseudoEquilibriumState_def (f : Fin d → E → E) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E) (lamLoc : Fin Nf → ℝ) :
    localPseudoEquilibriumState f s n uMinus lamLoc =
      (∑ k : Fin Nf, (normFaceWeight s k * lamLoc k /
          (∑ i : Fin Nf, normFaceWeight s i * lamLoc i)) •
        (uMinus k - (lamLoc k)⁻¹ • normalFlux f (n k) (uMinus k))) := rfl

/-- Specialization of `localPseudoEquilibriumState` to a constant speed `lamLoc k = lam` recovers
`pseudoEquilibriumState` whenever `lam ≠ 0`, `N_f ≥ 1`, and `∀ k, 0 < s k`. -/
theorem localPseudoEquilibriumState_const [NeZero Nf] (f : Fin d → E → E) {s : Fin Nf → ℝ}
    (hs : ∀ k, 0 < s k) (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus : Fin Nf → E)
    {lam : ℝ} (hlam : lam ≠ 0) :
    localPseudoEquilibriumState f s n uMinus (fun _ ↦ lam) =
      pseudoEquilibriumState f s n uMinus lam := by
  rw [localPseudoEquilibriumState_def, pseudoEquilibriumState_def]
  have hdenom : ∑ i : Fin Nf, normFaceWeight s i * lam = lam := by
    rw [← Finset.sum_mul, sum_normFaceWeight hs, one_mul]
  rw [hdenom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_cancel_right₀ _ hlam]

/-- Exact linear residual identity for the localized Rusanov boundary sum when $N_f \ge 1$,
$s_k > 0$, `SatisfiesSurfaceClosure s n`, and `lamLoc k > 0`. -/
theorem sum_rusanovDirFlux_local_eq [NeZero Nf] (f : Fin d → E → E) {s : Fin Nf → ℝ}
    (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (uMinus : Fin Nf → E) (uStar : E)
    {lamLoc : Fin Nf → ℝ} (hlam : ∀ k, 0 < lamLoc k) :
    ∑ k : Fin Nf, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) =
      ((cellPerimeterWeight s / 2) * ∑ i : Fin Nf, normFaceWeight s i * lamLoc i) •
        (uStar - localPseudoEquilibriumState f s n uMinus lamLoc) := by
  let denom : ℝ := ∑ i : Fin Nf, normFaceWeight s i * lamLoc i
  have hdenom_pos : 0 < denom :=
    Finset.sum_pos (fun i _ ↦ mul_pos (normFaceWeight_pos hs i) (hlam i)) Finset.univ_nonempty
  have hS : cellPerimeterWeight s ≠ 0 := (cellPerimeterWeight_pos hs).ne'
  have hterm : ∀ k : Fin Nf,
      s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) =
        (2 : ℝ)⁻¹ • (s k • normalFlux f (n k) uStar) +
          (s k * lamLoc k / 2) • uStar -
          ((cellPerimeterWeight s / 2) * denom) •
            ((normFaceWeight s k * lamLoc k / denom) •
              (uMinus k - (lamLoc k)⁻¹ • normalFlux f (n k) (uMinus k))) := fun k ↦ by
    have hc1 : ((cellPerimeterWeight s / 2) * denom) * (normFaceWeight s k * lamLoc k / denom) =
        s k * lamLoc k / 2 := by
      rw [normFaceWeight_def]; field_simp [hS, hdenom_pos.ne']
    have hc2 : (s k * lamLoc k / 2) * (lamLoc k)⁻¹ = s k * (2 : ℝ)⁻¹ := by
      field_simp [(hlam k).ne']
    rw [rusanovDirFlux_def, smul_sub, smul_add, smul_smul, smul_smul, smul_sub, smul_smul,
      hc1, smul_sub, smul_smul, hc2]
    module
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hcl.sum_smul_normalFlux_eq_zero, smul_zero, zero_add, ← Finset.sum_smul,
    show (∑ k : Fin Nf, s k * lamLoc k / 2) = (cellPerimeterWeight s / 2) * denom by
      dsimp only [denom]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [normFaceWeight_def]
      field_simp [hS],
    ← localPseudoEquilibriumState_def, smul_sub]

/-- **Localized Rusanov Flux Balance Equivalence**: for $N_f \ge 1$, $s_k > 0$,
`SatisfiesSurfaceClosure s n`, and `lamLoc k > 0`,
$\sum_k s_k h_{\lambda_k}(u^\star, u_k^-, n_k) = 0 \iff
u^\star = \mathrm{localPseudoEquilibriumState}\,f\,s\,n\,u^-\,\lambda$. -/
theorem rusanov_local_balance_iff_eq_localPseudoEquilibriumState [NeZero Nf] (f : Fin d → E → E)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) {n : Fin Nf → EuclideanSpace ℝ (Fin d)}
    (hcl : SatisfiesSurfaceClosure s n) (uMinus : Fin Nf → E) (uStar : E)
    {lamLoc : Fin Nf → ℝ} (hlam : ∀ k, 0 < lamLoc k) :
    ∑ k : Fin Nf, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) = 0 ↔
      uStar = localPseudoEquilibriumState f s n uMinus lamLoc := by
  have hdenom_pos : 0 < ∑ i : Fin Nf, normFaceWeight s i * lamLoc i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (normFaceWeight_pos hs i) (hlam i)) Finset.univ_nonempty
  have hcoeff : (cellPerimeterWeight s / 2) * ∑ i : Fin Nf, normFaceWeight s i * lamLoc i ≠ 0 := by
    positivity [cellPerimeterWeight_pos hs]
  rw [sum_rusanovDirFlux_local_eq f hs hcl uMinus uStar hlam, smul_eq_zero,
    or_iff_right hcoeff, sub_eq_zero]

/-- **Exact Convex-Combination Step Identity for `localPseudoEquilibriumState`**:
for any positive per-face speed vectors `0 < lamP k ≤ lamNext k` with $N_f \ge 1$ and $s_k > 0$,
`localPseudoEquilibriumState ... lamNext` is an explicit convex combination of
`localPseudoEquilibriumState ... lamP` and the boundary traces `(uMinus k)_k` with nonnegative
weights summing to `1`. -/
theorem localPseudoEquilibriumState_eq_convex_comb_of_le [NeZero Nf] (f : Fin d → E → E)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) (n : Fin Nf → EuclideanSpace ℝ (Fin d))
    (uMinus : Fin Nf → E) {lamP lamNext : Fin Nf → ℝ}
    (hlamP : ∀ k, 0 < lamP k) (hle : ∀ k, lamP k ≤ lamNext k) :
    let dp : ℝ := ∑ i : Fin Nf, normFaceWeight s i * lamP i
    let dnext : ℝ := ∑ i : Fin Nf, normFaceWeight s i * lamNext i
    localPseudoEquilibriumState f s n uMinus lamNext =
      (dp / dnext) • localPseudoEquilibriumState f s n uMinus lamP +
        ∑ k : Fin Nf, (normFaceWeight s k * (lamNext k - lamP k) / dnext) • uMinus k := by
  intro dp dnext
  have hdp_pos : 0 < dp :=
    Finset.sum_pos (fun i _ ↦ mul_pos (normFaceWeight_pos hs i) (hlamP i)) Finset.univ_nonempty
  have hlamNext : ∀ k, 0 < lamNext k := fun k ↦ lt_of_lt_of_le (hlamP k) (hle k)
  have hdnext_pos : 0 < dnext :=
    Finset.sum_pos (fun i _ ↦ mul_pos (normFaceWeight_pos hs i) (hlamNext i)) Finset.univ_nonempty
  have hd_diff : dnext • localPseudoEquilibriumState f s n uMinus lamNext -
      dp • localPseudoEquilibriumState f s n uMinus lamP =
      ∑ k : Fin Nf, (normFaceWeight s k * (lamNext k - lamP k)) • uMinus k := by
    rw [localPseudoEquilibriumState_def, localPseudoEquilibriumState_def, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : dnext * (normFaceWeight s k * lamNext k / dnext) = normFaceWeight s k * lamNext k :=
      mul_div_cancel₀ _ hdnext_pos.ne'
    have h2 : dp * (normFaceWeight s k * lamP k / dp) = normFaceWeight s k * lamP k :=
      mul_div_cancel₀ _ hdp_pos.ne'
    have h3 : (normFaceWeight s k * lamNext k) * (lamNext k)⁻¹ = normFaceWeight s k := by
      field_simp [(hlamNext k).ne']
    have h4 : (normFaceWeight s k * lamP k) * (lamP k)⁻¹ = normFaceWeight s k := by
      field_simp [(hlamP k).ne']
    rw [smul_smul, smul_smul, h1, h2, smul_sub, smul_sub, smul_smul, smul_smul, h3, h4]
    module
  have hscaled := congrArg (dnext⁻¹ • ·) hd_diff
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hdnext_pos.ne', one_smul, smul_smul, Finset.smul_sum]
    at hscaled
  have hfinal : localPseudoEquilibriumState f s n uMinus lamNext =
      (dnext⁻¹ * dp) • localPseudoEquilibriumState f s n uMinus lamP +
        ∑ k : Fin Nf, dnext⁻¹ • (normFaceWeight s k * (lamNext k - lamP k)) • uMinus k :=
    (add_eq_of_eq_sub' hscaled.symm).symm
  rw [hfinal, show dnext⁻¹ * dp = dp / dnext by ring]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, show dnext⁻¹ * (normFaceWeight s k * (lamNext k - lamP k)) =
    normFaceWeight s k * (lamNext k - lamP k) / dnext by ring]

/-- Whenever `0 < lamP k ≤ lamNext k`, `localPseudoEquilibriumState ... lamNext` lies in the convex
hull of `{localPseudoEquilibriumState ... lamP} ∪ Set.range uMinus`. -/
theorem localPseudoEquilibriumState_mem_convexHull [NeZero Nf] (f : Fin d → E → E)
    {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k) (n : Fin Nf → EuclideanSpace ℝ (Fin d))
    (uMinus : Fin Nf → E) {lamP lamNext : Fin Nf → ℝ}
    (hlamP : ∀ k, 0 < lamP k) (hle : ∀ k, lamP k ≤ lamNext k) :
    localPseudoEquilibriumState f s n uMinus lamNext ∈
      convexHull ℝ (insert (localPseudoEquilibriumState f s n uMinus lamP) (Set.range uMinus)) := by
  let uP := localPseudoEquilibriumState f s n uMinus lamP
  let dp : ℝ := ∑ i : Fin Nf, normFaceWeight s i * lamP i
  let dnext : ℝ := ∑ i : Fin Nf, normFaceWeight s i * lamNext i
  have hdp_pos : 0 < dp :=
    Finset.sum_pos (fun i _ ↦ mul_pos (normFaceWeight_pos hs i) (hlamP i)) Finset.univ_nonempty
  have hlamNext : ∀ k, 0 < lamNext k := fun k ↦ lt_of_lt_of_le (hlamP k) (hle k)
  have hdnext_pos : 0 < dnext :=
    Finset.sum_pos (fun i _ ↦ mul_pos (normFaceWeight_pos hs i) (hlamNext i)) Finset.univ_nonempty
  let w : Unit ⊕ Fin Nf → ℝ :=
    Sum.elim (fun _ ↦ dp / dnext) (fun k ↦ normFaceWeight s k * (lamNext k - lamP k) / dnext)
  let pts : Unit ⊕ Fin Nf → E := Sum.elim (fun _ ↦ uP) uMinus
  have hw₀ : ∀ x ∈ (Finset.univ : Finset (Unit ⊕ Fin Nf)), 0 ≤ w x := by
    rintro (_ | k) _
    · exact div_nonneg hdp_pos.le hdnext_pos.le
    · exact div_nonneg (mul_nonneg (normFaceWeight_pos hs k).le (sub_nonneg.mpr (hle k)))
        hdnext_pos.le
  have hw₁ : ∑ x : Unit ⊕ Fin Nf, w x = 1 := by
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    change dp / dnext + ∑ k : Fin Nf, normFaceWeight s k * (lamNext k - lamP k) / dnext = 1
    rw [← Finset.sum_div, ← add_div]
    refine (div_eq_one_iff_eq hdnext_pos.ne').mpr ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change dp + (dnext - dp) = dnext
    ring
  have hpts : ∀ x ∈ (Finset.univ : Finset (Unit ⊕ Fin Nf)),
      pts x ∈ convexHull ℝ (insert uP (Set.range uMinus)) := by
    rintro (_ | k) _
    · exact subset_convexHull ℝ _ (Set.mem_insert uP _)
    · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem uP ⟨k, rfl⟩)
  have hmem := (convex_convexHull ℝ (insert uP (Set.range uMinus))).sum_mem hw₀ hw₁ hpts
  have hcomb : ∑ x : Unit ⊕ Fin Nf, w x • pts x =
      (dp / dnext) • uP +
        ∑ k : Fin Nf, (normFaceWeight s k * (lamNext k - lamP k) / dnext) • uMinus k := by
    simp [w, pts, Fintype.sum_sum_type]
  rw [hcomb] at hmem
  simpa [uP, dp, dnext] using
    (localPseudoEquilibriumState_eq_convex_comb_of_le f hs n uMinus hlamP hle) ▸ hmem

/-- Per-face wave-speed sequence `localFastSeqLambda` for the localized fast iteration. -/
noncomputable def localFastSeqLambda (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E)
    (θ : ℝ) (p : ℕ) (k : Fin Nf) : ℝ :=
  Nat.rec
    (fun j ↦ θ⁻¹ * waveSpeed (uMinus j) (uPlus j) (n j))
    (fun q lq j ↦
      let uq : E := if q = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
        else localPseudoEquilibriumState f s n uMinus lq
      max (lq j) (θ⁻¹ * waveSpeed uq (uMinus j) (n j)))
    p k

/-- State iterate `localFastSeqState` paired with `localFastSeqLambda`. -/
noncomputable def localFastSeqState (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E)
    (θ : ℝ) (p : ℕ) : E :=
  if p = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
  else localPseudoEquilibriumState f s n uMinus
    (localFastSeqLambda f waveSpeed s n uMinus uPlus θ p)

theorem localFastSeqLambda_def (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (p : ℕ)
    (k : Fin Nf) :
    localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k =
      Nat.rec
        (fun j ↦ θ⁻¹ * waveSpeed (uMinus j) (uPlus j) (n j))
        (fun q lq j ↦
          let uq : E := if q = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
            else localPseudoEquilibriumState f s n uMinus lq
          max (lq j) (θ⁻¹ * waveSpeed uq (uMinus j) (n j))) p k := rfl

theorem localFastSeqState_def (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (p : ℕ) :
    localFastSeqState f waveSpeed s n uMinus uPlus θ p =
      if p = 0 then ∑ i : Fin Nf, normFaceWeight s i • uMinus i
      else localPseudoEquilibriumState f s n uMinus
        (localFastSeqLambda f waveSpeed s n uMinus uPlus θ p) := rfl

@[simp, grind =]
theorem localFastSeqState_zero (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) :
    localFastSeqState f waveSpeed s n uMinus uPlus θ 0 =
      ∑ i : Fin Nf, normFaceWeight s i • uMinus i := rfl

@[simp, grind =]
theorem localFastSeqState_succ (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (p : ℕ) :
    localFastSeqState f waveSpeed s n uMinus uPlus θ (p + 1) =
      localPseudoEquilibriumState f s n uMinus
        (localFastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1)) := rfl

/-- Monotonicity of `localFastSeqLambda` in the iteration index `p` for each face `k`. -/
theorem localFastSeqLambda_monotone (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (s : Fin Nf → ℝ)
    (n : Fin Nf → EuclideanSpace ℝ (Fin d)) (uMinus uPlus : Fin Nf → E) (θ : ℝ) (k : Fin Nf) :
    Monotone (fun p ↦ localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

end AlgebraicLocal

section TopologicalLocal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d Nf : ℕ}

/-- **Localized Pseudo-Equilibrium Existence**:
existence of $u^\star \in B$ and positive local speeds $\lambda^{\star k}_\kappa > 0$ satisfying
the localized pseudo-equilibrium formula, per-face wave-speed bounds, and localized Rusanov flux
balance whenever $B$ is a convex invariant domain in a real normed space $E$, $N_f \ge 1$,
$s_k > 0$, $\lVert n_k \rVert = 1$, `SatisfiesSurfaceClosure s n`, $u_k^- \in B$, and each
$u \mapsto \mathrm{waveSpeed}(u, u_k^-, n_k)$ is continuous on $B$. -/
theorem exists_localPseudoEquilibrium_of_continuousOn [NeZero Nf]
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hn : ∀ k, ‖n k‖ = 1)
    (hcl : SatisfiesSurfaceClosure s n) {uMinus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    (hcont : ∀ k : Fin Nf, ContinuousOn (fun u ↦ waveSpeed u (uMinus k) (n k)) B) :
    ∃ uStar ∈ B, ∃ lamLoc : Fin Nf → ℝ,
      (∀ k : Fin Nf, 0 < lamLoc k) ∧
      uStar = localPseudoEquilibriumState f s n uMinus lamLoc ∧
      (∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamLoc k) ∧
      ∑ k : Fin Nf, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) = 0 := by
  obtain ⟨uStar, huStar, lamStar, hlam_pos, hpeq, hbd, hbal⟩ :=
    exists_pseudoEquilibrium_of_continuousOn hB hs hn hcl hu hcont
  refine ⟨uStar, huStar, fun _ ↦ lamStar, fun _ ↦ hlam_pos, ?_, hbd, hbal⟩
  rw [hpeq, localPseudoEquilibriumState_const f hs n uMinus hlam_pos.ne']

/-- **Full Convergence of the Localized Fast Sequence**:
if `B` is an invariant domain in a real normed space `E`, $N_f \ge 1$, $s_k > 0$,
`SatisfiesSurfaceClosure s n`, $u_k^- \in B$, `0 < θ ≤ 1`,
`∀ k, 0 < localFastSeqLambda ... 1 k`, `localFastSeqState ... 1 ∈ B`, and each
`u ↦ waveSpeed u (uMinus k) (n k)` is continuous on the compact convex hull
`convexHull ℝ (insert (localFastSeqState ... 1) (Set.range uMinus))`, then every iterate
`localFastSeqState ... p` lies in `B`, each `localFastSeqLambda ... k` converges monotonically to a
finite `lamLoc k > 0`, and `localFastSeqState` converges to
`uStar = localPseudoEquilibriumState ... lamLoc ∈ B` satisfying the per-face wave-speed bounds and
localized Rusanov flux balance. -/
theorem tendsto_localFastSeq_of_continuousOn_convexHull [NeZero Nf] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    (hB : IsInvariantDomain f waveSpeed B) {s : Fin Nf → ℝ} (hs : ∀ k, 0 < s k)
    {n : Fin Nf → EuclideanSpace ℝ (Fin d)} (hcl : SatisfiesSurfaceClosure s n)
    {uMinus uPlus : Fin Nf → E} (hu : ∀ k, uMinus k ∈ B)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hl1_pos : ∀ k : Fin Nf, 0 < localFastSeqLambda f waveSpeed s n uMinus uPlus θ 1 k)
    (hu1_mem : localFastSeqState f waveSpeed s n uMinus uPlus θ 1 ∈ B)
    (hcont : ∀ k : Fin Nf, ContinuousOn (fun u ↦ waveSpeed u (uMinus k) (n k))
      (convexHull ℝ (insert (localFastSeqState f waveSpeed s n uMinus uPlus θ 1)
        (Set.range uMinus)))) :
    (∀ p : ℕ, localFastSeqState f waveSpeed s n uMinus uPlus θ p ∈ B) ∧
      ∃ uStar ∈ B, ∃ lamLoc : Fin Nf → ℝ,
        (∀ k : Fin Nf, 0 < lamLoc k) ∧
        uStar = localPseudoEquilibriumState f s n uMinus lamLoc ∧
        (∀ k : Fin Nf,
          Tendsto (fun p ↦ localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k)
            atTop (𝓝 (lamLoc k))) ∧
        Tendsto (localFastSeqState f waveSpeed s n uMinus uPlus θ) atTop (𝓝 uStar) ∧
        (∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamLoc k) ∧
        ∑ k : Fin Nf, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) = 0 := by
  let u₁ : E := localFastSeqState f waveSpeed s n uMinus uPlus θ 1
  let K : Set E := convexHull ℝ (insert u₁ (Set.range uMinus))
  have hK_sub : K ⊆ B := hB.convex.convexHull_subset_iff.mpr (Set.insert_subset hu1_mem
    (Set.range_subset_iff.mpr hu))
  have hK_fin : (insert u₁ (Set.range uMinus)).Finite :=
    (Set.finite_range uMinus).insert u₁
  have hK_compact : IsCompact K := hK_fin.isCompact_convexHull ℝ
  have hK_closed : IsClosed K := hK_fin.isClosed_convexHull ℝ
  have hu_K : ∀ p : ℕ, 1 ≤ p → localFastSeqState f waveSpeed s n uMinus uPlus θ p ∈ K := by
    intro p hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [localFastSeqState_succ]
    refine localPseudoEquilibriumState_mem_convexHull f hs n uMinus hl1_pos fun k ↦ ?_
    exact localFastSeqLambda_monotone f waveSpeed s n uMinus uPlus θ k (Nat.le_add_left 1 q)
  have hu_mem : ∀ p : ℕ, localFastSeqState f waveSpeed s n uMinus uPlus θ p ∈ B := fun p ↦ by
    rcases p with _ | p
    · rw [localFastSeqState_zero]; exact sum_normFaceWeight_mem hB.convex hs hu
    · exact hK_sub (hu_K (p + 1) (Nat.succ_pos p))
  have hK_bdd : ∃ M : ℝ, ∀ k : Fin Nf, ∀ u ∈ K, waveSpeed u (uMinus k) (n k) ≤ M := by
    have hex_k : ∀ k : Fin Nf, ∃ Mk : ℝ, ∀ u ∈ K, waveSpeed u (uMinus k) (n k) ≤ Mk := by
      intro k
      obtain ⟨Mk, hMk⟩ := (hK_compact.image_of_continuousOn (hcont k)).bddAbove
      exact ⟨Mk, fun u hu ↦ hMk ⟨u, hu, rfl⟩⟩
    choose Mk hMk using hex_k
    exact ⟨Finset.univ.sup' Finset.univ_nonempty Mk, fun k u hu ↦
      (hMk k u hu).trans (Finset.le_sup' Mk (Finset.mem_univ k))⟩
  obtain ⟨M, hM⟩ := hK_bdd
  let L₁ : Fin Nf → ℝ := fun k ↦ localFastSeqLambda f waveSpeed s n uMinus uPlus θ 1 k
  have hlam_bdd : ∀ k : Fin Nf,
      BddAbove (range (fun p ↦ localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k)) := by
    intro k
    refine ⟨max (L₁ k) (θ⁻¹ * M), ?_⟩
    rintro _ ⟨p, rfl⟩
    induction p with
    | zero =>
      exact (localFastSeqLambda_monotone f waveSpeed s n uMinus uPlus θ k (Nat.zero_le 1)).trans
        (le_max_left _ _)
    | succ p ih =>
      rcases p with _ | p
      · exact le_max_left _ _
      · change max (localFastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1) k)
          (θ⁻¹ * waveSpeed (localFastSeqState f waveSpeed s n uMinus uPlus θ (p + 1))
            (uMinus k) (n k)) ≤ max (L₁ k) (θ⁻¹ * M)
        refine max_le ih ?_
        exact (mul_le_mul_of_nonneg_left (hM k _ (hu_K (p + 1) (Nat.succ_pos p)))
          (inv_nonneg.mpr hθ_pos.le)).trans (le_max_right _ _)
  let lamLoc : Fin Nf → ℝ :=
    fun k ↦ ⨆ p, localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k
  have htend_lam : ∀ k : Fin Nf,
      Tendsto (fun p ↦ localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k)
        atTop (𝓝 (lamLoc k)) := fun k ↦
    tendsto_atTop_ciSup (localFastSeqLambda_monotone f waveSpeed s n uMinus uPlus θ k) (hlam_bdd k)
  have hlam_pos : ∀ k : Fin Nf, 0 < lamLoc k := fun k ↦
    lt_of_lt_of_le (hl1_pos k) (le_ciSup (hlam_bdd k) 1)
  let uStar : E := localPseudoEquilibriumState f s n uMinus lamLoc
  have htend_denom : Tendsto (fun p : ℕ ↦
      ∑ i : Fin Nf, normFaceWeight s i * localFastSeqLambda f waveSpeed s n uMinus uPlus θ p i)
      atTop (𝓝 (∑ i : Fin Nf, normFaceWeight s i * lamLoc i)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (htend_lam i)
  have hdenom_pos : 0 < ∑ i : Fin Nf, normFaceWeight s i * lamLoc i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (normFaceWeight_pos hs i) (hlam_pos i)) Finset.univ_nonempty
  have htend_u : Tendsto (localFastSeqState f waveSpeed s n uMinus uPlus θ) atTop (𝓝 uStar) := by
    have hev : ∀ᶠ p : ℕ in atTop,
        localFastSeqState f waveSpeed s n uMinus uPlus θ p =
          localPseudoEquilibriumState f s n uMinus
            (localFastSeqLambda f waveSpeed s n uMinus uPlus θ p) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
      rfl
    rw [tendsto_congr' hev]
    change Tendsto (fun p : ℕ ↦ ∑ k : Fin Nf,
        (normFaceWeight s k * localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k /
            ∑ i : Fin Nf,
              normFaceWeight s i * localFastSeqLambda f waveSpeed s n uMinus uPlus θ p i) •
          (uMinus k - (localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k)⁻¹ •
            normalFlux f (n k) (uMinus k))) atTop (𝓝 uStar)
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    have htend_w : Tendsto (fun p : ℕ ↦
        normFaceWeight s k * localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k /
          ∑ i : Fin Nf, normFaceWeight s i * localFastSeqLambda f waveSpeed s n uMinus uPlus θ p i)
        atTop (𝓝 (normFaceWeight s k * lamLoc k /
          ∑ i : Fin Nf, normFaceWeight s i * lamLoc i)) :=
      (tendsto_const_nhds.mul (htend_lam k)).div htend_denom hdenom_pos.ne'
    have htend_v : Tendsto (fun p : ℕ ↦
        uMinus k - (localFastSeqLambda f waveSpeed s n uMinus uPlus θ p k)⁻¹ •
          normalFlux f (n k) (uMinus k))
        atTop (𝓝 (uMinus k - (lamLoc k)⁻¹ • normalFlux f (n k) (uMinus k))) :=
      tendsto_const_nhds.sub (((htend_lam k).inv₀ (hlam_pos k).ne').smul_const _)
    exact htend_w.smul htend_v
  have huStar_K : uStar ∈ K := hK_closed.mem_of_tendsto htend_u
    ((Filter.eventually_ge_atTop 1).mono fun p hp ↦ hu_K p hp)
  have huStar_mem : uStar ∈ B := hK_sub huStar_K
  have hbd : ∀ k : Fin Nf, waveSpeed uStar (uMinus k) (n k) ≤ lamLoc k := fun k ↦ by
    have hcont_k : Tendsto (fun p : ℕ ↦
        waveSpeed (localFastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k) (n k))
        atTop (𝓝 (waveSpeed uStar (uMinus k) (n k))) :=
      ((hcont k).continuousWithinAt huStar_K).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_u
          ((Filter.eventually_ge_atTop 1).mono fun p hp ↦ hu_K p hp))
    have hle_seq : ∀ p : ℕ,
        waveSpeed (localFastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k) (n k) ≤
          localFastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1) k := fun p ↦ by
      by_cases hnn : 0 ≤ waveSpeed (localFastSeqState f waveSpeed s n uMinus uPlus θ p)
          (uMinus k) (n k)
      · have hk_le : waveSpeed (localFastSeqState f waveSpeed s n uMinus uPlus θ p) (uMinus k)
            (n k) ≤ θ⁻¹ * waveSpeed (localFastSeqState f waveSpeed s n uMinus uPlus θ p)
              (uMinus k) (n k) :=
          mul_le_mul_of_nonneg_right ((one_le_inv₀ hθ_pos).mpr hθ_le) hnn |>.trans_eq'
            (one_mul _)
        exact hk_le.trans (le_max_right _ _)
      · have hneg : waveSpeed (localFastSeqState f waveSpeed s n uMinus uPlus θ p)
            (uMinus k) (n k) ≤ 0 := le_of_not_ge hnn
        have hp_pos : 0 < localFastSeqLambda f waveSpeed s n uMinus uPlus θ (p + 1) k :=
          lt_of_lt_of_le (hl1_pos k)
            (localFastSeqLambda_monotone f waveSpeed s n uMinus uPlus θ k (Nat.le_add_left 1 p))
        exact hneg.trans hp_pos.le
    exact le_of_tendsto_of_tendsto hcont_k ((htend_lam k).comp (tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall hle_seq)
  have hbal : ∑ k : Fin Nf, s k • rusanovDirFlux f (lamLoc k) uStar (uMinus k) (n k) = 0 :=
    (rusanov_local_balance_iff_eq_localPseudoEquilibriumState f hs hcl uMinus uStar hlam_pos).mpr
      rfl
  exact ⟨hu_mem, uStar, huStar_mem, lamLoc, hlam_pos, rfl, htend_lam, htend_u, hbd, hbal⟩

end TopologicalLocal

end LocalizedPseudoEquilibrium

/-! ### 3. Concrete Non-Vacuity Witness (1D Burgers Non-Constant Cell Trace) -/

section ConcreteWitness

/-- **Concrete Non-Vacuity Witness**: for the 1D inviscid Burgers flux $f(u) = u^2 / 2$ on
$B = [0, 2] \subseteq \mathbb{R}$ with $N_v = 1$, $N_f = 2$, $s = (1/2, 1/2)$, antipodal normals
$n = (-1, 1)$, non-constant cell traces $u^- = (0, 2)$, $u^+ = (1, 1)$, $u_{\mathrm{vol}} = 1$,
$\nu = (1/2)$, and $\beta = (1/4, 1/4)$, `exists_pseudoEquilibrium_of_continuousOn` yields a
pseudo-equilibrium pair $(u^\star, \lambda^\star)$ for which
`cellAverage_mem_invariantDomain_of_cfl` certifies `uAvgNext ∈ [0, 2]` and the quasiconcave lower
bound for `ψ = id` at $\Delta t = (4 \lambda^\star)^{-1}$, alongside the explicit values
$u^\star = 1/2, \lambda^\star = 2, \Delta t = 1/8$. -/
theorem burgers_pseudoEquilibrium_cfl_witness :
    let f : Fin 1 → ℝ → ℝ := fun _ u ↦ u ^ 2 / 2
    let waveSpeed : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 2
    let B : Set ℝ := Icc 0 2
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let s : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let β : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let ν : Fin 1 → ℝ := ![1 / 2]
    let n : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![-e0, e0]
    let uVol : Fin 1 → ℝ := ![1]
    let uMinus : Fin 2 → ℝ := ![0, 2]
    let uPlus : Fin 2 → ℝ := ![1, 1]
    let hFlux := rusanovDirFlux f 2
    let uAvg : ℝ := (∑ i : Fin 1, ν i • uVol i) + ∑ k : Fin 2, β k • uMinus k
    let uAvgNextExp : ℝ :=
      uAvg - (1 / 8 : ℝ) • ∑ k : Fin 2, s k • hFlux (uMinus k) (uPlus k) (n k)
    uMinus 0 ≠ uMinus 1 ∧
      (∃ uStar ∈ B, ∃ lamStar : ℝ,
        0 < lamStar ∧
        uStar = pseudoEquilibriumState f s n uMinus lamStar ∧
        (∀ k : Fin 2, waveSpeed uStar (uMinus k) (n k) ≤ lamStar) ∧
        ∑ k : Fin 2, s k • rusanovDirFlux f lamStar uStar (uMinus k) (n k) = 0 ∧
        (let Δt := (4 * lamStar)⁻¹
         let uAvgNext := uAvg - Δt • ∑ k : Fin 2, s k • hFlux (uMinus k) (uPlus k) (n k)
         uAvgNext ∈ B ∧
           cellQuasiconcaveBound id uVol
             (faceIDPUpdate f hFlux Δt s β n uMinus uPlus uStar (fun _ ↦ lamStar)) ≤
               id uAvgNext)) ∧
      ((1 / 2 : ℝ) ∈ B ∧
        (1 / 2 : ℝ) = pseudoEquilibriumState f s n uMinus 2 ∧
        (∀ k : Fin 2, waveSpeed (1 / 2) (uMinus k) (n k) ≤ 2) ∧
        ∑ k : Fin 2, s k • rusanovDirFlux f 2 (1 / 2) (uMinus k) (n k) = 0 ∧
        uAvgNextExp ∈ B ∧
        cellQuasiconcaveBound id uVol
          (faceIDPUpdate f hFlux (1 / 8) s β n uMinus uPlus (1 / 2) (fun _ ↦ 2)) ≤
            id uAvgNextExp) := by
  intro f waveSpeed B e0 s β ν n uVol uMinus uPlus hFlux uAvg uAvgNextExp
  have hB : IsInvariantDomain f waveSpeed B :=
    (isInvariantDomain_burgers_Icc_zero 2).mono_waveSpeed fun uL huL uR huR _ _ ↦ by
      rw [maxWaveSpeedBounds_def]
      exact max_le (by rw [abs_of_nonneg huL.1]; exact huL.2)
        (by rw [abs_of_nonneg huR.1]; exact huR.2)
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have hs_pos : ∀ k : Fin 2, 0 < s k := by rw [Fin.forall_fin_two]; norm_num [s]
  have hβ_pos : ∀ k : Fin 2, 0 < β k := by rw [Fin.forall_fin_two]; norm_num [β]
  have hν_nn : ∀ i : Fin 1, 0 ≤ ν i := by rw [Fin.forall_fin_one]; norm_num [ν]
  have hsum : (∑ i : Fin 1, ν i) + ∑ k : Fin 2, β k = 1 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [ν, β]
  have hn_norm : ∀ k : Fin 2, ‖n k‖ = 1 := by
    rw [Fin.forall_fin_two]
    exact ⟨by simp [n, norm_neg, he0_norm], by simp [n, he0_norm]⟩
  have hcl : SatisfiesSurfaceClosure s n := by
    rw [satisfiesSurfaceClosure_iff, Fin.sum_univ_two]
    simp only [s, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    module
  have huVol_mem : ∀ i : Fin 1, uVol i ∈ B := by
    rw [Fin.forall_fin_one]; norm_num [B, uVol]
  have huMinus_mem : ∀ k : Fin 2, uMinus k ∈ B := by
    rw [Fin.forall_fin_two]; norm_num [B, uMinus]
  have huPlus_mem : ∀ k : Fin 2, uPlus k ∈ B := by
    rw [Fin.forall_fin_two]; norm_num [B, uPlus]
  have hcont : ∀ k : Fin 2, ContinuousOn (fun u ↦ waveSpeed u (uMinus k) (n k)) B := fun _ ↦
    continuousOn_const
  obtain ⟨uStar, huStar_mem, lamStar, hlam_pos, hpeq, hbd, hbal⟩ :=
    exists_pseudoEquilibrium_of_continuousOn hB hs_pos hn_norm hcl huMinus_mem hcont
  have hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux :=
    (hB.satisfiesInterfaceIDP_rusanovDirFlux (lam := 2) (by norm_num)
      fun _ _ _ _ _ _ ↦ le_rfl).1
  have hlam_ge_two : 2 ≤ lamStar := hbd 1
  have hΔt_cfl : ∀ k : Fin 2,
      (4 * lamStar)⁻¹ * (s k / β k) *
        max lamStar (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2 := by
    intro k
    have hmax_eq : max lamStar (waveSpeed (uMinus k) (uPlus k) (n k)) = lamStar :=
      max_eq_left hlam_ge_two
    have hratio : s k / β k = 2 := by fin_cases k <;> norm_num [s, β]
    rw [hmax_eq, hratio]
    have hmul : (4 * lamStar)⁻¹ * 2 * lamStar = 1 / 2 := by
      have : (4 : ℝ) = 2 * 2 := by norm_num
      field_simp [hlam_pos.ne']
      norm_num
    exact hmul.le
  have hmain := cellAverage_mem_invariantDomain_of_cfl hB hFlux_idp (by positivity) hν_nn
    (fun k ↦ (hs_pos k).le) hβ_pos hsum hn_norm huVol_mem huMinus_mem huPlus_mem huStar_mem
    hlam_pos hbd rfl rfl hbal hΔt_cfl
  have hexp_mem : (1 / 2 : ℝ) ∈ B := by norm_num [B]
  have hexp_peq : (1 / 2 : ℝ) = pseudoEquilibriumState f s n uMinus 2 := by
    rw [pseudoEquilibriumState_eq_sub, Fin.sum_univ_two, Fin.sum_univ_two]
    have hS : cellPerimeterWeight s = 1 := by
      rw [cellPerimeterWeight_def, Fin.sum_univ_two]; norm_num [s]
    simp only [normFaceWeight_def, hS, s, n, uMinus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, normalFlux_neg, f, smul_eq_mul, div_one]
    rw [show normalFlux (fun _ (u : ℝ) ↦ u ^ 2 / 2) e0 0 = 0 by simp [e0, normalFlux_single],
      show normalFlux (fun _ (u : ℝ) ↦ u ^ 2 / 2) e0 2 = 2 by
        simp [e0, normalFlux_single]; norm_num]
    norm_num
  have hexp_bd : ∀ k : Fin 2, waveSpeed (1 / 2) (uMinus k) (n k) ≤ 2 := fun _ ↦ le_rfl
  have hexp_bal : ∑ k : Fin 2, s k • rusanovDirFlux f 2 (1 / 2) (uMinus k) (n k) = 0 :=
    (rusanov_balance_iff_eq_pseudoEquilibriumState f hs_pos hcl uMinus (1 / 2) (by norm_num)).mpr
      hexp_peq
  have hexp_cfl : ∀ k : Fin 2,
      (1 / 8 : ℝ) * (s k / β k) * max 2 (waveSpeed (uMinus k) (uPlus k) (n k)) ≤ 1 / 2 := by
    intro k
    fin_cases k <;> norm_num [s, β, waveSpeed]
  have hexp_main := cellAverage_mem_invariantDomain_of_cfl hB hFlux_idp (by norm_num) hν_nn
    (fun k ↦ (hs_pos k).le) hβ_pos hsum hn_norm huVol_mem huMinus_mem huPlus_mem hexp_mem
    (by norm_num) hexp_bd rfl rfl hexp_bal hexp_cfl
  have hid_qc : QuasiconcaveOn ℝ B id := by
    intro r
    have hconv : Convex ℝ (B ∩ Ici r) := (convex_Icc (0 : ℝ) 2).inter (convex_Ici r)
    simpa [Set.inter_def, Set.mem_Ici] using hconv
  refine ⟨by norm_num [uMinus], ⟨uStar, huStar_mem, lamStar, hlam_pos, hpeq, hbd, hbal,
    hmain.2.1, hmain.2.2 id hid_qc⟩,
    hexp_mem, hexp_peq, hexp_bd, hexp_bal, hexp_main.2.1,
    hexp_main.2.2 id hid_qc⟩

end ConcreteWitness

end NumericalAnalysis

end Papers.arxiv_2203_05452

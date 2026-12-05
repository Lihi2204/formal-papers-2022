module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.Eigenvalues
public import Papers.arxiv_2208_06637.WeakMaximumPrinciples

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotone Iterative Method for Semilinear Elliptic Graph Equations (`arxiv-2208.06637`)

Upper and lower solutions method for semilinear elliptic equations on finite connected weighted
graphs $G = (V, E)$, covering both subgraph boundary value problems (Dirichlet and Neumann
boundary conditions) and whole-graph equations without boundary.

## Main declarations

- **Elliptic BVP predicates**: `IsEllipticBVPUpperSol`, `IsEllipticBVPLowerSol`,
  `IsEllipticBVPSol`.
- **Linear elliptic BVP solvability**: `linear_elliptic_bvp_exists_unique` (Lax–Milgram on
  $H_0^1(\bar{\Omega})$ for Dirichlet; Kron reduction and Neumann eigenfunction expansion for
  Neumann).
- **Elliptic BVP monotone method**: `elliptic_bvp_monotone_method`,
  `elliptic_bvp_monotone_method_lipschitz`.
- **Elliptic Cauchy predicates**: `IsEllipticCauchyUpperSol`, `IsEllipticCauchyLowerSol`,
  `IsEllipticCauchySol`.
- **Linear elliptic Cauchy solvability**: `linear_elliptic_cauchy_exists_unique` (Lax–Milgram on
  $H^1(V)$).
- **Elliptic Cauchy monotone method**: `elliptic_cauchy_monotone_method`.

## Source correspondence

Section 4.2 (Definitions at L1187/L1377, linear problems `\eqref{32}` and `\eqref{32c}`,
Theorem `\label{44}`, Remark `\label{L4}`, and Theorem `\label{44c}`) of
`sx1f.tex`, formalized under standard Lean axioms.

## Formalization Notes

In `sx1f.tex`, `\eqref{L3}` in Theorem `\label{44}` omits both the ordering constraint $u \ge v$
(which without ordering collapses $f(x, u) - f(x, v) = -M(u - v)$ to affine functions of slope
$-M$) and continuity of $f(x, \cdot)$ needed to pass to the limit in the monotone iteration
`T^m(u_low)` / `T^m(u_up)`; here `elliptic_bvp_monotone_method` formalizes the repaired ordered
one-sided Lipschitz and continuous statement (with both discrepancies witnessed in `Errata.lean`),
and `elliptic_bvp_monotone_method_lipschitz` proves Remark `\label{L4}`. In Theorem `\label{44c}`,
the concluding sentence prints $\bar{\Omega}$ in place of $V$; here the statement is formulated on
$V$ in accordance with its proof.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph
open scoped InnerProductSpace Topology

/-! ### Shared Analytic, Spectral, and Monotone-Iteration Helpers -/

section Helpers

private lemma graphIntegral_le_graphIntegral {V : Type*} (S : Finset V) {μ f g : V → ℝ}
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    graphIntegral μ S f ≤ graphIntegral μ S g :=
  Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hfg x hx) (hμ x hx)

private lemma graphIntegral_mul_indicator {V : Type*} [DecidableEq V] (S : Finset V)
    (μ f : V → ℝ) {x₀ : V} (hx₀ : x₀ ∈ S) :
    graphIntegral μ S (fun x ↦ (if x = x₀ then (1 : ℝ) else 0) * f x) = μ x₀ * f x₀ := by
  rw [graphIntegral_def, Finset.sum_eq_single x₀]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd hx₀ h

private lemma continuousOn_of_abs_sub_le {g : ℝ → ℝ} {s : Set ℝ} {M : ℝ} (hM : 0 < M)
    (hlip : ∀ u ∈ s, ∀ v ∈ s, |g u - g v| ≤ M * |u - v|) : ContinuousOn g s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / M, div_pos hε hM, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |g y - g x| ≤ M * |y - x| := hlip y hy x hx
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma laplacianV_sum {ι W : Type*} [Fintype W] (s : Finset ι) (ω : W → W → ℝ)
    (μ : W → ℝ) (f : ι → W → ℝ) (x : W) :
    laplacianV ω μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, laplacianV ω μ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfn, laplacianV_add, ih, Finset.sum_insert ha]

private lemma tendsto_mem_Icc {a b l : ℝ} {s : ℕ → ℝ}
    (ht : Filter.Tendsto s Filter.atTop (nhds l)) (hmem : ∀ m, s m ∈ Set.Icc a b) :
    l ∈ Set.Icc a b :=
  ⟨ge_of_tendsto ht (Filter.Eventually.of_forall fun m ↦ (hmem m).1),
    le_of_tendsto ht (Filter.Eventually.of_forall fun m ↦ (hmem m).2)⟩

private def iterSeq {V : Type*} (T : (V → ℝ) → (V → ℝ)) (u₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => T u₀
  | m + 1 => T (iterSeq T u₀ m)

private lemma monotone_iteration_on_finset {V : Type*} (S : Finset V)
    (T : (V → ℝ) → (V → ℝ)) {u_low u_up : V → ℝ}
    (hle : ∀ x ∈ S, u_low x ≤ u_up x)
    (hmono : ∀ v w : V → ℝ,
      (∀ x ∈ S, u_low x ≤ v x) → (∀ x ∈ S, v x ≤ w x) → (∀ x ∈ S, w x ≤ u_up x) →
      ∀ x ∈ S, T v x ≤ T w x)
    (hlow_step : ∀ x ∈ S, u_low x ≤ T u_low x) (hup_step : ∀ x ∈ S, T u_up x ≤ u_up x) :
    let u_low_seq := iterSeq T u_low
    let u_up_seq := iterSeq T u_up
    let u_min : V → ℝ := fun x ↦ ⨆ m : ℕ, u_low_seq m x
    let u_max : V → ℝ := fun x ↦ ⨅ m : ℕ, u_up_seq m x
    (∀ x ∈ S, Monotone (fun m ↦ u_low_seq m x)) ∧ (∀ x ∈ S, Antitone (fun m ↦ u_up_seq m x)) ∧
    (∀ m, ∀ x ∈ S,
      u_low x ≤ u_low_seq m x ∧ u_low_seq m x ≤ u_up_seq m x ∧ u_up_seq m x ≤ u_up x) ∧
    (∀ x ∈ S, Filter.Tendsto (fun m ↦ u_low_seq m x) Filter.atTop (nhds (u_min x))) ∧
    (∀ x ∈ S, Filter.Tendsto (fun m ↦ u_up_seq m x) Filter.atTop (nhds (u_max x))) ∧
    (∀ u : V → ℝ, (∀ x ∈ S, T u x = u x) → (∀ x ∈ S, u_low x ≤ u x ∧ u x ≤ u_up x) →
      ∀ x ∈ S, u_min x ≤ u x ∧ u x ≤ u_max x) := by
  intro u_low_seq u_up_seq u_min u_max
  have hord : ∀ m, ∀ x ∈ S, u_low x ≤ u_low_seq m x ∧ u_low_seq m x ≤ u_low_seq (m + 1) x ∧
      u_low_seq m x ≤ u_up_seq m x ∧ u_up_seq (m + 1) x ≤ u_up_seq m x ∧
      u_up_seq m x ≤ u_up x := by
    intro m; induction m with
    | zero =>
      have h13 := hmono u_low u_up (fun _ _ ↦ le_rfl) hle (fun _ _ ↦ le_rfl)
      have h12 := hmono u_low (T u_low) (fun _ _ ↦ le_rfl) hlow_step
        (fun x hx ↦ (h13 x hx).trans (hup_step x hx))
      have h45 := hmono (T u_up) u_up (fun x hx ↦ (hlow_step x hx).trans (h13 x hx)) hup_step
        (fun _ _ ↦ le_rfl)
      exact fun x hx ↦ ⟨hlow_step x hx, h12 x hx, h13 x hx, h45 x hx, hup_step x hx⟩
    | succ m ih =>
      have h1 : ∀ x ∈ S, u_low x ≤ u_low_seq (m + 1) x :=
        fun x hx ↦ (ih x hx).1.trans (ih x hx).2.1
      have h5 : ∀ x ∈ S, u_up_seq (m + 1) x ≤ u_up x :=
        fun x hx ↦ (ih x hx).2.2.2.1.trans (ih x hx).2.2.2.2
      have h3 := hmono (u_low_seq m) (u_up_seq m) (fun x hx ↦ (ih x hx).1)
        (fun x hx ↦ (ih x hx).2.2.1) (fun x hx ↦ (ih x hx).2.2.2.2)
      have h2 := hmono (u_low_seq m) (u_low_seq (m + 1)) (fun x hx ↦ (ih x hx).1)
        (fun x hx ↦ (ih x hx).2.1) (fun x hx ↦ (h3 x hx).trans (h5 x hx))
      have h4 := hmono (u_up_seq (m + 1)) (u_up_seq m) (fun x hx ↦ (h1 x hx).trans (h3 x hx))
        (fun x hx ↦ (ih x hx).2.2.2.1) (fun x hx ↦ (ih x hx).2.2.2.2)
      exact fun x hx ↦ ⟨h1 x hx, h2 x hx, h3 x hx, h4 x hx, h5 x hx⟩
  have hmono_low : ∀ x ∈ S, Monotone (fun m ↦ u_low_seq m x) :=
    fun x hx ↦ monotone_nat_of_le_succ fun m ↦ (hord m x hx).2.1
  have hanti_up : ∀ x ∈ S, Antitone (fun m ↦ u_up_seq m x) :=
    fun x hx ↦ antitone_nat_of_succ_le fun m ↦ (hord m x hx).2.2.2.1
  have htend_low : ∀ x ∈ S, Filter.Tendsto (fun m ↦ u_low_seq m x) Filter.atTop (nhds (u_min x)) :=
    fun x hx ↦ tendsto_atTop_ciSup (hmono_low x hx)
      ⟨u_up x, by rintro _ ⟨m, rfl⟩; exact (hord m x hx).2.2.1.trans (hord m x hx).2.2.2.2⟩
  have htend_up : ∀ x ∈ S, Filter.Tendsto (fun m ↦ u_up_seq m x) Filter.atTop (nhds (u_max x)) :=
    fun x hx ↦ tendsto_atTop_ciInf (hanti_up x hx)
      ⟨u_low x, by rintro _ ⟨m, rfl⟩; exact (hord m x hx).1.trans (hord m x hx).2.2.1⟩
  refine ⟨hmono_low, hanti_up, fun m x hx ↦ ⟨(hord m x hx).1, (hord m x hx).2.2.1,
    (hord m x hx).2.2.2.2⟩, htend_low, htend_up, fun u hTu hu x hx ↦ ?_⟩
  have hsand : ∀ m, ∀ y ∈ S, u_low_seq m y ≤ u y ∧ u y ≤ u_up_seq m y := by
    intro m; induction m with
    | zero =>
      have hl := hmono u_low u (fun _ _ ↦ le_rfl) (fun y hy ↦ (hu y hy).1) (fun y hy ↦ (hu y hy).2)
      have hr := hmono u u_up (fun y hy ↦ (hu y hy).1) (fun y hy ↦ (hu y hy).2) (fun _ _ ↦ le_rfl)
      exact fun y hy ↦ ⟨(hl y hy).trans_eq (hTu y hy), (hTu y hy).symm.trans_le (hr y hy)⟩
    | succ m ih =>
      have hl := hmono (u_low_seq m) u (fun y hy ↦ (hord m y hy).1)
        (fun y hy ↦ (ih y hy).1) (fun y hy ↦ (hu y hy).2)
      have hr := hmono u (u_up_seq m) (fun y hy ↦ (hu y hy).1)
        (fun y hy ↦ (ih y hy).2) (fun y hy ↦ (hord m y hy).2.2.2.2)
      exact fun y hy ↦ ⟨(hl y hy).trans_eq (hTu y hy), (hTu y hy).symm.trans_le (hr y hy)⟩
  exact ⟨le_of_tendsto (htend_low x hx) (Filter.Eventually.of_forall fun m ↦ (hsand m x hx).1),
    ge_of_tendsto (htend_up x hx) (Filter.Eventually.of_forall fun m ↦ (hsand m x hx).2)⟩

end Helpers

/-! ### Elliptic Boundary Value Problem: Definitions and Linear Solvability -/

section EllipticBVP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Ω : Finset V}
  {ω : V → V → ℝ} {μ : V → ℝ}

/-- An upper solution of $-\Delta_\Omega u = f(x, u)$ in $\Omega$,
$\mathcal{B}[u] = \phi$ on $\partial \Omega$. -/
def IsEllipticBVPUpperSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) : Prop :=
  (∀ x ∈ Ω, f x (u x) ≤ -laplacianOmega G Ω ω μ u x) ∧
    (∀ z ∈ vertexBoundary G Ω, φ z ≤ boundaryOp bc Ω ω μ u z)

lemma isEllipticBVPUpperSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) :
    IsEllipticBVPUpperSol G Ω ω μ bc f φ u =
      ((∀ x ∈ Ω, f x (u x) ≤ -laplacianOmega G Ω ω μ u x) ∧
        (∀ z ∈ vertexBoundary G Ω, φ z ≤ boundaryOp bc Ω ω μ u z)) := rfl
@[simp, grind =] lemma isEllipticBVPUpperSol_iff (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) :
    IsEllipticBVPUpperSol G Ω ω μ bc f φ u ↔
      (∀ x ∈ Ω, f x (u x) ≤ -laplacianOmega G Ω ω μ u x) ∧
        (∀ z ∈ vertexBoundary G Ω, φ z ≤ boundaryOp bc Ω ω μ u z) := Iff.rfl

/-- A lower solution of $-\Delta_\Omega u = f(x, u)$ in $\Omega$,
$\mathcal{B}[u] = \phi$ on $\partial \Omega$. -/
def IsEllipticBVPLowerSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) : Prop :=
  (∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x ≤ f x (u x)) ∧
    (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z ≤ φ z)

lemma isEllipticBVPLowerSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) :
    IsEllipticBVPLowerSol G Ω ω μ bc f φ u =
      ((∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x ≤ f x (u x)) ∧
        (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z ≤ φ z)) := rfl
@[simp, grind =] lemma isEllipticBVPLowerSol_iff (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) :
    IsEllipticBVPLowerSol G Ω ω μ bc f φ u ↔
      (∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x ≤ f x (u x)) ∧
        (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z ≤ φ z) := Iff.rfl

/-- A solution of $-\Delta_\Omega u = f(x, u)$ in $\Omega$,
$\mathcal{B}[u] = \phi$ on $\partial \Omega$. -/
def IsEllipticBVPSol (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) : Prop :=
  (∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x = f x (u x)) ∧
    (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z = φ z)

lemma isEllipticBVPSol_def (G : SimpleGraph V) (Ω : Finset V) (ω : V → V → ℝ) (μ : V → ℝ)
    (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) :
    IsEllipticBVPSol G Ω ω μ bc f φ u =
      ((∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x = f x (u x)) ∧
        (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z = φ z)) := rfl
@[simp, grind =] lemma isEllipticBVPSol_iff (G : SimpleGraph V) (Ω : Finset V)
    (ω : V → V → ℝ) (μ : V → ℝ) (bc : BoundaryCondition) (f : V → ℝ → ℝ) (φ u : V → ℝ) :
    IsEllipticBVPSol G Ω ω μ bc f φ u ↔
      (∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x = f x (u x)) ∧
        (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z = φ z) := Iff.rfl
lemma IsEllipticBVPSol.isUpperSol {bc : BoundaryCondition} {f : V → ℝ → ℝ} {φ u : V → ℝ}
    (hu : IsEllipticBVPSol G Ω ω μ bc f φ u) : IsEllipticBVPUpperSol G Ω ω μ bc f φ u :=
  ⟨fun x hx ↦ (hu.1 x hx).ge, fun z hz ↦ (hu.2 z hz).ge⟩
lemma IsEllipticBVPSol.isLowerSol {bc : BoundaryCondition} {f : V → ℝ → ℝ} {φ u : V → ℝ}
    (hu : IsEllipticBVPSol G Ω ω μ bc f φ u) : IsEllipticBVPLowerSol G Ω ω μ bc f φ u :=
  ⟨fun x hx ↦ (hu.1 x hx).le, fun z hz ↦ (hu.2 z hz).le⟩

private lemma linear_dirichlet_exists (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {M : ℝ} (hM : 0 < M) (F φ : V → ℝ) :
    ∃ u : V → ℝ, (∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x + M * u x = F x) ∧
      (∀ z ∈ vertexBoundary G Ω, u z = φ z) := by
  classical
  let H := H01SubgraphSpace G Ω ω μ hG hΩ
  let g : V → ℝ := fun x ↦ F x - M * φ x + laplacianOmega G Ω ω μ φ x
  let B_lin : H →ₗ[ℝ] H →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v ↦ graphIntegral μ (subgraphClosure G Ω)
      (fun x ↦ gradFormOmega G Ω ω μ u v x + M * (u x * v x)))
    (fun u₁ u₂ v ↦ by
      rw [← graphIntegral_add]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradFormOmega G Ω ω μ (⇑u₁ + ⇑u₂) ⇑v x + M * ((u₁ x + u₂ x) * v x) = _
      rw [gradFormOmega_add_left]; dsimp only [Pi.add_apply]; ring)
    (fun c u v ↦ by
      rw [smul_eq_mul, ← graphIntegral_smul]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradFormOmega G Ω ω μ (c • ⇑u) ⇑v x + M * (c * u x * v x) = _
      rw [gradFormOmega_smul_left]; dsimp only [Pi.smul_apply]; rw [smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      rw [← graphIntegral_add]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradFormOmega G Ω ω μ ⇑u (⇑v₁ + ⇑v₂) x + M * (u x * (v₁ x + v₂ x)) = _
      rw [gradFormOmega_add_right]; dsimp only [Pi.add_apply]; ring)
    (fun c u v ↦ by
      rw [smul_eq_mul, ← graphIntegral_smul]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradFormOmega G Ω ω μ ⇑u (c • ⇑v) x + M * (u x * (c * v x)) = _
      rw [gradFormOmega_smul_right]; dsimp only [Pi.smul_apply]; rw [smul_eq_mul]; ring)
  let B : H →L[ℝ] H →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B_lin).toContinuousLinearMap
  have hcoerc : IsCoercive B := by
    refine ⟨min 1 M, lt_min zero_lt_one hM, fun u ↦ ?_⟩
    change min 1 M * ‖u‖ * ‖u‖ ≤ graphIntegral μ (subgraphClosure G Ω)
      (fun x ↦ gradFormOmega G Ω ω μ u u x + M * (u x * u x))
    rw [mul_assoc, ← sq, h01SubgraphSpace_norm_sq_eq, ← graphIntegral_smul]
    refine graphIntegral_le_graphIntegral _ (fun x _ ↦ (hG.mu_pos x).le) fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 M) (gradFormOmega_nonneg (Ω := Ω) hG u x)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 M) (mul_self_nonneg (u x))
    linarith
  let L_lin : H →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ graphIntegral μ Ω (fun x ↦ g x * v x)
      map_add' := fun v₁ v₂ ↦ by
        rw [← graphIntegral_add]; exact graphIntegral_congr fun x _ ↦ by
          change g x * (v₁ x + v₂ x) = g x * v₁ x + g x * v₂ x; ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← graphIntegral_smul]
        exact graphIntegral_congr fun x _ ↦ by change g x * (c * v x) = c * (g x * v x); ring }
  let L : H →L[ℝ] ℝ := L_lin.toContinuousLinearMap
  let w : H := hcoerc.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H).symm L)
  have hweak : ∀ v : H, B w v = L v := fun v ↦ by
    have h1 := hcoerc.continuousLinearEquivOfBilin_apply w v
    simp only [w, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply] at h1
    exact h1.symm
  have hw_eq : ∀ x₀ ∈ Ω, -laplacianOmega G Ω ω μ w x₀ + M * w x₀ = g x₀ := by
    intro x₀ hx₀
    let e : H := ⟨fun y ↦ if y = x₀ then 1 else 0,
      fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hx₀) hy⟩
    have hBe := hweak e
    have hB_lhs : B w e =
        graphIntegral μ Ω (fun x ↦ e x * (-laplacianOmega G Ω ω μ w x + M * w x)) := by
      have hdiff : B w e = ⟪w, e⟫_ℝ + (M - 1) * graphIntegral μ (subgraphClosure G Ω)
          (fun x ↦ w x * e x) := by
        change graphIntegral μ (subgraphClosure G Ω)
          (fun x ↦ gradFormOmega G Ω ω μ w e x + M * (w x * e x)) = _
        rw [h01SubgraphSpace_inner_eq, ← graphIntegral_smul, ← graphIntegral_add]
        exact graphIntegral_congr fun x _ ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hwe : graphIntegral μ (subgraphClosure G Ω) (fun x ↦ w x * e x) =
          graphIntegral μ Ω (fun x ↦ w x * e x) := by
        rw [graphIntegral_def, subgraphClosure_def, Finset.sum_union (disjoint_vertexBoundary G Ω),
          graphIntegral_def]
        have h0 : ∑ z ∈ vertexBoundary G Ω, μ z * (w z * e z) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            rw [h01SubgraphSpace_boundary_eq_zero w hz, zero_mul, mul_zero]
        rw [h0, add_zero]
      rw [hdiff, h01SubgraphSpace_inner_eq_laplacianOmega, hwe, ← graphIntegral_smul,
        ← graphIntegral_add]
      exact graphIntegral_congr fun x _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have he_lhs : graphIntegral μ Ω (fun x ↦ e x * (-laplacianOmega G Ω ω μ w x + M * w x)) =
        μ x₀ * (-laplacianOmega G Ω ω μ w x₀ + M * w x₀) :=
      graphIntegral_mul_indicator Ω μ _ hx₀
    have he_rhs : L e = μ x₀ * g x₀ := by
      change graphIntegral μ Ω (fun x ↦ g x * e x) = _
      rw [graphIntegral_congr fun x _ ↦ mul_comm (g x) (e x)]
      exact graphIntegral_mul_indicator Ω μ g hx₀
    rw [hB_lhs, he_lhs, he_rhs] at hBe
    exact mul_left_cancel₀ (hG.mu_pos x₀).ne' hBe
  refine ⟨(w : V → ℝ) + φ, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [laplacianOmega_add]; have hwx := hw_eq x hx; simp only [Pi.add_apply, g] at hwx ⊢; linarith
  · simp [Pi.add_apply, h01SubgraphSpace_boundary_eq_zero w hz]

private lemma linear_neumann_exists (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    {M : ℝ} (hM : 0 < M) (F φ : V → ℝ) :
    ∃ u : V → ℝ, (∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x + M * u x = F x) ∧
      (∀ z ∈ vertexBoundary G Ω, normalDeriv Ω ω μ u z = φ z) := by
  let src : V → ℝ := fun x ↦
    (1 / μ x) * ∑ z ∈ vertexBoundary G Ω, ω z x * μ z * φ z / boundaryDeg Ω ω z
  let F_tilde : V → ℝ := fun x ↦ F x + src x
  let coeff : Fin Ω.card → ℝ := fun j ↦
    graphIntegral μ Ω (fun y ↦ F_tilde y * neumannEigenvec G Ω ω μ j y) /
      (neumannEigenvalue G Ω ω μ j + M)
  let u_int : V → ℝ := fun x ↦ ∑ j : Fin Ω.card, coeff j * neumannEigenvec G Ω ω μ j x
  refine ⟨neumannLift G Ω ω μ u_int φ, fun x hx ↦ ?_,
    fun z hz ↦ normalDeriv_neumannLift hG Ω u_int φ hz⟩
  rw [laplacianOmega_neumannLift hG Ω u_int φ hx, neumannLift_of_mem u_int φ hx]
  let ωK : {p // p ∈ Ω} → {p // p ∈ Ω} → ℝ := fun a b ↦ neumannWeight G Ω ω a.1 b.1
  let μK : {p // p ∈ Ω} → ℝ := fun a ↦ μ a.1
  have hGK := isWeightedGraph_neumannSupportGraph hG hΩ
  have hu_eq : (fun a : {p // p ∈ Ω} ↦ u_int a.1) = fun a ↦ ∑ j : Fin Ω.card,
      (coeff j • wholeEigenvec ωK μK (j.cast (Fintype.card_coe Ω).symm)) a := by
    ext a; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, neumannEigenvec_of_mem G Ω ω μ j a.2, ωK, μK]
  have hlapK : -laplacianV ωK μK (fun a : {p // p ∈ Ω} ↦ u_int a.1) ⟨x, hx⟩ + M * u_int x =
      F_tilde x := by
    rw [hu_eq, laplacianV_sum, ← Finset.sum_neg_distrib]
    have hMsum : M * u_int x = ∑ j : Fin Ω.card, coeff j * M * neumannEigenvec G Ω ω μ j x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hMsum, ← Finset.sum_add_distrib, neumann_spectral_expansion hG hΩ F_tilde hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [laplacianV_smul, ← mul_neg, laplacianV_wholeEigenvec hGK,
      ← neumannEigenvec_of_mem G Ω ω μ j hx, ← neumannEigenvalue_def]
    have hpos : neumannEigenvalue G Ω ω μ j + M ≠ 0 :=
      (add_pos_of_nonneg_of_pos (neumannEigenvalue_nonneg hG hΩ j) hM).ne'
    calc coeff j * (neumannEigenvalue G Ω ω μ j * neumannEigenvec G Ω ω μ j x) +
          coeff j * M * neumannEigenvec G Ω ω μ j x
        = coeff j * (neumannEigenvalue G Ω ω μ j + M) * neumannEigenvec G Ω ω μ j x := by ring
      _ = graphIntegral μ Ω (fun y ↦ F_tilde y * neumannEigenvec G Ω ω μ j y) *
            neumannEigenvec G Ω ω μ j x := by rw [div_mul_cancel₀ _ hpos]
  dsimp only [F_tilde, src] at hlapK; linarith

/-- Unique solvability of the linear elliptic boundary value problem
$-\Delta_\Omega u + M u = F$ in $\Omega$ with $\mathcal{B}[u] = \phi$ on $\partial \Omega$
for $M > 0$ under Dirichlet or Neumann boundary conditions. -/
theorem linear_elliptic_bvp_exists_unique
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) {M : ℝ} (hM : 0 < M) (F φ : V → ℝ) :
    ∃ u : V → ℝ,
      ((∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x + M * u x = F x) ∧
       (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z = φ z)) ∧
      ∀ v : V → ℝ,
        (∀ x ∈ Ω, -laplacianOmega G Ω ω μ v x + M * v x = F x) →
        (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ v z = φ z) →
        ∀ x ∈ subgraphClosure G Ω, v x = u x := by
  have hexists : ∃ u : V → ℝ, (∀ x ∈ Ω, -laplacianOmega G Ω ω μ u x + M * u x = F x) ∧
      (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ u z = φ z) := by
    cases bc
    · simpa [boundaryOp_dirichlet] using linear_dirichlet_exists hG hΩ hM F φ
    · simpa [boundaryOp_neumann] using linear_neumann_exists hG hΩ hM F φ
  obtain ⟨u, hu_pde, hu_bdry⟩ := hexists
  have hle : ∀ w₁ w₂ : V → ℝ,
      (∀ x ∈ Ω, -laplacianOmega G Ω ω μ w₁ x + M * w₁ x ≤
        -laplacianOmega G Ω ω μ w₂ x + M * w₂ x) →
      (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ w₁ z ≤ boundaryOp bc Ω ω μ w₂ z) →
      ∀ x ∈ subgraphClosure G Ω, w₁ x ≤ w₂ x := fun w₁ w₂ hp hb ↦
    elliptic_bvp_weak_max_principle_le hG hΩ (bc := bc) (b := 0) (c := fun _ ↦ M)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ hM)
      (fun y hy ↦ by rw [gradDot_zero_left, gradDot_zero_left]; linarith [hp y hy]) hb
  refine ⟨u, ⟨hu_pde, hu_bdry⟩, fun v hv_pde hv_bdry x hx ↦ le_antisymm
    (hle v u (fun y hy ↦ by rw [hv_pde y hy, hu_pde y hy])
      (fun z hz ↦ by rw [hv_bdry z hz, hu_bdry z hz]) x hx)
    (hle u v (fun y hy ↦ by rw [hu_pde y hy, hv_pde y hy])
      (fun z hz ↦ by rw [hu_bdry z hz, hv_bdry z hz]) x hx)⟩

private lemma isEllipticBVPSol_of_tendsto {bc : BoundaryCondition} {f : V → ℝ → ℝ}
    {φ : V → ℝ} {M c_low c_up : ℝ} {seq : ℕ → V → ℝ} {u_lim : V → ℝ}
    (htend : ∀ x ∈ subgraphClosure G Ω,
      Filter.Tendsto (fun m ↦ seq m x) Filter.atTop (nhds (u_lim x)))
    (hmem : ∀ m, ∀ x ∈ Ω, seq m x ∈ Set.Icc c_low c_up)
    (hcont : ∀ x ∈ Ω, ContinuousOn (f x) (Set.Icc c_low c_up))
    (hpde : ∀ m, ∀ x ∈ Ω, -laplacianOmega G Ω ω μ (seq (m + 1)) x + M * seq (m + 1) x =
      f x (seq m x) + M * seq m x)
    (hbdry : ∀ m, ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (seq m) z = φ z) :
    IsEllipticBVPSol G Ω ω μ bc f φ u_lim := by
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hx_cl := subset_subgraphClosure G Ω hx
    have hlap : Filter.Tendsto (fun m ↦ laplacianOmega G Ω ω μ (seq m) x) Filter.atTop
        (nhds (laplacianOmega G Ω ω μ u_lim x)) := by
      simp only [laplacianOmega_def]
      exact tendsto_finsetSum _ fun y hy ↦
        ((htend y hy).sub (htend x hx_cl)).mul_const (ω y x / μ x)
    have hlhs := (Filter.tendsto_add_atTop_iff_nat 1).mpr
      (hlap.neg.add ((htend x hx_cl).const_mul M))
    have hf_tend : Filter.Tendsto (fun m ↦ f x (seq m x)) Filter.atTop (nhds (f x (u_lim x))) :=
      (hcont x hx (u_lim x) (tendsto_mem_Icc (htend x hx_cl) fun m ↦ hmem m x hx)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend x hx_cl)
          (Filter.Eventually.of_forall fun m ↦ hmem m x hx))
    have heq := tendsto_nhds_unique (hlhs.congr fun m ↦ hpde m x hx)
      (hf_tend.add ((htend x hx_cl).const_mul M))
    linarith
  · have hz_cl := vertexBoundary_subset_subgraphClosure G Ω hz
    cases bc
    · exact tendsto_nhds_unique (htend z hz_cl)
        (tendsto_const_nhds.congr fun m ↦ (hbdry m z hz).symm)
    · have hnd : Filter.Tendsto (fun m ↦ normalDeriv Ω ω μ (seq m) z) Filter.atTop
          (nhds (normalDeriv Ω ω μ u_lim z)) := by
        simp only [normalDeriv_def]
        exact tendsto_finsetSum _ fun y hy ↦
          ((htend z hz_cl).sub (htend y (subset_subgraphClosure G Ω hy))).mul_const (ω z y / μ z)
      exact tendsto_nhds_unique hnd (tendsto_const_nhds.congr fun m ↦ (hbdry m z hz).symm)

/-- Monotone iterative method for the semilinear elliptic boundary value problem under continuity
and the ordered one-sided Lipschitz condition $f(x, u) - f(x, v) \ge -M (u - v)$ for $u \ge v$
in the value range $[\min_{\bar{\Omega}} \underline{u}, \max_{\bar{\Omega}} \bar{u}]$, producing
the Picard sequences $\underline{u}_{m+1} = T(\underline{u}_m)$ and
$\bar{u}_{m+1} = T(\bar{u}_m)$ converging to the minimal and maximal solutions in
$[\underline{u}, \bar{u}]$. -/
theorem elliptic_bvp_monotone_method
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) {f : V → ℝ → ℝ} {φ u_low u_up : V → ℝ} {M : ℝ} (hM : 0 < M)
    (hup : IsEllipticBVPUpperSol G Ω ω μ bc f φ u_up)
    (hlow : IsEllipticBVPLowerSol G Ω ω μ bc f φ u_low)
    (hle : ∀ x ∈ subgraphClosure G Ω, u_low x ≤ u_up x)
    (hcont : ∀ x ∈ Ω, ContinuousOn (f x)
      (Set.Icc ((subgraphClosure G Ω).inf' hΩ.closure_nonempty u_low)
        ((subgraphClosure G Ω).sup' hΩ.closure_nonempty u_up)))
    (hqlip : ∀ x ∈ Ω,
      ∀ u ∈ Set.Icc ((subgraphClosure G Ω).inf' hΩ.closure_nonempty u_low)
        ((subgraphClosure G Ω).sup' hΩ.closure_nonempty u_up),
      ∀ v ∈ Set.Icc ((subgraphClosure G Ω).inf' hΩ.closure_nonempty u_low)
        ((subgraphClosure G Ω).sup' hΩ.closure_nonempty u_up),
      v ≤ u → -M * (u - v) ≤ f x u - f x v) :
    ∃ (u_low_seq u_up_seq : ℕ → V → ℝ) (u_min u_max : V → ℝ),
      ((∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_low_seq 0) x +
            M * u_low_seq 0 x = f x (u_low x) + M * u_low x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_low_seq 0) z = φ z) ∧
      ((∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_up_seq 0) x +
            M * u_up_seq 0 x = f x (u_up x) + M * u_up x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_up_seq 0) z = φ z) ∧
      (∀ m, (∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_low_seq (m + 1)) x +
            M * u_low_seq (m + 1) x = f x (u_low_seq m x) + M * u_low_seq m x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_low_seq (m + 1)) z = φ z) ∧
      (∀ m, (∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_up_seq (m + 1)) x +
            M * u_up_seq (m + 1) x = f x (u_up_seq m x) + M * u_up_seq m x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_up_seq (m + 1)) z = φ z) ∧
      (∀ x ∈ subgraphClosure G Ω, Monotone (fun m ↦ u_low_seq m x)) ∧
      (∀ x ∈ subgraphClosure G Ω, Antitone (fun m ↦ u_up_seq m x)) ∧
      (∀ m, ∀ x ∈ subgraphClosure G Ω,
        u_low x ≤ u_low_seq m x ∧ u_low_seq m x ≤ u_up_seq m x ∧ u_up_seq m x ≤ u_up x) ∧
      (∀ x ∈ subgraphClosure G Ω,
        Filter.Tendsto (fun m ↦ u_low_seq m x) Filter.atTop (nhds (u_min x))) ∧
      (∀ x ∈ subgraphClosure G Ω,
        Filter.Tendsto (fun m ↦ u_up_seq m x) Filter.atTop (nhds (u_max x))) ∧
      IsEllipticBVPSol G Ω ω μ bc f φ u_min ∧
      IsEllipticBVPSol G Ω ω μ bc f φ u_max ∧
      ∀ u : V → ℝ, IsEllipticBVPSol G Ω ω μ bc f φ u →
        (∀ x ∈ subgraphClosure G Ω, u_low x ≤ u x ∧ u x ≤ u_up x) →
        ∀ x ∈ subgraphClosure G Ω, u_min x ≤ u x ∧ u x ≤ u_max x := by
  let S := subgraphClosure G Ω
  let c_low := S.inf' hΩ.closure_nonempty u_low
  let c_up := S.sup' hΩ.closure_nonempty u_up
  have hmem_Icc : ∀ {v : V → ℝ} {x : V}, x ∈ Ω → u_low x ≤ v x → v x ≤ u_up x →
      v x ∈ Set.Icc c_low c_up := fun {v x} hx hlv hvu ↦
    ⟨(Finset.inf'_le u_low (subset_subgraphClosure G Ω hx)).trans hlv,
      hvu.trans (Finset.le_sup' u_up (subset_subgraphClosure G Ω hx))⟩
  have hsolve := fun v : V → ℝ ↦
    linear_elliptic_bvp_exists_unique hG hΩ bc hM (fun x ↦ f x (v x) + M * v x) φ
  let T : (V → ℝ) → (V → ℝ) := fun v ↦ (hsolve v).choose
  have hT_pde := fun v ↦ (hsolve v).choose_spec.1.1
  have hT_bdry := fun v ↦ (hsolve v).choose_spec.1.2
  have hT_uniq := fun v ↦ (hsolve v).choose_spec.2
  have hcmp : ∀ w₁ w₂ : V → ℝ,
      (∀ x ∈ Ω, -laplacianOmega G Ω ω μ w₁ x + M * w₁ x ≤
        -laplacianOmega G Ω ω μ w₂ x + M * w₂ x) →
      (∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ w₁ z ≤ boundaryOp bc Ω ω μ w₂ z) →
      ∀ x ∈ S, w₁ x ≤ w₂ x := fun w₁ w₂ hp hb ↦
    elliptic_bvp_weak_max_principle_le hG hΩ (bc := bc) (b := 0) (c := fun _ ↦ M)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ hM)
      (fun x hx ↦ by rw [gradDot_zero_left, gradDot_zero_left]; linarith [hp x hx]) hb
  have hmono : ∀ v w : V → ℝ, (∀ x ∈ S, u_low x ≤ v x) → (∀ x ∈ S, v x ≤ w x) →
      (∀ x ∈ S, w x ≤ u_up x) → ∀ x ∈ S, T v x ≤ T w x := fun v w hlv hvw hwu ↦
    hcmp (T v) (T w) (fun x hx ↦ by
      have hc := subset_subgraphClosure G Ω hx
      have hlip := hqlip x hx (w x) (hmem_Icc hx ((hlv x hc).trans (hvw x hc)) (hwu x hc))
        (v x) (hmem_Icc hx (hlv x hc) ((hvw x hc).trans (hwu x hc))) (hvw x hc)
      linarith [hT_pde v x hx, hT_pde w x hx])
      (fun z hz ↦ by rw [hT_bdry v z hz, hT_bdry w z hz])
  have hlow_step : ∀ x ∈ S, u_low x ≤ T u_low x :=
    hcmp u_low (T u_low) (fun x hx ↦ by linarith [hlow.1 x hx, hT_pde u_low x hx])
      (fun z hz ↦ by rw [hT_bdry u_low z hz]; exact hlow.2 z hz)
  have hup_step : ∀ x ∈ S, T u_up x ≤ u_up x :=
    hcmp (T u_up) u_up (fun x hx ↦ by linarith [hup.1 x hx, hT_pde u_up x hx])
      (fun z hz ↦ by rw [hT_bdry u_up z hz]; exact hup.2 z hz)
  obtain ⟨hmono_low, hanti_up, hbounds, htend_low, htend_up, hminmax⟩ :=
    monotone_iteration_on_finset S T hle hmono hlow_step hup_step
  let u_low_seq := iterSeq T u_low
  let u_up_seq := iterSeq T u_up
  let u_min : V → ℝ := fun x ↦ ⨆ m : ℕ, u_low_seq m x
  let u_max : V → ℝ := fun x ↦ ⨅ m : ℕ, u_up_seq m x
  have hsol_min : IsEllipticBVPSol G Ω ω μ bc f φ u_min :=
    isEllipticBVPSol_of_tendsto htend_low
      (fun m x hx ↦ have hc := subset_subgraphClosure G Ω hx
        hmem_Icc hx (hbounds m x hc).1 ((hbounds m x hc).2.1.trans (hbounds m x hc).2.2))
      hcont (fun m x hx ↦ hT_pde (u_low_seq m) x hx)
      (fun m z hz ↦ by cases m <;> [exact hT_bdry u_low z hz; exact hT_bdry (u_low_seq _) z hz])
  have hsol_max : IsEllipticBVPSol G Ω ω μ bc f φ u_max :=
    isEllipticBVPSol_of_tendsto htend_up
      (fun m x hx ↦ have hc := subset_subgraphClosure G Ω hx
        hmem_Icc hx ((hbounds m x hc).1.trans (hbounds m x hc).2.1) (hbounds m x hc).2.2)
      hcont (fun m x hx ↦ hT_pde (u_up_seq m) x hx)
      (fun m z hz ↦ by cases m <;> [exact hT_bdry u_up z hz; exact hT_bdry (u_up_seq _) z hz])
  refine ⟨u_low_seq, u_up_seq, u_min, u_max,
    ⟨fun x hx ↦ hT_pde u_low x hx, fun z hz ↦ hT_bdry u_low z hz⟩,
    ⟨fun x hx ↦ hT_pde u_up x hx, fun z hz ↦ hT_bdry u_up z hz⟩,
    fun m ↦ ⟨fun x hx ↦ hT_pde (u_low_seq m) x hx, fun z hz ↦ hT_bdry (u_low_seq m) z hz⟩,
    fun m ↦ ⟨fun x hx ↦ hT_pde (u_up_seq m) x hx, fun z hz ↦ hT_bdry (u_up_seq m) z hz⟩,
    hmono_low, hanti_up, hbounds, htend_low, htend_up, hsol_min, hsol_max,
    fun u hu hsand ↦ hminmax u (fun x hx ↦
      (hT_uniq u u (fun y hy ↦ by rw [hu.1 y hy]) hu.2 x hx).symm) hsand⟩

/-- Monotone iterative method for the semilinear elliptic boundary value problem under a local
Lipschitz condition $|f(x, u) - f(x, v)| \le M |u - v|$. -/
theorem elliptic_bvp_monotone_method_lipschitz
    (hG : IsWeightedGraph G ω μ) (hΩ : IsSubgraphDomain G Ω)
    (bc : BoundaryCondition) {f : V → ℝ → ℝ} {φ u_low u_up : V → ℝ} {M : ℝ} (hM : 0 < M)
    (hup : IsEllipticBVPUpperSol G Ω ω μ bc f φ u_up)
    (hlow : IsEllipticBVPLowerSol G Ω ω μ bc f φ u_low)
    (hle : ∀ x ∈ subgraphClosure G Ω, u_low x ≤ u_up x)
    (hlip : ∀ x ∈ Ω,
      ∀ u ∈ Set.Icc ((subgraphClosure G Ω).inf' hΩ.closure_nonempty u_low)
        ((subgraphClosure G Ω).sup' hΩ.closure_nonempty u_up),
      ∀ v ∈ Set.Icc ((subgraphClosure G Ω).inf' hΩ.closure_nonempty u_low)
        ((subgraphClosure G Ω).sup' hΩ.closure_nonempty u_up),
      |f x u - f x v| ≤ M * |u - v|) :
    ∃ (u_low_seq u_up_seq : ℕ → V → ℝ) (u_min u_max : V → ℝ),
      ((∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_low_seq 0) x +
            M * u_low_seq 0 x = f x (u_low x) + M * u_low x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_low_seq 0) z = φ z) ∧
      ((∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_up_seq 0) x +
            M * u_up_seq 0 x = f x (u_up x) + M * u_up x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_up_seq 0) z = φ z) ∧
      (∀ m, (∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_low_seq (m + 1)) x +
            M * u_low_seq (m + 1) x = f x (u_low_seq m x) + M * u_low_seq m x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_low_seq (m + 1)) z = φ z) ∧
      (∀ m, (∀ x ∈ Ω, -laplacianOmega G Ω ω μ (u_up_seq (m + 1)) x +
            M * u_up_seq (m + 1) x = f x (u_up_seq m x) + M * u_up_seq m x) ∧
        ∀ z ∈ vertexBoundary G Ω, boundaryOp bc Ω ω μ (u_up_seq (m + 1)) z = φ z) ∧
      (∀ x ∈ subgraphClosure G Ω, Monotone (fun m ↦ u_low_seq m x)) ∧
      (∀ x ∈ subgraphClosure G Ω, Antitone (fun m ↦ u_up_seq m x)) ∧
      (∀ m, ∀ x ∈ subgraphClosure G Ω,
        u_low x ≤ u_low_seq m x ∧ u_low_seq m x ≤ u_up_seq m x ∧ u_up_seq m x ≤ u_up x) ∧
      (∀ x ∈ subgraphClosure G Ω,
        Filter.Tendsto (fun m ↦ u_low_seq m x) Filter.atTop (nhds (u_min x))) ∧
      (∀ x ∈ subgraphClosure G Ω,
        Filter.Tendsto (fun m ↦ u_up_seq m x) Filter.atTop (nhds (u_max x))) ∧
      IsEllipticBVPSol G Ω ω μ bc f φ u_min ∧
      IsEllipticBVPSol G Ω ω μ bc f φ u_max ∧
      ∀ u : V → ℝ, IsEllipticBVPSol G Ω ω μ bc f φ u →
        (∀ x ∈ subgraphClosure G Ω, u_low x ≤ u x ∧ u x ≤ u_up x) →
        ∀ x ∈ subgraphClosure G Ω, u_min x ≤ u x ∧ u x ≤ u_max x :=
  elliptic_bvp_monotone_method hG hΩ bc hM hup hlow hle
    (fun x hx ↦ continuousOn_of_abs_sub_le hM (hlip x hx))
    (fun x hx u hu v hv hvu ↦ by
      have h := hlip x hx u hu v hv
      rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at h; linarith [(abs_le.mp h).1])

end EllipticBVP

/-! ### Elliptic Equation Without Boundary: Definitions, Solvability, and Monotone Method -/

section EllipticCauchy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- An upper solution of $-\Delta_V u - \vec{b} \cdot \nabla u + c(x) u = f(x, u)$ on $V$. -/
def IsEllipticCauchyUpperSol (ω : V → V → ℝ) (μ b c : V → ℝ) (f : V → ℝ → ℝ)
    (u : V → ℝ) : Prop :=
  ∀ x, f x (u x) ≤ -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x

lemma isEllipticCauchyUpperSol_def (ω : V → V → ℝ) (μ b c : V → ℝ) (f : V → ℝ → ℝ)
    (u : V → ℝ) : IsEllipticCauchyUpperSol ω μ b c f u =
      ∀ x, f x (u x) ≤ -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x := rfl
@[simp, grind =] lemma isEllipticCauchyUpperSol_iff (ω : V → V → ℝ) (μ b c : V → ℝ)
    (f : V → ℝ → ℝ) (u : V → ℝ) : IsEllipticCauchyUpperSol ω μ b c f u ↔
      ∀ x, f x (u x) ≤ -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x := Iff.rfl

/-- A lower solution of $-\Delta_V u - \vec{b} \cdot \nabla u + c(x) u = f(x, u)$ on $V$. -/
def IsEllipticCauchyLowerSol (ω : V → V → ℝ) (μ b c : V → ℝ) (f : V → ℝ → ℝ)
    (u : V → ℝ) : Prop :=
  ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x ≤ f x (u x)

lemma isEllipticCauchyLowerSol_def (ω : V → V → ℝ) (μ b c : V → ℝ) (f : V → ℝ → ℝ)
    (u : V → ℝ) : IsEllipticCauchyLowerSol ω μ b c f u =
      ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x ≤ f x (u x) := rfl
@[simp, grind =] lemma isEllipticCauchyLowerSol_iff (ω : V → V → ℝ) (μ b c : V → ℝ)
    (f : V → ℝ → ℝ) (u : V → ℝ) : IsEllipticCauchyLowerSol ω μ b c f u ↔
      ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x ≤ f x (u x) := Iff.rfl

/-- A solution of $-\Delta_V u - \vec{b} \cdot \nabla u + c(x) u = f(x, u)$ on $V$. -/
def IsEllipticCauchySol (ω : V → V → ℝ) (μ b c : V → ℝ) (f : V → ℝ → ℝ) (u : V → ℝ) : Prop :=
  ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x = f x (u x)

lemma isEllipticCauchySol_def (ω : V → V → ℝ) (μ b c : V → ℝ) (f : V → ℝ → ℝ) (u : V → ℝ) :
    IsEllipticCauchySol ω μ b c f u =
      ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x = f x (u x) := rfl
@[simp, grind =] lemma isEllipticCauchySol_iff (ω : V → V → ℝ) (μ b c : V → ℝ)
    (f : V → ℝ → ℝ) (u : V → ℝ) : IsEllipticCauchySol ω μ b c f u ↔
      ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + c x * u x = f x (u x) := Iff.rfl
lemma IsEllipticCauchySol.isUpperSol {b c : V → ℝ} {f : V → ℝ → ℝ} {u : V → ℝ}
    (hu : IsEllipticCauchySol ω μ b c f u) : IsEllipticCauchyUpperSol ω μ b c f u :=
  fun x ↦ (hu x).ge
lemma IsEllipticCauchySol.isLowerSol {b c : V → ℝ} {f : V → ℝ → ℝ} {u : V → ℝ}
    (hu : IsEllipticCauchySol ω μ b c f u) : IsEllipticCauchyLowerSol ω μ b c f u :=
  fun x ↦ (hu x).le

/-- Unique solvability of the linear elliptic equation without boundary
$-\Delta_V u - \vec{b} \cdot \nabla u + (c(x) + M) u = F$ on $V$ via Lax–Milgram on $H^1(V)$. -/
theorem linear_elliptic_cauchy_exists_unique
    (hG : IsWeightedGraph G ω μ) (b c F : V → ℝ) {M : ℝ}
    (hM : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ M + c x - (∑ y : V, b y ^ 2) / 2) :
    ∃! u : V → ℝ, ∀ x, -laplacianV ω μ u x - gradDot ω μ b u x + (c x + M) * u x = F x := by
  classical
  obtain ⟨δ, hδ, hcoerc_pt⟩ := hM
  let H := H1GraphSpace G ω μ hG
  let E : V → ℝ := fun x ↦ M + c x
  let B_lin : H →ₗ[ℝ] H →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u w ↦ graphIntegral μ Finset.univ
      (fun x ↦ gradForm ω μ u w x - gradDot ω μ b u x * w x + E x * (u x * w x)))
    (fun u₁ u₂ w ↦ by
      rw [← graphIntegral_add]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradForm ω μ (⇑u₁ + ⇑u₂) ⇑w x - gradDot ω μ b (⇑u₁ + ⇑u₂) x * w x +
        E x * ((u₁ x + u₂ x) * w x) = _
      rw [gradForm_add_left, gradDot_add_right]; dsimp only [Pi.add_apply]; ring)
    (fun r u w ↦ by
      rw [smul_eq_mul, ← graphIntegral_smul]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradForm ω μ (r • ⇑u) ⇑w x - gradDot ω μ b (r • ⇑u) x * w x +
        E x * (r * u x * w x) = _
      rw [gradForm_smul_left, gradDot_smul_right]; dsimp only [Pi.smul_apply]
      rw [smul_eq_mul]; ring)
    (fun u w₁ w₂ ↦ by
      rw [← graphIntegral_add]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradForm ω μ ⇑u (⇑w₁ + ⇑w₂) x - gradDot ω μ b ⇑u x * (w₁ x + w₂ x) +
        E x * (u x * (w₁ x + w₂ x)) = _
      rw [gradForm_add_right]; dsimp only [Pi.add_apply]; ring)
    (fun r u w ↦ by
      rw [smul_eq_mul, ← graphIntegral_smul]; refine graphIntegral_congr fun x _ ↦ ?_
      change gradForm ω μ ⇑u (r • ⇑w) x - gradDot ω μ b ⇑u x * (r * w x) +
        E x * (u x * (r * w x)) = _
      rw [gradForm_smul_right]; dsimp only [Pi.smul_apply]; rw [smul_eq_mul]; ring)
  let B : H →L[ℝ] H →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B_lin).toContinuousLinearMap
  have hcoerc : IsCoercive B := by
    refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ, fun u ↦ ?_⟩
    change min (1 / 2) δ * ‖u‖ * ‖u‖ ≤ graphIntegral μ Finset.univ
      (fun x ↦ gradForm ω μ u u x - gradDot ω μ b u x * u x + E x * (u x * u x))
    rw [mul_assoc, ← sq, h1GraphSpace_norm_sq_eq, ← graphIntegral_smul]
    refine graphIntegral_le_graphIntegral Finset.univ (fun x _ ↦ (hG.mu_pos x).le) fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum_nn : 0 ≤ ∑ y : V, b y ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let bNorm := Real.sqrt (∑ y : V, b y ^ 2)
    have hyoung : gradDot ω μ b u x * u x ≤
        (1 / 2) * gradForm ω μ u u x + ((∑ y : V, b y ^ 2) / 2) * (u x * u x) := by
      have habs : gradDot ω μ b u x * u x ≤ (bNorm * |u x|) * gradNorm ω μ u x :=
        calc gradDot ω μ b u x * u x ≤ |gradDot ω μ b u x * u x| := le_abs_self _
          _ = |gradDot ω μ b u x| * |u x| := abs_mul _ _
          _ ≤ (bNorm * gradNorm ω μ u x) * |u x| :=
              mul_le_mul_of_nonneg_right (abs_gradDot_le hG b u x) (abs_nonneg _)
          _ = (bNorm * |u x|) * gradNorm ω μ u x := by ring
      have hsq : (bNorm * |u x|) * gradNorm ω μ u x ≤
          (1 / 2) * gradNorm ω μ u x ^ 2 + (1 / 2) * (bNorm * |u x|) ^ 2 := by
        nlinarith [sq_nonneg (gradNorm ω μ u x - bNorm * |u x|)]
      have hbn : (bNorm * |u x|) ^ 2 = (∑ y : V, b y ^ 2) * (u x * u x) := by
        rw [mul_pow, Real.sq_sqrt hsum_nn, sq_abs, sq]
      rw [sq_gradNorm hG, hbn] at hsq; linarith
    have hδx := mul_le_mul_of_nonneg_right (hcoerc_pt x) (mul_self_nonneg (u x))
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) δ) (gradForm_nonneg hG u x)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) δ) (mul_self_nonneg (u x))
    linarith
  let L_lin : H →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ graphIntegral μ Finset.univ (fun x ↦ F x * w x)
      map_add' := fun w₁ w₂ ↦ by
        rw [← graphIntegral_add]; exact graphIntegral_congr fun x _ ↦ by
          change F x * (w₁ x + w₂ x) = F x * w₁ x + F x * w₂ x; ring
      map_smul' := fun r w ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← graphIntegral_smul]
        exact graphIntegral_congr fun x _ ↦ by change F x * (r * w x) = r * (F x * w x); ring }
  let L : H →L[ℝ] ℝ := L_lin.toContinuousLinearMap
  have hB_strong : ∀ u w : H, B u w = graphIntegral μ Finset.univ
      (fun x ↦ w x * (-laplacianV ω μ u x - gradDot ω μ b u x + (c x + M) * u x)) := by
    intro u w
    have hdiff : B u w = ⟪u, w⟫_ℝ + graphIntegral μ Finset.univ
        (fun x ↦ -gradDot ω μ b u x * w x + (E x - 1) * (u x * w x)) := by
      change graphIntegral μ Finset.univ _ = _
      rw [h1GraphSpace_inner_eq, ← graphIntegral_add]
      exact graphIntegral_congr fun x _ ↦ by simp only [Pi.add_apply]; ring
    rw [hdiff, h1GraphSpace_inner_eq_laplacianV, ← graphIntegral_add]
    exact graphIntegral_congr fun x _ ↦ by simp only [Pi.add_apply, E]; ring
  let f_H : H := (InnerProductSpace.toDual ℝ H).symm L
  let u_H : H := hcoerc.continuousLinearEquivOfBilin.symm f_H
  have hweak : ∀ w : H, B u_H w = L w := fun w ↦ by
    have h1 := hcoerc.continuousLinearEquivOfBilin_apply u_H w
    simp only [u_H, ContinuousLinearEquiv.apply_symm_apply, f_H,
      InnerProductSpace.toDual_symm_apply] at h1
    exact h1.symm
  refine ⟨u_H, fun x₀ ↦ ?_, fun v hv ↦ ?_⟩
  · let e : H := ⟨fun y ↦ if y = x₀ then 1 else 0⟩
    have hBe := hweak e; rw [hB_strong] at hBe
    have hlhs : graphIntegral μ Finset.univ
          (fun x ↦ e x * (-laplacianV ω μ u_H x - gradDot ω μ b u_H x + (c x + M) * u_H x)) =
        μ x₀ * (-laplacianV ω μ u_H x₀ - gradDot ω μ b u_H x₀ + (c x₀ + M) * u_H x₀) :=
      graphIntegral_mul_indicator Finset.univ μ _ (Finset.mem_univ x₀)
    have hrhs : L e = μ x₀ * F x₀ := by
      change graphIntegral μ Finset.univ (fun x ↦ F x * e x) = _
      rw [graphIntegral_congr fun x _ ↦ mul_comm (F x) (e x)]
      exact graphIntegral_mul_indicator Finset.univ μ F (Finset.mem_univ x₀)
    rw [hlhs, hrhs] at hBe; exact mul_left_cancel₀ (hG.mu_pos x₀).ne' hBe
  · let v_H : H := ⟨v⟩
    have hfv := hcoerc.unique_continuousLinearEquivOfBilin (v := v_H) (f := f_H) fun w ↦ by
      rw [hB_strong v_H w]; simp only [f_H, InnerProductSpace.toDual_symm_apply]
      change graphIntegral μ Finset.univ (fun x ↦ F x * w x) = _
      exact graphIntegral_congr fun x _ ↦ by
        change F x * w x = w x * (-laplacianV ω μ v x - gradDot ω μ b v x + (c x + M) * v x)
        rw [hv x, mul_comm]
    exact congrArg DFunLike.coe
      (show v_H = u_H by dsimp only [u_H]; rw [hfv, ContinuousLinearEquiv.symm_apply_apply])

private lemma isEllipticCauchySol_of_tendsto {b c : V → ℝ} {f : V → ℝ → ℝ}
    {M c_low c_up : ℝ} {seq : ℕ → V → ℝ} {u_lim : V → ℝ}
    (htend : ∀ x, Filter.Tendsto (fun m ↦ seq m x) Filter.atTop (nhds (u_lim x)))
    (hmem : ∀ m x, seq m x ∈ Set.Icc c_low c_up)
    (hcont : ∀ x, ContinuousOn (f x) (Set.Icc c_low c_up))
    (hpde : ∀ m x, -laplacianV ω μ (seq (m + 1)) x - gradDot ω μ b (seq (m + 1)) x +
      (c x + M) * seq (m + 1) x = f x (seq m x) + M * seq m x) :
    IsEllipticCauchySol ω μ b c f u_lim := by
  intro x
  have hlap : Filter.Tendsto (fun m ↦ laplacianV ω μ (seq m) x) Filter.atTop
      (nhds (laplacianV ω μ u_lim x)) := by
    simp only [laplacianV_def]
    exact tendsto_finsetSum _ fun y _ ↦ ((htend y).sub (htend x)).mul_const (ω y x / μ x)
  have hgrad : Filter.Tendsto (fun m ↦ gradDot ω μ b (seq m) x) Filter.atTop
      (nhds (gradDot ω μ b u_lim x)) := by
    simp only [gradDot_def]
    exact tendsto_finsetSum _ fun y _ ↦
      (((htend y).sub (htend x)).const_mul (b y)).mul_const (Real.sqrt (ω x y / (2 * μ x)))
  have hlhs := (Filter.tendsto_add_atTop_iff_nat 1).mpr
    ((hlap.neg.sub hgrad).add ((htend x).const_mul (c x + M)))
  have hf_tend : Filter.Tendsto (fun m ↦ f x (seq m x)) Filter.atTop (nhds (f x (u_lim x))) :=
    (hcont x (u_lim x) (tendsto_mem_Icc (htend x) fun m ↦ hmem m x)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend x)
        (Filter.Eventually.of_forall fun m ↦ hmem m x))
  have heq := tendsto_nhds_unique (hlhs.congr fun m ↦ hpde m x)
    (hf_tend.add ((htend x).const_mul M))
  linarith

/-- Monotone iterative method for the semilinear elliptic equation without boundary
$-\Delta_V u - \vec{b} \cdot \nabla u + c(x) u = f(x, u)$ on a finite connected weighted graph. -/
theorem elliptic_cauchy_monotone_method
    (hG : IsWeightedGraph G ω μ) {b c : V → ℝ} {f : V → ℝ → ℝ}
    {u_low u_up : V → ℝ} {M' : ℝ} (hM' : 0 < M')
    (hb : ∀ x, 0 ≤ b x)
    (hup : IsEllipticCauchyUpperSol ω μ b c f u_up)
    (hlow : IsEllipticCauchyLowerSol ω μ b c f u_low)
    (hle : ∀ x, u_low x ≤ u_up x)
    (hlip : ∀ x,
      ∀ u ∈ Set.Icc (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty) u_low)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty) u_up),
      ∀ v ∈ Set.Icc (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty) u_low)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty) u_up),
      |f x u - f x v| ≤ M' * |u - v|) :
    ∃ (u_low_seq u_up_seq : ℕ → V → ℝ) (u_min u_max : V → ℝ),
      (∀ x, Monotone (fun m ↦ u_low_seq m x)) ∧
      (∀ x, Antitone (fun m ↦ u_up_seq m x)) ∧
      (∀ m x, u_low x ≤ u_low_seq m x ∧ u_low_seq m x ≤ u_up_seq m x ∧ u_up_seq m x ≤ u_up x) ∧
      (∀ x, Filter.Tendsto (fun m ↦ u_low_seq m x) Filter.atTop (nhds (u_min x))) ∧
      (∀ x, Filter.Tendsto (fun m ↦ u_up_seq m x) Filter.atTop (nhds (u_max x))) ∧
      IsEllipticCauchySol ω μ b c f u_min ∧
      IsEllipticCauchySol ω μ b c f u_max ∧
      ∀ u : V → ℝ, IsEllipticCauchySol ω μ b c f u →
        (∀ x, u_low x ≤ u x ∧ u x ≤ u_up x) →
        ∀ x, u_min x ≤ u x ∧ u x ≤ u_max x := by
  have huniv : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hG.connected.nonempty
  let c_low := Finset.univ.inf' huniv u_low
  let c_up := Finset.univ.sup' huniv u_up
  let c₀ := Finset.univ.inf' huniv c
  let M : ℝ := max M' (1 + (∑ y : V, b y ^ 2) / 2 - c₀) + 1
  have hM_gt : M' < M := by
    dsimp only [M]; linarith [le_max_left M' (1 + (∑ y : V, b y ^ 2) / 2 - c₀)]
  have hM_coerc : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ M + c x - (∑ y : V, b y ^ 2) / 2 :=
    ⟨1, zero_lt_one, fun x ↦ by
      have hc₀ : c₀ ≤ c x := Finset.inf'_le c (Finset.mem_univ x)
      have hmax := le_max_right M' (1 + (∑ y : V, b y ^ 2) / 2 - c₀)
      dsimp only [M]; linarith⟩
  have hcM_pos : ∀ x, 0 < c x + M := fun x ↦ by
    have hsum_nn : 0 ≤ ∑ y : V, b y ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨δ, hδ, hpt⟩ := hM_coerc; linarith [hpt x]
  have hmem_Icc : ∀ {v : V → ℝ} {x : V}, u_low x ≤ v x → v x ≤ u_up x →
      v x ∈ Set.Icc c_low c_up := fun {v x} hlv hvu ↦
    ⟨(Finset.inf'_le u_low (Finset.mem_univ x)).trans hlv,
      hvu.trans (Finset.le_sup' u_up (Finset.mem_univ x))⟩
  have hsolve := fun v : V → ℝ ↦
    linear_elliptic_cauchy_exists_unique hG b c (fun x ↦ f x (v x) + M * v x) hM_coerc
  let T : (V → ℝ) → (V → ℝ) := fun v ↦ (hsolve v).choose
  have hT_pde := fun v ↦ (hsolve v).choose_spec.1
  have hT_uniq := fun v ↦ (hsolve v).choose_spec.2
  have hcmp : ∀ w₁ w₂ : V → ℝ,
      (∀ y, -laplacianV ω μ w₁ y - gradDot ω μ b w₁ y + (c y + M) * w₁ y ≤
        -laplacianV ω μ w₂ y - gradDot ω μ b w₂ y + (c y + M) * w₂ y) →
      ∀ x ∈ (Finset.univ : Finset V), w₁ x ≤ w₂ x := fun w₁ w₂ hp x _ ↦
    elliptic_cauchy_weak_max_principle_le hG hb hcM_pos hp x
  have hmono : ∀ v w : V → ℝ, (∀ x ∈ (Finset.univ : Finset V), u_low x ≤ v x) →
      (∀ x ∈ (Finset.univ : Finset V), v x ≤ w x) →
      (∀ x ∈ (Finset.univ : Finset V), w x ≤ u_up x) →
      ∀ x ∈ (Finset.univ : Finset V), T v x ≤ T w x := fun v w hlv hvw hwu ↦
    hcmp (T v) (T w) fun y ↦ by
      have hvy := hvw y (Finset.mem_univ y)
      have h := hlip y (w y)
        (hmem_Icc ((hlv y (Finset.mem_univ y)).trans hvy) (hwu y (Finset.mem_univ y)))
        (v y) (hmem_Icc (hlv y (Finset.mem_univ y)) (hvy.trans (hwu y (Finset.mem_univ y))))
      rw [abs_of_nonneg (sub_nonneg.mpr hvy)] at h
      have hleM := mul_le_mul_of_nonneg_right hM_gt.le (sub_nonneg.mpr hvy)
      linarith [(abs_le.mp h).1, hT_pde v y, hT_pde w y]
  have hlow_step := hcmp u_low (T u_low) fun y ↦ by linarith [hlow y, hT_pde u_low y]
  have hup_step := hcmp (T u_up) u_up fun y ↦ by linarith [hup y, hT_pde u_up y]
  obtain ⟨hmono_low, hanti_up, hbounds, htend_low, htend_up, hminmax⟩ :=
    monotone_iteration_on_finset Finset.univ T (fun x _ ↦ hle x) hmono hlow_step hup_step
  let u_low_seq := iterSeq T u_low
  let u_up_seq := iterSeq T u_up
  let u_min : V → ℝ := fun x ↦ ⨆ m : ℕ, u_low_seq m x
  let u_max : V → ℝ := fun x ↦ ⨅ m : ℕ, u_up_seq m x
  have hcont : ∀ x, ContinuousOn (f x) (Set.Icc c_low c_up) :=
    fun x ↦ continuousOn_of_abs_sub_le hM' (hlip x)
  have hsol_min : IsEllipticCauchySol ω μ b c f u_min :=
    isEllipticCauchySol_of_tendsto (fun x ↦ htend_low x (Finset.mem_univ x))
      (fun m x ↦ hmem_Icc (hbounds m x (Finset.mem_univ x)).1
        ((hbounds m x (Finset.mem_univ x)).2.1.trans (hbounds m x (Finset.mem_univ x)).2.2))
      hcont (fun m x ↦ hT_pde (u_low_seq m) x)
  have hsol_max : IsEllipticCauchySol ω μ b c f u_max :=
    isEllipticCauchySol_of_tendsto (fun x ↦ htend_up x (Finset.mem_univ x))
      (fun m x ↦ hmem_Icc
        ((hbounds m x (Finset.mem_univ x)).1.trans (hbounds m x (Finset.mem_univ x)).2.1)
        (hbounds m x (Finset.mem_univ x)).2.2)
      hcont (fun m x ↦ hT_pde (u_up_seq m) x)
  refine ⟨u_low_seq, u_up_seq, u_min, u_max,
    fun x ↦ hmono_low x (Finset.mem_univ x), fun x ↦ hanti_up x (Finset.mem_univ x),
    fun m x ↦ hbounds m x (Finset.mem_univ x),
    fun x ↦ htend_low x (Finset.mem_univ x), fun x ↦ htend_up x (Finset.mem_univ x),
    hsol_min, hsol_max, fun u hu hsand x ↦ hminmax u
      (fun y _ ↦ congrFun (hT_uniq u u (fun z ↦ by linarith [hu z])).symm y)
      (fun y _ ↦ hsand y) x (Finset.mem_univ x)⟩

end EllipticCauchy

end Papers.arxiv_2208_06637

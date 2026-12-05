module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearPMap
public import Papers.arxiv_2202_13357.Defs
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Piecewise
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Application to the L1 Method, Adaptive Algorithm, and Numerical Benchmark Examples

Formalizes Section 5 (`\label{sec:L1method}`) of Kopteva and Stynes (`arXiv:2202.13357`, DOI
`10.1007/s10915-022-01936-2`):

1. **Temporal meshes, Lagrange piecewise-linear interpolant $v^I$, and discrete difference
   $\delta_t^j u_h$**: strict temporal meshes (`IsTemporalMesh`), graded and uniform meshes
   (`gradedMesh`, `uniformMesh`), the piecewise-linear temporal interpolant
   (`piecewiseLinearInterp`) with nodal interpolation, subinterval affine representation,
   linearity, commutation with continuous linear spatial operators (`(L u_h)^I = L u_h`),
   discrete backward differences (`deltaT` with $\delta_t^0 u_h = \delta_t^1 u_h$,
   `discreteTimeDeriv`), and the L1 residual identities for both $\alpha_1 < 1$ and
   $\alpha_1 = 1$.
2. **Adaptive time-stepping acceptance theorem** (`\ref{fig_alg}`): mesh acceptance predicate
   `IsAdaptiveAcceptedMesh` and global residual control $\|R_h(\cdot, t)\| \le \mathrm{TOL} \cdot
   \mathcal{R}_p(t)$ across $(0, T]$ (`adaptive_mesh_res_le`), together with step refinement and
   coarsening bounds.
3. **Benchmark examples (`\ref{exa:1}`–`\ref{exa:6}`) and 1D Dirichlet Laplacian on $(0, \pi)$**:
   all variable-coefficient test problems (`exa1Alpha`, `exa1Q`, `exa2Q`, `exa3Q`, `exa4Domain`,
   `exa4U0`, `exa5Alpha`, `exa5Q`, `exa5F` via `TauCeti.Real.erf`, `exa5Barrier`), verification
   of all standing coefficient and regularity hypotheses, and the concrete unbounded weak 1D
   Dirichlet Laplacian $-\frac{d^2}{dx^2}$ (`negLaplacian1D`) on $W^{1,2}_0(0, \pi)$ with
   Poincaré coercivity (`negLaplacian1D_coercive`) and nontrivial domain witness
   (`negLaplacian1D_domain_nontrivial`).

## Main declarations

- `Papers.«arxiv-2202.13357».IsTemporalMesh`, `Papers.«arxiv-2202.13357».gradedMesh`,
  `Papers.«arxiv-2202.13357».uniformMesh`
- `Papers.«arxiv-2202.13357».piecewiseLinearInterp`, `Papers.«arxiv-2202.13357».deltaT`,
  `Papers.«arxiv-2202.13357».discreteTimeDeriv`
- `Papers.«arxiv-2202.13357».l1_residual_nodes`,
  `Papers.«arxiv-2202.13357».l1_residual_zero_of_lt_one`,
  `Papers.«arxiv-2202.13357».l1_residual_interp_eq`,
  `Papers.«arxiv-2202.13357».l1_residual_sub_interp`,
  `Papers.«arxiv-2202.13357».l1_q1_deriv_interp`
- `Papers.«arxiv-2202.13357».IsAdaptiveAcceptedMesh`,
  `Papers.«arxiv-2202.13357».adaptive_mesh_res_le`
- `Papers.«arxiv-2202.13357».exa1Alpha`, `Papers.«arxiv-2202.13357».exa1Q`,
  `Papers.«arxiv-2202.13357».exa2Q`, `Papers.«arxiv-2202.13357».exa3Q`,
  `Papers.«arxiv-2202.13357».exa4Domain`, `Papers.«arxiv-2202.13357».exa4U0`,
  `Papers.«arxiv-2202.13357».exa5Alpha`, `Papers.«arxiv-2202.13357».exa5Q`,
  `Papers.«arxiv-2202.13357».exa5F`, `Papers.«arxiv-2202.13357».exa5Barrier`
- `Papers.«arxiv-2202.13357».negLaplacian1D`,
  `Papers.«arxiv-2202.13357».negLaplacian1D_coercive`,
  `Papers.«arxiv-2202.13357».negLaplacian1D_domain_nontrivial`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, Section 5):
  Eq. (5.1) (`l1_residual_nodes`, `l1_residual_zero_of_lt_one`, `l1_residual_interp_eq`,
  `l1_residual_sub_interp`, `l1_q1_deriv_interp`), Figure 2 (`IsAdaptiveAcceptedMesh`,
  `adaptive_mesh_res_le`), Example 5.1 and Eq. (5.2) (`exa1Alpha`, `exa1Q`),
  Example 5.2 (`exa2Q`), Example 5.3 (`exa3Q`), Example 5.4 (`exa4Domain`, `exa4U0`,
  `negLaplacian1D`, `negLaplacian1D_coercive`, `negLaplacian1D_domain_nontrivial`),
  Example 5.5 (`exa5Alpha`, `exa5Q`, `exa5F`, `exa5Barrier`), and Example 5.6
  (`uniformMesh`, `exa6_fineMesh_submesh`).
-/

public section

namespace Papers.arxiv_2202_13357

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Temporal Meshes, Piecewise-Linear Interpolant, and Discrete Differences -/

/-- Strict temporal mesh $0 = t_0 < t_1 < \dots < t_M = T$ on $[0, T]$ with $M \ge 1$
subintervals. -/
def IsTemporalMesh {M : ℕ} (T : ℝ) (tMesh : Fin (M + 1) → ℝ) : Prop :=
  0 < M ∧ StrictMono tMesh ∧ tMesh 0 = 0 ∧ tMesh ⟨M, Nat.lt_succ_self M⟩ = T

lemma isTemporalMesh_def {M : ℕ} (T : ℝ) (tMesh : Fin (M + 1) → ℝ) :
    IsTemporalMesh T tMesh =
      (0 < M ∧ StrictMono tMesh ∧ tMesh 0 = 0 ∧ tMesh ⟨M, Nat.lt_succ_self M⟩ = T) := by
  unfold IsTemporalMesh; rfl

@[simp, grind =] theorem isTemporalMesh_iff {M : ℕ} {T : ℝ} {tMesh : Fin (M + 1) → ℝ} :
    IsTemporalMesh T tMesh ↔
      0 < M ∧ StrictMono tMesh ∧ tMesh 0 = 0 ∧ tMesh ⟨M, Nat.lt_succ_self M⟩ = T := by
  unfold IsTemporalMesh; rfl

/-- Any temporal mesh on $[0, T]$ forces $0 < T$. -/
theorem IsTemporalMesh.pos_T {M : ℕ} {T : ℝ} {tMesh : Fin (M + 1) → ℝ}
    (h : IsTemporalMesh T tMesh) : 0 < T := by
  rw [isTemporalMesh_iff] at h
  rcases h with ⟨hM, hmono, h0, hT⟩
  rw [← h0, ← hT]
  exact hmono (show (0 : Fin (M + 1)) < ⟨M, Nat.lt_succ_self M⟩ from hM)

/-- Every time step $t_j - t_{j-1}$ of a temporal mesh is strictly positive. -/
theorem IsTemporalMesh.step_pos {M : ℕ} {T : ℝ} {tMesh : Fin (M + 1) → ℝ}
    (h : IsTemporalMesh T tMesh) (j : Fin M) :
    0 < tMesh j.succ - tMesh j.castSucc :=
  sub_pos.mpr (h.2.1 Fin.castSucc_lt_succ)

/-- Every node $t_j$ of a temporal mesh lies in $[0, T]$. -/
theorem IsTemporalMesh.mem_Icc {M : ℕ} {T : ℝ} {tMesh : Fin (M + 1) → ℝ}
    (h : IsTemporalMesh T tMesh) (j : Fin (M + 1)) : tMesh j ∈ Set.Icc 0 T := by
  rw [isTemporalMesh_iff] at h
  rcases h with ⟨_, hmono, h0, hT⟩
  refine ⟨?_, ?_⟩
  · rw [← h0]; exact hmono.monotone (Fin.zero_le j)
  · rw [← hT]; exact hmono.monotone (Fin.le_last j)

/-- Standard $(M + 1)$-point graded temporal mesh $t_k := T (k / M)^r$ on $[0, T]$. -/
noncomputable def gradedMesh (M : ℕ) (T r : ℝ) (k : Fin (M + 1)) : ℝ :=
  T * ((k : ℝ) / (M : ℝ)) ^ r

lemma gradedMesh_def (M : ℕ) (T r : ℝ) :
    gradedMesh M T r = fun k : Fin (M + 1) ↦ T * ((k : ℝ) / (M : ℝ)) ^ r := by
  unfold gradedMesh; rfl

@[simp, grind =] theorem gradedMesh_apply (M : ℕ) (T r : ℝ) (k : Fin (M + 1)) :
    gradedMesh M T r k = T * ((k : ℝ) / (M : ℝ)) ^ r := by
  unfold gradedMesh; rfl

/-- For $M \ge 1$, $T > 0$, and grading exponent $r > 0$ (in particular $r \ge 1$),
`gradedMesh M T r` is a valid temporal mesh on $[0, T]$. -/
theorem isTemporalMesh_gradedMesh {M : ℕ} {T r : ℝ} (hM : 0 < M) (hT : 0 < T) (hr : 0 < r) :
    IsTemporalMesh T (gradedMesh M T r) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [isTemporalMesh_iff]
  refine ⟨hM, fun i j hij ↦ ?_, ?_, ?_⟩
  · simp only [gradedMesh_apply]
    refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) ?_ hr) hT
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hM_pos
  · simp [gradedMesh_apply, Real.zero_rpow hr.ne']
  · simp [gradedMesh_apply, div_self hM_pos.ne']

/-- Uniform $(M + 1)$-point temporal mesh $t_k := T k / M$ on $[0, T]$. -/
noncomputable def uniformMesh (M : ℕ) (T : ℝ) (k : Fin (M + 1)) : ℝ :=
  T * (k : ℝ) / (M : ℝ)

lemma uniformMesh_def (M : ℕ) (T : ℝ) :
    uniformMesh M T = fun k : Fin (M + 1) ↦ T * (k : ℝ) / (M : ℝ) := by
  unfold uniformMesh; rfl

@[simp, grind =] theorem uniformMesh_apply (M : ℕ) (T : ℝ) (k : Fin (M + 1)) :
    uniformMesh M T k = T * (k : ℝ) / (M : ℝ) := by
  unfold uniformMesh; rfl

/-- `uniformMesh M T` coincides with the $r = 1$ graded mesh `gradedMesh M T 1`. -/
theorem uniformMesh_eq_gradedMesh_one (M : ℕ) (T : ℝ) (k : Fin (M + 1)) :
    uniformMesh M T k = gradedMesh M T 1 k := by
  simp [uniformMesh_apply, gradedMesh_apply, mul_div_assoc]

/-- For $M \ge 1$ and $T > 0$, `uniformMesh M T` is a valid temporal mesh on $[0, T]$. -/
theorem isTemporalMesh_uniformMesh {M : ℕ} {T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    IsTemporalMesh T (uniformMesh M T) := by
  have h := isTemporalMesh_gradedMesh hM hT one_pos
  rwa [show gradedMesh M T 1 = uniformMesh M T from
    funext fun k ↦ (uniformMesh_eq_gradedMesh_one M T k).symm] at h

section PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Standard Lagrange piecewise-linear temporal interpolant $v^I$ associated with a mesh
`tMesh : Fin (M + 1) → ℝ`, clamped to $v(t_0)$ for $t \le t_0$ and to $v(t_M)$ for $t > t_M$,
and affine on each subinterval $(t_{j-1}, t_j]$. -/
noncomputable def piecewiseLinearInterp {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (v : ℝ → E) (t : ℝ) : E :=
  if t ≤ tMesh 0 then v (tMesh 0)
  else if tMesh ⟨M, Nat.lt_succ_self M⟩ < t then v (tMesh ⟨M, Nat.lt_succ_self M⟩)
  else ∑ j : Fin M, (Set.Ioc (tMesh j.castSucc) (tMesh j.succ)).indicator (fun s ↦
    ((tMesh j.succ - s) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.castSucc) +
      ((s - tMesh j.castSucc) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.succ)) t

lemma piecewiseLinearInterp_def {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (v : ℝ → E) :
    piecewiseLinearInterp tMesh v = fun t ↦
      if t ≤ tMesh 0 then v (tMesh 0)
      else if tMesh ⟨M, Nat.lt_succ_self M⟩ < t then v (tMesh ⟨M, Nat.lt_succ_self M⟩)
      else ∑ j : Fin M, (Set.Ioc (tMesh j.castSucc) (tMesh j.succ)).indicator (fun s ↦
        ((tMesh j.succ - s) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.castSucc) +
          ((s - tMesh j.castSucc) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.succ)) t := by
  unfold piecewiseLinearInterp; rfl

@[simp, grind =] theorem piecewiseLinearInterp_apply {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (v : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh v t =
      if t ≤ tMesh 0 then v (tMesh 0)
      else if tMesh ⟨M, Nat.lt_succ_self M⟩ < t then v (tMesh ⟨M, Nat.lt_succ_self M⟩)
      else ∑ j : Fin M, (Set.Ioc (tMesh j.castSucc) (tMesh j.succ)).indicator (fun s ↦
        ((tMesh j.succ - s) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.castSucc) +
          ((s - tMesh j.castSucc) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.succ)) t := by
  unfold piecewiseLinearInterp; rfl

private lemma strictMono_Ioc_notMem_of_ne {M : ℕ} {tMesh : Fin (M + 1) → ℝ}
    (hmono : StrictMono tMesh) {i j : Fin M} (hij : i ≠ j) {t : ℝ}
    (ht : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)) :
    t ∉ Set.Ioc (tMesh i.castSucc) (tMesh i.succ) := by
  intro hti
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hti.2, ht.1]
  · exact hij rfl
  · have hle := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [ht.2, hti.1]

private lemma strictMono_exists_mem_Ioc :
    ∀ {M : ℕ} {tMesh : Fin (M + 1) → ℝ}, StrictMono tMesh →
      ∀ {t : ℝ}, t ∈ Set.Ioc (tMesh 0) (tMesh ⟨M, Nat.lt_succ_self M⟩) →
        ∃ j : Fin M, t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)
  | 0, tMesh, _, _, ht => by
      have h0 : (0 : Fin 1) = ⟨0, Nat.lt_succ_self 0⟩ := rfl
      rw [← h0] at ht
      exact False.elim (lt_irrefl _ (lt_of_lt_of_le ht.1 ht.2))
  | M + 1, tMesh, hmono, t, ht => by
      let tInit : Fin (M + 1) → ℝ := fun k ↦ tMesh k.castSucc
      have hmonoInit : StrictMono tInit :=
        fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)
      by_cases hmid : t ≤ tMesh ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩
      · obtain ⟨j, hj⟩ := strictMono_exists_mem_Ioc hmonoInit (t := t) ⟨ht.1, hmid⟩
        exact ⟨j.castSucc, hj⟩
      · refine ⟨⟨M, Nat.lt_succ_self M⟩, ?_, ht.2⟩
        exact lt_of_not_ge hmid

/-- Clamping of `piecewiseLinearInterp` to the left of $t_0$. -/
theorem piecewiseLinearInterp_of_le_zero {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (v : ℝ → E) {t : ℝ} (ht : t ≤ tMesh 0) :
    piecewiseLinearInterp tMesh v t = v (tMesh 0) := by
  simp [piecewiseLinearInterp_apply, ht]

/-- Subinterval formula for `piecewiseLinearInterp` on $(t_{j-1}, t_j]$. -/
theorem piecewiseLinearInterp_Ioc {M : ℕ} {tMesh : Fin (M + 1) → ℝ} (hmono : StrictMono tMesh)
    (v : ℝ → E) (j : Fin M) {t : ℝ} (ht : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)) :
    piecewiseLinearInterp tMesh v t =
      ((tMesh j.succ - t) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.castSucc) +
        ((t - tMesh j.castSucc) / (tMesh j.succ - tMesh j.castSucc)) • v (tMesh j.succ) := by
  have ht0 : ¬t ≤ tMesh 0 := by
    have hle := hmono.monotone (Fin.zero_le j.castSucc)
    linarith [ht.1]
  have htM : ¬tMesh ⟨M, Nat.lt_succ_self M⟩ < t := by
    have hle := hmono.monotone
      (show j.succ ≤ ⟨M, Nat.lt_succ_self M⟩ from Nat.le_of_lt_succ j.succ.2)
    linarith [ht.2]
  rw [piecewiseLinearInterp_apply, ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (htM h).elim, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem ht _
  · intro i _ hij
    exact Set.indicator_of_notMem (strictMono_Ioc_notMem_of_ne hmono hij ht) _
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Nodal exactness of `piecewiseLinearInterp`: $v^I(t_j) = v(t_j)$ for every
$j \in \{0, \dots, M\}$. -/
theorem piecewiseLinearInterp_node {M : ℕ} {tMesh : Fin (M + 1) → ℝ} (hmono : StrictMono tMesh)
    (v : ℝ → E) (j : Fin (M + 1)) :
    piecewiseLinearInterp tMesh v (tMesh j) = v (tMesh j) := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [piecewiseLinearInterp_apply]
  · have hpos : 0 < tMesh k.succ - tMesh k.castSucc :=
      sub_pos.mpr (hmono Fin.castSucc_lt_succ)
    have hmem : tMesh k.succ ∈ Set.Ioc (tMesh k.castSucc) (tMesh k.succ) :=
      ⟨hmono Fin.castSucc_lt_succ, le_rfl⟩
    rw [piecewiseLinearInterp_Ioc hmono v k hmem, sub_self, zero_div, zero_smul, zero_add,
      div_self hpos.ne', one_smul]

/-- Clamping of `piecewiseLinearInterp` to the right of $t_M$. -/
theorem piecewiseLinearInterp_of_ge_last {M : ℕ} {tMesh : Fin (M + 1) → ℝ}
    (hmono : StrictMono tMesh) (v : ℝ → E) {t : ℝ}
    (ht : tMesh ⟨M, Nat.lt_succ_self M⟩ ≤ t) :
    piecewiseLinearInterp tMesh v t = v (tMesh ⟨M, Nat.lt_succ_self M⟩) := by
  rcases ht.eq_or_lt with rfl | hlt
  · exact piecewiseLinearInterp_node hmono v ⟨M, Nat.lt_succ_self M⟩
  · have ht0 : ¬t ≤ tMesh 0 := by
      have hle := hmono.monotone (Fin.zero_le ⟨M, Nat.lt_succ_self M⟩)
      linarith
    simp [piecewiseLinearInterp_apply, ht0, hlt]

/-- `piecewiseLinearInterp` depends only on the nodal values of $v$ at `tMesh`. -/
theorem piecewiseLinearInterp_congr_nodes {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    {v₁ v₂ : ℝ → E} (h : ∀ k : Fin (M + 1), v₁ (tMesh k) = v₂ (tMesh k)) (t : ℝ) :
    piecewiseLinearInterp tMesh v₁ t = piecewiseLinearInterp tMesh v₂ t := by
  simp only [piecewiseLinearInterp_apply, h]

/-- Idempotence of `piecewiseLinearInterp`: $(v^I)^I = v^I$ on any strict mesh. -/
theorem piecewiseLinearInterp_idem {M : ℕ} {tMesh : Fin (M + 1) → ℝ} (hmono : StrictMono tMesh)
    (v : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh (piecewiseLinearInterp tMesh v) t =
      piecewiseLinearInterp tMesh v t :=
  piecewiseLinearInterp_congr_nodes tMesh (piecewiseLinearInterp_node hmono v) t

/-- `piecewiseLinearInterp` maps the zero function to zero. -/
theorem piecewiseLinearInterp_zero {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (t : ℝ) :
    piecewiseLinearInterp tMesh (0 : ℝ → E) t = 0 := by
  simp [piecewiseLinearInterp_apply]

/-- Additivity of `piecewiseLinearInterp` in the interpolated function. -/
theorem piecewiseLinearInterp_add {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (v₁ v₂ : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh (v₁ + v₂) t =
      piecewiseLinearInterp tMesh v₁ t + piecewiseLinearInterp tMesh v₂ t := by
  simp only [piecewiseLinearInterp_apply, Pi.add_apply]
  split_ifs
  · rfl
  · rfl
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)
    · simp only [Set.indicator_of_mem hj, smul_add]
      abel
    · simp [Set.indicator_of_notMem hj]

/-- Scalar homogeneity of `piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_smul {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (c : ℝ) (v : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh (c • v) t = c • piecewiseLinearInterp tMesh v t := by
  simp only [piecewiseLinearInterp_apply, Pi.smul_apply]
  split_ifs
  · rfl
  · rfl
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)
    · simp only [Set.indicator_of_mem hj, smul_add, smul_comm c]
    · simp [Set.indicator_of_notMem hj]

/-- Negation commutes with `piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_neg {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (v : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh (-v) t = -piecewiseLinearInterp tMesh v t := by
  rw [← neg_one_smul ℝ v, piecewiseLinearInterp_smul, neg_one_smul]

/-- Subtractivity of `piecewiseLinearInterp` in the interpolated function. -/
theorem piecewiseLinearInterp_sub {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (v₁ v₂ : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh (v₁ - v₂) t =
      piecewiseLinearInterp tMesh v₁ t - piecewiseLinearInterp tMesh v₂ t := by
  rw [sub_eq_add_neg, piecewiseLinearInterp_add, piecewiseLinearInterp_neg, sub_eq_add_neg]

/-- Linear-combination identity for `piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_linear {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (c₁ c₂ : ℝ) (v₁ v₂ : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh (c₁ • v₁ + c₂ • v₂) t =
      c₁ • piecewiseLinearInterp tMesh v₁ t + c₂ • piecewiseLinearInterp tMesh v₂ t := by
  rw [piecewiseLinearInterp_add, piecewiseLinearInterp_smul, piecewiseLinearInterp_smul]

/-- `piecewiseLinearInterp` reproduces constant functions on any strict mesh. -/
theorem piecewiseLinearInterp_const {M : ℕ} {tMesh : Fin (M + 1) → ℝ} (hmono : StrictMono tMesh)
    (c : E) (t : ℝ) :
    piecewiseLinearInterp tMesh (fun _ ↦ c) t = c := by
  by_cases ht0 : t ≤ tMesh 0
  · exact piecewiseLinearInterp_of_le_zero tMesh _ ht0
  · by_cases htM : tMesh ⟨M, Nat.lt_succ_self M⟩ ≤ t
    · exact piecewiseLinearInterp_of_ge_last hmono _ htM
    · obtain ⟨j, hj⟩ := strictMono_exists_mem_Ioc hmono ⟨not_le.mp ht0, (not_le.mp htM).le⟩
      have hpos : 0 < tMesh j.succ - tMesh j.castSucc :=
        sub_pos.mpr (hmono Fin.castSucc_lt_succ)
      rw [piecewiseLinearInterp_Ioc hmono _ j hj, ← add_smul, ← add_div,
        sub_add_sub_cancel, div_self hpos.ne', one_smul]

/-- Spatial continuous linear operators commute with temporal piecewise-linear interpolation:
$(L u)^I = L (u^I)$. -/
theorem piecewiseLinearInterp_clm {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (L : E →L[ℝ] F) (u : ℝ → E) (t : ℝ) :
    piecewiseLinearInterp tMesh (fun s ↦ L (u s)) t =
      L (piecewiseLinearInterp tMesh u t) := by
  simp only [piecewiseLinearInterp_apply]
  split_ifs
  · rfl
  · rfl
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)
    · simp [Set.indicator_of_mem hj, map_add, map_smul]
    · simp [Set.indicator_of_notMem hj]

/-! ### Discrete Backward Differences and Left-Continuous Time Derivative -/

/-- Discrete backward temporal difference $\delta_t^j u_h := (t_j - t_{j-1})^{-1} (u_h(t_j) -
u_h(t_{j-1}))$ for $1 \le j \le M$, with the convention $\delta_t^0 u_h := \delta_t^1 u_h$
(and clamped to $\delta_t^1 u_h$ for $j > M$, or $0$ when $M = 0$). -/
noncomputable def deltaT {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (u : ℝ → E) (j : ℕ) : E :=
  if h : 1 ≤ j ∧ j ≤ M then
    (tMesh ⟨j, by omega⟩ - tMesh ⟨j - 1, by omega⟩)⁻¹ •
      (u (tMesh ⟨j, by omega⟩) - u (tMesh ⟨j - 1, by omega⟩))
  else if hM : 0 < M then
    (tMesh ⟨1, by omega⟩ - tMesh 0)⁻¹ • (u (tMesh ⟨1, by omega⟩) - u (tMesh 0))
  else 0

lemma deltaT_def {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (u : ℝ → E) :
    deltaT tMesh u = fun j : ℕ ↦
      if h : 1 ≤ j ∧ j ≤ M then
        (tMesh ⟨j, by omega⟩ - tMesh ⟨j - 1, by omega⟩)⁻¹ •
          (u (tMesh ⟨j, by omega⟩) - u (tMesh ⟨j - 1, by omega⟩))
      else if hM : 0 < M then
        (tMesh ⟨1, by omega⟩ - tMesh 0)⁻¹ • (u (tMesh ⟨1, by omega⟩) - u (tMesh 0))
      else 0 := by
  unfold deltaT; rfl

@[simp, grind =] theorem deltaT_apply {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (u : ℝ → E) (j : ℕ) :
    deltaT tMesh u j =
      if h : 1 ≤ j ∧ j ≤ M then
        (tMesh ⟨j, by omega⟩ - tMesh ⟨j - 1, by omega⟩)⁻¹ •
          (u (tMesh ⟨j, by omega⟩) - u (tMesh ⟨j - 1, by omega⟩))
      else if hM : 0 < M then
        (tMesh ⟨1, by omega⟩ - tMesh 0)⁻¹ • (u (tMesh ⟨1, by omega⟩) - u (tMesh 0))
      else 0 := by
  unfold deltaT; rfl

/-- On each subinterval index $j + 1$ ($j : \mathrm{Fin}\,M$), `deltaT` evaluates to the
backward difference quotient $(t_{j+1} - t_j)^{-1}(u(t_{j+1}) - u(t_j))$. -/
theorem deltaT_succ {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (u : ℝ → E) (j : Fin M) :
    deltaT tMesh u (j.1 + 1) =
      (tMesh j.succ - tMesh j.castSucc)⁻¹ • (u (tMesh j.succ) - u (tMesh j.castSucc)) := by
  rw [deltaT_apply]
  split_ifs <;> first | rfl | omega

/-- Convention $\delta_t^0 u_h = \delta_t^1 u_h$ for the initial interval $[0, t_1]$. -/
theorem deltaT_zero_eq_one {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (u : ℝ → E) :
    deltaT tMesh u 0 = deltaT tMesh u 1 := by
  rw [deltaT_apply, deltaT_apply]
  split_ifs <;> first | rfl | omega

/-- Left-continuous piecewise-constant discrete temporal derivative of $u_h$, equal to
$\delta_t^{j+1} u_h$ on each $(t_j, t_{j+1}]$ and $\delta_t^0 u_h = \delta_t^1 u_h$ at $t_0$. -/
noncomputable def discreteTimeDeriv {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (u : ℝ → E) (t : ℝ) : E :=
  if t ≤ tMesh 0 then deltaT tMesh u 0
  else if tMesh ⟨M, Nat.lt_succ_self M⟩ < t then deltaT tMesh u M
  else ∑ j : Fin M, (Set.Ioc (tMesh j.castSucc) (tMesh j.succ)).indicator
    (fun _ ↦ deltaT tMesh u (j.1 + 1)) t

lemma discreteTimeDeriv_def {M : ℕ} (tMesh : Fin (M + 1) → ℝ) (u : ℝ → E) :
    discreteTimeDeriv tMesh u = fun t ↦
      if t ≤ tMesh 0 then deltaT tMesh u 0
      else if tMesh ⟨M, Nat.lt_succ_self M⟩ < t then deltaT tMesh u M
      else ∑ j : Fin M, (Set.Ioc (tMesh j.castSucc) (tMesh j.succ)).indicator
        (fun _ ↦ deltaT tMesh u (j.1 + 1)) t := by
  unfold discreteTimeDeriv; rfl

@[simp, grind =] theorem discreteTimeDeriv_apply {M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (u : ℝ → E) (t : ℝ) :
    discreteTimeDeriv tMesh u t =
      if t ≤ tMesh 0 then deltaT tMesh u 0
      else if tMesh ⟨M, Nat.lt_succ_self M⟩ < t then deltaT tMesh u M
      else ∑ j : Fin M, (Set.Ioc (tMesh j.castSucc) (tMesh j.succ)).indicator
        (fun _ ↦ deltaT tMesh u (j.1 + 1)) t := by
  unfold discreteTimeDeriv; rfl

/-- On each subinterval $(t_j, t_{j+1}]$, `discreteTimeDeriv` is constant and equal to
`deltaT tMesh u (j + 1)`. -/
theorem discreteTimeDeriv_Ioc {M : ℕ} {tMesh : Fin (M + 1) → ℝ} (hmono : StrictMono tMesh)
    (u : ℝ → E) (j : Fin M) {t : ℝ} (ht : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)) :
    discreteTimeDeriv tMesh u t = deltaT tMesh u (j.1 + 1) := by
  have ht0 : ¬t ≤ tMesh 0 := by
    have hle := hmono.monotone (Fin.zero_le j.castSucc)
    linarith [ht.1]
  have htM : ¬tMesh ⟨M, Nat.lt_succ_self M⟩ < t := by
    have hle := hmono.monotone
      (show j.succ ≤ ⟨M, Nat.lt_succ_self M⟩ from Nat.le_of_lt_succ j.succ.2)
    linarith [ht.2]
  rw [discreteTimeDeriv_apply, ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (htM h).elim, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem ht _
  · intro i _ hij
    exact Set.indicator_of_notMem (strictMono_Ioc_notMem_of_ne hmono hij ht) _
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- At every mesh node $t_k$ ($k \in \{0, \dots, M\}$), `discreteTimeDeriv` evaluates to
`deltaT tMesh u k`. -/
theorem discreteTimeDeriv_node {M : ℕ} {tMesh : Fin (M + 1) → ℝ} (hmono : StrictMono tMesh)
    (u : ℝ → E) (k : Fin (M + 1)) :
    discreteTimeDeriv tMesh u (tMesh k) = deltaT tMesh u k.1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [discreteTimeDeriv_apply]
  · exact discreteTimeDeriv_Ioc hmono u j ⟨hmono Fin.castSucc_lt_succ, le_rfl⟩

/-- On each subinterval $(t_j, t_{j+1}]$, the left-hand derivative `timeFracDeriv 1` of the
piecewise-linear interpolant $u^I$ equals the backward difference $\delta_t^{j+1} u$. -/
theorem timeFracDeriv_one_piecewiseLinearInterp_Ioc {M : ℕ} {tMesh : Fin (M + 1) → ℝ}
    (hmono : StrictMono tMesh) (u : ℝ → E) (j : Fin M) {t : ℝ}
    (ht : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)) :
    timeFracDeriv 1 (piecewiseLinearInterp tMesh u) t = deltaT tMesh u (j.1 + 1) := by
  rw [timeFracDeriv_one, deltaT_succ]
  let g : ℝ → E := fun s ↦
    ((tMesh j.succ - s) / (tMesh j.succ - tMesh j.castSucc)) • u (tMesh j.castSucc) +
      ((s - tMesh j.castSucc) / (tMesh j.succ - tMesh j.castSucc)) • u (tMesh j.succ)
  have heq : piecewiseLinearInterp tMesh u =ᶠ[𝓝[Set.Iic t] t] g := by
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1))
      self_mem_nhdsWithin] with s hs
    exact piecewiseLinearInterp_Ioc hmono u j ⟨hs.1, le_trans hs.2 ht.2⟩
  have hd1 : HasDerivAt (fun s : ℝ ↦ (tMesh j.succ - s) / (tMesh j.succ - tMesh j.castSucc))
      (-(tMesh j.succ - tMesh j.castSucc)⁻¹) t := by
    simpa [neg_div, one_div] using
      ((hasDerivAt_id t).const_sub (tMesh j.succ)).div_const (tMesh j.succ - tMesh j.castSucc)
  have hd2 : HasDerivAt (fun s : ℝ ↦ (s - tMesh j.castSucc) / (tMesh j.succ - tMesh j.castSucc))
      (tMesh j.succ - tMesh j.castSucc)⁻¹ t := by
    simpa [one_div] using
      ((hasDerivAt_id t).sub_const (tMesh j.castSucc)).div_const
        (tMesh j.succ - tMesh j.castSucc)
  have hdg : HasDerivAt g
      ((tMesh j.succ - tMesh j.castSucc)⁻¹ • (u (tMesh j.succ) - u (tMesh j.castSucc))) t := by
    convert (hd1.smul_const (u (tMesh j.castSucc))).add
      (hd2.smul_const (u (tMesh j.succ))) using 1
    rw [neg_smul, smul_sub, sub_eq_neg_add]
  exact ((hdg.hasDerivWithinAt (s := Set.Iic t)).congr_of_eventuallyEq heq
    (piecewiseLinearInterp_Ioc hmono u j ht)).derivWithin (uniqueDiffWithinAt_Iic t)

/-! ### L1 Residual Identities -/

private lemma fin_one_eq_succ_zero {M : ℕ} (hM : 0 < M) :
    (1 : Fin (M + 1)) = (⟨0, hM⟩ : Fin M).succ := by
  ext
  simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hM)]

/-- Nodal vanishing of the L1 residual at $t_1, \dots, t_M$ implies that $R_h^I$ is supported on
$[0, t_1]$ and affine between $R_h(t_0)$ and $0$ (`\eqref{L1method}`, valid for all $M \ge 1$). -/
theorem l1_residual_nodes {m M : ℕ} {T : ℝ} {tMesh : Fin (M + 1) → ℝ}
    (hMesh : IsTemporalMesh T tMesh) (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (u_h Lu_h f : ℝ → E)
    (hNodes : ∀ j : Fin M, pdeResidual α q u_h Lu_h f (tMesh j.succ) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    piecewiseLinearInterp tMesh (pdeResidual α q u_h Lu_h f) t =
      if t < tMesh 1 then
        ((tMesh 1 - t) / (tMesh 1 - tMesh 0)) • pdeResidual α q u_h Lu_h f (tMesh 0)
      else 0 := by
  rcases (isTemporalMesh_iff.mp hMesh) with ⟨hM, hmono, h0, hT⟩
  set R_h := pdeResidual α q u_h Lu_h f
  have h1_eq : (1 : Fin (M + 1)) = (⟨0, hM⟩ : Fin M).succ := fin_one_eq_succ_zero hM
  have ht1_pos : tMesh 0 < tMesh 1 := by
    rw [h1_eq]; exact hmono (Fin.succ_pos ⟨0, hM⟩)
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have ht0_lt : (0 : ℝ) < tMesh 1 := by linarith
    rw [← h0, piecewiseLinearInterp_node hmono R_h 0, h0,
      ite_eq_left_iff.mpr fun h ↦ (h ht0_lt).elim,
      div_self (by linarith : tMesh 1 - 0 ≠ 0), one_smul]
  · obtain ⟨j, hj⟩ := strictMono_exists_mem_Ioc hmono (t := t)
      ⟨by linarith, by linarith [ht.2]⟩
    rw [piecewiseLinearInterp_Ioc hmono R_h j hj, hNodes j, smul_zero, add_zero]
    by_cases hj0 : j = ⟨0, hM⟩
    · subst hj0
      change ((tMesh (⟨0, hM⟩ : Fin M).succ - t) /
          (tMesh (⟨0, hM⟩ : Fin M).succ - tMesh 0)) • R_h (tMesh 0) = _
      rw [← h1_eq]
      rcases hj.2.eq_or_lt with h_eq | h_lt
      · rw [← h1_eq] at h_eq
        rw [h_eq, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim,
          sub_self, zero_div, zero_smul]
      · rw [← h1_eq] at h_lt
        rw [ite_eq_left_iff.mpr fun h ↦ (h h_lt).elim]
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      let prev : Fin M := ⟨j.1 - 1, by omega⟩
      have hcast : j.castSucc = prev.succ := by ext; simp [prev]; omega
      have hnot_lt : ¬t < tMesh 1 := by
        rw [h1_eq]
        have hle : (⟨0, hM⟩ : Fin M).succ ≤ j.castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        have hm := hmono.monotone hle
        linarith [hj.1]
      rw [hcast, hNodes prev, smul_zero, ite_eq_right_iff.mpr fun h ↦ (hnot_lt h).elim]

/-- When every fractional order satisfies $\alpha_i < 1$, the PDE residual at $t = 0$ reduces to
$L u_h(0) - f(0)$ because $D_t^{\alpha_i} u_h(0) = 0$. -/
theorem l1_residual_zero_of_lt_one {m : ℕ} {α : Fin m → ℝ} (hα : ∀ i, α i < 1)
    (q : Fin m → ℝ → ℝ) (u_h Lu_h f : ℝ → E) :
    pdeResidual α q u_h Lu_h f 0 = Lu_h 0 - f 0 := by
  rw [pdeResidual_apply, multitermCaputoDeriv_apply]
  have hsum : (∑ i : Fin m, q i 0 • timeFracDeriv (α i) u_h 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [timeFracDeriv_of_ne_one (hα i).ne, MeasureTheory.marchaudCaputoZeroDeriv_same, smul_zero]
  rw [hsum, zero_add]

/-- Explicit closed form $R_h^I(t) = (1 - t / t_1)^+ (L u_h(0) - f(0))$ for $\alpha_i < 1$ on
$[0, T]$. -/
theorem l1_residual_interp_eq {m M : ℕ} {T : ℝ} {tMesh : Fin (M + 1) → ℝ}
    (hMesh : IsTemporalMesh T tMesh) {α : Fin m → ℝ} (hα : ∀ i, α i < 1)
    (q : Fin m → ℝ → ℝ) (u_h Lu_h f : ℝ → E)
    (hNodes : ∀ j : Fin M, pdeResidual α q u_h Lu_h f (tMesh j.succ) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    piecewiseLinearInterp tMesh (pdeResidual α q u_h Lu_h f) t =
      posPart (fun s ↦ 1 - s / tMesh 1) t • (Lu_h 0 - f 0) := by
  rcases (isTemporalMesh_iff.mp hMesh) with ⟨hM, hmono, h0, _⟩
  have ht1_pos : 0 < tMesh 1 := by
    rw [← h0, fin_one_eq_succ_zero hM]
    exact hmono (Fin.succ_pos ⟨0, hM⟩)
  rw [l1_residual_nodes hMesh α q u_h Lu_h f hNodes ht, h0, sub_zero,
    l1_residual_zero_of_lt_one hα, posPart_apply]
  split_ifs with hlt
  · have hpos : 0 ≤ 1 - t / tMesh 1 := sub_nonneg.mpr ((div_le_one ht1_pos).mpr hlt.le)
    rw [max_eq_right hpos, sub_div, div_self ht1_pos.ne']
  · have hnonpos : 1 - t / tMesh 1 ≤ 0 :=
      sub_nonpos.mpr ((one_le_div ht1_pos).mpr (not_lt.mp hlt))
    rw [max_eq_left hnonpos, zero_smul]

/-- Operator-free residual sampling identity: whenever $(L u_h)^I(t) = L u_h(t)$, the residual
bubble $R_h - R_h^I$ equals $(D_t^{\bar\alpha} u_h - f) - (D_t^{\bar\alpha} u_h - f)^I$ without
applying $L$. -/
theorem l1_residual_sub_interp {m M : ℕ} (tMesh : Fin (M + 1) → ℝ)
    (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (u_h Lu_h f : ℝ → E) {t : ℝ}
    (hL : piecewiseLinearInterp tMesh Lu_h t = Lu_h t) :
    pdeResidual α q u_h Lu_h f t -
        piecewiseLinearInterp tMesh (pdeResidual α q u_h Lu_h f) t =
      (multitermCaputoDeriv α q u_h t - f t) -
        piecewiseLinearInterp tMesh (fun s ↦ multitermCaputoDeriv α q u_h s - f s) t := by
  have hdecomp : pdeResidual α q u_h Lu_h f =
      (fun s ↦ multitermCaputoDeriv α q u_h s - f s) + Lu_h := by
    ext s
    rw [pdeResidual_apply, Pi.add_apply, add_sub_right_comm]
  rw [hdecomp, piecewiseLinearInterp_add, hL]
  simp only [Pi.add_apply]
  abel

/-- Subinterval evaluation of $(q_1 \partial_t u_h)^I$ when $\alpha_1 = 1$: on every
$(t_j, t_{j+1}]$ ($j \in \{0, \dots, M - 1\}$), $(q_1 \partial_t u_h)^I(t) = q_1^I(t)
\delta_t^{j+1} u_h - q_1(t_j) \frac{t_{j+1} - t}{t_{j+1} - t_j} (\delta_t^{j+1} u_h -
\delta_t^j u_h)$. -/
theorem l1_q1_deriv_interp {M : ℕ} {tMesh : Fin (M + 1) → ℝ} (hmono : StrictMono tMesh)
    (q₁ : ℝ → ℝ) (u_h : ℝ → E) (j : Fin M) {t : ℝ}
    (ht : t ∈ Set.Ioc (tMesh j.castSucc) (tMesh j.succ)) :
    piecewiseLinearInterp tMesh (fun s ↦ q₁ s • discreteTimeDeriv tMesh u_h s) t =
      piecewiseLinearInterp tMesh q₁ t • deltaT tMesh u_h (j.1 + 1) -
        (q₁ (tMesh j.castSucc) * ((tMesh j.succ - t) / (tMesh j.succ - tMesh j.castSucc))) •
          (deltaT tMesh u_h (j.1 + 1) - deltaT tMesh u_h j.1) := by
  rw [piecewiseLinearInterp_Ioc hmono _ j ht, piecewiseLinearInterp_Ioc hmono q₁ j ht,
    discreteTimeDeriv_node hmono u_h j.castSucc, discreteTimeDeriv_node hmono u_h j.succ]
  simp only [Fin.val_castSucc, Fin.val_succ, smul_eq_mul, add_smul, mul_smul, smul_sub]
  rw [smul_comm (q₁ (tMesh j.castSucc)), smul_comm (q₁ (tMesh j.castSucc))]
  abel

/-- On the initial interval $[t_0, t_1]$, since $\delta_t^0 u_h = \delta_t^1 u_h$, the
interpolant simplifies to $(q_1 \partial_t u_h)^I(t) = q_1^I(t) \delta_t^1 u_h$. -/
theorem l1_q1_deriv_interp_first {M : ℕ} (hM : 0 < M) {tMesh : Fin (M + 1) → ℝ}
    (hmono : StrictMono tMesh) (q₁ : ℝ → ℝ) (u_h : ℝ → E) {t : ℝ}
    (ht : t ∈ Set.Icc (tMesh 0) (tMesh 1)) :
    piecewiseLinearInterp tMesh (fun s ↦ q₁ s • discreteTimeDeriv tMesh u_h s) t =
      piecewiseLinearInterp tMesh q₁ t • deltaT tMesh u_h 1 := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · rw [piecewiseLinearInterp_node hmono _ 0, piecewiseLinearInterp_node hmono q₁ 0,
      discreteTimeDeriv_node hmono u_h 0, Fin.val_zero, deltaT_zero_eq_one]
  · have hmem : t ∈ Set.Ioc (tMesh (⟨0, hM⟩ : Fin M).castSucc)
        (tMesh (⟨0, hM⟩ : Fin M).succ) := by
      simpa [← fin_one_eq_succ_zero hM] using And.intro hlt ht.2
    rw [l1_q1_deriv_interp hmono q₁ u_h ⟨0, hM⟩ hmem, Fin.val_mk, Nat.zero_add,
      ← deltaT_zero_eq_one, sub_self, smul_zero, sub_zero]

end PiecewiseLinear

/-! ### Adaptive Algorithm Acceptance and Step Bounds -/

/-- Acceptance condition produced by the adaptive algorithm (`\ref{fig_alg}`): `tMesh` is a
temporal mesh on $[0, T]$ on each open subinterval $(t_{j-1}, t_j)$ of which the residual norm
satisfies $\|R_h(\cdot, t)\| \le \mathrm{TOL} \cdot \mathcal{R}_p(t)$. -/
def IsAdaptiveAcceptedMesh {M : ℕ} (T : ℝ) (tMesh : Fin (M + 1) → ℝ)
    (resNorm R_p : ℝ → ℝ) (tol : ℝ) : Prop :=
  IsTemporalMesh T tMesh ∧
    ∀ j : Fin M, ∀ t ∈ Set.Ioo (tMesh j.castSucc) (tMesh j.succ), resNorm t ≤ tol * R_p t

lemma isAdaptiveAcceptedMesh_def {M : ℕ} (T : ℝ) (tMesh : Fin (M + 1) → ℝ)
    (resNorm R_p : ℝ → ℝ) (tol : ℝ) :
    IsAdaptiveAcceptedMesh T tMesh resNorm R_p tol =
      (IsTemporalMesh T tMesh ∧
        ∀ j : Fin M, ∀ t ∈ Set.Ioo (tMesh j.castSucc) (tMesh j.succ),
          resNorm t ≤ tol * R_p t) := by
  unfold IsAdaptiveAcceptedMesh; rfl

@[simp, grind =] theorem isAdaptiveAcceptedMesh_iff {M : ℕ} {T : ℝ}
    {tMesh : Fin (M + 1) → ℝ} {resNorm R_p : ℝ → ℝ} {tol : ℝ} :
    IsAdaptiveAcceptedMesh T tMesh resNorm R_p tol ↔
      IsTemporalMesh T tMesh ∧
        ∀ j : Fin M, ∀ t ∈ Set.Ioo (tMesh j.castSucc) (tMesh j.succ),
          resNorm t ≤ tol * R_p t := by
  unfold IsAdaptiveAcceptedMesh; rfl

/-- When `tMesh` is accepted by the adaptive algorithm and the L1 residual vanishes at the nodes
$t_1, \dots, t_M$, the global bound $\|R_h(\cdot, t)\| \le \mathrm{TOL} \cdot \mathcal{R}_p(t)$
holds on all of $(0, T]$. -/
theorem adaptive_mesh_res_le {M : ℕ} {T : ℝ} {tMesh : Fin (M + 1) → ℝ}
    {resNorm R_p : ℝ → ℝ} {tol : ℝ}
    (hAcc : IsAdaptiveAcceptedMesh T tMesh resNorm R_p tol)
    (hNodeZero : ∀ j : Fin M, resNorm (tMesh j.succ) = 0)
    (htol : 0 ≤ tol) (hRp : ∀ j : Fin M, 0 ≤ R_p (tMesh j.succ)) :
    ∀ t ∈ Set.Ioc 0 T, resNorm t ≤ tol * R_p t := by
  intro t ht
  rcases (isAdaptiveAcceptedMesh_iff.mp hAcc) with ⟨hMesh, hSub⟩
  rcases (isTemporalMesh_iff.mp hMesh) with ⟨_, hmono, h0, hT⟩
  obtain ⟨j, hj⟩ := strictMono_exists_mem_Ioc hmono (t := t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases hj.2.eq_or_lt with rfl | hlt
  · rw [hNodeZero j]
    exact mul_nonneg htol (hRp j)
  · exact hSub j t ⟨hj.1, hlt⟩

/-- Step-halving / $Q$-refinement update in `\ref{fig_alg}` (`flag = 0`): for $Q > 1$ and
$t_{m-1} < t_m$, the refined candidate $t_{m-1} + (t_m - t_{m-1}) / Q$ lies strictly in
$(t_{m-1}, t_m)$. -/
theorem adaptive_step_refine_mem_Ioo {tPrev tCurr Q : ℝ} (ht : tPrev < tCurr) (hQ : 1 < Q) :
    tPrev + (tCurr - tPrev) / Q ∈ Set.Ioo tPrev tCurr := by
  have hdiff : 0 < tCurr - tPrev := sub_pos.mpr ht
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  refine ⟨by linarith [div_pos hdiff hQ0], ?_⟩
  have hlt : (tCurr - tPrev) / Q < tCurr - tPrev := div_lt_self hdiff hQ
  linarith

/-- Step-coarsening update in `\ref{fig_alg}` (`flag = 1`): for $Q > 1$ and $t_{m-1} < t_m < T$,
the coarsened candidate $\min\{t_{m-1} + Q (t_m - t_{m-1}), T\}$ lies in $(t_m, T]$. -/
theorem adaptive_step_coarsen_mem_Ioc {tPrev tCurr T Q : ℝ}
    (ht : tPrev < tCurr) (hT : tCurr < T) (hQ : 1 < Q) :
    min (tPrev + Q * (tCurr - tPrev)) T ∈ Set.Ioc tCurr T := by
  refine ⟨lt_min ?_ hT, min_le_right _ _⟩
  nlinarith

/-! ### Numerical Benchmark Examples (`exa:1`–`exa:6`) -/

private lemma continuous_if_lt_const {c : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : f c = g c) :
    Continuous (fun t ↦ if t < c then f t else g t) := by
  refine continuous_if (fun a ha ↦ ?_) hf.continuousOn hg.continuousOn
  have heq : a = c := frontier_lt_subset_eq continuous_id continuous_const ha
  rwa [heq]

/-- Fractional order tuple $(\alpha_1, \alpha_2) = (\alpha, \frac{2}{3}\alpha)$ of Examples
`\ref{exa:1}`–`\ref{exa:4}` (`\eqref{testA}`). -/
noncomputable def exa1Alpha (α : ℝ) (i : Fin 2) : ℝ := if i = 0 then α else (2 / 3) * α

lemma exa1Alpha_def (α : ℝ) : exa1Alpha α = fun i : Fin 2 ↦ if i = 0 then α else (2 / 3) * α := by
  unfold exa1Alpha; rfl

@[simp, grind =] theorem exa1Alpha_apply (α : ℝ) (i : Fin 2) :
    exa1Alpha α i = if i = 0 then α else (2 / 3) * α := by unfold exa1Alpha; rfl

/-- For $\alpha \in (0, 1)$, `exa1Alpha α` is strictly decreasing and lies in $(0, 1)$. -/
theorem exa1Alpha_valid {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictAnti (exa1Alpha α) ∧ ∀ i : Fin 2, 0 < exa1Alpha α i ∧ exa1Alpha α i < 1 := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all; linarith [hα.1]
  · fin_cases i <;> simp <;> constructor <;> linarith [hα.1, hα.2]

/-- Variable coefficients $q_1(t) = \frac{1}{2} e^{-t/5}$ and $q_2(t) = 1 - q_1(t)$ of Examples
`\ref{exa:1}` and `\ref{exa:4}` (`\eqref{testA}`). -/
noncomputable def exa1Q (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then (1 / 2) * Real.exp (-t / 5) else 1 - (1 / 2) * Real.exp (-t / 5)

lemma exa1Q_def : exa1Q = fun (i : Fin 2) (t : ℝ) ↦
    if i = 0 then (1 / 2) * Real.exp (-t / 5) else 1 - (1 / 2) * Real.exp (-t / 5) := by
  unfold exa1Q; rfl

@[simp, grind =] theorem exa1Q_apply (i : Fin 2) (t : ℝ) : exa1Q i t =
    if i = 0 then (1 / 2) * Real.exp (-t / 5) else 1 - (1 / 2) * Real.exp (-t / 5) := by
  unfold exa1Q; rfl

/-- `exa1Q` satisfies all standing continuity, nonnegativity, and positive-sum hypotheses on
$[0, 1]$. -/
theorem exa1Q_valid :
    (∀ i : Fin 2, ContinuousOn (exa1Q i) (Set.Icc 0 1)) ∧
    (∀ i : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ exa1Q i t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin 2, exa1Q i t) := by
  refine ⟨fun i ↦ ?_, fun i t ht ↦ ?_, fun t _ ↦ by simp [Fin.sum_univ_two]⟩
  · rw [exa1Q_def]; fin_cases i
    · simpa using (by fun_prop : Continuous fun t : ℝ ↦ (1 / 2) * Real.exp (-t / 5)).continuousOn
    · simpa using
        (by fun_prop : Continuous fun t : ℝ ↦ 1 - (1 / 2) * Real.exp (-t / 5)).continuousOn
  · have hexp_pos : 0 < Real.exp (-t / 5) := Real.exp_pos _
    have hexp_le : Real.exp (-t / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    fin_cases i <;> simp <;> linarith

/-- Piecewise variable coefficients $q_1(t) = \cos^2(\pi t)$ ($t < 1/2$), $q_1(t) = 0$
($t \ge 1/2$), and $q_2(t) = 1 - q_1(t)$ of Example `\ref{exa:2}`. -/
noncomputable def exa2Q (i : Fin 2) (t : ℝ) : ℝ :=
  let q1 := if t < 1 / 2 then Real.cos (Real.pi * t) ^ 2 else 0
  if i = 0 then q1 else 1 - q1

lemma exa2Q_def : exa2Q = fun (i : Fin 2) (t : ℝ) ↦
    let q1 := if t < 1 / 2 then Real.cos (Real.pi * t) ^ 2 else 0
    if i = 0 then q1 else 1 - q1 := by unfold exa2Q; rfl

@[simp, grind =] theorem exa2Q_apply (i : Fin 2) (t : ℝ) : exa2Q i t =
    if i = 0 then (if t < 1 / 2 then Real.cos (Real.pi * t) ^ 2 else 0)
    else 1 - (if t < 1 / 2 then Real.cos (Real.pi * t) ^ 2 else 0) := by unfold exa2Q; rfl

/-- `exa2Q` satisfies continuity (across the $t = 1/2$ interface via $\cos(\pi / 2) = 0$),
nonnegativity, and positive sum on $[0, 1]$. -/
theorem exa2Q_valid :
    (∀ i : Fin 2, ContinuousOn (exa2Q i) (Set.Icc 0 1)) ∧
    (∀ i : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ exa2Q i t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin 2, exa2Q i t) := by
  have hq1 : Continuous (fun t : ℝ ↦ if t < 1 / 2 then Real.cos (Real.pi * t) ^ 2 else 0) := by
    refine continuous_if_lt_const (by fun_prop) continuous_const ?_
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, sq, mul_zero]
  have hq2 : Continuous (fun t : ℝ ↦
      1 - if t < 1 / 2 then Real.cos (Real.pi * t) ^ 2 else 0) := continuous_const.sub hq1
  refine ⟨fun i ↦ ?_, fun i t _ ↦ ?_, fun t _ ↦ by simp [Fin.sum_univ_two]⟩
  · rw [exa2Q_def]; fin_cases i
    · simpa using hq1.continuousOn
    · simpa using hq2.continuousOn
  · have h1 := Real.cos_sq_le_one (Real.pi * t)
    have h2 := sq_nonneg (Real.cos (Real.pi * t))
    fin_cases i <;> simp only [exa2Q_apply] <;> split_ifs <;> linarith

/-- Piecewise variable coefficients $q_1(t) = 0$ ($t < 1/2$), $q_1(t) = \cos^2(\pi t)$
($t \ge 1/2$), and $q_2(t) = 1 - q_1(t)$ of Example `\ref{exa:3}`. -/
noncomputable def exa3Q (i : Fin 2) (t : ℝ) : ℝ :=
  let q1 := if t < 1 / 2 then 0 else Real.cos (Real.pi * t) ^ 2
  if i = 0 then q1 else 1 - q1

lemma exa3Q_def : exa3Q = fun (i : Fin 2) (t : ℝ) ↦
    let q1 := if t < 1 / 2 then 0 else Real.cos (Real.pi * t) ^ 2
    if i = 0 then q1 else 1 - q1 := by unfold exa3Q; rfl

@[simp, grind =] theorem exa3Q_apply (i : Fin 2) (t : ℝ) : exa3Q i t =
    if i = 0 then (if t < 1 / 2 then 0 else Real.cos (Real.pi * t) ^ 2)
    else 1 - (if t < 1 / 2 then 0 else Real.cos (Real.pi * t) ^ 2) := by unfold exa3Q; rfl

/-- `exa3Q` satisfies continuity across $t = 1/2$, nonnegativity, and positive sum on $[0, 1]$. -/
theorem exa3Q_valid :
    (∀ i : Fin 2, ContinuousOn (exa3Q i) (Set.Icc 0 1)) ∧
    (∀ i : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ exa3Q i t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin 2, exa3Q i t) := by
  have hq1 : Continuous (fun t : ℝ ↦ if t < 1 / 2 then 0 else Real.cos (Real.pi * t) ^ 2) := by
    refine continuous_if_lt_const continuous_const (by fun_prop) ?_
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, sq, mul_zero]
  have hq2 : Continuous (fun t : ℝ ↦
      1 - if t < 1 / 2 then 0 else Real.cos (Real.pi * t) ^ 2) := continuous_const.sub hq1
  refine ⟨fun i ↦ ?_, fun i t _ ↦ ?_, fun t _ ↦ by simp [Fin.sum_univ_two]⟩
  · rw [exa3Q_def]; fin_cases i
    · simpa using hq1.continuousOn
    · simpa using hq2.continuousOn
  · have h1 := Real.cos_sq_le_one (Real.pi * t)
    have h2 := sq_nonneg (Real.cos (Real.pi * t))
    fin_cases i <;> simp only [exa3Q_apply] <;> split_ifs <;> linarith

/-- One-dimensional spatial domain $\Omega = (0, \pi) \subseteq \mathbb{R}^1$ of Examples
`\ref{exa:4}` and `\ref{exa:6}` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def exa4Domain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 Real.pi},
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩

lemma exa4Domain_def : exa4Domain =
    ⟨{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 Real.pi},
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩ := by unfold exa4Domain; rfl

@[simp, grind =] theorem mem_exa4Domain_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ exa4Domain ↔ x 0 ∈ Set.Ioo 0 Real.pi := by unfold exa4Domain; rfl

/-- Initial condition $u_0(x) = \sin(x^2 / \pi)$ of Examples `\ref{exa:4}` and `\ref{exa:6}`. -/
noncomputable def exa4U0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.sin (x 0 ^ 2 / Real.pi)

lemma exa4U0_def : exa4U0 = fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0 ^ 2 / Real.pi) := by
  unfold exa4U0; rfl

@[simp, grind =] theorem exa4U0_apply (x : EuclideanSpace ℝ (Fin 1)) :
    exa4U0 x = Real.sin (x 0 ^ 2 / Real.pi) := by unfold exa4U0; rfl

/-- `exa4U0` is smooth and vanishes at both endpoints $0$ and $\pi$ of $\Omega = (0, \pi)$. -/
theorem exa4U0_smooth_and_boundary :
    ContDiff ℝ (⊤ : ℕ∞) exa4U0 ∧ exa4U0 0 = 0 ∧
      exa4U0 (EuclideanSpace.single 0 Real.pi) = 0 := by
  refine ⟨?_, by simp [exa4U0_apply],
    by simp [exa4U0_apply, sq, mul_div_cancel_right₀ _ Real.pi_ne_zero]⟩
  rw [exa4U0_def]
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  exact Real.contDiff_sin.comp ((hcoord.pow 2).div_const Real.pi)

/-- Fractional order tuple $(\alpha_1, \alpha_2) = (1, \alpha_2)$ for the $\alpha_1 = 1$
benchmark problems (Examples `\ref{exa:5}` and `\ref{exa:6}`). -/
def exa5Alpha (α₂ : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else α₂

lemma exa5Alpha_def (α₂ : ℝ) : exa5Alpha α₂ = fun i : Fin 2 ↦ if i = 0 then 1 else α₂ := by
  unfold exa5Alpha; rfl

@[simp, grind =] theorem exa5Alpha_apply (α₂ : ℝ) (i : Fin 2) :
    exa5Alpha α₂ i = if i = 0 then 1 else α₂ := by unfold exa5Alpha; rfl

/-- For $\alpha_2 \in (0, 1)$, `exa5Alpha α₂` satisfies $0 < \alpha_2 < \alpha_1 = 1$. -/
theorem exa5Alpha_valid {α₂ : ℝ} (hα₂ : α₂ ∈ Set.Ioo 0 1) :
    StrictAnti (exa5Alpha α₂) ∧ exa5Alpha α₂ 0 = 1 ∧
      ∀ i : Fin 2, 0 < exa5Alpha α₂ i ∧ exa5Alpha α₂ i ≤ 1 := by
  refine ⟨fun i j hij ↦ ?_, by simp, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [hα₂.2]
  · fin_cases i <;> simp [hα₂.1, hα₂.2.le]

/-- Piecewise coefficients $q_1(t) = c_1 e^{-5t} \cos^2(\pi t)$ ($t < 1/2$), $q_1(t) = 0$
($t \ge 1/2$), and $q_2(t) = 1 - q_1(t)$ of Examples `\ref{exa:5}` and `\ref{exa:6}`. -/
noncomputable def exa5Q (c₁ : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  let q1 := if t < 1 / 2 then c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 else 0
  if i = 0 then q1 else 1 - q1

lemma exa5Q_def (c₁ : ℝ) : exa5Q c₁ = fun (i : Fin 2) (t : ℝ) ↦
    let q1 := if t < 1 / 2 then c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 else 0
    if i = 0 then q1 else 1 - q1 := by unfold exa5Q; rfl

@[simp, grind =] theorem exa5Q_apply (c₁ : ℝ) (i : Fin 2) (t : ℝ) : exa5Q c₁ i t =
    if i = 0 then (if t < 1 / 2 then c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 else 0)
    else 1 - (if t < 1 / 2 then c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 else 0) := by
  unfold exa5Q; rfl

/-- For every $c_1 \in [0, 1]$ (including both $c_1 = 1$ and $c_1 = 1/2$), `exa5Q c₁` satisfies
continuity on $[0, 1]$ across $t = 1/2$, nonnegativity, and positive sum. -/
theorem exa5Q_valid {c₁ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) :
    (∀ i : Fin 2, ContinuousOn (exa5Q c₁ i) (Set.Icc 0 1)) ∧
    (∀ i : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ exa5Q c₁ i t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin 2, exa5Q c₁ i t) := by
  have hq1 : Continuous (fun t : ℝ ↦
      if t < 1 / 2 then c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 else 0) := by
    refine continuous_if_lt_const (by fun_prop) continuous_const ?_
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, sq, mul_zero, mul_zero]
  have hq2 : Continuous (fun t : ℝ ↦
      1 - if t < 1 / 2 then c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 else 0) :=
    continuous_const.sub hq1
  refine ⟨fun i ↦ ?_, fun i t ht ↦ ?_, fun t _ ↦ by simp [Fin.sum_univ_two]⟩
  · rw [exa5Q_def]; fin_cases i
    · simpa using hq1.continuousOn
    · simpa using hq2.continuousOn
  · have hexp_le : Real.exp (-5 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hprod_nn : 0 ≤ c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 :=
      mul_nonneg (mul_nonneg hc₁.1 (Real.exp_nonneg _)) (sq_nonneg _)
    have hprod_le : c₁ * Real.exp (-5 * t) * Real.cos (Real.pi * t) ^ 2 ≤ 1 := by
      have h1 : c₁ * Real.exp (-5 * t) ≤ 1 :=
        (mul_le_mul hc₁.2 hexp_le (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h1 (Real.cos_sq_le_one _) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    fin_cases i <;> simp only [exa5Q_apply] <;> split_ifs <;> linarith

/-- For $c_1 = 1/2$ in Examples `\ref{exa:5}` and `\ref{exa:6}`, one has $q_2(0) = 1/2 > 0$. -/
theorem exa5Q_half_q2_zero_pos : 0 < exa5Q (1 / 2) 1 0 := by norm_num [exa5Q_apply]

/-- Forcing function $f(t) = 1 + \frac{1}{2} \mathrm{erf}(20(1 - t))$ of Examples `\ref{exa:5}`
and `\ref{exa:6}`. -/
noncomputable def exa5F (t : ℝ) : ℝ := 1 + (1 / 2) * TauCeti.Real.erf (20 * (1 - t))

lemma exa5F_def : exa5F = fun t : ℝ ↦ 1 + (1 / 2) * TauCeti.Real.erf (20 * (1 - t)) := by
  unfold exa5F; rfl

@[simp, grind =] theorem exa5F_apply (t : ℝ) :
    exa5F t = 1 + (1 / 2) * TauCeti.Real.erf (20 * (1 - t)) := by unfold exa5F; rfl

/-- `exa5F` is continuous on $\mathbb{R}$ and strictly bounded between $1/2$ and $3/2$. -/
theorem exa5F_valid : Continuous exa5F ∧ ∀ t : ℝ, exa5F t ∈ Set.Ioo (1 / 2) (3 / 2) := by
  refine ⟨by rw [exa5F_def]; fun_prop, fun t ↦ ?_⟩
  rw [exa5F_apply]
  exact ⟨by linarith [TauCeti.Real.neg_one_lt_erf (20 * (1 - t))],
    by linarith [TauCeti.Real.erf_lt_one (20 * (1 - t))]⟩

/-- Exponential barrier function $\mathcal{E}(t) := 1 - \exp(-10 t)$ used in Example `\ref{exa:5}`
for $c_1 = 1$. -/
noncomputable def exa5Barrier (t : ℝ) : ℝ := 1 - Real.exp (-10 * t)

lemma exa5Barrier_def : exa5Barrier = fun t : ℝ ↦ 1 - Real.exp (-10 * t) := by
  unfold exa5Barrier; rfl

@[simp, grind =] theorem exa5Barrier_apply (t : ℝ) :
    exa5Barrier t = 1 - Real.exp (-10 * t) := by unfold exa5Barrier; rfl

/-- `exa5Barrier` satisfies $\mathcal{E}(0) = 0$, $\mathcal{E}(t) \ge 0$ for $t \ge 0$, the
regularity condition `TimeContLipOn T 1`, and explicit derivative $D_t^1 \mathcal{E}(t) =
10 e^{-10 t}$. -/
theorem exa5Barrier_valid (T : ℝ) :
    exa5Barrier 0 = 0 ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ exa5Barrier t) ∧ TimeContLipOn T 1 exa5Barrier ∧
      ∀ t : ℝ, timeFracDeriv 1 exa5Barrier t = 10 * Real.exp (-10 * t) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) exa5Barrier := by rw [exa5Barrier_def]; fun_prop
  refine ⟨by simp, fun t ht ↦ ?_, ?_, fun t ↦ ?_⟩
  · rw [exa5Barrier_apply, sub_nonneg, Real.exp_le_one_iff]; linarith
  · exact timeContLipOn_of_continuousOn_of_contDiffOn hcd.continuous.continuousOn
      ((hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn)
  · rw [timeFracDeriv_one, exa5Barrier_def]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-10 * s)) (Real.exp (-10 * t) * (-10)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-10 : ℝ)).exp
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-10 * s)) (10 * Real.exp (-10 * t)) t := by
      convert hexp.const_sub 1 using 1; ring
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)

/-- Example `\ref{exa:6}` fine residual sampling grid: inserting 15 equidistant points into each
subinterval of `uniformMesh M T` produces `uniformMesh (16 * M) T`, which is a valid temporal
mesh extending `uniformMesh M T` via $k \mapsto 16 k$. -/
theorem exa6_fineMesh_submesh {M : ℕ} {T : ℝ} (hM : 0 < M) (hT : 0 < T) :
    IsTemporalMesh T (uniformMesh (16 * M) T) ∧
      ∀ k : Fin (M + 1),
        uniformMesh (16 * M) T ⟨16 * k.1, by omega⟩ = uniformMesh M T k := by
  refine ⟨isTemporalMesh_uniformMesh (by omega) hT, fun k ↦ ?_⟩
  simp only [uniformMesh_apply, Nat.cast_mul, Nat.cast_ofNat]
  have h16 : (16 : ℝ) ≠ 0 := by norm_num
  calc T * (16 * (k : ℝ)) / (16 * (M : ℝ))
      = (16 * (T * (k : ℝ))) / (16 * (M : ℝ)) := by ring
    _ = T * (k : ℝ) / (M : ℝ) := mul_div_mul_left _ _ h16

/-! ### 1D Dirichlet Laplacian on $\Omega = (0, \pi)$ and Coercivity Non-Vacuity Witness -/

private lemma ofTestFunction_inner_gradient_eq_setIntegral (φ : 𝓓(exa4Domain, ℝ))
    (u : TauCeti.W1p MeasureTheory.volume exa4Domain 2) :
    ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 φ),
        TauCeti.W1p.gradient u⟫_ℝ =
      ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient u x⟫_ℝ := by
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := MeasureTheory.volume) 2 φ]
    with x hx
  rw [hx]

private lemma ofTestFunction_inner_value_eq_setIntegral (φ : 𝓓(exa4Domain, ℝ))
    (f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))) :
    ⟪TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 φ), f⟫_ℝ =
      ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
        (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * f x := by
  rw [TauCeti.W1p.value_ofTestFunctionₗ, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := MeasureTheory.volume) 2 φ] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Weak Dirichlet Laplacian relation $-\frac{d^2 u}{dx^2} = f$ on $\Omega = (0, \pi)$ for
$u \in W^{1,2}_0(0, \pi)$ and $f \in L^2(0, \pi)$. -/
def IsWeakNegLaplacian1D (u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2)
    (f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))) : Prop :=
  ∀ φ : 𝓓(exa4Domain, ℝ),
    ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
      ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient u.1 x⟫_ℝ =
    ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
      (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * f x

lemma isWeakNegLaplacian1D_def (u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2)
    (f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))) :
    IsWeakNegLaplacian1D u f =
      ∀ φ : 𝓓(exa4Domain, ℝ),
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient u.1 x⟫_ℝ =
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * f x := by
  unfold IsWeakNegLaplacian1D; rfl

@[simp, grind =] theorem isWeakNegLaplacian1D_iff
    {u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2}
    {f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))} :
    IsWeakNegLaplacian1D u f ↔
      ∀ φ : 𝓓(exa4Domain, ℝ),
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient u.1 x⟫_ℝ =
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * f x := by
  rw [isWeakNegLaplacian1D_def]

private lemma isWeakNegLaplacian1D_iff_inner
    {u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2}
    {f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))} :
    IsWeakNegLaplacian1D u f ↔
      ∀ φ : 𝓓(exa4Domain, ℝ),
        ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 φ),
            TauCeti.W1p.gradient u.1⟫_ℝ =
          ⟪TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 φ),
            f⟫_ℝ := by
  rw [isWeakNegLaplacian1D_iff]
  refine forall_congr' fun φ ↦ ?_
  rw [ofTestFunction_inner_gradient_eq_setIntegral, ofTestFunction_inner_value_eq_setIntegral]

private lemma w1p_value_zero :
    TauCeti.W1p.value (0 : TauCeti.W1p MeasureTheory.volume exa4Domain 2) = 0 :=
  (TauCeti.W1p.valueL_apply 0).symm.trans
    (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := exa4Domain) (p := 2)).map_zero

private lemma w1p_value_add (u v : TauCeti.W1p MeasureTheory.volume exa4Domain 2) :
    TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v :=
  (TauCeti.W1p.valueL_apply (u + v)).symm.trans <|
    ((TauCeti.W1p.valueL (mu := MeasureTheory.volume)
      (Omega := exa4Domain) (p := 2)).map_add u v).trans <|
      congrArg₂ (· + ·) (TauCeti.W1p.valueL_apply u) (TauCeti.W1p.valueL_apply v)

private lemma w1p_value_smul (c : ℝ) (u : TauCeti.W1p MeasureTheory.volume exa4Domain 2) :
    TauCeti.W1p.value (c • u) = c • TauCeti.W1p.value u :=
  (TauCeti.W1p.valueL_apply (c • u)).symm.trans <|
    ((TauCeti.W1p.valueL (mu := MeasureTheory.volume)
      (Omega := exa4Domain) (p := 2)).map_smul c u).trans <|
      congrArg (c • ·) (TauCeti.W1p.valueL_apply u)

private lemma w1p_gradient_zero :
    TauCeti.W1p.gradient (0 : TauCeti.W1p MeasureTheory.volume exa4Domain 2) = 0 :=
  (TauCeti.W1p.gradientL_apply 0).symm.trans
    (TauCeti.W1p.gradientL (mu := MeasureTheory.volume) (Omega := exa4Domain) (p := 2)).map_zero

private lemma w1p_gradient_add (u v : TauCeti.W1p MeasureTheory.volume exa4Domain 2) :
    TauCeti.W1p.gradient (u + v) = TauCeti.W1p.gradient u + TauCeti.W1p.gradient v :=
  (TauCeti.W1p.gradientL_apply (u + v)).symm.trans <|
    ((TauCeti.W1p.gradientL (mu := MeasureTheory.volume)
      (Omega := exa4Domain) (p := 2)).map_add u v).trans <|
      congrArg₂ (· + ·) (TauCeti.W1p.gradientL_apply u) (TauCeti.W1p.gradientL_apply v)

private lemma w1p_gradient_smul (c : ℝ) (u : TauCeti.W1p MeasureTheory.volume exa4Domain 2) :
    TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u :=
  (TauCeti.W1p.gradientL_apply (c • u)).symm.trans <|
    ((TauCeti.W1p.gradientL (mu := MeasureTheory.volume)
      (Omega := exa4Domain) (p := 2)).map_smul c u).trans <|
      congrArg (c • ·) (TauCeti.W1p.gradientL_apply u)

private lemma w1p0_coe_zero :
    ((0 : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) :
      TauCeti.W1p MeasureTheory.volume exa4Domain 2) = 0 :=
  TauCeti.W1p.ext_value <|
    (TauCeti.W1p0.valueL_apply 0).symm.trans <|
      ((TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
        (Omega := exa4Domain) (p := 2)).map_zero).trans w1p_value_zero.symm

private lemma w1p0_coe_add (u v : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) :
    ((u + v : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) :
      TauCeti.W1p MeasureTheory.volume exa4Domain 2) = u.1 + v.1 :=
  TauCeti.W1p.ext_value <| calc
    TauCeti.W1p.value (u + v : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2).1
      = TauCeti.W1p0.valueL (u + v) := (TauCeti.W1p0.valueL_apply (u + v)).symm
    _ = TauCeti.W1p0.valueL u + TauCeti.W1p0.valueL v :=
        (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
          (Omega := exa4Domain) (p := 2)).map_add u v
    _ = TauCeti.W1p.value u.1 + TauCeti.W1p.value v.1 :=
        congrArg₂ (· + ·) (TauCeti.W1p0.valueL_apply u) (TauCeti.W1p0.valueL_apply v)
    _ = TauCeti.W1p.value (u.1 + v.1) := (w1p_value_add u.1 v.1).symm

private lemma w1p0_coe_smul (c : ℝ) (u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) :
    ((c • u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) :
      TauCeti.W1p MeasureTheory.volume exa4Domain 2) = c • u.1 :=
  TauCeti.W1p.ext_value <| calc
    TauCeti.W1p.value (c • u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2).1
      = TauCeti.W1p0.valueL (c • u) := (TauCeti.W1p0.valueL_apply (c • u)).symm
    _ = c • TauCeti.W1p0.valueL u :=
        (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
          (Omega := exa4Domain) (p := 2)).map_smul c u
    _ = c • TauCeti.W1p.value u.1 := congrArg (c • ·) (TauCeti.W1p0.valueL_apply u)
    _ = TauCeti.W1p.value (c • u.1) := (w1p_value_smul c u.1).symm

private lemma isWeakNegLaplacian1D_zero : IsWeakNegLaplacian1D 0 0 := by
  rw [isWeakNegLaplacian1D_iff_inner]
  intro φ
  let ψ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 φ
  have hg : TauCeti.W1p.gradient
      (0 : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2).1 = 0 :=
    (congrArg TauCeti.W1p.gradient w1p0_coe_zero).trans w1p_gradient_zero
  exact (congrArg (⟪TauCeti.W1p.gradient ψ, ·⟫_ℝ) hg).trans <|
    (inner_zero_right (TauCeti.W1p.gradient ψ)).trans
      (inner_zero_right (TauCeti.W1p.value ψ)).symm

private lemma isWeakNegLaplacian1D_add
    {u₁ u₂ : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2}
    {f₁ f₂ : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))}
    (h₁ : IsWeakNegLaplacian1D u₁ f₁) (h₂ : IsWeakNegLaplacian1D u₂ f₂) :
    IsWeakNegLaplacian1D (u₁ + u₂) (f₁ + f₂) := by
  rw [isWeakNegLaplacian1D_iff_inner] at h₁ h₂ ⊢
  intro φ
  let ψ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 φ
  have hg : TauCeti.W1p.gradient (u₁ + u₂).1 =
      TauCeti.W1p.gradient u₁.1 + TauCeti.W1p.gradient u₂.1 :=
    (congrArg TauCeti.W1p.gradient (w1p0_coe_add u₁ u₂)).trans (w1p_gradient_add u₁.1 u₂.1)
  calc ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient (u₁ + u₂).1⟫_ℝ
      = ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient u₁.1 + TauCeti.W1p.gradient u₂.1⟫_ℝ :=
          congrArg (⟪TauCeti.W1p.gradient ψ, ·⟫_ℝ) hg
    _ = ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient u₁.1⟫_ℝ +
          ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient u₂.1⟫_ℝ := inner_add_right _ _ _
    _ = ⟪TauCeti.W1p.value ψ, f₁⟫_ℝ + ⟪TauCeti.W1p.value ψ, f₂⟫_ℝ :=
          congrArg₂ (· + ·) (h₁ φ) (h₂ φ)
    _ = ⟪TauCeti.W1p.value ψ, f₁ + f₂⟫_ℝ := (inner_add_right _ _ _).symm

private lemma isWeakNegLaplacian1D_smul (c : ℝ)
    {u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2}
    {f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))}
    (hu : IsWeakNegLaplacian1D u f) :
    IsWeakNegLaplacian1D (c • u) (c • f) := by
  rw [isWeakNegLaplacian1D_iff_inner] at hu ⊢
  intro φ
  let ψ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 φ
  have hg : TauCeti.W1p.gradient (c • u).1 = c • TauCeti.W1p.gradient u.1 :=
    (congrArg TauCeti.W1p.gradient (w1p0_coe_smul c u)).trans (w1p_gradient_smul c u.1)
  calc ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient (c • u).1⟫_ℝ
      = ⟪TauCeti.W1p.gradient ψ, c • TauCeti.W1p.gradient u.1⟫_ℝ :=
          congrArg (⟪TauCeti.W1p.gradient ψ, ·⟫_ℝ) hg
    _ = c * ⟪TauCeti.W1p.gradient ψ, TauCeti.W1p.gradient u.1⟫_ℝ :=
          real_inner_smul_right _ _ _
    _ = c * ⟪TauCeti.W1p.value ψ, f⟫_ℝ := congrArg (c * ·) (hu φ)
    _ = ⟪TauCeti.W1p.value ψ, c • f⟫_ℝ := (real_inner_smul_right _ _ _).symm

private lemma isWeakNegLaplacian1D_pairing_w1p0
    {u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2}
    {f : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))}
    (huf : IsWeakNegLaplacian1D u f)
    (v : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) :
    ⟪TauCeti.W1p.gradient v.1, TauCeti.W1p.gradient u.1⟫_ℝ =
      ⟪TauCeti.W1p0.valueL v, f⟫_ℝ := by
  have hclosedL : IsClosed {w : TauCeti.W1p MeasureTheory.volume exa4Domain 2 |
      ⟪TauCeti.W1p.gradientL w, TauCeti.W1p.gradient u.1⟫_ℝ =
        ⟪TauCeti.W1p.valueL w, f⟫_ℝ} :=
    isClosed_eq
      (TauCeti.W1p.gradientL.continuous.inner continuous_const)
      (TauCeti.W1p.valueL.continuous.inner continuous_const)
  have hclosed : IsClosed {w : TauCeti.W1p MeasureTheory.volume exa4Domain 2 |
      ⟪TauCeti.W1p.gradient w, TauCeti.W1p.gradient u.1⟫_ℝ =
        ⟪TauCeti.W1p.value w, f⟫_ℝ} := by
    simpa only [TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply] using hclosedL
  have hmem : ⟪TauCeti.W1p.gradient v.1, TauCeti.W1p.gradient u.1⟫_ℝ =
      ⟪TauCeti.W1p.value v.1, f⟫_ℝ :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed
      (fun φ ↦ isWeakNegLaplacian1D_iff_inner.mp huf φ) v.2
  exact hmem.trans (congrArg (⟪·, f⟫_ℝ) (TauCeti.W1p0.valueL_apply v).symm)

private lemma isWeakNegLaplacian1D_unique
    {u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2}
    {f₁ f₂ : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))))}
    (hf₁ : IsWeakNegLaplacian1D u f₁) (hf₂ : IsWeakNegLaplacian1D u f₂) :
    f₁ = f₂ := by
  have horth : ∀ v : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2,
      ⟪TauCeti.W1p0.valueL v, f₁ - f₂⟫_ℝ = 0 := fun v ↦
    (inner_sub_right (TauCeti.W1p0.valueL v) f₁ f₂).trans <|
      (congrArg₂ (· - ·) (isWeakNegLaplacian1D_pairing_w1p0 hf₁ v).symm
        (isWeakNegLaplacian1D_pairing_w1p0 hf₂ v).symm).trans (sub_self _)
  have hclosed : IsClosed {g : MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))) |
      ⟪g, f₁ - f₂⟫_ℝ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : Set.range (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
      (Omega := exa4Domain) (p := 2)) ⊆ {g | ⟪g, f₁ - f₂⟫_ℝ = 0} := by
    rintro _ ⟨v, rfl⟩; exact horth v
  have huniv : f₁ - f₂ ∈ closure (Set.range (TauCeti.W1p0.valueL (mu := MeasureTheory.volume)
      (Omega := exa4Domain) (p := 2))) := by
    rw [(TauCeti.W1p0.denseRange_valueL_two (mu := MeasureTheory.volume)
      (Omega := exa4Domain)).closure_eq]
    exact Set.mem_univ _
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (closure_minimal hsub hclosed huniv))

private noncomputable def negLaplacian1DDomain :
    @Submodule ℝ (TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) _
      TauCeti.instSeminormedAddCommGroupW1p0.toAddCommGroup.toAddCommMonoid
      TauCeti.instNormedSpaceW1p0.toModule where
  carrier := {u | ∃ f, IsWeakNegLaplacian1D u f}
  zero_mem' := ⟨0, isWeakNegLaplacian1D_zero⟩
  add_mem' := by
    rintro _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    exact ⟨f₁ + f₂, isWeakNegLaplacian1D_add hf₁ hf₂⟩
  smul_mem' := by
    rintro c _ ⟨f, hf⟩
    exact ⟨c • f, isWeakNegLaplacian1D_smul c hf⟩

private noncomputable def negLaplacian1DRaw (r : negLaplacian1DDomain) :
    MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  Classical.choose r.2

private lemma negLaplacian1DRaw_spec (r : negLaplacian1DDomain) :
    IsWeakNegLaplacian1D r.1 (negLaplacian1DRaw r) :=
  Classical.choose_spec r.2

private lemma negLaplacian1DRaw_add (r₁ r₂ : negLaplacian1DDomain) :
    negLaplacian1DRaw (r₁ + r₂) = negLaplacian1DRaw r₁ + negLaplacian1DRaw r₂ :=
  isWeakNegLaplacian1D_unique (negLaplacian1DRaw_spec (r₁ + r₂))
    (isWeakNegLaplacian1D_add (negLaplacian1DRaw_spec r₁) (negLaplacian1DRaw_spec r₂))

private lemma negLaplacian1DRaw_smul (c : ℝ) (r : negLaplacian1DDomain) :
    negLaplacian1DRaw (c • r) = (RingHom.id ℝ c) • negLaplacian1DRaw r :=
  isWeakNegLaplacian1D_unique (negLaplacian1DRaw_spec (c • r))
    (isWeakNegLaplacian1D_smul c (negLaplacian1DRaw_spec r))

private noncomputable def negLaplacian1DLinearMap :
    negLaplacian1DDomain →ₗ[ℝ]
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))) where
  toFun := negLaplacian1DRaw
  map_add' := negLaplacian1DRaw_add
  map_smul' := negLaplacian1DRaw_smul

/-- Unbounded 1D Dirichlet Laplacian $-\frac{d^2}{dx^2}$ on $\Omega = (0, \pi)$ as a
`LinearPMap` from $W^{1,2}_0(0, \pi)$ to $L^2(0, \pi)$. -/
noncomputable def negLaplacian1D :
    TauCeti.W1p0 MeasureTheory.volume exa4Domain 2 →ₗ.[ℝ]
      MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))) where
  domain := negLaplacian1DDomain
  toFun := negLaplacian1DLinearMap

/-- Domain characterization of `negLaplacian1D`: $u \in D(-\frac{d^2}{dx^2})$ iff $u \in
W^{1,2}_0(0, \pi)$ admits a weak Dirichlet Laplacian $f \in L^2(0, \pi)$. -/
@[simp, grind =] theorem mem_negLaplacian1D_domain_iff
    (u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2) :
    u ∈ negLaplacian1D.domain ↔
      ∃ f : MeasureTheory.Lp ℝ 2
          (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))),
        ∀ φ : 𝓓(exa4Domain, ℝ),
          ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
            ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient u.1 x⟫_ℝ =
          ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
            (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * f x := by
  unfold negLaplacian1D negLaplacian1DDomain
  exact exists_congr fun _ ↦ isWeakNegLaplacian1D_iff

lemma negLaplacian1D_def (r : negLaplacian1D.domain) :
    negLaplacian1D r = Classical.choose ((mem_negLaplacian1D_domain_iff r.1).mp r.2) := by
  have h₁ : IsWeakNegLaplacian1D r.1 (negLaplacian1D r) := by
    unfold negLaplacian1D negLaplacian1DLinearMap
    exact negLaplacian1DRaw_spec r
  have h₂ : IsWeakNegLaplacian1D r.1
      (Classical.choose ((mem_negLaplacian1D_domain_iff r.1).mp r.2)) :=
    isWeakNegLaplacian1D_iff.mpr
      (Classical.choose_spec ((mem_negLaplacian1D_domain_iff r.1).mp r.2))
  exact isWeakNegLaplacian1D_unique h₁ h₂

/-- Defining weak integration-by-parts identity for `negLaplacian1D r` against every test
function $\varphi \in \mathcal{D}(0, \pi)$. -/
theorem negLaplacian1D_spec (r : negLaplacian1D.domain) (φ : 𝓓(exa4Domain, ℝ)) :
    ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
      ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient r.1.1 x⟫_ℝ =
    ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
      (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * negLaplacian1D r x := by
  have hr : IsWeakNegLaplacian1D r.1 (negLaplacian1D r) := by
    unfold negLaplacian1D negLaplacian1DLinearMap
    exact negLaplacian1DRaw_spec r
  exact isWeakNegLaplacian1D_iff.mp hr φ

/-- Energy identity $\langle -\frac{d^2}{dx^2} r, r \rangle_{L^2(0, \pi)} = \|\nabla r\|_{L^2}^2$
for every $r$ in the domain of `negLaplacian1D`. -/
theorem negLaplacian1D_inner_eq_norm_gradient_sq (r : negLaplacian1D.domain) :
    ⟪negLaplacian1D r, TauCeti.W1p0.valueL r.1⟫_ℝ =
      ‖TauCeti.W1p.gradient r.1.1‖ ^ 2 := by
  have hr : IsWeakNegLaplacian1D r.1 (negLaplacian1D r) :=
    isWeakNegLaplacian1D_iff.mpr (negLaplacian1D_spec r)
  exact (real_inner_comm _ _).trans <|
    (isWeakNegLaplacian1D_pairing_w1p0 hr r.1).symm.trans (real_inner_self_eq_norm_sq _)

/-- Poincaré coercivity of the 1D Dirichlet Laplacian on $\Omega = (0, \pi)$:
$\frac{1}{\pi^2} \|r\|_{L^2(0, \pi)}^2 \le \langle -\frac{d^2}{dx^2} r, r \rangle_{L^2(0, \pi)}$
for every $r \in D(-\frac{d^2}{dx^2})$. -/
theorem negLaplacian1D_coercive (r : negLaplacian1D.domain) :
    (1 / Real.pi ^ 2) * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤
      ⟪negLaplacian1D r, TauCeti.W1p0.valueL r.1⟫_ℝ := by
  have hslab : ∀ x ∈ (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
      x (0 : Fin 1) ∈ Set.Icc 0 Real.pi := fun x hx ↦ by
    have hx' : x 0 ∈ Set.Ioo 0 Real.pi := mem_exa4Domain_iff x |>.mp hx
    exact ⟨hx'.1.le, hx'.2.le⟩
  have hmem0 : r.1.1 ∈ TauCeti.w1p0Submodule MeasureTheory.volume exa4Domain 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff r.1.1 _).mp r.1.2
  have hp : ‖TauCeti.W1p.value r.1.1‖ ≤ (Real.pi - 0) * ‖TauCeti.W1p.gradient r.1.1‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab hmem0
  have hpoinc : ‖TauCeti.W1p0.valueL r.1‖ ≤ Real.pi * ‖TauCeti.W1p.gradient r.1.1‖ :=
    (congrArg norm (TauCeti.W1p0.valueL_apply r.1)).trans_le <|
      hp.trans_eq (congrArg (· * ‖TauCeti.W1p.gradient r.1.1‖) (sub_zero Real.pi))
  have hsq : ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤
      Real.pi ^ 2 * ‖TauCeti.W1p.gradient r.1.1‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hpoinc 2).trans_eq
      (mul_pow Real.pi ‖TauCeti.W1p.gradient r.1.1‖ 2)
  have hdiv : (1 / Real.pi ^ 2) * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient r.1.1‖ ^ 2 :=
    (one_div_mul_eq_div (Real.pi ^ 2) (‖TauCeti.W1p0.valueL r.1‖ ^ 2)).trans_le <|
      (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (hsq.trans_eq (mul_comm _ _))
  exact hdiv.trans_eq (negLaplacian1D_inner_eq_norm_gradient_sq r).symm

/-- Non-vacuity of `negLaplacian1D`: there exists $r \in D(-\frac{d^2}{dx^2}) \subseteq
W^{1,2}_0(0, \pi)$ with nonzero $L^2(0, \pi)$ value. -/
theorem negLaplacian1D_domain_nontrivial :
    ∃ r : negLaplacian1D.domain, TauCeti.W1p0.valueL r.1 ≠ 0 := by
  have hne : (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨EuclideanSpace.single 0 (Real.pi / 2), by
      change EuclideanSpace.single 0 (Real.pi / 2) ∈ exa4Domain
      rw [mem_exa4Domain_iff]
      simp [EuclideanSpace.single, half_pos Real.pi_pos, half_lt_self Real.pi_pos]⟩
  have hex_phi : ∃ ψ : 𝓓(exa4Domain, ℝ),
      TauCeti.W1p.value
        (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 ψ) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have hclosedL : IsClosed {w : TauCeti.W1p MeasureTheory.volume exa4Domain 2 |
        TauCeti.W1p.valueL w = 0} :=
      isClosed_eq TauCeti.W1p.valueL.continuous continuous_const
    have hclosed : IsClosed {w : TauCeti.W1p MeasureTheory.volume exa4Domain 2 |
        TauCeti.W1p.value w = 0} := by
      simpa only [TauCeti.W1p.valueL_apply] using hclosedL
    obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero
      (mu := MeasureTheory.volume) (Omega := exa4Domain) (p := 2) hne
    exact hw (TauCeti.w1p0Submodule_subset_of_isClosed hclosed h_all w.2)
  obtain ⟨ψ, hψ_ne⟩ := hex_phi
  let u : TauCeti.W1p0 MeasureTheory.volume exa4Domain 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume exa4Domain 2 ψ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hψ2 : ContDiff ℝ 2 (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    ψ.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hΔ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      -Δ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x) :=
    hψ2.continuous_laplacian.neg
  have hΔ_cs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 1) ↦
      -Δ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x) :=
    ψ.hasCompactSupport.laplacian.neg
  have hΔ_memLp : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦
      -Δ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x) 2
      (MeasureTheory.volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    hΔ_cont.memLp_of_hasCompactSupport hΔ_cs
  let f := hΔ_memLp.toLp (fun x : EuclideanSpace ℝ (Fin 1) ↦
    -Δ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x)
  have hu_dom : u ∈ negLaplacian1D.domain := by
    rw [mem_negLaplacian1D_domain_iff]
    refine ⟨f, fun φ ↦ ?_⟩
    have hweak :=
      (TauCeti.W1p.hasWeakFDerivOn u.1).integral_laplacian_smul_eq_neg_integral_inner φ
    have hψ_cdOn : ContDiffOn ℝ 2 (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
        (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))) := hψ2.contDiffOn
    have hgreen := hψ_cdOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := MeasureTheory.volume) φ
    have hΔφ_compl : ∀ x ∉ (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
        Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hts ↦
        hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ hts))
    have hgrad_set :
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient u.1 x⟫_ℝ =
        ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x, TauCeti.W1p.gradient u.1 x⟫_ℝ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hg0 : ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0 :=
        Function.notMem_support.mp fun h ↦ hx (TauCeti.support_gradient_testFunction_subset φ h)
      simp [hg0]
    have hval1 :
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • TauCeti.W1p.value u.1 x =
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • TauCeti.W1p.value u.1 x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx ↦ by simp [hΔφ_compl x hx]).symm
    have hval2 :
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x •
          (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x =
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x •
            (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx ↦ by simp [hΔφ_compl x hx]).symm
    have hval_eq :
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • TauCeti.W1p.value u.1 x =
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x := by
      rw [hval1, hval2]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae
        (mu := MeasureTheory.volume) (Omega := exa4Domain) (p := 2) ψ] with x hx
      change Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x •
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ _ _ 2 ψ) x = _
      rw [hx]
    have hf_set :
        ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
          (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * f x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x •
          Δ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x := by
      have hf_ae : ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
            (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x * f x =
          ∫ x in (exa4Domain : Set (EuclideanSpace ℝ (Fin 1))),
            (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x *
              (-Δ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x) := by
        refine integral_congr_ae ?_
        filter_upwards [hΔ_memLp.coeFn_toLp] with x hx
        rw [hx]
      rw [hf_ae, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ by simp [φ.zero_on_compl hx])]
      simp only [smul_eq_mul, mul_neg, integral_neg]
    linarith
  refine ⟨⟨u, hu_dom⟩, ?_⟩
  simpa [TauCeti.W1p0.valueL_apply, u] using hψ_ne

end Papers.arxiv_2202_13357

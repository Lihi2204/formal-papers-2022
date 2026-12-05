module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa D'Amore, Emil Constantinescu, Luisa
   Carracciuolo, "A scalable space-time domain decomposition approach for solving large-scale
   nonlinear regularized inverse ill-posed problems in 4D variational data assimilation",
   arXiv:2205.06649 (v1), https://arxiv.org/abs/2205.06649, DOI:
   https://doi.org/10.1007/s10915-022-01826-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Convergence Analysis of Space-Time Domain Decomposition 4D-Var

Standard Lean axioms Lean 4 formalization of Section 5 (`\label{convergenza}`) of Luisa D'Amore,
Emil Constantinescu, and Luisa Carracciuolo, *A scalable space-time domain decomposition approach
for solving large-scale nonlinear regularized inverse ill-posed problems in 4D variational data
assimilation* (`DD4DVARrevisedversion2021.tex`, lines 1043–1092).

While the source works in finite-dimensional $\ell_\infty$ spaces (`PiLp ⊤ (fun _ : Fin n ↦ ℝ)`),
the convergence theory holds in an arbitrary normed additive commutative group `E` without
finite-dimensionality assumptions, and specializes directly to `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` under
the diagonal inner/outer schedule `r = id`.

## Main declarations

- `Papers.«arxiv-2205.06649».ddOuterApprox`,
  `Papers.«arxiv-2205.06649».ddOuterApprox_def`,
  `Papers.«arxiv-2205.06649».ddOuterApprox_apply`: outer-loop incremental update
  $u_{j,i}^l = u_{j,i}^{M, l+1} + (u_{j,i}^{\mathrm{ASM}, r(l)} - u_{j,i}^{M, l})$.
- `Papers.«arxiv-2205.06649».ddError`, `Papers.«arxiv-2205.06649».ddError_def`,
  `Papers.«arxiv-2205.06649».ddError_apply`: normed outer-loop approximation error
  $\|u^\ast - u_{\mathrm{approx}}(l)\|$.
- `Papers.«arxiv-2205.06649».tendsto_model_step_sub_zero_of_tendsto`,
  `Papers.«arxiv-2205.06649».exists_norm_model_step_sub_le`: consecutive step-difference decay
  $\|u_M(l+1) - u_M(l)\| \to 0$ and strictly positive threshold bound (`0 < N`) derived from
  convergence of $u_M$.
- `Papers.«arxiv-2205.06649».ddError_le_asm_add_model`,
  `Papers.«arxiv-2205.06649».exists_ddError_le_asm_add`: triangle-inequality splitting of
  `Papers.«arxiv-2205.06649».ddError` into the inner-loop ASM residual and the consecutive
  forward-model step increment.
- `Papers.«arxiv-2205.06649».asm_increment_convergence`,
  `Papers.«arxiv-2205.06649».tendsto_ddError_ddOuterApprox`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_eps`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_of_contractingWith`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_subdomain`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_subdomain_eps`: repaired general
  convergence of `Papers.«arxiv-2205.06649».ddOuterApprox` and decay of
  `Papers.«arxiv-2205.06649».ddError` under `Filter.Tendsto r Filter.atTop Filter.atTop`, including
  explicit Banach-contraction derivation of inner-loop ASM convergence and subdomain-indexed
  forms for fixed `(j, i)`.
- `Papers.«arxiv-2205.06649».asm_increment_convergence_piLp_top_id`,
  `Papers.«arxiv-2205.06649».tendsto_ddError_ddOuterApprox_piLp_top_id`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_piLp_top_id_eps`: specialization to
  `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` and `r = id`.
- `Papers.«arxiv-2205.06649».ddOuterApprox_uncoupled_counterexample`: explicit disproof on
  `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` showing that uncoupled schedules (such as `r = fun _ ↦ 0`) falsify
  outer-loop convergence even when both `uM` and `uASM` converge.
- `Papers.«arxiv-2205.06649».exists_ddOuterApprox_convergence_witness`: non-degenerate geometric
  convergence witness on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` with distinct non-zero limits
  `uLim ≠ uStar` and explicit decay rate `(5 / 2 : ℝ) * (1 / 2 : ℝ) ^ l`.

## Source correspondence

Read against `DD4DVARrevisedversion2021.tex`, Section 5
(`lines 1043–1092`):

- Line 1044 (`\|\cdot\| = \|\cdot\|_\infty`): modeled by `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`, while all
  core theorems hold for any `[NormedAddCommGroup E]`.
- Line 1059 (`\mathbf{u}_{j,i}^l = u_{j,i}^{M,l+1} + [u_{j,i}^{ASM,r} - u_{j,i}^{M,l}]`):
  `Papers.«arxiv-2205.06649».ddOuterApprox`.
- Line 1053 & Eq. `\label{pri}` (`lines 1061–1065`): `Papers.«arxiv-2205.06649».ddError`,
  `Papers.«arxiv-2205.06649».ddError_le_asm_add_model`.
- Eq. `\label{ipotesi1}` (`lines 1067–1070`):
  `Papers.«arxiv-2205.06649».tendsto_model_step_sub_zero_of_tendsto`,
  `Papers.«arxiv-2205.06649».exists_norm_model_step_sub_le`.
- Eq. `\label{rel}` (`lines 1072–1076`): `Papers.«arxiv-2205.06649».exists_ddError_le_asm_add`.
- Proposition `\label{convergenza}` & Eq. `\label{tesi0}` (`lines 1047–1056, 1082–1088`):
  repaired in `Papers.«arxiv-2205.06649».asm_increment_convergence`,
  `Papers.«arxiv-2205.06649».tendsto_ddError_ddOuterApprox`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_eps`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_subdomain`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_subdomain_eps`, and specialized in
  `Papers.«arxiv-2205.06649».asm_increment_convergence_piLp_top_id`,
  `Papers.«arxiv-2205.06649».tendsto_ddError_ddOuterApprox_piLp_top_id`,
  `Papers.«arxiv-2205.06649».asm_increment_convergence_piLp_top_id_eps`.

## Formalization Notes

In `DD4DVARrevisedversion2021.tex` (Section 5, `lines 1048–1088`),
Proposition `\label{convergenza}` leaves the ASM inner-loop iteration index `r` uncoupled from the
outer-loop index `l` on lines 1048, 1059, 1063, 1074, and 1079–1080, before silently substituting
`r = l` on line 1085 (where the left-hand side also misprints `u_{j,i}^{ASM,l}` for `u_{j,i}^l`,
line 1088 swaps the arguments `M^1(\epsilon^{ASM})` and `M^2(\epsilon^{\mathcal{M}})`, and line 1088
cites missing `\label{tesi}` instead of `\label{tesi0}`). Without coupling `r = r(l)` so that
`Filter.Tendsto r Filter.atTop Filter.atTop`, the uncoupled proposition is false (e.g., for constant
`r = 0`, `ddOuterApprox uM uASM (fun _ ↦ 0)` converges to `uASM 0` instead of `uStar`; see
`Papers.«arxiv-2205.06649».ddOuterApprox_uncoupled_counterexample`). The repaired theorems add the
explicit schedule divergence hypothesis `hr : Filter.Tendsto r Filter.atTop Filter.atTop` (and
specialize to `r = id`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2205_06649

section Definitions

/-- Incremental outer-loop approximation at step `l`, formed by adding the inner-loop ASM
increment `uASM (r l) - uM l` to the forward model iterate `uM (l + 1)`. -/
def ddOuterApprox {E : Type*} [AddCommGroup E]
    (uM uASM : ℕ → E) (r : ℕ → ℕ) (l : ℕ) : E :=
  uM (l + 1) + (uASM (r l) - uM l)

/-- Definitional equation for `Papers.«arxiv-2205.06649».ddOuterApprox`. -/
lemma ddOuterApprox_def {E : Type*} [AddCommGroup E]
    (uM uASM : ℕ → E) (r : ℕ → ℕ) (l : ℕ) :
    ddOuterApprox uM uASM r l = uM (l + 1) + (uASM (r l) - uM l) := rfl

@[simp, grind =]
lemma ddOuterApprox_apply {E : Type*} [AddCommGroup E]
    (uM uASM : ℕ → E) (r : ℕ → ℕ) (l : ℕ) :
    ddOuterApprox uM uASM r l = uM (l + 1) + (uASM (r l) - uM l) := rfl

/-- Approximation error `‖uStar - uApprox l‖` at outer step `l` relative to target `uStar`. -/
def ddError {E : Type*} [NormedAddCommGroup E]
    (uStar : E) (uApprox : ℕ → E) (l : ℕ) : ℝ :=
  ‖uStar - uApprox l‖

/-- Definitional equation for `Papers.«arxiv-2205.06649».ddError`. -/
lemma ddError_def {E : Type*} [NormedAddCommGroup E]
    (uStar : E) (uApprox : ℕ → E) (l : ℕ) :
    ddError uStar uApprox l = ‖uStar - uApprox l‖ := rfl

@[simp, grind =]
lemma ddError_apply {E : Type*} [NormedAddCommGroup E]
    (uStar : E) (uApprox : ℕ → E) (l : ℕ) :
    ddError uStar uApprox l = ‖uStar - uApprox l‖ := rfl

end Definitions

section GeneralConvergence

/-- If `uM` converges to `uLim` in a normed additive commutative group, then the norm of its
consecutive step differences `‖uM (l + 1) - uM l‖` converges to `0`. -/
theorem tendsto_model_step_sub_zero_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {uM : ℕ → E} {uLim : E} (hM : Tendsto uM atTop (𝓝 uLim)) :
    Tendsto (fun l ↦ ‖uM (l + 1) - uM l‖) atTop (𝓝 0) := by
  have hShift : Tendsto (fun l ↦ uM (l + 1)) atTop (𝓝 uLim) :=
    (tendsto_add_atTop_iff_nat 1).mpr hM
  have hDiff : Tendsto (fun l ↦ uM (l + 1) - uM l) atTop (𝓝 (uLim - uLim)) :=
    hShift.sub hM
  rw [sub_self] at hDiff
  simpa only [norm_zero] using hDiff.norm

/-- Explicit positive threshold bound for consecutive model-step differences: if `uM` converges to
`uLim`, then for every `ε > 0` there exists `N > 0` such that `‖uM (l + 1) - uM l‖ ≤ ε` for all
`l > N`. -/
theorem exists_norm_model_step_sub_le {E : Type*} [NormedAddCommGroup E]
    {uM : ℕ → E} {uLim : E} (hM : Tendsto uM atTop (𝓝 uLim)) :
    ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ l : ℕ, N < l → ‖uM (l + 1) - uM l‖ ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_model_step_sub_zero_of_tendsto hM) ε hε
  refine ⟨N + 1, Nat.succ_pos N, fun l hl ↦ ?_⟩
  have hdist := hN l (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
  exact hdist.le

/-- Triangle-inequality bound decomposing the outer-loop error
`ddError uStar (ddOuterApprox uM uASM r) l` into the inner-loop ASM residual `‖uStar - uASM (r l)‖`
and the consecutive model step increment `‖uM l - uM (l + 1)‖`. -/
theorem ddError_le_asm_add_model {E : Type*} [NormedAddCommGroup E]
    (uStar : E) (uM uASM : ℕ → E) (r : ℕ → ℕ) (l : ℕ) :
    ddError uStar (ddOuterApprox uM uASM r) l ≤
      ‖uStar - uASM (r l)‖ + ‖uM l - uM (l + 1)‖ := by
  have hsplit : uStar - ddOuterApprox uM uASM r l =
      (uStar - uASM (r l)) + (uM l - uM (l + 1)) := by
    rw [ddOuterApprox_apply]
    abel
  rw [ddError_apply, hsplit]
  exact norm_add_le _ _

/-- For a convergent forward model sequence `uM` and any tolerance `εM > 0`, beyond a positive
threshold index `N` the outer-loop error is bounded by the inner-loop ASM error plus `εM`. -/
theorem exists_ddError_le_asm_add {E : Type*} [NormedAddCommGroup E]
    {uM : ℕ → E} {uLim : E} (hM : Tendsto uM atTop (𝓝 uLim))
    (uStar : E) (uASM : ℕ → E) (r : ℕ → ℕ) {εM : ℝ} (hεM : 0 < εM) :
    ∃ N : ℕ, 0 < N ∧ ∀ l : ℕ, N < l →
      ddError uStar (ddOuterApprox uM uASM r) l ≤ ‖uStar - uASM (r l)‖ + εM := by
  obtain ⟨N, hNpos, hN⟩ := exists_norm_model_step_sub_le hM εM hεM
  refine ⟨N, hNpos, fun l hl ↦ ?_⟩
  have hstep : ‖uM l - uM (l + 1)‖ ≤ εM := by
    rw [norm_sub_rev]
    exact hN l hl
  exact (ddError_le_asm_add_model uStar uM uASM r l).trans (add_le_add_right hstep _)

/-- Repaired outer-loop convergence in any normed additive commutative group: if `uM` converges to
`uLim`, `uASM` converges to `uStar`, and the inner-loop schedule `r` diverges to `atTop`, then
`ddOuterApprox uM uASM r` converges to `uStar`. -/
theorem asm_increment_convergence {E : Type*} [NormedAddCommGroup E]
    {uM uASM : ℕ → E} {uLim uStar : E} {r : ℕ → ℕ}
    (hM : Tendsto uM atTop (𝓝 uLim))
    (hASM : Tendsto uASM atTop (𝓝 uStar))
    (hr : Tendsto r atTop atTop) :
    Tendsto (ddOuterApprox uM uASM r) atTop (𝓝 uStar) := by
  have hShift : Tendsto (fun l ↦ uM (l + 1)) atTop (𝓝 uLim) :=
    (tendsto_add_atTop_iff_nat 1).mpr hM
  have hComp : Tendsto (fun l ↦ uASM (r l)) atTop (𝓝 uStar) := hASM.comp hr
  have hLim : Tendsto (fun l ↦ uM (l + 1) + (uASM (r l) - uM l)) atTop
      (𝓝 (uLim + (uStar - uLim))) :=
    hShift.add (hComp.sub hM)
  have heq : uLim + (uStar - uLim) = uStar := by abel
  rw [heq] at hLim
  exact hLim.congr fun l ↦ (ddOuterApprox_apply uM uASM r l).symm

/-- Convergence to `0` of the outer-loop approximation error
`ddError uStar (ddOuterApprox uM uASM r)` under convergent `uM`, convergent `uASM`, and a diverging
schedule `r`. -/
theorem tendsto_ddError_ddOuterApprox {E : Type*} [NormedAddCommGroup E]
    {uM uASM : ℕ → E} {uLim uStar : E} {r : ℕ → ℕ}
    (hM : Tendsto uM atTop (𝓝 uLim))
    (hASM : Tendsto uASM atTop (𝓝 uStar))
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun l ↦ ddError uStar (ddOuterApprox uM uASM r) l) atTop (𝓝 0) := by
  have hDiff : Tendsto (fun l ↦ uStar - ddOuterApprox uM uASM r l) atTop (𝓝 (uStar - uStar)) :=
    tendsto_const_nhds.sub (asm_increment_convergence hM hASM hr)
  rw [sub_self] at hDiff
  simpa only [ddError_apply, norm_zero] using hDiff.norm

/-- Explicit `ε`-`N` form of repaired outer-loop convergence (`\label{tesi0}`): under convergent
`uM`, convergent `uASM`, and diverging `r`, for every `ε > 0` there exists `N > 0` such that
`ddError uStar (ddOuterApprox uM uASM r) l ≤ ε` for all `l > N`. -/
theorem asm_increment_convergence_eps {E : Type*} [NormedAddCommGroup E]
    {uM uASM : ℕ → E} {uLim uStar : E} {r : ℕ → ℕ}
    (hM : Tendsto uM atTop (𝓝 uLim))
    (hASM : Tendsto uASM atTop (𝓝 uStar))
    (hr : Tendsto r atTop atTop) :
    ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ l : ℕ, N < l → ddError uStar (ddOuterApprox uM uASM r) l ≤ ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁pos, hN₁⟩ := exists_ddError_le_asm_add hM uStar uASM r hε2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hASM.comp hr) (ε / 2) hε2
  refine ⟨max N₁ N₂, lt_of_lt_of_le hN₁pos (le_max_left N₁ N₂), fun l hl ↦ ?_⟩
  have h1 : ddError uStar (ddOuterApprox uM uASM r) l ≤ ‖uStar - uASM (r l)‖ + ε / 2 :=
    hN₁ l (lt_of_le_of_lt (le_max_left _ _) hl)
  have h2 : ‖uStar - uASM (r l)‖ ≤ ε / 2 := by
    have hdist := hN₂ l ((le_max_right N₁ N₂).trans hl.le)
    rw [dist_comm, dist_eq_norm] at hdist
    exact hdist.le
  linarith

/-- Banach-contraction ASM instantiation: when the inner-loop ASM fixed-point operator `T` is
`ContractingWith K` on a complete normed space `E`, its iterates `r ↦ T^[r] u0` converge to
`hT.fixedPoint T`, yielding outer-loop convergence of `ddOuterApprox` without passing inner-loop
convergence as an external oracle. -/
theorem asm_increment_convergence_of_contractingWith {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {uM : ℕ → E} {uLim : E} {T : E → E} {K : NNReal} (u0 : E) {r : ℕ → ℕ}
    (hM : Tendsto uM atTop (𝓝 uLim))
    (hT : ContractingWith K T)
    (hr : Tendsto r atTop atTop) :
    Tendsto (ddOuterApprox uM (fun m ↦ T^[m] u0) r) atTop (𝓝 (hT.fixedPoint T)) :=
  asm_increment_convergence hM (hT.tendsto_iterate_fixedPoint u0) hr

/-- Subdomain-indexed outer-loop convergence for fixed subdomain indices `(j, i)` in any normed
additive commutative group: if `uM j i` converges to `uLim j i`, `uASM j i` converges to
`uStar j i`, and the local inner-loop schedule `r j i` diverges to `atTop`, then
`ddOuterApprox (uM j i) (uASM j i) (r j i)` converges to `uStar j i`. -/
theorem asm_increment_convergence_subdomain {Q P : ℕ} {E : Type*} [NormedAddCommGroup E]
    (uM uASM : Fin Q → Fin P → ℕ → E) (uLim uStar : Fin Q → Fin P → E)
    (r : Fin Q → Fin P → ℕ → ℕ) (j : Fin Q) (i : Fin P)
    (hM : Tendsto (uM j i) atTop (𝓝 (uLim j i)))
    (hASM : Tendsto (uASM j i) atTop (𝓝 (uStar j i)))
    (hr : Tendsto (r j i) atTop atTop) :
    Tendsto (ddOuterApprox (uM j i) (uASM j i) (r j i)) atTop (𝓝 (uStar j i)) :=
  asm_increment_convergence hM hASM hr

/-- Explicit `ε`-`N` subdomain-indexed outer-loop convergence for fixed `(j, i)`: under convergent
`uM j i`, convergent `uASM j i`, and diverging `r j i`, for every `ε > 0` there exists `N > 0`
such that `ddError (uStar j i) (ddOuterApprox (uM j i) (uASM j i) (r j i)) l ≤ ε` for all
`l > N`. -/
theorem asm_increment_convergence_subdomain_eps {Q P : ℕ} {E : Type*} [NormedAddCommGroup E]
    (uM uASM : Fin Q → Fin P → ℕ → E) (uLim uStar : Fin Q → Fin P → E)
    (r : Fin Q → Fin P → ℕ → ℕ) (j : Fin Q) (i : Fin P)
    (hM : Tendsto (uM j i) atTop (𝓝 (uLim j i)))
    (hASM : Tendsto (uASM j i) atTop (𝓝 (uStar j i)))
    (hr : Tendsto (r j i) atTop atTop) :
    ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ l : ℕ, N < l →
      ddError (uStar j i) (ddOuterApprox (uM j i) (uASM j i) (r j i)) l ≤ ε :=
  asm_increment_convergence_eps hM hASM hr

end GeneralConvergence

section PiLpInfinity

/-- Specialization of repaired outer-loop convergence to the finite-dimensional $\ell_\infty$
space `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` with diagonal inner/outer schedule `r = id`. -/
theorem asm_increment_convergence_piLp_top_id {n : ℕ}
    {uM uASM : ℕ → PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    {uLim uStar : PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    (hM : Tendsto uM atTop (𝓝 uLim))
    (hASM : Tendsto uASM atTop (𝓝 uStar)) :
    Tendsto (ddOuterApprox uM uASM id) atTop (𝓝 uStar) :=
  asm_increment_convergence hM hASM tendsto_id

/-- Decay of `ddError` to `0` on `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` with diagonal schedule `r = id`. -/
theorem tendsto_ddError_ddOuterApprox_piLp_top_id {n : ℕ}
    {uM uASM : ℕ → PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    {uLim uStar : PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    (hM : Tendsto uM atTop (𝓝 uLim))
    (hASM : Tendsto uASM atTop (𝓝 uStar)) :
    Tendsto (fun l ↦ ddError uStar (ddOuterApprox uM uASM id) l) atTop (𝓝 0) :=
  tendsto_ddError_ddOuterApprox hM hASM tendsto_id

/-- Explicit `ε`-`N` decay of `ddError` on `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` with `r = id`. -/
theorem asm_increment_convergence_piLp_top_id_eps {n : ℕ}
    {uM uASM : ℕ → PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    {uLim uStar : PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    (hM : Tendsto uM atTop (𝓝 uLim))
    (hASM : Tendsto uASM atTop (𝓝 uStar)) :
    ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ l : ℕ, N < l → ddError uStar (ddOuterApprox uM uASM id) l ≤ ε :=
  asm_increment_convergence_eps hM hASM tendsto_id

end PiLpInfinity

section CounterexampleAndWitness

/-- Counterexample showing that without a diverging schedule `r`, the outer-loop sequence
`ddOuterApprox uM uASM r` need not converge to `uStar` even when both `uM` and `uASM` converge.
Specifically, for `r = fun _ ↦ 0` on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`, `uM ≡ 0`, and
`uASM l = (1 - (1 / 2) ^ l) • uStar` converging to `uStar ≠ 0`, every outer iterate is `0`, so
`ddError uStar (ddOuterApprox uM uASM (fun _ ↦ 0)) l = 1`. -/
theorem ddOuterApprox_uncoupled_counterexample :
    ∃ (uM uASM : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
      (uLim uStar : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
      Tendsto uM atTop (𝓝 uLim) ∧
      Tendsto uASM atTop (𝓝 uStar) ∧
      ¬ Tendsto (ddOuterApprox uM uASM (fun _ ↦ 0)) atTop (𝓝 uStar) ∧
      ∃ ε > 0, ∀ N : ℕ, ∃ l : ℕ, N < l ∧
        ε < ddError uStar (ddOuterApprox uM uASM (fun _ ↦ 0)) l := by
  let uLim : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := 0
  let uStar : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 0]
  let uM : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ 0
  let uASM : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun l ↦ (1 - (1 / 2 : ℝ) ^ l) • uStar
  have hM : Tendsto uM atTop (𝓝 uLim) := tendsto_const_nhds
  have hpow : Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hASM : Tendsto uASM atTop (𝓝 uStar) := by
    have hcoeff : Tendsto (fun l : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ l) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    rw [sub_zero] at hcoeff
    simpa only [one_smul] using hcoeff.smul_const uStar
  have huStar_norm : ‖uStar‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> simp [uStar]
    · have h0 : ‖uStar 0‖ ≤ ‖uStar‖ := PiLp.norm_apply_le uStar 0
      have hval : uStar 0 = 1 := rfl
      rw [hval, norm_one] at h0
      exact h0
  have hdd : ∀ l : ℕ, ddOuterApprox uM uASM (fun _ ↦ 0) l = 0 := fun l ↦ by
    simp [ddOuterApprox_apply, uM, uASM]
  have herr : ∀ l : ℕ, ddError uStar (ddOuterApprox uM uASM (fun _ ↦ 0)) l = 1 := fun l ↦ by
    rw [ddError_apply, hdd l, sub_zero, huStar_norm]
  refine ⟨uM, uASM, uLim, uStar, hM, hASM, ?_, 1 / 2, by norm_num, fun N ↦ ⟨N + 1, by omega, ?_⟩⟩
  · intro hconv
    have hconst : ddOuterApprox uM uASM (fun _ ↦ 0) = fun _ ↦ 0 := funext hdd
    rw [hconst] at hconv
    have hlim : uStar = 0 := tendsto_nhds_unique hconv tendsto_const_nhds
    rw [hlim, norm_zero] at huStar_norm
    norm_num at huStar_norm
  · rw [herr (N + 1)]
    norm_num

/-- Non-degenerate intended-domain convergence witness on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`:
explicit non-constant geometric sequences `uM` and `uASM` converging to distinct non-zero limits
`uLim ≠ uStar`, satisfying all joint hypotheses of `asm_increment_convergence_piLp_top_id` and
yielding `ddError uStar (ddOuterApprox uM uASM id) l ≤ (5 / 2) * (1 / 2) ^ l`. -/
theorem exists_ddOuterApprox_convergence_witness :
    ∃ (uM uASM : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
      (uLim uStar : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
      uLim ≠ 0 ∧ uStar ≠ 0 ∧ uLim ≠ uStar ∧ uM 0 ≠ uLim ∧ uASM 0 ≠ uStar ∧
      Tendsto uM atTop (𝓝 uLim) ∧
      Tendsto uASM atTop (𝓝 uStar) ∧
      Tendsto (ddOuterApprox uM uASM id) atTop (𝓝 uStar) ∧
      ∀ l : ℕ, ddError uStar (ddOuterApprox uM uASM id) l ≤ (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ l := by
  let uLim : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 2]
  let uStar : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![3, -1]
  let δM : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, -1]
  let δASM : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 2]
  let uM : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun l ↦ uLim + ((1 / 2 : ℝ) ^ l) • δM
  let uASM : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun l ↦ uStar + ((1 / 2 : ℝ) ^ l) • δASM
  have hpow : Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hM : Tendsto uM atTop (𝓝 uLim) := by
    have h := (tendsto_const_nhds (x := uLim)).add (hpow.smul_const δM)
    simpa only [zero_smul, add_zero] using h
  have hASM : Tendsto uASM atTop (𝓝 uStar) := by
    have h := (tendsto_const_nhds (x := uStar)).add (hpow.smul_const δASM)
    simpa only [zero_smul, add_zero] using h
  have hdd : Tendsto (ddOuterApprox uM uASM id) atTop (𝓝 uStar) :=
    asm_increment_convergence_piLp_top_id hM hASM
  have hδM_norm : ‖δM‖ ≤ 1 := by
    rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num [δM]
  have hδASM_norm : ‖δASM‖ ≤ 2 := by
    rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num [δASM]
  have hne0 : ∀ {x y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)}, x 0 ≠ y 0 → x ≠ y :=
    fun hne heq ↦ hne (congrArg (fun z ↦ z 0) heq)
  refine ⟨uM, uASM, uLim, uStar, hne0 (by norm_num [uLim]), hne0 (by norm_num [uStar]),
    hne0 (by norm_num [uLim, uStar]), hne0 (by norm_num [uM, uLim, δM]),
    hne0 (by norm_num [uASM, uStar, δASM]), hM, hASM, hdd, fun l ↦ ?_⟩
  have htri := ddError_le_asm_add_model uStar uM uASM id l
  have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := pow_nonneg (by norm_num) l
  have hpow_succ_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l := by positivity
  have hasm_norm : ‖uStar - uASM l‖ ≤ 2 * (1 / 2 : ℝ) ^ l := by
    have hsub : uStar - uASM l = -(((1 / 2 : ℝ) ^ l) • δASM) := by
      simp [uASM]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hpow_nonneg]
    exact (mul_le_mul_of_nonneg_left hδASM_norm hpow_nonneg).trans_eq (mul_comm _ _)
  have hmodel_norm : ‖uM l - uM (l + 1)‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l := by
    have hsub : uM l - uM (l + 1) = (((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l)) • δM := by
      simp only [uM]
      rw [add_sub_add_left_eq_sub, ← sub_smul, pow_succ']
      congr 1
      ring
    rw [hsub, norm_smul, Real.norm_of_nonneg hpow_succ_nonneg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hδM_norm hpow_succ_nonneg
  change ddError uStar (ddOuterApprox uM uASM id) l ≤ ‖uStar - uASM l‖ + ‖uM l - uM (l + 1)‖ at htri
  linarith

end CounterexampleAndWitness

end Papers.arxiv_2205_06649

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolas Koumpis, Anastasios Tsiamis, and Dionysios Kalogerias, "State-Output Risk-Constrained
Quadratic Control of Partially Observed Linear Systems", arXiv:2204.08548 (arXiv:2204.08548v1),
https://arxiv.org/abs/2204.08548. Original paper copyright (c) 2022 Nikolas Koumpis, Anastasios
Tsiamis, and Dionysios Kalogerias, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Lagrangian Duality for Two-Constraint Risk-Constrained Optimization

This module formalizes the Lagrangian duality framework for a general primal optimization problem
over a feasible set `𝒰 : Set U` with objective `J : U → ℝ`, two inequality constraint functionals
`Js Jo : U → ℝ`, and constraint tolerances `εs εo : ℝ`.

## Main declarations

- `Papers.arxiv_2204_08548.primalFeasible`: the constraint-feasible subset
  `{u ∈ 𝒰 | Js u ≤ εs ∧ Jo u ≤ εo}`.
- `Papers.arxiv_2204_08548.variationalLagrangian`: the variational Lagrangian
  `J u + μs * (Js u - εs) + μo * (Jo u - εo)`.
- `Papers.arxiv_2204_08548.dualFunction`: the extended-real dual function
  `⨅ u ∈ 𝒰, (variationalLagrangian J Js Jo εs εo u μs μo : EReal)`.
- `Papers.arxiv_2204_08548.primalOptVal`, `Papers.arxiv_2204_08548.dualOptVal`:
  the extended-real primal and dual optimal values.
- `Papers.arxiv_2204_08548.dualFunction_concave_ereal`,
  `Papers.arxiv_2204_08548.dualFunction_real_concaveOn`: concavity of the dual function in the
  multipliers `(μs, μo)`.
- `Papers.arxiv_2204_08548.dualFunction_le_of_mem_primalFeasible`,
  `Papers.arxiv_2204_08548.dualOptVal_le_primalOptVal`: weak duality.
- `Papers.arxiv_2204_08548.optimality_conditions_of_lagrangian_saddle` (plus projections
  `primal_optimal_of_kkt`, `dual_optimal_of_kkt`, `zero_duality_gap_of_kkt`): sufficient
  Karush–Kuhn–Tucker / saddle-point optimality conditions yielding primal optimality, dual
  optimality, and zero duality gap.
- `Papers.arxiv_2204_08548.primal_optimal_of_constraint_shift`: transfer of primal feasibility
  and optimality under constant additive shifts of the constraint functionals and tolerances.
- `Papers.arxiv_2204_08548.optimality_conditions_reverse_calibration`: reverse calibration of
  tolerances `(Js uStar, Jo uStar)` from a Lagrangian minimizer for fixed nonnegative multipliers.
- `Papers.arxiv_2204_08548.exists_nondegenerate_saddle_witness`: concrete non-degenerate
  witness on `Fin 2 → ℝ` with strictly positive multipliers and both quadratic constraints active.

## Source correspondence

Corresponds to Section 3.1 (eqs. (11)–(12), Theorem 1, and the reverse calibration remark
following Theorem 1) of `arXiv:2204.08548v1`.
-/

public section

namespace Papers.arxiv_2204_08548

section Definitions

variable {U : Type*}

/-- The primal feasible set `{u ∈ 𝒰 | Js u ≤ εs ∧ Jo u ≤ εo}` of policies in `𝒰` satisfying
both inequality constraints `Js u ≤ εs` and `Jo u ≤ εo`. -/
@[expose] def primalFeasible (𝒰 : Set U) (Js Jo : U → ℝ) (εs εo : ℝ) : Set U :=
  {u ∈ 𝒰 | Js u ≤ εs ∧ Jo u ≤ εo}

/-- Unfolding lemma for `primalFeasible`. -/
lemma primalFeasible_def (𝒰 : Set U) (Js Jo : U → ℝ) (εs εo : ℝ) :
    primalFeasible 𝒰 Js Jo εs εo = {u ∈ 𝒰 | Js u ≤ εs ∧ Jo u ≤ εo} :=
  rfl

/-- Membership characterization for `primalFeasible`. -/
@[simp, grind =]
lemma mem_primalFeasible (𝒰 : Set U) (Js Jo : U → ℝ) (εs εo : ℝ) {u : U} :
    u ∈ primalFeasible 𝒰 Js Jo εs εo ↔ u ∈ 𝒰 ∧ Js u ≤ εs ∧ Jo u ≤ εo :=
  Iff.rfl

/-- The primal feasible set is contained in the base policy set `𝒰`. -/
lemma primalFeasible_subset (𝒰 : Set U) (Js Jo : U → ℝ) (εs εo : ℝ) :
    primalFeasible 𝒰 Js Jo εs εo ⊆ 𝒰 :=
  fun _ hu ↦ hu.1

/-- The variational Lagrangian `J u + μs * (Js u - εs) + μo * (Jo u - εo)` associated with
objective `J`, two constraint functionals `Js, Jo`, tolerances `εs, εo`, and multipliers
`μs, μo`. -/
@[expose] def variationalLagrangian (J Js Jo : U → ℝ) (εs εo : ℝ) (u : U) (μs μo : ℝ) : ℝ :=
  J u + μs * (Js u - εs) + μo * (Jo u - εo)

/-- Unfolding lemma for `variationalLagrangian`. -/
lemma variationalLagrangian_def (J Js Jo : U → ℝ) (εs εo : ℝ) (u : U) (μs μo : ℝ) :
    variationalLagrangian J Js Jo εs εo u μs μo =
      J u + μs * (Js u - εs) + μo * (Jo u - εo) :=
  rfl

/-- Expanded form of the variational Lagrangian matching
`J u + μs * Js u + μo * Jo u - μs * εs - μo * εo`. -/
lemma variationalLagrangian_eq_expanded (J Js Jo : U → ℝ) (εs εo : ℝ) (u : U) (μs μo : ℝ) :
    variationalLagrangian J Js Jo εs εo u μs μo =
      J u + μs * Js u + μo * Jo u - μs * εs - μo * εo := by
  rw [variationalLagrangian_def]
  ring

/-- Evaluating `variationalLagrangian` at zero multipliers recovers the objective `J u`. -/
@[simp, grind =]
lemma variationalLagrangian_zero_zero (J Js Jo : U → ℝ) (εs εo : ℝ) (u : U) :
    variationalLagrangian J Js Jo εs εo u 0 0 = J u := by
  rw [variationalLagrangian_def]
  ring

/-- Evaluating `variationalLagrangian` when both constraints are tight recovers the objective
`J u`. -/
@[simp, grind =]
lemma variationalLagrangian_of_eq (J Js Jo : U → ℝ) (u : U) (μs μo : ℝ) :
    variationalLagrangian J Js Jo (Js u) (Jo u) u μs μo = J u := by
  rw [variationalLagrangian_def]
  ring

/-- The variational Lagrangian is affine in the multiplier pair `(μs, μo)`. -/
lemma variationalLagrangian_convex_comb (J Js Jo : U → ℝ) (εs εo : ℝ) (u : U)
    (t μs₁ μo₁ μs₂ μo₂ : ℝ) :
    variationalLagrangian J Js Jo εs εo u (t * μs₁ + (1 - t) * μs₂) (t * μo₁ + (1 - t) * μo₂) =
      t * variationalLagrangian J Js Jo εs εo u μs₁ μo₁ +
        (1 - t) * variationalLagrangian J Js Jo εs εo u μs₂ μo₂ := by
  simp only [variationalLagrangian_def]
  ring

/-- For nonnegative multipliers and a primal feasible policy, the variational Lagrangian is bounded
above by the objective value `J u`. -/
lemma variationalLagrangian_le_obj {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ} {u : U}
    {μs μo : ℝ} (hu : u ∈ primalFeasible 𝒰 Js Jo εs εo) (hμs : 0 ≤ μs) (hμo : 0 ≤ μo) :
    variationalLagrangian J Js Jo εs εo u μs μo ≤ J u := by
  rw [mem_primalFeasible] at hu
  rw [variationalLagrangian_def]
  have hs := mul_nonpos_of_nonneg_of_nonpos hμs (sub_nonpos.mpr hu.2.1)
  have ho := mul_nonpos_of_nonneg_of_nonpos hμo (sub_nonpos.mpr hu.2.2)
  linarith

/-- The extended-real dual function `⨅ u ∈ 𝒰, (variationalLagrangian J Js Jo εs εo u μs μo : EReal)`
of the two-constraint primal problem. -/
@[expose]
noncomputable def dualFunction (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) (μs μo : ℝ) : EReal :=
  ⨅ u ∈ 𝒰, (variationalLagrangian J Js Jo εs εo u μs μo : EReal)

/-- Unfolding lemma for `dualFunction`. -/
lemma dualFunction_def (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) (μs μo : ℝ) :
    dualFunction 𝒰 J Js Jo εs εo μs μo =
      ⨅ u ∈ 𝒰, (variationalLagrangian J Js Jo εs εo u μs μo : EReal) :=
  rfl

/-- Lower-bound characterization for `dualFunction`. -/
@[simp, grind =]
lemma le_dualFunction_iff (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) (μs μo : ℝ) (c : EReal) :
    c ≤ dualFunction 𝒰 J Js Jo εs εo μs μo ↔
      ∀ u ∈ 𝒰, c ≤ (variationalLagrangian J Js Jo εs εo u μs μo : EReal) := by
  rw [dualFunction_def, le_iInf₂_iff]

/-- Every policy in `𝒰` upper-bounds `dualFunction` by its variational Lagrangian value. -/
lemma dualFunction_le_variationalLagrangian {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ}
    {μs μo : ℝ} {u : U} (hu : u ∈ 𝒰) :
    dualFunction 𝒰 J Js Jo εs εo μs μo ≤ (variationalLagrangian J Js Jo εs εo u μs μo : EReal) :=
  iInf₂_le u hu

/-- The extended-real primal optimal value `⨅ u ∈ primalFeasible 𝒰 Js Jo εs εo, (J u : EReal)`. -/
@[expose] noncomputable def primalOptVal (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) : EReal :=
  ⨅ u ∈ primalFeasible 𝒰 Js Jo εs εo, (J u : EReal)

/-- Unfolding lemma for `primalOptVal`. -/
lemma primalOptVal_def (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) :
    primalOptVal 𝒰 J Js Jo εs εo = ⨅ u ∈ primalFeasible 𝒰 Js Jo εs εo, (J u : EReal) :=
  rfl

/-- Lower-bound characterization for `primalOptVal`. -/
@[simp, grind =]
lemma le_primalOptVal_iff (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) (c : EReal) :
    c ≤ primalOptVal 𝒰 J Js Jo εs εo ↔
      ∀ u ∈ primalFeasible 𝒰 Js Jo εs εo, c ≤ (J u : EReal) := by
  rw [primalOptVal_def, le_iInf₂_iff]

/-- Every primal feasible policy upper-bounds `primalOptVal` by its objective value. -/
lemma primalOptVal_le_of_mem {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ} {u : U}
    (hu : u ∈ primalFeasible 𝒰 Js Jo εs εo) :
    primalOptVal 𝒰 J Js Jo εs εo ≤ (J u : EReal) :=
  iInf₂_le u hu

/-- The extended-real dual optimal value obtained by maximizing `dualFunction` over all pairs of
nonnegative multipliers `μs ≥ 0`, `μo ≥ 0`. -/
@[expose] noncomputable def dualOptVal (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) : EReal :=
  ⨆ μs : ℝ, ⨆ (_ : 0 ≤ μs), ⨆ μo : ℝ, ⨆ (_ : 0 ≤ μo), dualFunction 𝒰 J Js Jo εs εo μs μo

/-- Unfolding lemma for `dualOptVal`. -/
lemma dualOptVal_def (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) :
    dualOptVal 𝒰 J Js Jo εs εo =
      ⨆ μs : ℝ, ⨆ (_ : 0 ≤ μs), ⨆ μo : ℝ, ⨆ (_ : 0 ≤ μo),
        dualFunction 𝒰 J Js Jo εs εo μs μo :=
  rfl

/-- Upper-bound characterization for `dualOptVal`. -/
@[simp, grind =]
lemma dualOptVal_le_iff (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) (c : EReal) :
    dualOptVal 𝒰 J Js Jo εs εo ≤ c ↔
      ∀ μs : ℝ, 0 ≤ μs → ∀ μo : ℝ, 0 ≤ μo → dualFunction 𝒰 J Js Jo εs εo μs μo ≤ c := by
  rw [dualOptVal_def]
  simp only [iSup_le_iff]

/-- Any pair of nonnegative multipliers yields a lower bound on `dualOptVal`. -/
lemma dualFunction_le_dualOptVal {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ}
    {μs μo : ℝ} (hμs : 0 ≤ μs) (hμo : 0 ≤ μo) :
    dualFunction 𝒰 J Js Jo εs εo μs μo ≤ dualOptVal 𝒰 J Js Jo εs εo := by
  rw [dualOptVal_def]
  exact le_iSup_of_le μs <| le_iSup_of_le hμs <| le_iSup_of_le μo <| le_iSup_of_le hμo le_rfl

end Definitions

section Concavity

variable {U : Type*}

/-- Extended-real concavity of the dual function: if real numbers `d₁, d₂` lower-bound
`dualFunction` at `(μs₁, μo₁)` and `(μs₂, μo₂)`, then their convex combination
`t * d₁ + (1 - t) * d₂` lower-bounds `dualFunction` at the convex combination of multipliers for
every `t ∈ [0, 1]`. -/
theorem dualFunction_concave_ereal (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μs₁ μo₁ μs₂ μo₂ d₁ d₂ : ℝ}
    (hd₁ : (d₁ : EReal) ≤ dualFunction 𝒰 J Js Jo εs εo μs₁ μo₁)
    (hd₂ : (d₂ : EReal) ≤ dualFunction 𝒰 J Js Jo εs εo μs₂ μo₂) :
    ((t * d₁ + (1 - t) * d₂ : ℝ) : EReal) ≤
      dualFunction 𝒰 J Js Jo εs εo (t * μs₁ + (1 - t) * μs₂) (t * μo₁ + (1 - t) * μo₂) := by
  rw [le_dualFunction_iff] at hd₁ hd₂ ⊢
  intro u hu
  have h1 := EReal.coe_le_coe_iff.mp (hd₁ u hu)
  have h2 := EReal.coe_le_coe_iff.mp (hd₂ u hu)
  rw [EReal.coe_le_coe_iff, variationalLagrangian_convex_comb]
  have hm1 := mul_le_mul_of_nonneg_left h1 ht.1
  have hm2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht.2)
  linarith

/-- Real-valued concavity of the dual function on `ℝ × ℝ` when the base policy set `𝒰` is nonempty
and the variational Lagrangian is bounded below on `𝒰` for every multiplier pair. -/
theorem dualFunction_real_concaveOn (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ)
    (h𝒰 : 𝒰.Nonempty)
    (hbdd : ∀ μ : ℝ × ℝ,
      BddBelow ((fun u ↦ variationalLagrangian J Js Jo εs εo u μ.1 μ.2) '' 𝒰)) :
    ConcaveOn ℝ (Set.univ : Set (ℝ × ℝ))
      (fun μ ↦ sInf ((fun u ↦ variationalLagrangian J Js Jo εs εo u μ.1 μ.2) '' 𝒰)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  refine le_csInf (h𝒰.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hle_x := csInf_le (hbdd x) ⟨u, hu, rfl⟩
  have hle_y := csInf_le (hbdd y) ⟨u, hu, rfl⟩
  have hcomb :
      variationalLagrangian J Js Jo εs εo u (a • x + b • y).1 (a • x + b • y).2 =
        a * variationalLagrangian J Js Jo εs εo u x.1 x.2 +
          b * variationalLagrangian J Js Jo εs εo u y.1 y.2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simpa [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      variationalLagrangian_convex_comb J Js Jo εs εo u a x.1 x.2 y.1 y.2
  dsimp only
  rw [hcomb, smul_eq_mul, smul_eq_mul]
  have hax := mul_le_mul_of_nonneg_left hle_x ha
  have hby := mul_le_mul_of_nonneg_left hle_y hb
  linarith

end Concavity

section WeakDuality

variable {U : Type*}

/-- Pointwise weak duality: for any primal feasible policy `u` and any nonnegative multipliers
`μs, μo`, the dual function value is at most the primal objective value `(J u : EReal)`. -/
theorem dualFunction_le_of_mem_primalFeasible {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ}
    {u : U} {μs μo : ℝ} (hu : u ∈ primalFeasible 𝒰 Js Jo εs εo)
    (hμs : 0 ≤ μs) (hμo : 0 ≤ μo) :
    dualFunction 𝒰 J Js Jo εs εo μs μo ≤ (J u : EReal) :=
  (dualFunction_le_variationalLagrangian hu.1).trans <|
    EReal.coe_le_coe_iff.mpr (variationalLagrangian_le_obj hu hμs hμo)

/-- Global weak duality: the dual optimal value never exceeds the primal optimal value. -/
theorem dualOptVal_le_primalOptVal (𝒰 : Set U) (J Js Jo : U → ℝ) (εs εo : ℝ) :
    dualOptVal 𝒰 J Js Jo εs εo ≤ primalOptVal 𝒰 J Js Jo εs εo := by
  rw [dualOptVal_le_iff]
  intro μs hμs μo hμo
  rw [le_primalOptVal_iff]
  intro u hu
  exact dualFunction_le_of_mem_primalFeasible hu hμs hμo

end WeakDuality

section OptimalityConditions

variable {U : Type*}

/-- Sufficient Lagrangian saddle-point / Karush–Kuhn–Tucker optimality conditions for a
two-constraint primal optimization problem: if `(uStar, μsStar, μoStar)` satisfies Lagrangian
minimization on `𝒰`, primal feasibility, and complementary slackness, then `uStar` is primal
optimal, `(μsStar, μoStar)` is dual optimal, and the problem has zero duality gap. -/
theorem optimality_conditions_of_lagrangian_saddle {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ}
    {uStar : U} {μsStar μoStar : ℝ}
    (huStar : uStar ∈ 𝒰) (hμs : 0 ≤ μsStar) (hμo : 0 ≤ μoStar)
    (hmin : ∀ u ∈ 𝒰, variationalLagrangian J Js Jo εs εo uStar μsStar μoStar ≤
      variationalLagrangian J Js Jo εs εo u μsStar μoStar)
    (hfeas_s : Js uStar ≤ εs) (hfeas_o : Jo uStar ≤ εo)
    (hcs_s : μsStar * (Js uStar - εs) = 0) (hcs_o : μoStar * (Jo uStar - εo) = 0) :
    dualFunction 𝒰 J Js Jo εs εo μsStar μoStar = (J uStar : EReal) ∧
    (uStar ∈ primalFeasible 𝒰 Js Jo εs εo ∧
      ∀ u ∈ primalFeasible 𝒰 Js Jo εs εo, J uStar ≤ J u) ∧
    primalOptVal 𝒰 J Js Jo εs εo = (J uStar : EReal) ∧
    (∀ μs : ℝ, 0 ≤ μs → ∀ μo : ℝ, 0 ≤ μo →
      dualFunction 𝒰 J Js Jo εs εo μs μo ≤ dualFunction 𝒰 J Js Jo εs εo μsStar μoStar) ∧
    dualOptVal 𝒰 J Js Jo εs εo = dualFunction 𝒰 J Js Jo εs εo μsStar μoStar ∧
    dualOptVal 𝒰 J Js Jo εs εo = primalOptVal 𝒰 J Js Jo εs εo := by
  have hlag_eq : variationalLagrangian J Js Jo εs εo uStar μsStar μoStar = J uStar := by
    rw [variationalLagrangian_def, hcs_s, hcs_o]
    ring
  have hdual_eq : dualFunction 𝒰 J Js Jo εs εo μsStar μoStar = (J uStar : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [← hlag_eq]
      exact dualFunction_le_variationalLagrangian huStar
    · rw [le_dualFunction_iff]
      intro u hu
      rw [← hlag_eq, EReal.coe_le_coe_iff]
      exact hmin u hu
  have hfeas : uStar ∈ primalFeasible 𝒰 Js Jo εs εo := ⟨huStar, hfeas_s, hfeas_o⟩
  have hprimal_min : ∀ u ∈ primalFeasible 𝒰 Js Jo εs εo, J uStar ≤ J u := by
    intro u hu
    calc
      J uStar = variationalLagrangian J Js Jo εs εo uStar μsStar μoStar := hlag_eq.symm
      _ ≤ variationalLagrangian J Js Jo εs εo u μsStar μoStar := hmin u hu.1
      _ ≤ J u := variationalLagrangian_le_obj hu hμs hμo
  have hprimal_val : primalOptVal 𝒰 J Js Jo εs εo = (J uStar : EReal) := by
    refine le_antisymm (primalOptVal_le_of_mem hfeas) ?_
    rw [le_primalOptVal_iff]
    intro u hu
    exact EReal.coe_le_coe_iff.mpr (hprimal_min u hu)
  have hdual_max : ∀ μs : ℝ, 0 ≤ μs → ∀ μo : ℝ, 0 ≤ μo →
      dualFunction 𝒰 J Js Jo εs εo μs μo ≤ dualFunction 𝒰 J Js Jo εs εo μsStar μoStar := by
    intro μs hμs' μo hμo'
    rw [hdual_eq]
    exact dualFunction_le_of_mem_primalFeasible hfeas hμs' hμo'
  have hdual_val : dualOptVal 𝒰 J Js Jo εs εo = dualFunction 𝒰 J Js Jo εs εo μsStar μoStar := by
    refine le_antisymm ?_ (dualFunction_le_dualOptVal hμs hμo)
    rw [dualOptVal_le_iff]
    exact hdual_max
  have hgap : dualOptVal 𝒰 J Js Jo εs εo = primalOptVal 𝒰 J Js Jo εs εo := by
    rw [hdual_val, hdual_eq, hprimal_val]
  exact ⟨hdual_eq, ⟨hfeas, hprimal_min⟩, hprimal_val, hdual_max, hdual_val, hgap⟩

/-- Projection of the KKT / saddle-point optimality theorem: `uStar` is feasible and minimizes `J`
over `primalFeasible 𝒰 Js Jo εs εo`. -/
theorem primal_optimal_of_kkt {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ}
    {uStar : U} {μsStar μoStar : ℝ}
    (huStar : uStar ∈ 𝒰) (hμs : 0 ≤ μsStar) (hμo : 0 ≤ μoStar)
    (hmin : ∀ u ∈ 𝒰, variationalLagrangian J Js Jo εs εo uStar μsStar μoStar ≤
      variationalLagrangian J Js Jo εs εo u μsStar μoStar)
    (hfeas_s : Js uStar ≤ εs) (hfeas_o : Jo uStar ≤ εo)
    (hcs_s : μsStar * (Js uStar - εs) = 0) (hcs_o : μoStar * (Jo uStar - εo) = 0) :
    uStar ∈ primalFeasible 𝒰 Js Jo εs εo ∧
      ∀ u ∈ primalFeasible 𝒰 Js Jo εs εo, J uStar ≤ J u :=
  (optimality_conditions_of_lagrangian_saddle huStar hμs hμo hmin hfeas_s hfeas_o hcs_s hcs_o).2.1

/-- Projection of the KKT / saddle-point optimality theorem: `(μsStar, μoStar)` maximizes
`dualFunction` over nonnegative multipliers and attains `dualOptVal`. -/
theorem dual_optimal_of_kkt {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ}
    {uStar : U} {μsStar μoStar : ℝ}
    (huStar : uStar ∈ 𝒰) (hμs : 0 ≤ μsStar) (hμo : 0 ≤ μoStar)
    (hmin : ∀ u ∈ 𝒰, variationalLagrangian J Js Jo εs εo uStar μsStar μoStar ≤
      variationalLagrangian J Js Jo εs εo u μsStar μoStar)
    (hfeas_s : Js uStar ≤ εs) (hfeas_o : Jo uStar ≤ εo)
    (hcs_s : μsStar * (Js uStar - εs) = 0) (hcs_o : μoStar * (Jo uStar - εo) = 0) :
    (∀ μs : ℝ, 0 ≤ μs → ∀ μo : ℝ, 0 ≤ μo →
      dualFunction 𝒰 J Js Jo εs εo μs μo ≤ dualFunction 𝒰 J Js Jo εs εo μsStar μoStar) ∧
    dualOptVal 𝒰 J Js Jo εs εo = dualFunction 𝒰 J Js Jo εs εo μsStar μoStar :=
  let h := optimality_conditions_of_lagrangian_saddle huStar hμs hμo hmin hfeas_s hfeas_o
    hcs_s hcs_o
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- Projection of the KKT / saddle-point optimality theorem: the primal and dual optimal values
coincide (zero duality gap). -/
theorem zero_duality_gap_of_kkt {𝒰 : Set U} {J Js Jo : U → ℝ} {εs εo : ℝ}
    {uStar : U} {μsStar μoStar : ℝ}
    (huStar : uStar ∈ 𝒰) (hμs : 0 ≤ μsStar) (hμo : 0 ≤ μoStar)
    (hmin : ∀ u ∈ 𝒰, variationalLagrangian J Js Jo εs εo uStar μsStar μoStar ≤
      variationalLagrangian J Js Jo εs εo u μsStar μoStar)
    (hfeas_s : Js uStar ≤ εs) (hfeas_o : Jo uStar ≤ εo)
    (hcs_s : μsStar * (Js uStar - εs) = 0) (hcs_o : μoStar * (Jo uStar - εo) = 0) :
    dualOptVal 𝒰 J Js Jo εs εo = primalOptVal 𝒰 J Js Jo εs εo :=
  (optimality_conditions_of_lagrangian_saddle huStar hμs hμo hmin hfeas_s hfeas_o hcs_s
    hcs_o).2.2.2.2.2

/-- Constant additive shifts of the two constraint functionals together with the matching shift of
the tolerances preserve the primal feasible set and transfer primal optimality between the original
and shifted problems. -/
theorem primal_optimal_of_constraint_shift {𝒰 : Set U} {J Js Jo Js₀ Jo₀ : U → ℝ}
    {εs εo εs₀ εo₀ cs co : ℝ}
    (hJs : ∀ u ∈ 𝒰, Js₀ u = Js u + cs) (hJo : ∀ u ∈ 𝒰, Jo₀ u = Jo u + co)
    (hεs : εs = εs₀ - cs) (hεo : εo = εo₀ - co) :
    primalFeasible 𝒰 Js₀ Jo₀ εs₀ εo₀ = primalFeasible 𝒰 Js Jo εs εo ∧
    primalOptVal 𝒰 J Js₀ Jo₀ εs₀ εo₀ = primalOptVal 𝒰 J Js Jo εs εo ∧
    ∀ uStar : U,
      (uStar ∈ primalFeasible 𝒰 Js Jo εs εo ∧
        ∀ u ∈ primalFeasible 𝒰 Js Jo εs εo, J uStar ≤ J u) →
      (uStar ∈ primalFeasible 𝒰 Js₀ Jo₀ εs₀ εo₀ ∧
        ∀ u ∈ primalFeasible 𝒰 Js₀ Jo₀ εs₀ εo₀, J uStar ≤ J u) := by
  have hset : primalFeasible 𝒰 Js₀ Jo₀ εs₀ εo₀ = primalFeasible 𝒰 Js Jo εs εo := by
    ext u
    simp only [mem_primalFeasible]
    constructor <;> rintro ⟨hu, hs, ho⟩ <;>
      exact ⟨hu, by have := hJs u hu; linarith, by have := hJo u hu; linarith⟩
  have hval : primalOptVal 𝒰 J Js₀ Jo₀ εs₀ εo₀ = primalOptVal 𝒰 J Js Jo εs εo := by
    rw [primalOptVal_def, primalOptVal_def, hset]
  refine ⟨hset, hval, fun uStar huStar ↦ ?_⟩
  rwa [hset]

/-- Reverse calibration (verification) of the optimality conditions: for any fixed nonnegative
multipliers `μs, μo`, any policy `uStar ∈ 𝒰` minimizing the Lagrangian calibrated at tolerances
`εs = Js uStar`, `εo = Jo uStar` is automatically primal optimal for those tolerances, with
`(μs, μo)` dual optimal and zero duality gap. -/
theorem optimality_conditions_reverse_calibration {𝒰 : Set U} {J Js Jo : U → ℝ}
    {uStar : U} {μs μo : ℝ}
    (huStar : uStar ∈ 𝒰) (hμs : 0 ≤ μs) (hμo : 0 ≤ μo)
    (hmin : ∀ u ∈ 𝒰, variationalLagrangian J Js Jo (Js uStar) (Jo uStar) uStar μs μo ≤
      variationalLagrangian J Js Jo (Js uStar) (Jo uStar) u μs μo) :
    (uStar ∈ primalFeasible 𝒰 Js Jo (Js uStar) (Jo uStar) ∧
      ∀ u ∈ primalFeasible 𝒰 Js Jo (Js uStar) (Jo uStar), J uStar ≤ J u) ∧
    (∀ μs' : ℝ, 0 ≤ μs' → ∀ μo' : ℝ, 0 ≤ μo' →
      dualFunction 𝒰 J Js Jo (Js uStar) (Jo uStar) μs' μo' ≤
        dualFunction 𝒰 J Js Jo (Js uStar) (Jo uStar) μs μo) ∧
    dualOptVal 𝒰 J Js Jo (Js uStar) (Jo uStar) =
      primalOptVal 𝒰 J Js Jo (Js uStar) (Jo uStar) := by
  have h := optimality_conditions_of_lagrangian_saddle huStar hμs hμo hmin
    le_rfl le_rfl (by ring) (by ring)
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end OptimalityConditions

section ConcreteWitness

/-- Non-degenerate intended-domain witness on `Fin 2 → ℝ` with strictly positive multipliers
`μsStar = 1`, `μoStar = 2` and both quadratic constraints active at the unique minimizer
`uStar = (1/2, 1/3)`, confirming that the hypotheses of
`optimality_conditions_of_lagrangian_saddle` are jointly inhabited and yield strict optimality
with zero duality gap. -/
theorem exists_nondegenerate_saddle_witness :
    ∃ (𝒰 : Set (Fin 2 → ℝ)) (J Js Jo : (Fin 2 → ℝ) → ℝ) (εs εo : ℝ)
      (uStar : Fin 2 → ℝ) (μsStar μoStar : ℝ),
      0 < μsStar ∧ 0 < μoStar ∧ 0 < εs ∧ 0 < εo ∧ 0 < J uStar ∧
      uStar ∈ 𝒰 ∧
      (∃ u ∈ 𝒰, J u < J uStar) ∧
      Js uStar = εs ∧ Jo uStar = εo ∧
      (∀ u ∈ 𝒰, variationalLagrangian J Js Jo εs εo uStar μsStar μoStar ≤
        variationalLagrangian J Js Jo εs εo u μsStar μoStar) ∧
      (uStar ∈ primalFeasible 𝒰 Js Jo εs εo ∧
        ∀ u ∈ primalFeasible 𝒰 Js Jo εs εo, J uStar ≤ J u) ∧
      dualOptVal 𝒰 J Js Jo εs εo = primalOptVal 𝒰 J Js Jo εs εo := by
  let 𝒰 : Set (Fin 2 → ℝ) := Set.univ
  let J : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 0 - 1) ^ 2 + (u 1 - 1) ^ 2
  let Js : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 0) ^ 2
  let Jo : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 1) ^ 2
  let εs : ℝ := (1 / 2 : ℝ) ^ 2
  let εo : ℝ := (1 / 3 : ℝ) ^ 2
  let uStar : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  let μsStar : ℝ := 1
  let μoStar : ℝ := 2
  have huStar : uStar ∈ 𝒰 := Set.mem_univ uStar
  have hμs_pos : 0 < μsStar := by norm_num [μsStar]
  have hμo_pos : 0 < μoStar := by norm_num [μoStar]
  have hεs_pos : 0 < εs := by norm_num [εs]
  have hεo_pos : 0 < εo := by norm_num [εo]
  have hJ_pos : 0 < J uStar := by norm_num [J, uStar]
  have hunconstr : ∃ u ∈ 𝒰, J u < J uStar :=
    ⟨![1, 1], Set.mem_univ _, by norm_num [J, uStar]⟩
  have hJs_eq : Js uStar = εs := by simp [Js, uStar, εs]
  have hJo_eq : Jo uStar = εo := by simp [Jo, uStar, εo]
  have hmin : ∀ u ∈ 𝒰, variationalLagrangian J Js Jo εs εo uStar μsStar μoStar ≤
      variationalLagrangian J Js Jo εs εo u μsStar μoStar := by
    intro u _
    have hdiff :
        variationalLagrangian J Js Jo εs εo u μsStar μoStar -
          variationalLagrangian J Js Jo εs εo uStar μsStar μoStar =
          2 * (u 0 - 1 / 2) ^ 2 + 3 * (u 1 - 1 / 3) ^ 2 := by
      simp only [variationalLagrangian_def, J, Js, Jo, εs, εo, uStar, μsStar, μoStar,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hsq : 0 ≤ 2 * (u 0 - 1 / 2) ^ 2 + 3 * (u 1 - 1 / 3) ^ 2 := by positivity
    exact sub_nonneg.mp (hdiff.symm ▸ hsq)
  have hkkt := optimality_conditions_of_lagrangian_saddle huStar hμs_pos.le hμo_pos.le hmin
    hJs_eq.le hJo_eq.le (by rw [hJs_eq]; ring) (by rw [hJo_eq]; ring)
  exact ⟨𝒰, J, Js, Jo, εs, εo, uStar, μsStar, μoStar,
    hμs_pos, hμo_pos, hεs_pos, hεo_pos, hJ_pos, huStar, hunconstr,
    hJs_eq, hJo_eq, hmin, hkkt.2.1, hkkt.2.2.2.2.2⟩

end ConcreteWitness

end Papers.arxiv_2204_08548

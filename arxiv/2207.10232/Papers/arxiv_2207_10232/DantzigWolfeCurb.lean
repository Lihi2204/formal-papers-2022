module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir, Shushman Choudhury, Stephen
   Zoepf, Ke Ma, and Chase Dowling, "Optimal, centralized dynamic curbside parking space zoning",
   arXiv:2207.10232 (2022-07-20), https://arxiv.org/abs/2207.10232. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.DantzigWolfe
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2207_10232.MIPFormulation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dantzig–Wolfe Decomposition for Centralized Dynamic Curbside Zoning

Formalization of Section V (`sec:DW`: `eq:DW_LP`, `eq:relax_cons`, `eq:MIP_local`, reduced-cost
pricing, and finite column-generation termination) of Nawaf Nazir, Shushman Choudhury, Stephen
Zoepf, Ke Ma, and Chase Dowling, *Optimal, centralized dynamic curbside parking space zoning*
(`arXiv:2207.10232`, `2022-07-20`, compiled source `main.tex`), proved under standard Lean axioms
inside `namespace Papers.arxiv_2207_10232`.

## Main declarations

- `curbDWCombined`, `CurbZoningInstance.curbLinkingRhs`, `curbLinkingRes`,
  `curbLinkingRes_le_rhs_iff`, `totalUtility_curbDWCombined_eq_masterObj`,
  `typeCount_curbDWCombined_eq_masterUsage`, `stepChangeCount_curbDWCombined_le`,
  `totalUtility_le_curbDWMasterOptimal`, `curbDW_strong_duality`
- `curbLocalSubproblemObj`, `curbLocalSubproblemObj_eq_signedLowerShadow`,
  `curbDWReducedCost`, `curbDWReducedCost_eq`, `curbDWReducedCost_separable_eq`,
  `curbDW_pricing_optimality_of_local_max`
- `localOneHot`, `exists_localSubproblem_maximizer`, `curbDW_pricing_dichotomy`
- `curbDW_column_generation_finite_termination`,
  `curbDW_pricing_column_generation_finite_termination`
-/

public section

namespace Papers.arxiv_2207_10232

open LinearProgramming

/-! ### 1. Master LP and convex-combination aggregation -/

/-- Convex-combination aggregated allocation
`u_{k, c_j}^{(i)} = ∑_{m ∈ Q} z_m U^{(m)}_{k, c_j}^{(i)}` (`eq:Um_constraint`). -/
def curbDWCombined {T : ℕ} {N M Q : Type*} [Fintype Q]
    (U : Q → Fin T → N → M → ℝ) (z : Q → ℝ) (k : Fin T) (j : N) (i : M) : ℝ :=
  ∑ q : Q, z q * U q k j i

lemma curbDWCombined_def {T : ℕ} {N M Q : Type*} [Fintype Q]
    (U : Q → Fin T → N → M → ℝ) (z : Q → ℝ) (k : Fin T) (j : N) (i : M) :
    curbDWCombined U z k j i = ∑ q : Q, z q * U q k j i := by unfold curbDWCombined; rfl

@[simp, grind =] lemma curbDWCombined_apply {T : ℕ} {N M Q : Type*} [Fintype Q]
    (U : Q → Fin T → N → M → ℝ) (z : Q → ℝ) (k : Fin T) (j : N) (i : M) :
    curbDWCombined U z k j i = ∑ q : Q, z q * U q k j i := by unfold curbDWCombined; rfl

/-- Right-hand side vector `rhs : CurbLinkingIdx T M → ℝ` for the curb-zoning master LP. -/
def CurbZoningInstance.curbLinkingRhs {T : ℕ} {N M : Type*}
    (P : CurbZoningInstance T N M) : CurbLinkingIdx T M → ℝ
  | .change _ => P.changeBound
  | .upper _ i => P.upper i
  | .lower _ i => -P.lower i

@[simp, grind =] lemma CurbZoningInstance.curbLinkingRhs_change {T : ℕ} {N M : Type*}
    (P : CurbZoningInstance T N M) (k : Fin (T - 1)) :
    P.curbLinkingRhs (.change k) = P.changeBound := by unfold curbLinkingRhs; rfl

@[simp, grind =] lemma CurbZoningInstance.curbLinkingRhs_upper {T : ℕ} {N M : Type*}
    (P : CurbZoningInstance T N M) (k : Fin T) (i : M) :
    P.curbLinkingRhs (.upper k i) = P.upper i := by unfold curbLinkingRhs; rfl

@[simp, grind =] lemma CurbZoningInstance.curbLinkingRhs_lower {T : ℕ} {N M : Type*}
    (P : CurbZoningInstance T N M) (k : Fin T) (i : M) :
    P.curbLinkingRhs (.lower k i) = -P.lower i := by unfold curbLinkingRhs; rfl

section CurbDWMaster
variable {T : ℕ} {N M Q : Type*} [Fintype N] [Fintype M]

/-- Linking-constraint usage vector of a single curb-allocation schedule `u : Fin T → N → M → ℝ`
across all constraints in `CurbLinkingIdx T M`. -/
noncomputable def curbLinkingRes (u : Fin T → N → M → ℝ) : CurbLinkingIdx T M → ℝ
  | .change k => stepChangeCount u k
  | .upper k i => typeCount u k i
  | .lower k i => -typeCount u k i

@[simp, grind =] lemma curbLinkingRes_change (u : Fin T → N → M → ℝ) (k : Fin (T - 1)) :
    curbLinkingRes u (.change k) = stepChangeCount u k := by unfold curbLinkingRes; rfl

@[simp, grind =] lemma curbLinkingRes_upper (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) :
    curbLinkingRes u (.upper k i) = typeCount u k i := by unfold curbLinkingRes; rfl

@[simp, grind =] lemma curbLinkingRes_lower (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) :
    curbLinkingRes u (.lower k i) = -typeCount u k i := by unfold curbLinkingRes; rfl

/-- Exact equivalence: a single schedule `u` satisfies all linking constraints
`curbLinkingRes u idx ≤ P.curbLinkingRhs idx` iff it satisfies both `SatisfiesChangeBound` and
`SatisfiesTypeCountBounds`. -/
theorem curbLinkingRes_le_rhs_iff (P : CurbZoningInstance T N M) (u : Fin T → N → M → ℝ) :
    (∀ idx : CurbLinkingIdx T M, curbLinkingRes u idx ≤ P.curbLinkingRhs idx) ↔
      P.SatisfiesChangeBound u ∧ P.SatisfiesTypeCountBounds u := by
  rw [P.satisfiesChangeBound_iff, P.satisfiesTypeCountBounds_iff]
  constructor
  · intro h
    refine ⟨fun k ↦ h (.change k), fun k i ↦ ⟨?_, h (.upper k i)⟩⟩
    have hl := h (.lower k i)
    simp only [curbLinkingRes_lower, CurbZoningInstance.curbLinkingRhs_lower] at hl
    linarith
  · rintro ⟨hch, hcnt⟩ idx
    cases idx with
    | change k => exact hch k
    | upper k i => exact (hcnt k i).2
    | lower k i =>
      simp only [curbLinkingRes_lower, CurbZoningInstance.curbLinkingRhs_lower]
      linarith [(hcnt k i).1]

/-- Linearity of `totalUtility` on convex combinations `curbDWCombined U z` equals
`LinearProgramming.masterObj`. -/
theorem totalUtility_curbDWCombined_eq_masterObj [Fintype Q]
    (P : CurbZoningInstance T N M) (U : Q → Fin T → N → M → ℝ) (z : Q → ℝ) :
    P.totalUtility (curbDWCombined U z) = masterObj (fun q ↦ P.totalUtility (U q)) z := by
  simp only [CurbZoningInstance.totalUtility_def, CurbZoningInstance.curbUtility_def,
    curbDWCombined_def, masterObj_def, Finset.mul_sum]
  calc ∑ k : Fin T, ∑ j : N, ∑ i : M, ∑ q : Q, P.val k j i * (z q * U q k j i)
      = ∑ k : Fin T, ∑ j : N, ∑ q : Q, ∑ i : M, z q * (P.val k j i * U q k j i) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k : Fin T, ∑ q : Q, ∑ j : N, ∑ i : M, z q * (P.val k j i * U q k j i) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ q : Q, ∑ k : Fin T, ∑ j : N, ∑ i : M, z q * (P.val k j i * U q k j i) :=
          Finset.sum_comm

/-- Linearity of `typeCount` on convex combinations `curbDWCombined U z` equals
`masterUsage` on `.upper k i`. -/
theorem typeCount_curbDWCombined_eq_masterUsage [Fintype Q]
    (U : Q → Fin T → N → M → ℝ) (z : Q → ℝ) (k : Fin T) (i : M) :
    typeCount (curbDWCombined U z) k i =
      masterUsage (fun q ↦ curbLinkingRes (U q)) z (.upper k i) := by
  simp only [typeCount_def, curbDWCombined_def, masterUsage_def, curbLinkingRes_upper,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Convexity of the half-`L¹` switching functional (`eq:diff_constraint`): for any nonnegative
weights `z`, the switching count of `curbDWCombined U z` is bounded above by the linearized
master switching usage `∑_q z_q · stepChangeCount (U q) k`. -/
theorem stepChangeCount_curbDWCombined_le [Fintype Q]
    (U : Q → Fin T → N → M → ℝ) {z : Q → ℝ} (hz : ∀ q, 0 ≤ z q) (k : Fin (T - 1)) :
    stepChangeCount (curbDWCombined U z) k ≤
      masterUsage (fun q ↦ curbLinkingRes (U q)) z (.change k) := by
  let k0 : Fin T := ⟨k.1, by omega⟩
  let k1 : Fin T := ⟨k.1 + 1, by omega⟩
  have hpt : ∀ j i, |curbDWCombined U z k1 j i - curbDWCombined U z k0 j i| ≤
      ∑ q : Q, z q * |U q k1 j i - U q k0 j i| := fun j i ↦ by
    have hdiff : curbDWCombined U z k1 j i - curbDWCombined U z k0 j i =
        ∑ q : Q, z q * (U q k1 j i - U q k0 j i) := by
      simp only [curbDWCombined_def, ← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun q _ ↦ by rw [abs_mul, abs_of_nonneg (hz q)])
  calc stepChangeCount (curbDWCombined U z) k
      = ∑ j : N, ∑ i : M, ((1 : ℝ) / 2) *
          |curbDWCombined U z k1 j i - curbDWCombined U z k0 j i| := stepChangeCount_apply _ k
    _ ≤ ∑ j : N, ∑ i : M, ((1 : ℝ) / 2) * ∑ q : Q, z q * |U q k1 j i - U q k0 j i| :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hpt j i) (by norm_num)
    _ = ∑ q : Q, ∑ j : N, ∑ i : M, z q * (((1 : ℝ) / 2) * |U q k1 j i - U q k0 j i|) := by
        simp only [Finset.mul_sum]
        have hswap : ∀ j : N,
            (∑ i : M, ∑ q : Q, ((1 : ℝ) / 2) * (z q * |U q k1 j i - U q k0 j i|)) =
              ∑ q : Q, ∑ i : M, z q * (((1 : ℝ) / 2) * |U q k1 j i - U q k0 j i|) := fun j ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        simp only [hswap]
        rw [Finset.sum_comm]
    _ = masterUsage (fun q ↦ curbLinkingRes (U q)) z (.change k) := by
        simp only [masterUsage_def, curbLinkingRes_change, stepChangeCount_def, Finset.mul_sum,
          k0, k1]

/-- **Relaxation bound over the unregularized curb MIP (`eq:DW_LP` + `eq:relax_cons`)**:
for any column pool `U` containing a pure-binary feasible schedule `U q₀`, the relaxed
Dantzig–Wolfe master LP optimal value is an upper bound on `P.totalUtility (U q₀)`. -/
theorem totalUtility_le_curbDWMasterOptimal [Fintype Q]
    {P : CurbZoningInstance T N M} {U : Q → Fin T → N → M → ℝ} {z : Q → ℝ} {q₀ : Q}
    (hz : IsDWMasterOptimal (fun q ↦ P.totalUtility (U q))
      (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs z)
    (hq₀ : P.IsPureBinaryFeasible (U q₀)) :
    P.totalUtility (U q₀) ≤ masterObj (fun q ↦ P.totalUtility (U q)) z := by
  rw [P.isPureBinaryFeasible_iff] at hq₀
  exact le_masterObj_of_isDWMasterOptimal_of_single hz
    ((curbLinkingRes_le_rhs_iff P (U q₀)).mpr ⟨hq₀.2.1, hq₀.2.2⟩)

/-- **Unconditional strong duality for the curb-zoning Dantzig–Wolfe master LP**: whenever the
relaxed master LP (`eq:DW_LP`, `eq:relax_cons`) is feasible, there exist primal optimal simplex
weights `z` and structured Lagrange multipliers `d = (ν, \overline{λ}, \underline{λ}, μ)` with
nonnegative linking multipliers, nonpositive reduced cost for every column, and zero duality gap. -/
theorem curbDW_strong_duality [Fintype Q]
    {P : CurbZoningInstance T N M} {U : Q → Fin T → N → M → ℝ}
    (hfeas : ∃ z, IsDWMasterFeasible (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs z) :
    ∃ (z : Q → ℝ) (d : CurbDualMultipliers T M),
      IsDWMasterOptimal (fun q ↦ P.totalUtility (U q))
        (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs z ∧
      IsDWDualOptimal (fun q ↦ P.totalUtility (U q))
        (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs d.toLinkingVec d.mu ∧
      masterObj (fun q ↦ P.totalUtility (U q)) z =
        dwDualObj P.curbLinkingRhs d.toLinkingVec d.mu := by
  obtain ⟨z, lam, mu, hzOpt, hdOpt, hEq⟩ :=
    exists_isDWMasterOptimal_and_isDWDualOptimal_of_feasible
      (val := fun q ↦ P.totalUtility (U q)) hfeas
  refine ⟨z, curbDualOfVec lam mu, hzOpt, ?_, ?_⟩
  · rw [curbDualOfVec_toLinkingVec, curbDualOfVec_mu]; exact hdOpt
  · rw [curbDualOfVec_toLinkingVec, curbDualOfVec_mu]; exact hEq

end CurbDWMaster

/-! ### 2. Exact reduced cost, shadow-price bridge, and separable per-curb pricing -/

section CurbLocalPricing
variable {T : ℕ} {N M : Type*} [Fintype M]

/-- Local per-curb pricing subproblem objective for curb `j : N` and local plan
`uLoc : Fin T → M → ℝ`, incorporating the exact dual multipliers `(ν, \overline{λ}, \underline{λ})`
on per-curb utility, per-curb count contributions, and per-curb half-`L¹` switching cost. -/
noncomputable def curbLocalSubproblemObj (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (j : N) (uLoc : Fin T → M → ℝ) : ℝ :=
  (∑ k : Fin T, ∑ i : M, P.val k j i * uLoc k i) -
    (∑ k : Fin T, ∑ i : M, d.lamUpper k i * uLoc k i) +
    (∑ k : Fin T, ∑ i : M, d.lamLower k i * uLoc k i) -
    (∑ k : Fin (T - 1), d.nu k *
      ∑ i : M, ((1 : ℝ) / 2) * |uLoc ⟨k.1 + 1, by omega⟩ i - uLoc ⟨k.1, by omega⟩ i|)

lemma curbLocalSubproblemObj_def (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (j : N) (uLoc : Fin T → M → ℝ) :
    curbLocalSubproblemObj P d j uLoc =
      (∑ k : Fin T, ∑ i : M, P.val k j i * uLoc k i) -
        (∑ k : Fin T, ∑ i : M, d.lamUpper k i * uLoc k i) +
        (∑ k : Fin T, ∑ i : M, d.lamLower k i * uLoc k i) -
        (∑ k : Fin (T - 1), d.nu k *
          ∑ i : M, ((1 : ℝ) / 2) * |uLoc ⟨k.1 + 1, by omega⟩ i - uLoc ⟨k.1, by omega⟩ i|) := by
  unfold curbLocalSubproblemObj; rfl

@[simp, grind =] lemma curbLocalSubproblemObj_apply (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (j : N) (uLoc : Fin T → M → ℝ) :
    curbLocalSubproblemObj P d j uLoc =
      (∑ k : Fin T, ∑ i : M, P.val k j i * uLoc k i) -
        (∑ k : Fin T, ∑ i : M, d.lamUpper k i * uLoc k i) +
        (∑ k : Fin T, ∑ i : M, d.lamLower k i * uLoc k i) -
        (∑ k : Fin (T - 1), d.nu k *
          ∑ i : M, ((1 : ℝ) / 2) * |uLoc ⟨k.1 + 1, by omega⟩ i - uLoc ⟨k.1, by omega⟩ i|) := by
  unfold curbLocalSubproblemObj; rfl

/-- **Shadow-price sign bridge for `eq:MIP_local`**: defining signed lower-bound shadow prices
`piLower := fun k i ↦ -d.lamLower k i`, the lower-bound dual term
`+ ∑_k ∑_i d.lamLower k i * uLoc k i` rewrites as `- ∑_k ∑_i (-d.lamLower k i) * uLoc k i`. -/
theorem curbLocalSubproblemObj_eq_signedLowerShadow (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (j : N) (uLoc : Fin T → M → ℝ) :
    curbLocalSubproblemObj P d j uLoc =
      (∑ k : Fin T, ∑ i : M, P.val k j i * uLoc k i) -
        (∑ k : Fin T, ∑ i : M, d.lamUpper k i * uLoc k i) -
        (∑ k : Fin T, ∑ i : M, (-d.lamLower k i) * uLoc k i) -
        (∑ k : Fin (T - 1), d.nu k *
          ∑ i : M, ((1 : ℝ) / 2) * |uLoc ⟨k.1 + 1, by omega⟩ i - uLoc ⟨k.1, by omega⟩ i|) := by
  simp only [curbLocalSubproblemObj_def, neg_mul, Finset.sum_neg_distrib]; ring

end CurbLocalPricing

section CurbDWPricing
variable {T : ℕ} {N M Q : Type*} [Fintype N] [Fintype M]

/-- Exact maximization reduced cost of a candidate schedule `u : Fin T → N → M → ℝ` with respect to
dual multipliers `d = (ν, \overline{λ}, \underline{λ}, μ)`. -/
noncomputable def curbDWReducedCost (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (u : Fin T → N → M → ℝ) : ℝ :=
  dwReducedCost (fun v ↦ P.totalUtility v) curbLinkingRes d.toLinkingVec d.mu u

lemma curbDWReducedCost_def (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (u : Fin T → N → M → ℝ) :
    curbDWReducedCost P d u =
      dwReducedCost (fun v ↦ P.totalUtility v) curbLinkingRes d.toLinkingVec d.mu u := by
  unfold curbDWReducedCost; rfl

@[simp, grind =] lemma curbDWReducedCost_apply (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (u : Fin T → N → M → ℝ) :
    curbDWReducedCost P d u =
      dwReducedCost (fun v ↦ P.totalUtility v) curbLinkingRes d.toLinkingVec d.mu u := by
  unfold curbDWReducedCost; rfl

/-- **Exact expanded reduced-cost formula**: explicitly shows the sign `- \overline{λ}`,
`+ \underline{λ}`, and `- ν_k · stepChangeCount(u, k)` matching the LP dual of `eq:DW_LP`. -/
theorem curbDWReducedCost_eq (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (u : Fin T → N → M → ℝ) :
    curbDWReducedCost P d u =
      P.totalUtility u -
        (∑ k : Fin T, ∑ i : M, d.lamUpper k i * typeCount u k i) +
        (∑ k : Fin T, ∑ i : M, d.lamLower k i * typeCount u k i) -
        (∑ k : Fin (T - 1), d.nu k * stepChangeCount u k) -
        d.mu := by
  simp only [curbDWReducedCost_def, dwReducedCost_def, sum_curbLinkingIdx,
    CurbDualMultipliers.toLinkingVec_change, CurbDualMultipliers.toLinkingVec_upper,
    CurbDualMultipliers.toLinkingVec_lower, curbLinkingRes_change, curbLinkingRes_upper,
    curbLinkingRes_lower, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Exact parallel per-curb pricing decomposition (`eq:MIP_local`)**:
for any multi-curb schedule `u : Fin T → N → M → ℝ`, its exact global reduced cost decomposes
additively over the `N` independent per-curb pricing subproblems:
`curbDWReducedCost P d u = (∑ j : N, curbLocalSubproblemObj P d j (fun k i ↦ u k j i)) - d.mu`. -/
theorem curbDWReducedCost_separable_eq (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (u : Fin T → N → M → ℝ) :
    curbDWReducedCost P d u =
      (∑ j : N, curbLocalSubproblemObj P d j (fun k i ↦ u k j i)) - d.mu := by
  let valLoc : ∀ _j : N, (Fin T → M → ℝ) → ℝ :=
    fun j uLoc ↦ ∑ k : Fin T, ∑ i : M, P.val k j i * uLoc k i
  let resLoc : ∀ _j : N, (Fin T → M → ℝ) → CurbLinkingIdx T M → ℝ :=
    fun _ uLoc idx ↦ match idx with
      | .change k => ∑ i : M, ((1 : ℝ) / 2) *
          |uLoc ⟨k.1 + 1, by omega⟩ i - uLoc ⟨k.1, by omega⟩ i|
      | .upper k i => uLoc k i
      | .lower k i => -uLoc k i
  have hval : P.totalUtility u = ∑ j : N, valLoc j (fun k i ↦ u k j i) := by
    rw [P.totalUtility_eq_sum_curb]; simp only [CurbZoningInstance.curbUtility_def, valLoc]
  have hres : ∀ idx : CurbLinkingIdx T M,
      curbLinkingRes u idx = ∑ j : N, resLoc j (fun k i ↦ u k j i) idx := fun idx ↦ by
    cases idx with
    | change k => simp [curbLinkingRes_change, resLoc]
    | upper k i => simp [curbLinkingRes_upper, resLoc]
    | lower k i => simp [curbLinkingRes_lower, resLoc, Finset.sum_neg_distrib]
  have hsub : ∀ j : N,
      dwSeparableSubproblemObj valLoc resLoc d.toLinkingVec j (fun k i ↦ u k j i) =
        curbLocalSubproblemObj P d j (fun k i ↦ u k j i) := fun j ↦ by
    simp only [dwSeparableSubproblemObj_def, sum_curbLinkingIdx,
      CurbDualMultipliers.toLinkingVec_change, CurbDualMultipliers.toLinkingVec_upper,
      CurbDualMultipliers.toLinkingVec_lower, valLoc, resLoc, curbLocalSubproblemObj_def, mul_neg,
      Finset.sum_neg_distrib]
    ring
  have hsep := dwReducedCost_separable_eq valLoc resLoc d.toLinkingVec d.mu (fun j k i ↦ u k j i)
  have hlhs : curbDWReducedCost P d u =
      dwReducedCost (fun q : N → Fin T → M → ℝ ↦ ∑ j : N, valLoc j (q j))
        (fun q idx ↦ ∑ j : N, resLoc j (q j) idx) d.toLinkingVec d.mu (fun j k i ↦ u k j i) := by
    simp only [curbDWReducedCost_def, dwReducedCost_def, hval, hres]
  rw [hlhs, hsep]
  exact congrArg (· - d.mu) (Finset.sum_congr rfl fun j _ ↦ hsub j)

/-- **Global pricing optimality certification from parallel per-curb subproblems**:
if `z` is restricted-master feasible on column pool `S : Finset Q` with dual pair `d` achieving
`dwDualObj = masterObj` and `d ≥ 0` on linking constraints, and for every curb `j : N` the local
maximizer `uStarLoc j` achieves `(∑ j, curbLocalSubproblemObj P d j (uStarLoc j)) - d.mu ≤ 0`,
then `z` is globally optimal for the full master LP over all columns in `Q`. -/
theorem curbDW_pricing_optimality_of_local_max [Fintype Q]
    {P : CurbZoningInstance T N M} {U : Q → Fin T → N → M → ℝ}
    {S : Finset Q} {z : Q → ℝ} {d : CurbDualMultipliers T M}
    {uStarLoc : N → Fin T → M → ℝ}
    (hz : IsDWRestrictedFeasible (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs S z)
    (hdNonneg : ∀ idx, 0 ≤ d.toLinkingVec idx)
    (hgap : dwDualObj P.curbLinkingRhs d.toLinkingVec d.mu =
      masterObj (fun q ↦ P.totalUtility (U q)) z)
    (hloc : ∀ q : Q, ∀ j : N,
      curbLocalSubproblemObj P d j (fun k i ↦ U q k j i) ≤
        curbLocalSubproblemObj P d j (uStarLoc j))
    (hnonpos : (∑ j : N, curbLocalSubproblemObj P d j (uStarLoc j)) - d.mu ≤ 0) :
    IsDWMasterOptimal (fun q ↦ P.totalUtility (U q))
      (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs z := by
  refine isDWMasterOptimal_of_restricted_pricing hz hdNonneg hgap fun q ↦ ?_
  have hrc : dwReducedCost (fun q ↦ P.totalUtility (U q))
      (fun q ↦ curbLinkingRes (U q)) d.toLinkingVec d.mu q =
      curbDWReducedCost P d (U q) := by
    simp only [curbDWReducedCost_def, dwReducedCost_def]
  rw [hrc, curbDWReducedCost_separable_eq]
  have hsum : ∑ j : N, curbLocalSubproblemObj P d j (fun k i ↦ U q k j i) ≤
      ∑ j : N, curbLocalSubproblemObj P d j (uStarLoc j) :=
    Finset.sum_le_sum fun j _ ↦ hloc q j
  linarith

end CurbDWPricing

/-! ### 3. Local per-curb binary maximizer existence, pricing dichotomy, and finite termination -/

section CurbPricingDichotomyAndTermination

/-- Local per-curb binary one-hot indicator vector for a per-curb zone trajectory
`aLoc : Fin T → M`. -/
def localOneHot {T : ℕ} {M : Type*} [DecidableEq M]
    (aLoc : Fin T → M) (k : Fin T) (i : M) : ℝ :=
  if i = aLoc k then 1 else 0

lemma localOneHot_def {T : ℕ} {M : Type*} [DecidableEq M] (aLoc : Fin T → M) :
    localOneHot aLoc = fun k i ↦ if i = aLoc k then 1 else 0 := by unfold localOneHot; rfl

@[simp, grind =] lemma localOneHot_apply {T : ℕ} {M : Type*} [DecidableEq M]
    (aLoc : Fin T → M) (k : Fin T) (i : M) :
    localOneHot aLoc k i = if i = aLoc k then 1 else 0 := by unfold localOneHot; rfl

lemma slice_oneHotOfAssign_eq_localOneHot {T : ℕ} {N M : Type*} [DecidableEq M]
    (a : Fin T → N → M) (j : N) :
    (fun k i ↦ oneHotOfAssign a k j i) = localOneHot (fun k ↦ a k j) := by
  funext k i; simp [oneHotOfAssign_apply, localOneHot_apply]

/-- **Existence of a per-curb binary maximizer (`eq:MIP_local`)**: for every curb `j : N` and dual
multipliers `d`, the local pricing subproblem objective attains its maximum over binary one-hot
per-curb trajectories `localOneHot a` (`a : Fin T → M`). -/
theorem exists_localSubproblem_maximizer {T : ℕ} {N M : Type*}
    [Fintype M] [DecidableEq M] [Nonempty M]
    (P : CurbZoningInstance T N M) (d : CurbDualMultipliers T M) (j : N) :
    ∃ aStar : Fin T → M, ∀ a : Fin T → M,
      curbLocalSubproblemObj P d j (localOneHot a) ≤
        curbLocalSubproblemObj P d j (localOneHot aStar) := by
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin T → M))
    (fun a ↦ curbLocalSubproblemObj P d j (localOneHot a)) Finset.univ_nonempty
  exact ⟨aStar, fun a ↦ haStar a (Finset.mem_univ a)⟩

/-- **Exact Dantzig–Wolfe pricing dichotomy**: given a restricted-master feasible solution `z` on
column pool `S` with nonnegative linking multipliers `d` attaining zero restricted duality gap and
nonpositive reduced cost on `S`, either `z` is globally optimal for the full master LP over all
one-hot schedules, or assembling the per-curb local maximizers produces a new schedule `aNew ∉ S`
with strictly positive reduced cost. -/
theorem curbDW_pricing_dichotomy {T : ℕ} {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Nonempty M]
    {P : CurbZoningInstance T N M} {S : Finset (Fin T → N → M)}
    {z : (Fin T → N → M) → ℝ} {d : CurbDualMultipliers T M}
    (hz : IsDWRestrictedFeasible (fun a ↦ curbLinkingRes (oneHotOfAssign a))
      P.curbLinkingRhs S z)
    (hdNonneg : ∀ idx, 0 ≤ d.toLinkingVec idx)
    (hgap : dwDualObj P.curbLinkingRhs d.toLinkingVec d.mu =
      masterObj (fun a ↦ P.totalUtility (oneHotOfAssign a)) z)
    (hS : ∀ a ∈ S, curbDWReducedCost P d (oneHotOfAssign a) ≤ 0) :
    IsDWMasterOptimal (fun a ↦ P.totalUtility (oneHotOfAssign a))
      (fun a ↦ curbLinkingRes (oneHotOfAssign a)) P.curbLinkingRhs z ∨
    ∃ aNew : Fin T → N → M, aNew ∉ S ∧ 0 < curbDWReducedCost P d (oneHotOfAssign aNew) := by
  have hex : ∀ j : N, ∃ aLoc : Fin T → M, ∀ a : Fin T → M,
      curbLocalSubproblemObj P d j (localOneHot a) ≤
        curbLocalSubproblemObj P d j (localOneHot aLoc) :=
    fun j ↦ exists_localSubproblem_maximizer P d j
  choose aStar haStar using hex
  let aNew : Fin T → N → M := fun k j ↦ aStar j k
  rcases le_or_gt (curbDWReducedCost P d (oneHotOfAssign aNew)) 0 with hnonpos | hpos
  · refine Or.inl (curbDW_pricing_optimality_of_local_max
      (uStarLoc := fun j ↦ localOneHot (aStar j)) hz hdNonneg hgap ?_ ?_)
    · intro a j
      rw [slice_oneHotOfAssign_eq_localOneHot]
      exact haStar j (fun k ↦ a k j)
    · have hrc := curbDWReducedCost_separable_eq P d (oneHotOfAssign aNew)
      simp only [slice_oneHotOfAssign_eq_localOneHot] at hrc
      linarith
  · exact Or.inr ⟨aNew, not_mem_of_pos_dwReducedCost hS hpos, hpos⟩

/-- **Finite termination of curb-zoning column generation**: over the finite set of all one-hot
curb assignments `Fin T → N → M`, any column-generation trajectory whose pool cardinality strictly
grows at each step `t < k` terminates in at most
`(Fintype.card M) ^ (T * Fintype.card N) - (S 0).card` iterations. -/
theorem curbDW_column_generation_finite_termination {T : ℕ} {N M : Type*}
    [Fintype N] [Fintype M]
    (S : ℕ → Finset (Fin T → N → M)) {k : ℕ}
    (hstep : ∀ t < k, (S t).card + 1 ≤ (S (t + 1)).card) :
    k ≤ (Fintype.card M) ^ (T * Fintype.card N) - (S 0).card := by
  classical
  have hbound := columnGeneration_steps_le_card_sub S hstep
  have hcard : Fintype.card (Fin T → N → M) = (Fintype.card M) ^ (T * Fintype.card N) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
  rwa [hcard] at hbound

/-- **Pricing-driven finite termination of curb-zoning column generation**: any trajectory that
inserts a positively priced column `aNew t` against restricted-master dual multipliers `d t` at
each step `t < k` terminates in at most
`(Fintype.card M) ^ (T * Fintype.card N) - (S 0).card` iterations. -/
theorem curbDW_pricing_column_generation_finite_termination {T : ℕ} {N M : Type*}
    [Fintype N] [Fintype M] [DecidableEq M]
    (P : CurbZoningInstance T N M) (S : ℕ → Finset (Fin T → N → M))
    (d : ℕ → CurbDualMultipliers T M) (aNew : ℕ → Fin T → N → M) {k : ℕ}
    (hdual : ∀ t < k, ∀ a ∈ S t, curbDWReducedCost P (d t) (oneHotOfAssign a) ≤ 0)
    (hpos : ∀ t < k, 0 < curbDWReducedCost P (d t) (oneHotOfAssign (aNew t)))
    (hins : ∀ t < k, insert (aNew t) (S t) ⊆ S (t + 1)) :
    k ≤ (Fintype.card M) ^ (T * Fintype.card N) - (S 0).card := by
  refine curbDW_column_generation_finite_termination S fun t ht ↦ ?_
  have hnotMem : aNew t ∉ S t :=
    not_mem_of_pos_dwReducedCost (val := fun a ↦ P.totalUtility (oneHotOfAssign a))
      (res := fun a ↦ curbLinkingRes (oneHotOfAssign a)) (hdual t ht) (hpos t ht)
  have hcardIns : (insert (aNew t) (S t)).card = (S t).card + 1 :=
    Finset.card_insert_of_notMem hnotMem
  have hle : (insert (aNew t) (S t)).card ≤ (S (t + 1)).card :=
    Finset.card_le_card (hins t ht)
  omega

end CurbPricingDichotomyAndTermination

end Papers.arxiv_2207_10232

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

public import Papers.arxiv_2207_10232.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Curbside Parking Space Zoning: MIP Constraints, Reformulation, and Stage Decomposition

Valuation objective, policy-driven constraints, quadratic spatial regularization, exact
mixed-integer programming (MIP) formulation, and single-stage decomposition following Section III-A
(`eq:obj_def`, `eq:change_cons`, `eq:max_min_cons`, `eq:max_dist_cons`, `eq:MIP_opt`) of Nawaf
Nazir, Shushman Choudhury, Stephen Zoepf, Ke Ma, and Chase Dowling,
*Optimal, centralized dynamic curbside parking space zoning* (`arXiv:2207.10232`, `2022-07-20`,
compiled source `main.tex`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2207_10232`.

## Main declarations

- `IsBinary`, `IsOneHot`, `IsBinaryOneHot`, `oneHotOfAssign`,
  `isBinaryOneHot_iff_existsUnique_assign`
- `CurbZoningInstance.curbUtility`, `CurbZoningInstance.totalUtility`, `stepChangeCount`,
  `switchCard`, `stepChangeCount_oneHotOfAssign_eq`, `typeCount`,
  `CurbZoningInstance.distQuadForm`
- `CurbZoningInstance.SatisfiesChangeBound`, `CurbZoningInstance.SatisfiesTypeCountBounds`,
  `CurbZoningInstance.SatisfiesDistBound`, `CurbZoningInstance.mipObj`,
  `CurbZoningInstance.pureBinaryMIPObj`, `CurbZoningInstance.IsMIPFeasible`,
  `CurbZoningInstance.IsMIPOptimal`, `CurbZoningInstance.IsPureBinaryFeasible`
- `CurbZoningInstance.mipObj_le_pureBinaryMIPObj`,
  `CurbZoningInstance.exists_isMIPOptimal_of_feasible`,
  `CurbZoningInstance.sum_lower_le_card_le_sum_upper`,
  `CurbZoningInstance.isMIPFeasible_const_of_typeCountBounds`
- `CurbZoningInstance.SatisfiesStepTypeCount`, `CurbZoningInstance.stepDistQuad`,
  `CurbZoningInstance.stageMIPReward`,
  `CurbZoningInstance.pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward`
-/

public section

namespace Papers.arxiv_2207_10232

open scoped Matrix

/-! ### 1. Binary one-hot allocations and exact bijection with zone assignments -/

section BinaryOneHot
variable {T : ℕ} {N M : Type*}

/-- Integrality (binary `{0, 1}` restriction) of an allocation array `u : Fin T → N → M → ℝ`. -/
def IsBinary (u : Fin T → N → M → ℝ) : Prop :=
  ∀ k j i, u k j i = 0 ∨ u k j i = 1
lemma isBinary_def (u : Fin T → N → M → ℝ) :
    IsBinary u = ∀ k j i, u k j i = 0 ∨ u k j i = 1 := by unfold IsBinary; rfl
@[simp, grind =] lemma isBinary_iff {u : Fin T → N → M → ℝ} :
    IsBinary u ↔ ∀ k j i, u k j i = 0 ∨ u k j i = 1 := .rfl

/-- Every coordinate of a binary allocation is nonnegative. -/
theorem IsBinary.nonneg {u : Fin T → N → M → ℝ} (hu : IsBinary u) (k : Fin T) (j : N) (i : M) :
    0 ≤ u k j i := by
  rcases hu k j i with h | h <;> simp [h]

/-- Every coordinate of a binary allocation is at most `1`. -/
theorem IsBinary.le_one {u : Fin T → N → M → ℝ} (hu : IsBinary u) (k : Fin T) (j : N) (i : M) :
    u k j i ≤ 1 := by
  rcases hu k j i with h | h <;> simp [h]

/-- Indicator (one-hot) embedding of a zone assignment `a : Fin T → N → M` into
`Fin T → N → M → ℝ`. -/
def oneHotOfAssign [DecidableEq M] (a : Fin T → N → M) (k : Fin T) (j : N) (i : M) : ℝ :=
  if i = a k j then 1 else 0
lemma oneHotOfAssign_def [DecidableEq M] (a : Fin T → N → M) :
    oneHotOfAssign a = fun k j i ↦ if i = a k j then 1 else 0 := by unfold oneHotOfAssign; rfl
@[simp, grind =] lemma oneHotOfAssign_apply [DecidableEq M] (a : Fin T → N → M)
    (k : Fin T) (j : N) (i : M) :
    oneHotOfAssign a k j i = if i = a k j then 1 else 0 := by unfold oneHotOfAssign; rfl

/-- `oneHotOfAssign` is injective: distinct zone assignments produce distinct binary arrays. -/
theorem oneHotOfAssign_injective [DecidableEq M] :
    Function.Injective (oneHotOfAssign (T := T) (N := N) (M := M)) := by
  intro a₁ a₂ h
  funext k j
  have hval := congrFun (congrFun (congrFun h k) j) (a₁ k j)
  simp only [oneHotOfAssign_apply, ↓reduceIte] at hval
  by_contra hne
  simp only [hne, ↓reduceIte] at hval
  exact one_ne_zero hval

variable [Fintype M]

/-- Per-curb, per-time-step unit-sum constraint `∑_i u_{k, c_j}^{(i)} = 1` (`eq:MIP_e`). -/
def IsOneHot (u : Fin T → N → M → ℝ) : Prop :=
  ∀ k j, ∑ i : M, u k j i = 1
lemma isOneHot_def (u : Fin T → N → M → ℝ) :
    IsOneHot u = ∀ k j, ∑ i : M, u k j i = 1 := by unfold IsOneHot; rfl
@[simp, grind =] lemma isOneHot_iff {u : Fin T → N → M → ℝ} :
    IsOneHot u ↔ ∀ k j, ∑ i : M, u k j i = 1 := .rfl

/-- Combined binary and one-hot allocation constraint (`u_{k, c_j}^{(i)} ∈ {0, 1}` and
`∑_i u_{k, c_j}^{(i)} = 1`). -/
def IsBinaryOneHot (u : Fin T → N → M → ℝ) : Prop :=
  IsBinary u ∧ IsOneHot u
lemma isBinaryOneHot_def (u : Fin T → N → M → ℝ) :
    IsBinaryOneHot u = (IsBinary u ∧ IsOneHot u) := by unfold IsBinaryOneHot; rfl
@[simp, grind =] lemma isBinaryOneHot_iff {u : Fin T → N → M → ℝ} :
    IsBinaryOneHot u ↔ IsBinary u ∧ IsOneHot u := .rfl

/-- Every indicator embedding `oneHotOfAssign a` is binary and one-hot. -/
theorem isBinaryOneHot_oneHotOfAssign [DecidableEq M] (a : Fin T → N → M) :
    IsBinaryOneHot (oneHotOfAssign a) := by
  refine ⟨fun k j i ↦ ?_, fun k j ↦ ?_⟩
  · by_cases h : i = a k j <;> simp [h]
  · simp

/-- Exact bijection between binary one-hot arrays and zone-assignment functions `Fin T → N → M`. -/
theorem isBinaryOneHot_iff_existsUnique_assign [DecidableEq M] (u : Fin T → N → M → ℝ) :
    IsBinaryOneHot u ↔ ∃! a : Fin T → N → M, u = oneHotOfAssign a := by
  constructor
  · rintro ⟨hbin, hsum⟩
    have hex : ∀ k j, ∃ i₀ : M, u k j i₀ = 1 := fun k j ↦ by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ i : M, u k j i = 0 := fun i ↦ (hbin k j i).resolve_right (hnone i)
      have hzero : ∑ i : M, u k j i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      exact zero_ne_one (hzero.symm.trans (hsum k j))
    choose a ha using hex
    have huEq : u = oneHotOfAssign a := by
      funext k j i
      by_cases hi : i = a k j
      · subst hi; simp [oneHotOfAssign_apply, ha k j]
      · simp only [oneHotOfAssign_apply, hi, ↓reduceIte]
        by_contra hne0
        have hi1 : u k j i = 1 := (hbin k j i).resolve_left hne0
        have htwo : (2 : ℝ) ≤ ∑ i' : M, u k j i' := by
          calc (2 : ℝ) = u k j (a k j) + u k j i := by rw [ha k j, hi1]; norm_num
            _ = ∑ i' ∈ ({a k j, i} : Finset M), u k j i' := by rw [Finset.sum_pair (Ne.symm hi)]
            _ ≤ ∑ i' : M, u k j i' :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun i' _ _ ↦ hbin.nonneg k j i'
        linarith [hsum k j]
    exact ⟨a, huEq, fun _ ha' ↦ oneHotOfAssign_injective (ha'.symm.trans huEq)⟩
  · rintro ⟨a, rfl, _⟩
    exact isBinaryOneHot_oneHotOfAssign a

end BinaryOneHot

/-! ### 2. Objective terms, constraint functionals, and exact switching identity -/

section CurbUtility
variable {T : ℕ} {N M : Type*} [Fintype M]

/-- Linear curb utility `F_k(u_{k, c_j}, c_j) = ∑_i H_{k, c_j}^{(i)} u_{k, c_j}^{(i)}`
(`eq:obj_def`). -/
def CurbZoningInstance.curbUtility (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (k : Fin T) (j : N) : ℝ :=
  ∑ i : M, P.val k j i * u k j i
lemma CurbZoningInstance.curbUtility_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (k : Fin T) (j : N) :
    P.curbUtility u k j = ∑ i : M, P.val k j i * u k j i := by unfold curbUtility; rfl
@[simp, grind =] lemma CurbZoningInstance.curbUtility_apply (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (k : Fin T) (j : N) :
    P.curbUtility u k j = ∑ i : M, P.val k j i * u k j i := by unfold curbUtility; rfl

/-- Evaluating `curbUtility` on a one-hot zone assignment recovers `P.val k j (a k j)`. -/
theorem CurbZoningInstance.curbUtility_oneHotOfAssign [DecidableEq M]
    (P : CurbZoningInstance T N M) (a : Fin T → N → M) (k : Fin T) (j : N) :
    P.curbUtility (oneHotOfAssign a) k j = P.val k j (a k j) := by
  simp [oneHotOfAssign_apply]

end CurbUtility

section CurbCountsAndDist
variable {T : ℕ} {N M : Type*} [Fintype N]

/-- Exact combinatorial count of curb spaces whose zone changes from step `k` to `k + 1`. -/
def switchCard [DecidableEq M] (a : Fin T → N → M) (k : Fin (T - 1)) : ℕ :=
  (Finset.univ.filter fun j : N ↦ a ⟨k.1 + 1, by omega⟩ j ≠ a ⟨k.1, by omega⟩ j).card
lemma switchCard_def [DecidableEq M] (a : Fin T → N → M) (k : Fin (T - 1)) :
    switchCard a k =
      (Finset.univ.filter fun j : N ↦ a ⟨k.1 + 1, by omega⟩ j ≠ a ⟨k.1, by omega⟩ j).card := by
  unfold switchCard; rfl

/-- Number of curbs allocated to zone type `i` at time step `k`:
`∑_{c_j ∈ N} u_{k, c_j}^{(i)}` (`eq:max_min_cons`). -/
def typeCount (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) : ℝ :=
  ∑ j : N, u k j i
lemma typeCount_def (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) :
    typeCount u k i = ∑ j : N, u k j i := by unfold typeCount; rfl
@[simp, grind =] lemma typeCount_apply (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) :
    typeCount u k i = ∑ j : N, u k j i := by unfold typeCount; rfl

/-- Spatial separation quadratic form `(u_k^{(i)})ᵀ A_m u_k^{(i)}` for time step `k` and zone
type `i` (`eq:max_dist_cons`, `eq:MIP_d`). -/
def CurbZoningInstance.distQuadForm (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) : ℝ :=
  (fun j ↦ u k j i) ⬝ᵥ (P.distMat *ᵥ (fun j ↦ u k j i))
lemma CurbZoningInstance.distQuadForm_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) :
    P.distQuadForm u k i = (fun j ↦ u k j i) ⬝ᵥ (P.distMat *ᵥ (fun j ↦ u k j i)) := by
  unfold distQuadForm; rfl
@[simp, grind =] lemma CurbZoningInstance.distQuadForm_apply (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) :
    P.distQuadForm u k i = (fun j ↦ u k j i) ⬝ᵥ (P.distMat *ᵥ (fun j ↦ u k j i)) := by
  unfold distQuadForm; rfl

/-- Explicit double-sum expansion of `distQuadForm`. -/
theorem CurbZoningInstance.distQuadForm_eq_sum (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (k : Fin T) (i : M) :
    P.distQuadForm u k i = ∑ j₁ : N, ∑ j₂ : N, u k j₁ i * P.distMat j₁ j₂ * u k j₂ i := by
  simp only [distQuadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-- Per-type allocation count bounds (`eq:MIP_c`):
`P.lower i ≤ typeCount u k i ≤ P.upper i` for all `k` and `i`. -/
def CurbZoningInstance.SatisfiesTypeCountBounds (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) : Prop :=
  ∀ k : Fin T, ∀ i : M, P.lower i ≤ typeCount u k i ∧ typeCount u k i ≤ P.upper i
lemma CurbZoningInstance.satisfiesTypeCountBounds_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.SatisfiesTypeCountBounds u =
      ∀ k : Fin T, ∀ i : M, P.lower i ≤ typeCount u k i ∧ typeCount u k i ≤ P.upper i := by
  unfold SatisfiesTypeCountBounds; rfl
@[simp, grind =] lemma CurbZoningInstance.satisfiesTypeCountBounds_iff
    (P : CurbZoningInstance T N M) {u : Fin T → N → M → ℝ} :
    P.SatisfiesTypeCountBounds u ↔
      ∀ k : Fin T, ∀ i : M, P.lower i ≤ typeCount u k i ∧ typeCount u k i ≤ P.upper i := .rfl

/-- Quadratic distance epigraph constraint (`eq:MIP_d`):
`w k i ≤ (u_k^{(i)})ᵀ A_m u_k^{(i)}` for all `k` and `i`. -/
def CurbZoningInstance.SatisfiesDistBound (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) : Prop :=
  ∀ k : Fin T, ∀ i : M, w k i ≤ P.distQuadForm u k i
lemma CurbZoningInstance.satisfiesDistBound_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) :
    P.SatisfiesDistBound u w = ∀ k : Fin T, ∀ i : M, w k i ≤ P.distQuadForm u k i := by
  unfold SatisfiesDistBound; rfl
@[simp, grind =] lemma CurbZoningInstance.satisfiesDistBound_iff (P : CurbZoningInstance T N M)
    {u : Fin T → N → M → ℝ} {w : Fin T → M → ℝ} :
    P.SatisfiesDistBound u w ↔ ∀ k : Fin T, ∀ i : M, w k i ≤ P.distQuadForm u k i := .rfl

end CurbCountsAndDist

section ObjectiveAndConstraints
variable {T : ℕ} {N M : Type*} [Fintype N] [Fintype M]

/-- Total linear curb utility `∑_k ∑_j F_k(u_{k, c_j}, c_j)` across the horizon and all curbs. -/
def CurbZoningInstance.totalUtility (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) : ℝ :=
  ∑ k : Fin T, ∑ j : N, P.curbUtility u k j
lemma CurbZoningInstance.totalUtility_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.totalUtility u = ∑ k : Fin T, ∑ j : N, P.curbUtility u k j := by unfold totalUtility; rfl
@[simp, grind =] lemma CurbZoningInstance.totalUtility_apply (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.totalUtility u = ∑ k : Fin T, ∑ j : N, P.curbUtility u k j := by unfold totalUtility; rfl

/-- Total linear utility decomposes equivalently as a sum of per-curb trajectories. -/
theorem CurbZoningInstance.totalUtility_eq_sum_curb (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.totalUtility u = ∑ j : N, ∑ k : Fin T, P.curbUtility u k j :=
  Finset.sum_comm

/-- Half-`L¹` inter-temporal switching measure between consecutive steps `k` and `k + 1`
(`eq:change_cons`, `eq:MIP_b`): `∑_{j, i} (1 / 2) * |u_{k+1, j}^{(i)} - u_{k, j}^{(i)}|`. -/
noncomputable def stepChangeCount (u : Fin T → N → M → ℝ) (k : Fin (T - 1)) : ℝ :=
  ∑ j : N, ∑ i : M, ((1 : ℝ) / 2) *
    |u ⟨k.1 + 1, by omega⟩ j i - u ⟨k.1, by omega⟩ j i|
lemma stepChangeCount_def (u : Fin T → N → M → ℝ) (k : Fin (T - 1)) :
    stepChangeCount u k =
      ∑ j : N, ∑ i : M, ((1 : ℝ) / 2) *
        |u ⟨k.1 + 1, by omega⟩ j i - u ⟨k.1, by omega⟩ j i| := by unfold stepChangeCount; rfl
@[simp, grind =] lemma stepChangeCount_apply (u : Fin T → N → M → ℝ) (k : Fin (T - 1)) :
    stepChangeCount u k =
      ∑ j : N, ∑ i : M, ((1 : ℝ) / 2) *
        |u ⟨k.1 + 1, by omega⟩ j i - u ⟨k.1, by omega⟩ j i| := by unfold stepChangeCount; rfl

/-- **Exact half-`L¹` switching identity**: for any one-hot assignment `oneHotOfAssign a`, the
half-`L¹` inter-temporal switching expression (`eq:change_cons`) equals the exact integer number
of curb spaces whose zone changed between step `k` and `k + 1`. -/
theorem stepChangeCount_oneHotOfAssign_eq [DecidableEq M] (a : Fin T → N → M)
    (k : Fin (T - 1)) :
    stepChangeCount (oneHotOfAssign a) k = (switchCard a k : ℝ) := by
  classical
  let k0 : Fin T := ⟨k.1, by omega⟩
  let k1 : Fin T := ⟨k.1 + 1, by omega⟩
  have hcurb : ∀ j : N,
      (∑ i : M, ((1 : ℝ) / 2) * |oneHotOfAssign a k1 j i - oneHotOfAssign a k0 j i|) =
        if a k1 j ≠ a k0 j then (1 : ℝ) else 0 := fun j ↦ by
    by_cases h : a k1 j = a k0 j
    · simp [oneHotOfAssign_apply, h]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      have hpair : ∑ i : M, ((1 : ℝ) / 2) * |oneHotOfAssign a k1 j i - oneHotOfAssign a k0 j i| =
          ∑ i ∈ ({a k1 j, a k0 j} : Finset M),
            ((1 : ℝ) / 2) * |oneHotOfAssign a k1 j i - oneHotOfAssign a k0 j i| := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [oneHotOfAssign_apply, hi.1, hi.2]
      rw [hpair, Finset.sum_pair h]
      have hne' : a k0 j ≠ a k1 j := Ne.symm h
      simp only [oneHotOfAssign_apply, ↓reduceIte, h, hne']
      norm_num
  calc stepChangeCount (oneHotOfAssign a) k
      = ∑ j : N, if a k1 j ≠ a k0 j then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ hcurb j
    _ = ∑ j ∈ Finset.univ.filter (fun j : N ↦ a k1 j ≠ a k0 j), (1 : ℝ) := by
          rw [Finset.sum_filter]
    _ = (switchCard a k : ℝ) := by simp [switchCard_def, k0, k1]

/-- Total allocation count across all zone types at time `k` equals `Fintype.card N` for any
one-hot allocation. -/
theorem sum_typeCount_eq_card {u : Fin T → N → M → ℝ} (hu : IsOneHot u) (k : Fin T) :
    ∑ i : M, typeCount u k i = (Fintype.card N : ℝ) := by
  calc ∑ i : M, typeCount u k i
      = ∑ j : N, ∑ i : M, u k j i := Finset.sum_comm
    _ = ∑ _j : N, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hu k j
    _ = (Fintype.card N : ℝ) := by simp

/-! ### 3. Full MIP constraints, objective, and exact epigraph reduction -/

/-- Inter-temporal curb change bound (`eq:MIP_b`): `stepChangeCount u k ≤ P.changeBound` for all
`k ∈ {0, ..., T - 2}`. -/
def CurbZoningInstance.SatisfiesChangeBound (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) : Prop :=
  ∀ k : Fin (T - 1), stepChangeCount u k ≤ P.changeBound
lemma CurbZoningInstance.satisfiesChangeBound_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.SatisfiesChangeBound u = ∀ k : Fin (T - 1), stepChangeCount u k ≤ P.changeBound := by
  unfold SatisfiesChangeBound; rfl
@[simp, grind =] lemma CurbZoningInstance.satisfiesChangeBound_iff (P : CurbZoningInstance T N M)
    {u : Fin T → N → M → ℝ} :
    P.SatisfiesChangeBound u ↔ ∀ k : Fin (T - 1), stepChangeCount u k ≤ P.changeBound := .rfl

/-- Necessary compatibility condition on `(P.lower, P.upper)` for any one-hot allocation to satisfy
the per-type count bounds when `0 < T`. -/
theorem CurbZoningInstance.sum_lower_le_card_le_sum_upper {P : CurbZoningInstance T N M}
    {u : Fin T → N → M → ℝ} (hT : 0 < T) (hoh : IsOneHot u)
    (hcnt : P.SatisfiesTypeCountBounds u) :
    (∑ i : M, P.lower i) ≤ (Fintype.card N : ℝ) ∧ (Fintype.card N : ℝ) ≤ ∑ i : M, P.upper i := by
  let k0 : Fin T := ⟨0, hT⟩
  have hsum := sum_typeCount_eq_card hoh k0
  refine ⟨?_, ?_⟩
  · rw [← hsum]; exact Finset.sum_le_sum fun i _ ↦ (hcnt k0 i).1
  · rw [← hsum]; exact Finset.sum_le_sum fun i _ ↦ (hcnt k0 i).2

/-- Full MIP objective (`eq:MIP_a`):
`∑_k ∑_j F_k(u_{k, c_j}, c_j) + ρ ∑_k ∑_i w_k^{(i)}`. -/
def CurbZoningInstance.mipObj (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) : ℝ :=
  P.totalUtility u + P.regWeight * ∑ k : Fin T, ∑ i : M, w k i
lemma CurbZoningInstance.mipObj_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) :
    P.mipObj u w = P.totalUtility u + P.regWeight * ∑ k : Fin T, ∑ i : M, w k i := by
  unfold mipObj; rfl
@[simp, grind =] lemma CurbZoningInstance.mipObj_apply (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) :
    P.mipObj u w = P.totalUtility u + P.regWeight * ∑ k : Fin T, ∑ i : M, w k i := by
  unfold mipObj; rfl

/-- Reduced pure-binary objective obtained by eliminating `w_k^{(i)} = P.distQuadForm u k i`. -/
def CurbZoningInstance.pureBinaryMIPObj (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) : ℝ :=
  P.mipObj u (P.distQuadForm u)
lemma CurbZoningInstance.pureBinaryMIPObj_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.pureBinaryMIPObj u = P.mipObj u (P.distQuadForm u) := by unfold pureBinaryMIPObj; rfl
@[simp, grind =] lemma CurbZoningInstance.pureBinaryMIPObj_apply (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.pureBinaryMIPObj u = P.mipObj u (P.distQuadForm u) := by unfold pureBinaryMIPObj; rfl

/-- Feasibility of a binary allocation `u` (without auxiliary variables `w`) for constraints
`(eq:MIP_b)`, `(eq:MIP_c)`, and `(eq:MIP_e)`. -/
def CurbZoningInstance.IsPureBinaryFeasible (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) : Prop :=
  IsBinaryOneHot u ∧ P.SatisfiesChangeBound u ∧ P.SatisfiesTypeCountBounds u
lemma CurbZoningInstance.isPureBinaryFeasible_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) :
    P.IsPureBinaryFeasible u =
      (IsBinaryOneHot u ∧ P.SatisfiesChangeBound u ∧ P.SatisfiesTypeCountBounds u) := by
  unfold IsPureBinaryFeasible; rfl
@[simp, grind =] lemma CurbZoningInstance.isPureBinaryFeasible_iff (P : CurbZoningInstance T N M)
    {u : Fin T → N → M → ℝ} :
    P.IsPureBinaryFeasible u ↔
      IsBinaryOneHot u ∧ P.SatisfiesChangeBound u ∧ P.SatisfiesTypeCountBounds u := .rfl

/-- Full MIP feasibility of `(u, w)` for `(eq:MIP_opt)` (`eq:MIP_b`–`eq:MIP_e` and binarity). -/
def CurbZoningInstance.IsMIPFeasible (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) : Prop :=
  P.IsPureBinaryFeasible u ∧ P.SatisfiesDistBound u w
lemma CurbZoningInstance.isMIPFeasible_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) :
    P.IsMIPFeasible u w = (P.IsPureBinaryFeasible u ∧ P.SatisfiesDistBound u w) := by
  unfold IsMIPFeasible; rfl
@[simp, grind =] lemma CurbZoningInstance.isMIPFeasible_iff (P : CurbZoningInstance T N M)
    {u : Fin T → N → M → ℝ} {w : Fin T → M → ℝ} :
    P.IsMIPFeasible u w ↔ P.IsPureBinaryFeasible u ∧ P.SatisfiesDistBound u w := .rfl

/-- Global optimality of `(u, w)` for the MIP `(eq:MIP_opt)`. -/
def CurbZoningInstance.IsMIPOptimal (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) : Prop :=
  P.IsMIPFeasible u w ∧ ∀ u' w', P.IsMIPFeasible u' w' → P.mipObj u' w' ≤ P.mipObj u w
lemma CurbZoningInstance.isMIPOptimal_def (P : CurbZoningInstance T N M)
    (u : Fin T → N → M → ℝ) (w : Fin T → M → ℝ) :
    P.IsMIPOptimal u w =
      (P.IsMIPFeasible u w ∧ ∀ u' w', P.IsMIPFeasible u' w' → P.mipObj u' w' ≤ P.mipObj u w) := by
  unfold IsMIPOptimal; rfl
@[simp, grind =] lemma CurbZoningInstance.isMIPOptimal_iff (P : CurbZoningInstance T N M)
    {u : Fin T → N → M → ℝ} {w : Fin T → M → ℝ} :
    P.IsMIPOptimal u w ↔
      P.IsMIPFeasible u w ∧ ∀ u' w', P.IsMIPFeasible u' w' → P.mipObj u' w' ≤ P.mipObj u w := .rfl

/-- Epigraph dominance: when `0 ≤ P.regWeight`, every feasible `(u, w)` satisfies
`P.mipObj u w ≤ P.pureBinaryMIPObj u`, with equality attained at `w = P.distQuadForm u`. -/
theorem CurbZoningInstance.mipObj_le_pureBinaryMIPObj {P : CurbZoningInstance T N M}
    (hρ : 0 ≤ P.regWeight) {u : Fin T → N → M → ℝ} {w : Fin T → M → ℝ}
    (hw : P.SatisfiesDistBound u w) :
    P.mipObj u w ≤ P.pureBinaryMIPObj u := by
  simp only [pureBinaryMIPObj_def, mipObj_def]
  have hsum : ∑ k : Fin T, ∑ i : M, w k i ≤ ∑ k : Fin T, ∑ i : M, P.distQuadForm u k i :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hw k i
  exact add_le_add_right (mul_le_mul_of_nonneg_left hsum hρ) _

/-- Setting `w = P.distQuadForm u` always yields a MIP feasible pair whenever `u` is pure-binary
feasible. -/
theorem CurbZoningInstance.isMIPFeasible_distQuadForm {P : CurbZoningInstance T N M}
    {u : Fin T → N → M → ℝ} (hu : P.IsPureBinaryFeasible u) :
    P.IsMIPFeasible u (P.distQuadForm u) :=
  ⟨hu, fun _ _ ↦ le_rfl⟩

/-- **Existence of a global MIP optimum**: when `0 ≤ P.regWeight` and at least one pure-binary
feasible schedule exists, the finite-horizon MIP `(eq:MIP_opt)` attains a global maximum at some
feasible `(uStar, P.distQuadForm uStar)`. -/
theorem CurbZoningInstance.exists_isMIPOptimal_of_feasible
    {P : CurbZoningInstance T N M} (hρ : 0 ≤ P.regWeight)
    (hfeas : ∃ u, P.IsPureBinaryFeasible u) :
    ∃ uStar, P.IsMIPOptimal uStar (P.distQuadForm uStar) := by
  classical
  let A : Finset (Fin T → N → M) :=
    Finset.univ.filter fun a ↦ P.IsPureBinaryFeasible (oneHotOfAssign a)
  have hAne : A.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hfeas
    obtain ⟨a₀, ha₀, _⟩ := (isBinaryOneHot_iff_existsUnique_assign u₀).mp hu₀.1
    exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀ ▸ hu₀⟩⟩
  obtain ⟨aStar, haStarMem, haStarMax⟩ :=
    Finset.exists_max_image A (fun a ↦ P.pureBinaryMIPObj (oneHotOfAssign a)) hAne
  have haStarFeas : P.IsPureBinaryFeasible (oneHotOfAssign aStar) :=
    (Finset.mem_filter.mp haStarMem).2
  refine ⟨oneHotOfAssign aStar, P.isMIPFeasible_distQuadForm haStarFeas, fun u' w' h' ↦ ?_⟩
  obtain ⟨a', ha', _⟩ := (isBinaryOneHot_iff_existsUnique_assign u').mp h'.1.1
  have ha'Mem : a' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha' ▸ h'.1⟩
  calc P.mipObj u' w'
      ≤ P.pureBinaryMIPObj u' := P.mipObj_le_pureBinaryMIPObj hρ h'.2
    _ = P.pureBinaryMIPObj (oneHotOfAssign a') := by rw [ha']
    _ ≤ P.pureBinaryMIPObj (oneHotOfAssign aStar) := haStarMax a' ha'Mem

/-- A time-constant (stationary) assignment `fun _ j ↦ a₀ j` has zero inter-temporal changes
(`stepChangeCount = 0`). -/
theorem stepChangeCount_const [DecidableEq M] (a₀ : N → M) (k : Fin (T - 1)) :
    stepChangeCount (oneHotOfAssign (T := T) (fun _ j ↦ a₀ j)) k = 0 := by
  rw [stepChangeCount_oneHotOfAssign_eq]; simp [switchCard_def]

/-- Whenever `0 < T`, `0 ≤ P.changeBound`, and a single static assignment `a₀ : N → M` meets the
per-type count bounds, repeating `a₀` across the entire horizon gives a feasible MIP schedule. -/
theorem CurbZoningInstance.isMIPFeasible_const_of_typeCountBounds [DecidableEq M]
    {P : CurbZoningInstance T N M} {a₀ : N → M} (hT : 0 < T) (hb : 0 ≤ P.changeBound)
    (hcnt : ∀ i : M,
      P.lower i ≤ typeCount (oneHotOfAssign (T := T) (fun _ j ↦ a₀ j)) ⟨0, hT⟩ i ∧
      typeCount (oneHotOfAssign (T := T) (fun _ j ↦ a₀ j)) ⟨0, hT⟩ i ≤ P.upper i) :
    P.IsMIPFeasible (oneHotOfAssign (fun _ j ↦ a₀ j))
      (P.distQuadForm (oneHotOfAssign (fun _ j ↦ a₀ j))) := by
  refine P.isMIPFeasible_distQuadForm ⟨isBinaryOneHot_oneHotOfAssign _, fun k ↦ ?_, fun k i ↦ ?_⟩
  · rw [stepChangeCount_const]; exact hb
  · have heq : typeCount (oneHotOfAssign (T := T) (fun _ j ↦ a₀ j)) k i =
        typeCount (oneHotOfAssign (T := T) (fun _ j ↦ a₀ j)) ⟨0, hT⟩ i := by
      simp [oneHotOfAssign_apply]
    rw [heq]; exact hcnt i

end ObjectiveAndConstraints

/-! ### 4. Single-stage constraints, spatial separation, and additive stage-reward decomposition -/

section SingleStage
variable {T : ℕ} {N M : Type*} [Fintype N] [DecidableEq M]

/-- Single-step per-type count constraint (`eq:max_min_cons`, `eq:MIP_c`) for a single-stage zone
assignment `a : N → M`. -/
def CurbZoningInstance.SatisfiesStepTypeCount (P : CurbZoningInstance T N M) (a : N → M) : Prop :=
  ∀ i : M, P.lower i ≤ (∑ j : N, if i = a j then (1 : ℝ) else 0) ∧
    (∑ j : N, if i = a j then (1 : ℝ) else 0) ≤ P.upper i
lemma CurbZoningInstance.satisfiesStepTypeCount_def (P : CurbZoningInstance T N M) (a : N → M) :
    P.SatisfiesStepTypeCount a = ∀ i : M, P.lower i ≤ (∑ j : N, if i = a j then (1 : ℝ) else 0) ∧
      (∑ j : N, if i = a j then (1 : ℝ) else 0) ≤ P.upper i := by
  unfold SatisfiesStepTypeCount; rfl
@[simp, grind =] lemma CurbZoningInstance.satisfiesStepTypeCount_iff
    (P : CurbZoningInstance T N M) {a : N → M} :
    P.SatisfiesStepTypeCount a ↔ ∀ i : M, P.lower i ≤ (∑ j : N, if i = a j then (1 : ℝ) else 0) ∧
      (∑ j : N, if i = a j then (1 : ℝ) else 0) ≤ P.upper i := .rfl

/-- Single-step spatial quadratic form `(u_k^{(i)})ᵀ A_m u_k^{(i)}` (`eq:max_dist_cons`) for a
single-stage zone assignment `a : N → M` and zone type `i : M`. -/
def CurbZoningInstance.stepDistQuad (P : CurbZoningInstance T N M) (a : N → M) (i : M) : ℝ :=
  (fun j ↦ if i = a j then (1 : ℝ) else 0) ⬝ᵥ
    (P.distMat *ᵥ fun j ↦ if i = a j then (1 : ℝ) else 0)
lemma CurbZoningInstance.stepDistQuad_def (P : CurbZoningInstance T N M) (a : N → M) (i : M) :
    P.stepDistQuad a i = (fun j ↦ if i = a j then (1 : ℝ) else 0) ⬝ᵥ
      (P.distMat *ᵥ fun j ↦ if i = a j then (1 : ℝ) else 0) := by unfold stepDistQuad; rfl
@[simp, grind =] lemma CurbZoningInstance.stepDistQuad_apply (P : CurbZoningInstance T N M)
    (a : N → M) (i : M) :
    P.stepDistQuad a i = (fun j ↦ if i = a j then (1 : ℝ) else 0) ⬝ᵥ
      (P.distMat *ᵥ fun j ↦ if i = a j then (1 : ℝ) else 0) := by unfold stepDistQuad; rfl

variable [Fintype M]

/-- Single-stage regularized MIP reward at step `k : ℕ` for stage assignment `a : N → M`: equals
`∑_j H_{k, j}^{(a_j)} + ρ ∑_i (u_k^{(i)})ᵀ A_m u_k^{(i)}` for `k < T` and `0` beyond `T`. -/
def CurbZoningInstance.stageMIPReward (P : CurbZoningInstance T N M) (k : ℕ) (a : N → M) : ℝ :=
  if hk : k < T then
    (∑ j : N, P.val ⟨k, hk⟩ j (a j)) + P.regWeight * ∑ i : M, P.stepDistQuad a i
  else 0
lemma CurbZoningInstance.stageMIPReward_def (P : CurbZoningInstance T N M)
    (k : ℕ) (a : N → M) :
    P.stageMIPReward k a = if hk : k < T then
      (∑ j : N, P.val ⟨k, hk⟩ j (a j)) + P.regWeight * ∑ i : M, P.stepDistQuad a i else 0 := by
  unfold stageMIPReward; rfl

/-- Exact additive stage decomposition of the pure-binary MIP objective on a one-hot schedule. -/
theorem CurbZoningInstance.pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward
    (P : CurbZoningInstance T N M) (a : Fin T → N → M) :
    P.pureBinaryMIPObj (oneHotOfAssign a) = ∑ k : Fin T, P.stageMIPReward k.1 (a k) := by
  simp only [pureBinaryMIPObj_apply, mipObj_apply, totalUtility_apply, stageMIPReward_def,
    Fin.is_lt, ↓reduceDIte, curbUtility_oneHotOfAssign, distQuadForm_apply, stepDistQuad_apply,
    oneHotOfAssign_apply, Finset.sum_add_distrib, ← Finset.mul_sum]

end SingleStage

end Papers.arxiv_2207_10232

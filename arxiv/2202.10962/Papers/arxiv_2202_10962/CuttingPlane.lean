module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Thorsten Koch, Felipe Serrano,
   Michael Winkler, "Adaptive Cut Selection in Mixed-Integer Linear Programming",
   arXiv:2202.10962v3, https://arxiv.org/abs/2202.10962. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10962.LPOptimality
public import Papers.arxiv_2202_10962.Region

import Mathlib.Tactic.Linter.Lint

/-!
# Multi-Round Single-Cut Pure Cutting-Plane Process and Equation (38)

Formalization of the multi-round single-cut pure cutting-plane process, round-level cut selection
under `simpleCutScore`, Lemma A.5, Equation (38) (`cutsAdded`), exact finite-round solvability
to mixed-integer optimality, infinite-round limit fractionality, and stagewise strict separation
of LP optima for Mark Turner, Thorsten Koch, Felipe Serrano, and Michael Winkler, *Adaptive Cut
Selection in Mixed-Integer Linear Programming* (`main.tex`, `arXiv:2202.10962v3`).

## Main declarations

- **Multi-cut MILP augmentation & candidate pools**: `addCuts`, `addCuts_lpFeasibleSet`,
  `addCuts_intFeasibleSet_of_validFor`, `roundObjParalCandidate`, `roundCandidateCuts`,
  `allCandidateCuts`, `infinite_allCandidateCuts`, `allCandidateCuts_validFor`.
- **Single-cut round selector & Lemma A.5**: `selectRoundCut`, `selectRoundCut_maximizes_score`,
  `selectRoundCut_eq_goodCut_iff`, `selectRoundCut_eq_goodCut_of_mem_lambdaInterval`,
  `selectRoundCut_eq_intSupCut_of_lambdaUb_lt`,
  `selectRoundCut_eq_roundObjParalCandidate_of_lt_lambdaLb`,
  `selectRoundCut_eq_objParalCut_of_lt_lambdaLb`.
- **Pure cutting-plane process & Equation (38)**: `lastWasIntSup`, `cuttingPlaneCutsUpTo`,
  `cuttingPlaneRoundMIP`, `cuttingPlaneRoundCandidates`, `SolvesToIntOptimalityAtRound`,
  `SolvesToIntOptimality`, `cutsAdded`, `solvesToIntOptimalityAtRound_imp_isIntOptimal`,
  `not_solvesToIntOptimalityAtRound_zero`, `cutsAdded_eq_goodCut_singleton`,
  `cuttingPlane_intSupCut_trajectory`, `cuttingPlane_objParalCut_trajectory`,
  `cutsAdded_eq_range_intSupCut`, `cutsAdded_eq_range_objParalCut`,
  `solvesToIntOptimality_iff_mem_lambdaInterval`, `persistentFracPoint_mem_iInter_cuttingPlane`,
  `all_three_candidates_separate_lpOptima`, `cuttingPlaneRoundCandidates_validFor_and_separates`.

## Source correspondence

- `main.tex` (`arXiv:2202.10962v3`):
  - Pure cutting-plane simulation & candidate cuts (`lines 721–741`, Equations (19)–(21)):
    `roundObjParalCandidate`, `roundCandidateCuts`, `allCandidateCuts`, `infinite_allCandidateCuts`,
    `allCandidateCuts_validFor`, `selectRoundCut`.
  - Lemma A.3 & Lemma A.4 (`lines 762–785`, Equation (27)):
    `all_three_candidates_separate_lpOptima`, `cuttingPlaneRoundCandidates_validFor_and_separates`.
  - Lemma A.5 (`lines 799–813`, Equations (34)–(35)): `selectRoundCut_eq_goodCut_iff`.
  - Equation (38) (`lines 956–963`): `cutsAdded_eq_goodCut_singleton`,
    `cutsAdded_eq_range_intSupCut`, `cutsAdded_eq_range_objParalCut`,
    `solvesToIntOptimality_iff_mem_lambdaInterval`.
-/

public section

namespace Papers.arxiv_2202_10962

open Optimization

section CuttingPlaneProcess

/-- Appending a list of linear cuts `cuts : List (LinearCut n)` to a `MixedIntegerLP m n` as
additional constraint rows indexed by `Fin cuts.length`. -/
@[nolint defsWithUnderscore]
def addCuts {m n : Type*} (P : MixedIntegerLP m n) (cuts : List (LinearCut n)) :
    MixedIntegerLP (m ⊕ Fin cuts.length) n where
  obj := P.obj
  A := Matrix.of (Sum.elim P.A fun j ↦ (cuts.get j).coeff)
  b := Sum.elim P.b fun j ↦ (cuts.get j).rhs
  lower := P.lower
  upper := P.upper
  intVars := P.intVars

lemma addCuts_def {m n : Type*} (P : MixedIntegerLP m n) (cuts : List (LinearCut n)) :
    addCuts P cuts =
      { obj := P.obj, A := Matrix.of (Sum.elim P.A fun j ↦ (cuts.get j).coeff),
        b := Sum.elim P.b fun j ↦ (cuts.get j).rhs, lower := P.lower, upper := P.upper,
        intVars := P.intVars } := by rfl

@[simp, grind =] lemma addCuts_obj {m n : Type*} (P : MixedIntegerLP m n)
    (cuts : List (LinearCut n)) : (addCuts P cuts).obj = P.obj := by rfl
@[simp, grind =] lemma addCuts_lower {m n : Type*} (P : MixedIntegerLP m n)
    (cuts : List (LinearCut n)) : (addCuts P cuts).lower = P.lower := by rfl
@[simp, grind =] lemma addCuts_upper {m n : Type*} (P : MixedIntegerLP m n)
    (cuts : List (LinearCut n)) : (addCuts P cuts).upper = P.upper := by rfl
@[simp, grind =] lemma addCuts_intVars {m n : Type*} (P : MixedIntegerLP m n)
    (cuts : List (LinearCut n)) : (addCuts P cuts).intVars = P.intVars := by rfl

/-- The LP feasible set of `addCuts P cuts` is the intersection of `P.lpFeasibleSet` with the
half-spaces of all cuts in `cuts`. -/
theorem addCuts_lpFeasibleSet {m n : Type*} [Fintype n] (P : MixedIntegerLP m n)
    (cuts : List (LinearCut n)) :
    (addCuts P cuts).lpFeasibleSet =
      {x ∈ P.lpFeasibleSet | ∀ c ∈ cuts, x ∈ c.halfspace} := by
  ext x
  simp only [MixedIntegerLP.mem_lpFeasibleSet_iff, addCuts_def, Pi.le_def, Sum.forall,
    Matrix.mulVec, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, LinearCut.mem_halfspace_iff,
    List.mem_iff_get]
  exact ⟨fun ⟨⟨hA, hcuts⟩, hbnd⟩ ↦ ⟨⟨hA, hbnd⟩, fun c ⟨j, hj⟩ ↦ hj ▸ hcuts j⟩,
    fun ⟨⟨hA, hbnd⟩, hcuts⟩ ↦ ⟨⟨hA, fun j ↦ hcuts _ ⟨j, rfl⟩⟩, hbnd⟩⟩

/-- Adding cuts that are valid for `P.intFeasibleSet` preserves `intFeasibleSet`. -/
theorem addCuts_intFeasibleSet_of_validFor {m n : Type*} [Fintype n] (P : MixedIntegerLP m n)
    (cuts : List (LinearCut n)) (hvalid : ∀ c ∈ cuts, c.ValidFor P.intFeasibleSet) :
    (addCuts P cuts).intFeasibleSet = P.intFeasibleSet := by
  ext x
  rw [MixedIntegerLP.mem_intFeasibleSet_iff, MixedIntegerLP.mem_intFeasibleSet_iff,
    addCuts_intVars, addCuts_lpFeasibleSet, Set.mem_sep_iff]
  refine ⟨fun ⟨⟨hx, _⟩, hint⟩ ↦ ⟨hx, hint⟩, fun ⟨hx, hint⟩ ↦ ⟨⟨hx, fun c hc ↦ ?_⟩, hint⟩⟩
  exact LinearCut.mem_halfspace_iff.mpr (LinearCut.validFor_iff.mp (hvalid c hc) x
    (MixedIntegerLP.mem_intFeasibleSet_iff.mpr ⟨hx, hint⟩))

@[simp] lemma addCuts_nil_lpFeasibleSet {m n : Type*} [Fintype n] (P : MixedIntegerLP m n) :
    (addCuts P []).lpFeasibleSet = P.lpFeasibleSet := by
  rw [addCuts_lpFeasibleSet]; ext x; simp

@[simp] lemma addCuts_singleton_lpFeasibleSet {m n : Type*} [Fintype n] (P : MixedIntegerLP m n)
    (cut : LinearCut n) :
    (addCuts P [cut]).lpFeasibleSet = (P.addCut cut).lpFeasibleSet := by
  rw [addCuts_lpFeasibleSet, MixedIntegerLP.addCut_lpFeasibleSet]; ext x; simp

private lemma addCuts_isLPOptimal_congr {m₁ m₂ n : Type*} [Fintype n]
    {P₁ : MixedIntegerLP m₁ n} {P₂ : MixedIntegerLP m₂ n}
    (hobj : P₁.obj = P₂.obj) (hfe : P₁.lpFeasibleSet = P₂.lpFeasibleSet) (x : n → ℝ) :
    P₁.IsLPOptimal x ↔ P₂.IsLPOptimal x := by
  simp only [MixedIntegerLP.isLPOptimal_iff, hobj, hfe]

/-- The objective-parallelism candidate cut presented at round `n`: at round `0` or after a
non-`intSupCut` round (`afterIntSup = false`), `objParalCut (eps n)` is presented; at round
`m + 1` immediately following an `intSupCut (eps m)` round (`afterIntSup = true`),
`deepObjParalCut (eps m)` is presented instead (Lemma A.3, Equation (27)). -/
@[nolint defsWithUnderscore]
noncomputable def roundObjParalCandidate (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    LinearCut (Fin 3) :=
  match n, afterIntSup with
  | m + 1, true => deepObjParalCut (eps m)
  | _, _ => objParalCut (eps n)

@[simp] lemma roundObjParalCandidate_zero (eps : ℕ → ℝ) (afterIntSup : Bool) :
    roundObjParalCandidate eps 0 afterIntSup = objParalCut (eps 0) := by
  cases afterIntSup <;> rfl

@[simp] lemma roundObjParalCandidate_succ_true (eps : ℕ → ℝ) (m : ℕ) :
    roundObjParalCandidate eps (m + 1) true = deepObjParalCut (eps m) := by rfl

@[simp] lemma roundObjParalCandidate_false (eps : ℕ → ℝ) (n : ℕ) :
    roundObjParalCandidate eps n false = objParalCut (eps n) := by
  cases n <;> rfl

@[simp, grind =] lemma roundObjParalCandidate_coeff (eps : ℕ → ℝ) (n : ℕ)
    (afterIntSup : Bool) :
    (roundObjParalCandidate eps n afterIntSup).coeff = ![-1, 10, 0] := by
  match n, afterIntSup with
  | m + 1, true =>
    rw [roundObjParalCandidate_succ_true]; ext i; fin_cases i <;> simp
  | 0, _ =>
    rw [roundObjParalCandidate_zero]; ext i; fin_cases i <;> simp
  | m + 1, false =>
    rw [roundObjParalCandidate_false]; ext i; fin_cases i <;> simp

lemma simpleCutScore_roundObjParalCandidate_eq (lam a d : ℝ) (eps : ℕ → ℝ) (n : ℕ)
    (afterIntSup : Bool) :
    simpleCutScore mipIntVars lam (roundObjParalCandidate eps n afterIntSup) (mipObj a d) =
      simpleCutScore mipIntVars lam (objParalCut 0) (mipObj a d) := by
  match n, afterIntSup with
  | m + 1, true =>
    rw [roundObjParalCandidate_succ_true, deepObjParalCut_def, simpleCutScore_objParalCut_eq]
  | 0, _ => rw [roundObjParalCandidate_zero, simpleCutScore_objParalCut_eq]
  | m + 1, false => rw [roundObjParalCandidate_false, simpleCutScore_objParalCut_eq]

/-- The three candidate cuts `{GC, ISC^{ε_n}, OPC_cand}` presented at cutting-plane round `n`,
where `OPC_cand = roundObjParalCandidate eps n afterIntSup` replaces `objParalCut (eps (m + 1))`
with `deepObjParalCut (eps m)` when `n = m + 1` and `afterIntSup = true`. -/
@[nolint defsWithUnderscore]
noncomputable def roundCandidateCuts (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    Set (LinearCut (Fin 3)) :=
  {goodCut, intSupCut (eps n), roundObjParalCandidate eps n afterIntSup}

lemma roundCandidateCuts_def (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    roundCandidateCuts eps n afterIntSup =
      {goodCut, intSupCut (eps n), roundObjParalCandidate eps n afterIntSup} := by rfl

@[simp, grind =] lemma mem_roundCandidateCuts_iff (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool)
    (c : LinearCut (Fin 3)) :
    c ∈ roundCandidateCuts eps n afterIntSup ↔
      c = goodCut ∨ c = intSupCut (eps n) ∨ c = roundObjParalCandidate eps n afterIntSup := by
  simp [roundCandidateCuts]

/-- The infinite family-wide candidate cut pool
`{goodCut} ∪ {intSupCut (eps n) | n} ∪ {objParalCut (eps n) | n} ∪ {deepObjParalCut (eps n) | n}`.
-/
@[nolint defsWithUnderscore]
noncomputable def allCandidateCuts (eps : ℕ → ℝ) : Set (LinearCut (Fin 3)) :=
  {goodCut} ∪ Set.range (fun n ↦ intSupCut (eps n)) ∪
    Set.range (fun n ↦ objParalCut (eps n)) ∪ Set.range (fun n ↦ deepObjParalCut (eps n))

lemma allCandidateCuts_def (eps : ℕ → ℝ) :
    allCandidateCuts eps =
      {goodCut} ∪ Set.range (fun n ↦ intSupCut (eps n)) ∪
        Set.range (fun n ↦ objParalCut (eps n)) ∪
        Set.range (fun n ↦ deepObjParalCut (eps n)) := by rfl

/-- Every round candidate set is a subset of `allCandidateCuts eps`. -/
theorem roundCandidateCuts_subset_allCandidateCuts (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    roundCandidateCuts eps n afterIntSup ⊆ allCandidateCuts eps := by
  rintro c (rfl | rfl | rfl)
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))
  · match n, afterIntSup with
    | m + 1, true => exact Or.inr ⟨m, rfl⟩
    | 0, _ => exact Or.inl (Or.inr ⟨0, rfl⟩)
    | m + 1, false => exact Or.inl (Or.inr ⟨m + 1, rfl⟩)

/-- For any admissible shift sequence `eps`, `allCandidateCuts eps` is infinite. -/
theorem infinite_allCandidateCuts {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) :
    (allCandidateCuts eps).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n ↦ intSupCut (eps n)) (fun m n h ↦ ?_)
    fun n ↦ Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))
  have hrhs := congrArg LinearCut.rhs h
  simp only [intSupCut_rhs] at hrhs
  exact heps.strictMono.injective (by linarith)

/-- Every cut in `allCandidateCuts eps` is valid for `(mipInstance a d).intFeasibleSet` across all
parameters `(a, d) : ℝ × ℝ`. -/
theorem allCandidateCuts_validFor {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) (a d : ℝ)
    {c : LinearCut (Fin 3)} (hc : c ∈ allCandidateCuts eps) :
    c.ValidFor (mipInstance a d).intFeasibleSet := by
  rcases hc with ((rfl | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩
  · exact goodCut_validFor_intFeasibleSet a d
  · exact intSupCut_validFor_intFeasibleSet a d
      (by linarith [eps_lt_one_tenth_of_isValidEpsSeq heps n])
  · exact objParalCut_validFor_intFeasibleSet a d
      (by linarith [eps_lt_one_tenth_of_isValidEpsSeq heps n])
  · exact deepObjParalCut_validFor_intFeasibleSet a d
      (eps_lt_one_tenth_of_isValidEpsSeq heps n)

/-- Single-cut round selector choosing the highest-scoring cut in
`roundCandidateCuts eps n afterIntSup` under `simpleCutScore mipIntVars lam · (mipObj a d)`,
breaking ties in favor of `goodCut` (and `intSupCut (eps n)` over
`roundObjParalCandidate eps n afterIntSup`). -/
@[nolint defsWithUnderscore]
noncomputable def selectRoundCut (a d lam : ℝ) (eps : ℕ → ℝ) (n : ℕ)
    (afterIntSup : Bool) : LinearCut (Fin 3) :=
  let sGC := simpleCutScore mipIntVars lam goodCut (mipObj a d)
  let sISC := simpleCutScore mipIntVars lam (intSupCut (eps n)) (mipObj a d)
  let opc := roundObjParalCandidate eps n afterIntSup
  let sOPC := simpleCutScore mipIntVars lam opc (mipObj a d)
  if sISC ≤ sGC ∧ sOPC ≤ sGC then goodCut
  else if sOPC ≤ sISC then intSupCut (eps n)
  else opc

lemma selectRoundCut_def (a d lam : ℝ) (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    selectRoundCut a d lam eps n afterIntSup =
      let sGC := simpleCutScore mipIntVars lam goodCut (mipObj a d)
      let sISC := simpleCutScore mipIntVars lam (intSupCut (eps n)) (mipObj a d)
      let opc := roundObjParalCandidate eps n afterIntSup
      let sOPC := simpleCutScore mipIntVars lam opc (mipObj a d)
      if sISC ≤ sGC ∧ sOPC ≤ sGC then goodCut
      else if sOPC ≤ sISC then intSupCut (eps n)
      else opc := by rfl

/-- `selectRoundCut` always chooses one of the three cuts in `roundCandidateCuts eps n afterIntSup`.
-/
theorem selectRoundCut_mem_roundCandidateCuts (a d lam : ℝ) (eps : ℕ → ℝ) (n : ℕ)
    (afterIntSup : Bool) :
    selectRoundCut a d lam eps n afterIntSup ∈ roundCandidateCuts eps n afterIntSup := by
  rw [selectRoundCut_def]; dsimp only
  split_ifs <;> simp

/-- `selectRoundCut` always chooses a cut from `allCandidateCuts eps`. -/
theorem selectRoundCut_mem_allCandidateCuts (a d lam : ℝ) (eps : ℕ → ℝ) (n : ℕ)
    (afterIntSup : Bool) :
    selectRoundCut a d lam eps n afterIntSup ∈ allCandidateCuts eps :=
  roundCandidateCuts_subset_allCandidateCuts eps n afterIntSup
    (selectRoundCut_mem_roundCandidateCuts a d lam eps n afterIntSup)

/-- `selectRoundCut a d lam eps n afterIntSup` achieves the maximum `simpleCutScore` among all
cuts in `roundCandidateCuts eps n afterIntSup`. -/
theorem selectRoundCut_maximizes_score (a d lam : ℝ) (eps : ℕ → ℝ) (n : ℕ)
    (afterIntSup : Bool) {c : LinearCut (Fin 3)}
    (hc : c ∈ roundCandidateCuts eps n afterIntSup) :
    simpleCutScore mipIntVars lam c (mipObj a d) ≤
      simpleCutScore mipIntVars lam (selectRoundCut a d lam eps n afterIntSup) (mipObj a d) := by
  rw [selectRoundCut_def]; dsimp only
  rw [mem_roundCandidateCuts_iff] at hc
  split_ifs with h1 h2
  · rcases hc with rfl | rfl | rfl <;> [exact le_rfl; exact h1.1; exact h1.2]
  · have hGC : simpleCutScore mipIntVars lam goodCut (mipObj a d) <
        simpleCutScore mipIntVars lam (intSupCut (eps n)) (mipObj a d) := by
      by_contra hle; exact h1 ⟨le_of_not_gt hle, le_trans h2 (le_of_not_gt hle)⟩
    rcases hc with rfl | rfl | rfl <;> [exact hGC.le; exact le_rfl; exact h2]
  · have h2' := lt_of_not_ge h2
    have hGC : simpleCutScore mipIntVars lam goodCut (mipObj a d) <
        simpleCutScore mipIntVars lam (roundObjParalCandidate eps n afterIntSup) (mipObj a d) := by
      by_contra hle; exact h1 ⟨le_trans h2'.le (le_of_not_gt hle), le_of_not_gt hle⟩
    rcases hc with rfl | rfl | rfl <;> [exact hGC.le; exact h2'.le; exact le_rfl]

private lemma goodCut_ne_intSupCut (ε : ℝ) : goodCut ≠ intSupCut ε := fun h ↦ by
  have h1 := congrFun (congrArg LinearCut.coeff h) 1; norm_num at h1

private lemma goodCut_ne_roundObjParalCandidate (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    goodCut ≠ roundObjParalCandidate eps n afterIntSup := fun h ↦ by
  have h2 := congrFun (congrArg LinearCut.coeff h) 2
  rw [roundObjParalCandidate_coeff] at h2
  norm_num at h2

/-- For `lam ∈ [0, 1]`, `selectRoundCut` selects `goodCut` at round `n` if and only if
`lam ∈ goodCutLambdaSet a d`. -/
theorem selectRoundCut_eq_goodCut_iff {a d lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    selectRoundCut a d lam eps n afterIntSup = goodCut ↔ lam ∈ goodCutLambdaSet a d := by
  rw [selectRoundCut_def, mem_goodCutLambdaSet_iff_scores a d lam (eps n) 0]
  dsimp only
  rw [simpleCutScore_roundObjParalCandidate_eq]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ ⟨hlam, h1⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h.symm (goodCut_ne_intSupCut (eps n)), fun ⟨_, h⟩ ↦ absurd h h1⟩
  · exact ⟨fun h ↦ absurd h.symm (goodCut_ne_roundObjParalCandidate eps n afterIntSup),
      fun ⟨_, h⟩ ↦ absurd h h1⟩

/-- On `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `lam ∈ lambdaInterval a d` selects `goodCut`. -/
theorem selectRoundCut_eq_goodCut_of_mem_lambdaInterval {a d lam : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d)
    (hlam : lam ∈ lambdaInterval a d) (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    selectRoundCut a d lam eps n afterIntSup = goodCut := by
  have hg := goodCutLambdaSet_eq_Icc hd ha₀ ha₁
  have hmem : lam ∈ goodCutLambdaSet a d := by rwa [hg, ← lambdaInterval_def]
  exact (selectRoundCut_eq_goodCut_iff (mem_goodCutLambdaSet_iff a d lam |>.mp hmem).1
    eps n afterIntSup).mpr hmem

/-- On `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `lambdaUb a d < lam` selects `intSupCut (eps n)`. -/
theorem selectRoundCut_eq_intSupCut_of_lambdaUb_lt {a d lam : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d)
    (hlam : lambdaUb a d < lam) (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    selectRoundCut a d lam eps n afterIntSup = intSupCut (eps n) := by
  obtain ⟨h1, h2⟩ := intSupCut_strict_best_of_lambdaUb_lt hd ha₀ ha₁ hlam (eps n) 0
  rw [selectRoundCut_def]; dsimp only
  rw [simpleCutScore_roundObjParalCandidate_eq]
  split_ifs with ha hb
  · exact absurd h1 (not_lt_of_ge ha.1)
  · rfl
  · exact absurd h2.le hb

/-- On `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `lam < lambdaLb a d` selects
`roundObjParalCandidate eps n afterIntSup`. -/
theorem selectRoundCut_eq_roundObjParalCandidate_of_lt_lambdaLb {a d lam : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d)
    (hlam : lam < lambdaLb a d) (eps : ℕ → ℝ) (n : ℕ) (afterIntSup : Bool) :
    selectRoundCut a d lam eps n afterIntSup = roundObjParalCandidate eps n afterIntSup := by
  obtain ⟨h1, h2⟩ := objParalCut_strict_best_of_lt_lambdaLb hd ha₀ ha₁ hlam (eps n) 0
  rw [selectRoundCut_def]; dsimp only
  rw [simpleCutScore_roundObjParalCandidate_eq]
  split_ifs with ha hb
  · exact absurd h1 (not_lt_of_ge ha.2)
  · exact absurd h2 (not_lt_of_ge hb)
  · rfl

/-- On `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`, `lam < lambdaLb a d` with `afterIntSup = false`
selects `objParalCut (eps n)`. -/
theorem selectRoundCut_eq_objParalCut_of_lt_lambdaLb {a d lam : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d)
    (hlam : lam < lambdaLb a d) (eps : ℕ → ℝ) (n : ℕ) :
    selectRoundCut a d lam eps n false = objParalCut (eps n) := by
  simpa using selectRoundCut_eq_roundObjParalCandidate_of_lt_lambdaLb hd ha₀ ha₁ hlam eps n false

/-- Whether the most recently added cut in `cuts` has the `intSupCut` normal vector `(-1, 0, 1)`.
-/
@[nolint defsWithUnderscore]
noncomputable def lastWasIntSup (cuts : List (LinearCut (Fin 3))) : Bool := by
  classical
  exact match cuts.getLast? with
    | some c => decide (c.coeff = (intSupCut 0).coeff)
    | none => false

@[simp] lemma lastWasIntSup_nil : lastWasIntSup [] = false := by rfl

lemma lastWasIntSup_append_intSupCut (cuts : List (LinearCut (Fin 3))) (ε : ℝ) :
    lastWasIntSup (cuts ++ [intSupCut ε]) = true := by
  classical
  unfold lastWasIntSup
  rw [List.getLast?_concat]
  exact decide_eq_true (by ext i; fin_cases i <;> simp)

lemma lastWasIntSup_append_objParalCut (cuts : List (LinearCut (Fin 3))) (ε : ℝ) :
    lastWasIntSup (cuts ++ [objParalCut ε]) = false := by
  classical
  unfold lastWasIntSup
  rw [List.getLast?_concat]
  refine decide_eq_false fun h ↦ ?_
  have h1 := congrFun h 1
  norm_num at h1

/-- List of cuts added up to round `N` in the single-cut pure cutting-plane process: at each round,
if the current LP relaxation already admits a mixed-integer feasible LP optimum the process
terminates; otherwise `selectRoundCut a d lam eps N (lastWasIntSup cuts)` is appended. -/
@[nolint defsWithUnderscore]
noncomputable def cuttingPlaneCutsUpTo (a d lam : ℝ) (eps : ℕ → ℝ) :
    ℕ → List (LinearCut (Fin 3))
  | 0 => []
  | N + 1 => by
      classical
      let cuts := cuttingPlaneCutsUpTo a d lam eps N
      let P := addCuts (mipInstance a d) cuts
      exact if ∃ x ∈ mixedIntPoints P.intVars, P.IsLPOptimal x then cuts
        else cuts ++ [selectRoundCut a d lam eps N (lastWasIntSup cuts)]

@[simp] lemma cuttingPlaneCutsUpTo_zero (a d lam : ℝ) (eps : ℕ → ℝ) :
    cuttingPlaneCutsUpTo a d lam eps 0 = [] := by rfl

/-- The augmented MILP formulation at round `N` of the pure cutting-plane process. -/
@[nolint defsWithUnderscore]
noncomputable def cuttingPlaneRoundMIP (a d lam : ℝ) (eps : ℕ → ℝ) (N : ℕ) :
    MixedIntegerLP (Fin 4 ⊕ Fin (cuttingPlaneCutsUpTo a d lam eps N).length) (Fin 3) :=
  addCuts (mipInstance a d) (cuttingPlaneCutsUpTo a d lam eps N)

lemma cuttingPlaneRoundMIP_def (a d lam : ℝ) (eps : ℕ → ℝ) (N : ℕ) :
    cuttingPlaneRoundMIP a d lam eps N =
      addCuts (mipInstance a d) (cuttingPlaneCutsUpTo a d lam eps N) := by rfl

/-- The three candidate cuts presented at round `N` of the pure cutting-plane process. -/
@[nolint defsWithUnderscore]
noncomputable def cuttingPlaneRoundCandidates (a d lam : ℝ) (eps : ℕ → ℝ) (N : ℕ) :
    Set (LinearCut (Fin 3)) :=
  roundCandidateCuts eps N (lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps N))

lemma cuttingPlaneRoundCandidates_def (a d lam : ℝ) (eps : ℕ → ℝ) (N : ℕ) :
    cuttingPlaneRoundCandidates a d lam eps N =
      roundCandidateCuts eps N (lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps N)) := by rfl

/-- The pure cutting-plane process solves `mipInstance a d` to integer optimality at round `N`
when `cuttingPlaneRoundMIP a d lam eps N` has an LP-optimal solution lying in `mixedIntPoints`. -/
@[nolint defsWithUnderscore]
def SolvesToIntOptimalityAtRound (a d lam : ℝ) (eps : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ x ∈ mixedIntPoints (cuttingPlaneRoundMIP a d lam eps N).intVars,
    (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x

lemma solvesToIntOptimalityAtRound_def (a d lam : ℝ) (eps : ℕ → ℝ) (N : ℕ) :
    SolvesToIntOptimalityAtRound a d lam eps N =
      (∃ x ∈ mixedIntPoints (cuttingPlaneRoundMIP a d lam eps N).intVars,
        (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x) := by rfl

/-- Finite-round termination of the pure cutting-plane process to mixed-integer optimality. -/
@[nolint defsWithUnderscore]
def SolvesToIntOptimality (a d lam : ℝ) (eps : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, SolvesToIntOptimalityAtRound a d lam eps N

lemma solvesToIntOptimality_def (a d lam : ℝ) (eps : ℕ → ℝ) :
    SolvesToIntOptimality a d lam eps = ∃ N : ℕ, SolvesToIntOptimalityAtRound a d lam eps N := by
  rfl

/-- Set `S` of all cuts added over the course of the pure cutting-plane process. -/
@[nolint defsWithUnderscore]
def cutsAdded (a d lam : ℝ) (eps : ℕ → ℝ) : Set (LinearCut (Fin 3)) :=
  {c | ∃ N : ℕ, c ∈ cuttingPlaneCutsUpTo a d lam eps N}

lemma cutsAdded_def (a d lam : ℝ) (eps : ℕ → ℝ) :
    cutsAdded a d lam eps = {c | ∃ N : ℕ, c ∈ cuttingPlaneCutsUpTo a d lam eps N} := by rfl

lemma cuttingPlaneCutsUpTo_succ_of_solves {a d lam : ℝ} {eps : ℕ → ℝ} {N : ℕ}
    (h : SolvesToIntOptimalityAtRound a d lam eps N) :
    cuttingPlaneCutsUpTo a d lam eps (N + 1) = cuttingPlaneCutsUpTo a d lam eps N := by
  classical
  change (if SolvesToIntOptimalityAtRound a d lam eps N then _ else _) = _
  simp [h]

lemma cuttingPlaneCutsUpTo_succ_of_not_solves {a d lam : ℝ} {eps : ℕ → ℝ} {N : ℕ}
    (h : ¬ SolvesToIntOptimalityAtRound a d lam eps N) :
    cuttingPlaneCutsUpTo a d lam eps (N + 1) =
      cuttingPlaneCutsUpTo a d lam eps N ++
        [selectRoundCut a d lam eps N (lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps N))] := by
  classical
  change (if SolvesToIntOptimalityAtRound a d lam eps N then _ else _) = _
  simp [h]

/-- Every cut added up to round `N` belongs to `allCandidateCuts eps`. -/
theorem cuttingPlaneCutsUpTo_subset_allCandidateCuts (a d lam : ℝ) (eps : ℕ → ℝ) (N : ℕ) :
    ∀ c ∈ cuttingPlaneCutsUpTo a d lam eps N, c ∈ allCandidateCuts eps := by
  induction N with
  | zero => intro c hc; simp at hc
  | succ N ih =>
    by_cases h : SolvesToIntOptimalityAtRound a d lam eps N
    · rw [cuttingPlaneCutsUpTo_succ_of_solves h]; exact ih
    · rw [cuttingPlaneCutsUpTo_succ_of_not_solves h]
      intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact ih c hc1
      · rw [List.mem_singleton] at hc2; subst hc2
        exact selectRoundCut_mem_allCandidateCuts a d lam eps N _

/-- Every cut in `cutsAdded a d lam eps` belongs to `allCandidateCuts eps`. -/
theorem cutsAdded_subset_allCandidateCuts (a d lam : ℝ) (eps : ℕ → ℝ) :
    cutsAdded a d lam eps ⊆ allCandidateCuts eps := fun c ⟨N, hN⟩ ↦
  cuttingPlaneCutsUpTo_subset_allCandidateCuts a d lam eps N c hN

/-- Any mixed-integer feasible LP-optimal solution found at round `N` under an admissible sequence
`eps` is genuinely integer optimal for the original MILP `mipInstance a d`. -/
theorem solvesToIntOptimalityAtRound_imp_isIntOptimal {a d lam : ℝ} {eps : ℕ → ℝ}
    (heps : IsValidEpsSeq eps) {N : ℕ} (h : SolvesToIntOptimalityAtRound a d lam eps N) :
    ∃ x, (mipInstance a d).IsIntOptimal x := by
  obtain ⟨x, hxint, hxlp⟩ := h
  have hint_opt := MixedIntegerLP.isIntOptimal_of_isLPOptimal_of_mem hxlp hxint
  have hvalid : ∀ c ∈ cuttingPlaneCutsUpTo a d lam eps N,
      c.ValidFor (mipInstance a d).intFeasibleSet := fun c hc ↦
    allCandidateCuts_validFor heps a d
      (cuttingPlaneCutsUpTo_subset_allCandidateCuts a d lam eps N c hc)
  have hfe := addCuts_intFeasibleSet_of_validFor (mipInstance a d)
    (cuttingPlaneCutsUpTo a d lam eps N) hvalid
  refine ⟨x, ?_⟩
  rw [MixedIntegerLP.isIntOptimal_iff] at hint_opt ⊢
  rw [cuttingPlaneRoundMIP_def, hfe, addCuts_obj] at hint_opt
  exact hint_opt

private lemma vFrac_not_mem_mixedIntPoints : vFrac ∉ mixedIntPoints mipIntVars := by
  rw [mem_mixedIntPoints_iff]; push Not
  refine ⟨0, by simp, fun z hz ↦ ?_⟩
  have h2 : (2 * z : ℤ) = (-1 : ℤ) := by
    exact_mod_cast (by rw [vFrac_zero] at hz; push_cast; linarith : ((2 * z : ℤ) : ℝ) = -1)
  omega

private lemma roundZero_isLPOptimal_eq_vFrac {a d lam : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (eps : ℕ → ℝ) {x : Fin 3 → ℝ}
    (hx : (cuttingPlaneRoundMIP a d lam eps 0).IsLPOptimal x) : x = vFrac := by
  have hx' : (mipInstance a d).IsLPOptimal x :=
    (addCuts_isLPOptimal_congr (addCuts_obj _ _) (addCuts_nil_lpFeasibleSet _) x).mp hx
  obtain ⟨hx_fe, hx_min⟩ := MixedIntegerLP.isLPOptimal_iff.mp hx'
  obtain ⟨hvFrac, huniq⟩ := isLPOptimal_vFrac_of_le_six ha hd
  obtain ⟨hv_fe, _⟩ := MixedIntegerLP.isLPOptimal_iff.mp hvFrac
  by_contra hne
  have hlt := huniq x hx_fe hne
  have hle := hx_min vFrac hv_fe
  rw [mipInstance_obj] at hle; linarith

/-- For `a ∈ [0, 6]` and `d ∈ [0, 1]`, Round `0` never solves `mipInstance a d` to integer
optimality (its unique LP optimum is `vFrac`). -/
theorem not_solvesToIntOptimalityAtRound_zero {a d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) (eps : ℕ → ℝ) :
    ¬ SolvesToIntOptimalityAtRound a d lam eps 0 := by
  rintro ⟨x, hxint, hxlp⟩
  rw [cuttingPlaneRoundMIP_def, addCuts_intVars, mipInstance_intVars] at hxint
  rw [roundZero_isLPOptimal_eq_vFrac ha hd eps hxlp] at hxint
  exact vFrac_not_mem_mixedIntPoints hxint

private lemma goodCut_roundOne_solves {a d lam : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) {eps : ℕ → ℝ}
    (hsel0 : selectRoundCut a d lam eps 0 false = goodCut) :
    cuttingPlaneCutsUpTo a d lam eps 1 = [goodCut] ∧
      ∀ k : ℕ, SolvesToIntOptimalityAtRound a d lam eps (k + 1) ∧
        cuttingPlaneCutsUpTo a d lam eps (k + 1) = [goodCut] := by
  have h0 := not_solvesToIntOptimalityAtRound_zero ha hd lam eps
  have hcuts1 : cuttingPlaneCutsUpTo a d lam eps 1 = [goodCut] := by
    rw [cuttingPlaneCutsUpTo_succ_of_not_solves h0, cuttingPlaneCutsUpTo_zero, lastWasIntSup_nil,
      List.nil_append, hsel0]
  have hsol1 : SolvesToIntOptimalityAtRound a d lam eps 1 := by
    obtain ⟨hlp, _, _⟩ := isLPOptimal_v110_addCut_goodCut_of_le_six ha hd
    refine ⟨v110, ?_, ?_⟩
    · rw [cuttingPlaneRoundMIP_def, addCuts_intVars, mipInstance_intVars, mem_mixedIntPoints_iff]
      intro i hi; rw [mem_mipIntVars_iff] at hi
      rcases hi with rfl | rfl <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
    · refine (addCuts_isLPOptimal_congr ?_ ?_ v110).mpr hlp
      · rw [cuttingPlaneRoundMIP_def, addCuts_obj, MixedIntegerLP.addCut_obj]
      · rw [cuttingPlaneRoundMIP_def, hcuts1, addCuts_singleton_lpFeasibleSet]
  refine ⟨hcuts1, fun k ↦ ?_⟩
  induction k with
  | zero => exact ⟨hsol1, hcuts1⟩
  | succ k ih =>
    have hcuts_next : cuttingPlaneCutsUpTo a d lam eps (k + 2) = [goodCut] := by
      rw [cuttingPlaneCutsUpTo_succ_of_solves ih.1, ih.2]
    refine ⟨?_, hcuts_next⟩
    obtain ⟨x, hxint, hxlp⟩ := hsol1
    refine ⟨x, ?_, (addCuts_isLPOptimal_congr ?_ ?_ x).mpr hxlp⟩
    · simpa [cuttingPlaneRoundMIP_def] using hxint
    · simp [cuttingPlaneRoundMIP_def]
    · rw [cuttingPlaneRoundMIP_def, cuttingPlaneRoundMIP_def, hcuts_next, hcuts1]

/-- For `d ∈ [0, 1]`, `0 ≤ a ≤ maxA d`, and `lam ∈ lambdaInterval a d`, the pure cutting-plane
process terminates at Round `1` with `v110` optimal and `cutsAdded = {goodCut}`. -/
theorem cutsAdded_eq_goodCut_singleton {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d) (hlam : lam ∈ lambdaInterval a d) (eps : ℕ → ℝ) :
    SolvesToIntOptimalityAtRound a d lam eps 1 ∧
      SolvesToIntOptimality a d lam eps ∧
      cutsAdded a d lam eps = {goodCut} := by
  have ha6 : a ∈ Set.Icc (0 : ℝ) 6 := ⟨ha₀, le_trans ha₁ (maxA_lt_six hd).le⟩
  have hsel0 := selectRoundCut_eq_goodCut_of_mem_lambdaInterval hd ha₀ ha₁ hlam eps 0 false
  obtain ⟨hcuts1, hstep⟩ := goodCut_roundOne_solves ha6 hd hsel0
  have hsol1 := (hstep 0).1
  refine ⟨hsol1, ⟨1, hsol1⟩, ?_⟩
  ext c; rw [cutsAdded_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun hc ↦ ⟨1, by rw [hcuts1, hc]; simp⟩⟩
  cases N with
  | zero => simp at hN
  | succ k => rw [(hstep k).2, List.mem_singleton] at hN; exact hN

private lemma roundZero_candidates_validFor_and_separates {a d lam : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) :
    ∀ c ∈ cuttingPlaneRoundCandidates a d lam eps 0,
      c.ValidFor (mipInstance a d).intFeasibleSet ∧
        ∀ x, (cuttingPlaneRoundMIP a d lam eps 0).IsLPOptimal x → c.Separates x := by
  have hlast0 : lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps 0) = false := by simp
  rw [cuttingPlaneRoundCandidates_def, hlast0]
  intro c hc
  rw [mem_roundCandidateCuts_iff, roundObjParalCandidate_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨goodCut_validFor_intFeasibleSet a d, fun x hx ↦ by
      rw [roundZero_isLPOptimal_eq_vFrac ha hd eps hx]; exact goodCut_separates_vFrac⟩
  · exact ⟨intSupCut_validFor_intFeasibleSet a d
        (by linarith [eps_lt_one_tenth_of_isValidEpsSeq heps 0]),
      fun x hx ↦ by
        rw [roundZero_isLPOptimal_eq_vFrac ha hd eps hx]
        exact intSupCut_separates_vFrac (heps.pos 0)⟩
  · exact ⟨objParalCut_validFor_intFeasibleSet a d
        (by linarith [eps_lt_one_tenth_of_isValidEpsSeq heps 0]),
      fun x hx ↦ by
        rw [roundZero_isLPOptimal_eq_vFrac ha hd eps hx]
        exact objParalCut_separates_vFrac (heps.pos 0)⟩

/-- Stagewise strict separation of LP optima: after `intSupCut (eps n)`, all three candidate cuts
`{goodCut, intSupCut (eps (n + 1)), deepObjParalCut (eps n)}` are valid for `intFeasibleSet` and
strictly separate every LP optimum; after `objParalCut (eps n)`, all three candidate cuts
`{goodCut, intSupCut (eps (n + 1)), objParalCut (eps (n + 1))}` are valid for `intFeasibleSet` and
strictly separate all LP optima. -/
theorem all_three_candidates_separate_lpOptima {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) (n : ℕ) :
    (∀ c ∈ ({goodCut, intSupCut (eps (n + 1)), deepObjParalCut (eps n)} :
        Set (LinearCut (Fin 3))),
      c.ValidFor (mipInstance a d).intFeasibleSet ∧
        ∀ x, ((mipInstance a d).addCut (intSupCut (eps n))).IsLPOptimal x → c.Separates x) ∧
    (∀ c ∈ ({goodCut, intSupCut (eps (n + 1)), objParalCut (eps (n + 1))} :
        Set (LinearCut (Fin 3))),
      c.ValidFor (mipInstance a d).intFeasibleSet ∧
        ∀ x, ((mipInstance a d).addCut (objParalCut (eps n))).IsLPOptimal x → c.Separates x) := by
  have hε0 := heps.pos n
  have hε1 := eps_lt_one_tenth_of_isValidEpsSeq heps n
  have hε_succ1 := eps_lt_one_tenth_of_isValidEpsSeq heps (n + 1)
  have hmono := heps.strictMono (Nat.lt_succ_self n)
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rcases hc with rfl | rfl | rfl
    · exact ⟨goodCut_validFor_intFeasibleSet a d, fun x hx ↦
        goodCut_separates_intSupCut_newFacet hε1
          (isLPOptimal_addCut_intSupCut_mem_newFacet ha hd hε0 hε1 hx)⟩
    · exact ⟨intSupCut_validFor_intFeasibleSet a d (by linarith), fun x hx ↦
        intSupCut_separates_intSupCut_newFacet hmono
          (isLPOptimal_addCut_intSupCut_mem_newFacet ha hd hε0 hε1 hx)⟩
    · exact ⟨deepObjParalCut_validFor_intFeasibleSet a d hε1, fun x hx ↦
        deepObjParalCut_separates_intSupCut_newFacet hε0
          (isLPOptimal_addCut_intSupCut_mem_newFacet ha hd hε0 hε1 hx)⟩
  · rcases hc with rfl | rfl | rfl
    · exact ⟨goodCut_validFor_intFeasibleSet a d, fun x hx ↦
        goodCut_separates_objParalCut_newFacet hε1
          (isLPOptimal_addCut_objParalCut_mem_newFacet ha hd hε0 hε1 hx)⟩
    · exact ⟨intSupCut_validFor_intFeasibleSet a d (by linarith), fun x hx ↦
        intSupCut_succ_separates_objParalCut_newFacet heps n
          (isLPOptimal_addCut_objParalCut_mem_newFacet ha hd hε0 hε1 hx)⟩
    · exact ⟨objParalCut_validFor_intFeasibleSet a d (by linarith), fun x hx ↦
        objParalCut_separates_objParalCut_newFacet hmono
          (isLPOptimal_addCut_objParalCut_mem_newFacet ha hd hε0 hε1 hx)⟩

/-- Trajectory when `selectRoundCut` chooses `intSupCut (eps n)` at every round `n`: no round solves
to integer optimality, every round's LP optima are strictly separated by `intSupCut (eps N)`, and
every round's three candidate cuts (with `deepObjParalCut (eps m)` at round `m + 1`) are valid and
strictly separate every current LP optimum. -/
theorem cuttingPlane_intSupCut_trajectory {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 6) {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps)
    (hsel : ∀ n afterIntSup, selectRoundCut a d lam eps n afterIntSup = intSupCut (eps n)) :
    ∀ N : ℕ,
      cuttingPlaneCutsUpTo a d lam eps N = (List.range N).map (fun k ↦ intSupCut (eps k)) ∧
        ¬ SolvesToIntOptimalityAtRound a d lam eps N ∧
        (∀ x, (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x →
          (intSupCut (eps N)).Separates x) ∧
        (∀ c ∈ cuttingPlaneRoundCandidates a d lam eps N,
          c.ValidFor (mipInstance a d).intFeasibleSet ∧
            ∀ x, (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x → c.Separates x) := by
  intro N; induction N with
  | zero =>
    refine ⟨rfl, not_solvesToIntOptimalityAtRound_zero ha hd lam eps, fun x hx ↦ ?_,
      roundZero_candidates_validFor_and_separates ha hd heps⟩
    rw [roundZero_isLPOptimal_eq_vFrac ha hd eps hx]
    exact intSupCut_separates_vFrac (heps.pos 0)
  | succ m ih =>
    have hcuts : cuttingPlaneCutsUpTo a d lam eps (m + 1) =
        (List.range (m + 1)).map (fun k ↦ intSupCut (eps k)) := by
      rw [cuttingPlaneCutsUpTo_succ_of_not_solves ih.2.1, ih.1, hsel m _, List.range_succ,
        List.map_append, List.map_singleton]
    have hlast : lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps (m + 1)) = true := by
      rw [hcuts, List.range_succ, List.map_append, List.map_singleton]
      exact lastWasIntSup_append_intSupCut _ _
    have hfe : (cuttingPlaneRoundMIP a d lam eps (m + 1)).lpFeasibleSet =
        ((mipInstance a d).addCut (intSupCut (eps m))).lpFeasibleSet := by
      rw [cuttingPlaneRoundMIP_def, hcuts, addCuts_lpFeasibleSet,
        MixedIntegerLP.addCut_lpFeasibleSet]
      ext x; simp only [Set.mem_sep_iff, List.mem_map, List.mem_range, Set.mem_inter_iff]
      refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, hall _ ⟨m, Nat.lt_succ_self m, rfl⟩⟩,
        fun ⟨hx, hm⟩ ↦ ⟨hx, fun c ⟨k, hk, hc⟩ ↦ ?_⟩⟩
      subst hc
      exact intSupCut_halfspace_antitone (heps.strictMono.monotone (Nat.lt_succ_iff.mp hk)) hm
    have hε0 := heps.pos m
    have hε1 := eps_lt_one_tenth_of_isValidEpsSeq heps m
    have hnot : ¬ SolvesToIntOptimalityAtRound a d lam eps (m + 1) := by
      rintro ⟨x, hxint, hxlp⟩
      rw [cuttingPlaneRoundMIP_def, addCuts_intVars, mipInstance_intVars] at hxint
      have hxlp' : ((mipInstance a d).addCut (intSupCut (eps m))).IsLPOptimal x :=
        (addCuts_isLPOptimal_congr (by simp [cuttingPlaneRoundMIP_def]) hfe x).mp hxlp
      have hxmem : x ∈ ((mipInstance a d).addCut (intSupCut (eps m))).intFeasibleSet :=
        MixedIntegerLP.mem_intFeasibleSet_iff.mpr
          ⟨(MixedIntegerLP.isLPOptimal_iff.mp hxlp').1, by simpa using hxint⟩
      exact not_isLPOptimal_addCut_intSupCut_of_mem_intFeasibleSet ha.1 hd.1 hε0 hε1 hxmem hxlp'
    refine ⟨hcuts, hnot, fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · have hx' : ((mipInstance a d).addCut (intSupCut (eps m))).IsLPOptimal x :=
        (addCuts_isLPOptimal_congr (by simp [cuttingPlaneRoundMIP_def]) hfe x).mp hx
      exact intSupCut_separates_intSupCut_newFacet (heps.strictMono (Nat.lt_succ_self m))
        (isLPOptimal_addCut_intSupCut_mem_newFacet ha.1 hd.1 hε0 hε1 hx')
    · rw [cuttingPlaneRoundCandidates_def, hlast, roundCandidateCuts_def,
        roundObjParalCandidate_succ_true] at hc
      obtain ⟨hvalid, hsep⟩ := (all_three_candidates_separate_lpOptima ha.1 hd.1 heps m).1 c hc
      refine ⟨hvalid, fun x hx ↦ hsep x ?_⟩
      exact (addCuts_isLPOptimal_congr (by simp [cuttingPlaneRoundMIP_def]) hfe x).mp hx

/-- Trajectory when `selectRoundCut` chooses `objParalCut (eps n)` at every round `n` (starting
with `afterIntSup = false`): no round solves to integer optimality, every round's LP optima are
strictly separated by `objParalCut (eps N)`, and every round's three candidate cuts are valid and
strictly separate every current LP optimum. -/
theorem cuttingPlane_objParalCut_trajectory {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 6) {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps)
    (hsel : ∀ n, selectRoundCut a d lam eps n false = objParalCut (eps n)) :
    ∀ N : ℕ,
      cuttingPlaneCutsUpTo a d lam eps N = (List.range N).map (fun k ↦ objParalCut (eps k)) ∧
        ¬ SolvesToIntOptimalityAtRound a d lam eps N ∧
        (∀ x, (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x →
          (objParalCut (eps N)).Separates x) ∧
        (∀ c ∈ cuttingPlaneRoundCandidates a d lam eps N,
          c.ValidFor (mipInstance a d).intFeasibleSet ∧
            ∀ x, (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x → c.Separates x) ∧
        lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps N) = false := by
  intro N; induction N with
  | zero =>
    refine ⟨rfl, not_solvesToIntOptimalityAtRound_zero ha hd lam eps, fun x hx ↦ ?_,
      roundZero_candidates_validFor_and_separates ha hd heps, lastWasIntSup_nil⟩
    rw [roundZero_isLPOptimal_eq_vFrac ha hd eps hx]
    exact objParalCut_separates_vFrac (heps.pos 0)
  | succ m ih =>
    have hcuts : cuttingPlaneCutsUpTo a d lam eps (m + 1) =
        (List.range (m + 1)).map (fun k ↦ objParalCut (eps k)) := by
      rw [cuttingPlaneCutsUpTo_succ_of_not_solves ih.2.1, ih.2.2.2.2, ih.1, hsel m,
        List.range_succ, List.map_append, List.map_singleton]
    have hlast : lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps (m + 1)) = false := by
      rw [hcuts, List.range_succ, List.map_append, List.map_singleton]
      exact lastWasIntSup_append_objParalCut _ _
    have hfe : (cuttingPlaneRoundMIP a d lam eps (m + 1)).lpFeasibleSet =
        ((mipInstance a d).addCut (objParalCut (eps m))).lpFeasibleSet := by
      rw [cuttingPlaneRoundMIP_def, hcuts, addCuts_lpFeasibleSet,
        MixedIntegerLP.addCut_lpFeasibleSet]
      ext x; simp only [Set.mem_sep_iff, List.mem_map, List.mem_range, Set.mem_inter_iff]
      refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, hall _ ⟨m, Nat.lt_succ_self m, rfl⟩⟩,
        fun ⟨hx, hm⟩ ↦ ⟨hx, fun c ⟨k, hk, hc⟩ ↦ ?_⟩⟩
      subst hc
      exact objParalCut_halfspace_antitone (heps.strictMono.monotone (Nat.lt_succ_iff.mp hk)) hm
    have hε0 := heps.pos m
    have hε1 := eps_lt_one_tenth_of_isValidEpsSeq heps m
    have hnot : ¬ SolvesToIntOptimalityAtRound a d lam eps (m + 1) := by
      rintro ⟨x, hxint, hxlp⟩
      rw [cuttingPlaneRoundMIP_def, addCuts_intVars, mipInstance_intVars] at hxint
      have hxlp' : ((mipInstance a d).addCut (objParalCut (eps m))).IsLPOptimal x :=
        (addCuts_isLPOptimal_congr (by simp [cuttingPlaneRoundMIP_def]) hfe x).mp hxlp
      have hxmem : x ∈ ((mipInstance a d).addCut (objParalCut (eps m))).intFeasibleSet :=
        MixedIntegerLP.mem_intFeasibleSet_iff.mpr
          ⟨(MixedIntegerLP.isLPOptimal_iff.mp hxlp').1, by simpa using hxint⟩
      exact not_isLPOptimal_addCut_objParalCut_of_mem_intFeasibleSet ha.1 hd.1 hε0 hε1 hxmem hxlp'
    refine ⟨hcuts, hnot, fun x hx ↦ ?_, fun c hc ↦ ?_, hlast⟩
    · have hx' : ((mipInstance a d).addCut (objParalCut (eps m))).IsLPOptimal x :=
        (addCuts_isLPOptimal_congr (by simp [cuttingPlaneRoundMIP_def]) hfe x).mp hx
      exact objParalCut_separates_objParalCut_newFacet (heps.strictMono (Nat.lt_succ_self m))
        (isLPOptimal_addCut_objParalCut_mem_newFacet ha.1 hd.1 hε0 hε1 hx')
    · rw [cuttingPlaneRoundCandidates_def, hlast, roundCandidateCuts_def,
        roundObjParalCandidate_false] at hc
      obtain ⟨hvalid, hsep⟩ := (all_three_candidates_separate_lpOptima ha.1 hd.1 heps m).2 c hc
      refine ⟨hvalid, fun x hx ↦ hsep x ?_⟩
      exact (addCuts_isLPOptimal_congr (by simp [cuttingPlaneRoundMIP_def]) hfe x).mp hx

/-- Round-by-round validity and strict separation across the entire pure cutting-plane process:
for `a ∈ [0, 6]`, `d ∈ [0, 1]`, any `lam : ℝ`, and any admissible shift sequence `eps`, at every
unsolved round `N`, all three candidate cuts in `cuttingPlaneRoundCandidates a d lam eps N` are
valid for `(mipInstance a d).intFeasibleSet` and strictly separate every LP optimum of
`cuttingPlaneRoundMIP a d lam eps N`. -/
theorem cuttingPlaneRoundCandidates_validFor_and_separates {a d : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 6) (hd : d ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ)
    {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) (N : ℕ)
    (hnot : ¬ SolvesToIntOptimalityAtRound a d lam eps N) :
    ∀ c ∈ cuttingPlaneRoundCandidates a d lam eps N,
      c.ValidFor (mipInstance a d).intFeasibleSet ∧
        ∀ x, (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x → c.Separates x := by
  let sGC := simpleCutScore mipIntVars lam goodCut (mipObj a d)
  let sISC := simpleCutScore mipIntVars lam (intSupCut 0) (mipObj a d)
  let sOPC := simpleCutScore mipIntVars lam (objParalCut 0) (mipObj a d)
  have hisc : ∀ n, simpleCutScore mipIntVars lam (intSupCut (eps n)) (mipObj a d) = sISC :=
    fun n ↦ simpleCutScore_intSupCut_eq lam a d (eps n)
  have hopc : ∀ n afterIntSup,
      simpleCutScore mipIntVars lam (roundObjParalCandidate eps n afterIntSup) (mipObj a d) =
        sOPC := fun n afterIntSup ↦
    simpleCutScore_roundObjParalCandidate_eq lam a d eps n afterIntSup
  by_cases h1 : sISC ≤ sGC ∧ sOPC ≤ sGC
  · have hsel0 : selectRoundCut a d lam eps 0 false = goodCut := by
      rw [selectRoundCut_def]; dsimp only
      rw [hisc 0, hopc 0 false]
      dsimp only [sGC] at h1
      split_ifs
      rfl
    cases N with
    | zero => exact roundZero_candidates_validFor_and_separates ha hd heps
    | succ k => exact absurd ((goodCut_roundOne_solves ha hd hsel0).2 k).1 hnot
  · by_cases h2 : sOPC ≤ sISC
    · have hsel : ∀ n afterIntSup, selectRoundCut a d lam eps n afterIntSup = intSupCut (eps n) :=
        fun n afterIntSup ↦ by
          rw [selectRoundCut_def]; dsimp only
          rw [hisc n, hopc n afterIntSup]
          dsimp only [sGC] at h1
          split_ifs
          rfl
      exact (cuttingPlane_intSupCut_trajectory hd ha heps hsel N).2.2.2
    · have hsel : ∀ n, selectRoundCut a d lam eps n false = objParalCut (eps n) := fun n ↦ by
        rw [selectRoundCut_def]; dsimp only
        rw [hisc n, hopc n false, roundObjParalCandidate_false]
        dsimp only [sGC] at h1
        split_ifs
        rfl
      exact (cuttingPlane_objParalCut_trajectory hd ha heps hsel N).2.2.2.1

/-- When `d ∈ [0, 1]`, `0 ≤ a ≤ maxA d`, and `lambdaUb a d < lam`, the pure cutting-plane process
never solves to integer optimality, every round's selected cut strictly separates all current LP
optima, and `cutsAdded = {intSupCut (eps n) | n}`. -/
theorem cutsAdded_eq_range_intSupCut {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d) (hlam : lambdaUb a d < lam)
    {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) :
    ¬ SolvesToIntOptimality a d lam eps ∧
      cutsAdded a d lam eps = Set.range (fun n ↦ intSupCut (eps n)) ∧
      ∀ N x, (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x →
        (selectRoundCut a d lam eps N
          (lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps N))).Separates x := by
  have hsel : ∀ n afterIntSup, selectRoundCut a d lam eps n afterIntSup = intSupCut (eps n) :=
    fun n afterIntSup ↦ selectRoundCut_eq_intSupCut_of_lambdaUb_lt hd ha₀ ha₁ hlam eps n afterIntSup
  have htraj := cuttingPlane_intSupCut_trajectory hd ⟨ha₀, le_trans ha₁ (maxA_lt_six hd).le⟩
    heps hsel
  refine ⟨fun ⟨N, hN⟩ ↦ (htraj N).2.1 hN, ?_,
    fun N x hx ↦ by rw [hsel N _]; exact (htraj N).2.2.1 x hx⟩
  ext c; rw [cutsAdded_def, Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩⟩
  · rw [(htraj N).1, List.mem_map] at hN; obtain ⟨k, _, rfl⟩ := hN; exact ⟨k, rfl⟩
  · subst hn; rw [(htraj (n + 1)).1, List.mem_map]
    exact ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), rfl⟩

/-- When `d ∈ [0, 1]`, `0 ≤ a ≤ maxA d`, and `lam < lambdaLb a d`, the pure cutting-plane process
never solves to integer optimality, every round's selected cut strictly separates all current LP
optima, and `cutsAdded = {objParalCut (eps n) | n}`. -/
theorem cutsAdded_eq_range_objParalCut {a d lam : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d) (hlam : lam < lambdaLb a d)
    {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) :
    ¬ SolvesToIntOptimality a d lam eps ∧
      cutsAdded a d lam eps = Set.range (fun n ↦ objParalCut (eps n)) ∧
      ∀ N x, (cuttingPlaneRoundMIP a d lam eps N).IsLPOptimal x →
        (selectRoundCut a d lam eps N
          (lastWasIntSup (cuttingPlaneCutsUpTo a d lam eps N))).Separates x := by
  have hsel : ∀ n, selectRoundCut a d lam eps n false = objParalCut (eps n) :=
    selectRoundCut_eq_objParalCut_of_lt_lambdaLb hd ha₀ ha₁ hlam eps
  have htraj := cuttingPlane_objParalCut_trajectory hd ⟨ha₀, le_trans ha₁ (maxA_lt_six hd).le⟩
    heps hsel
  refine ⟨fun ⟨N, hN⟩ ↦ (htraj N).2.1 hN, ?_,
    fun N x hx ↦ by rw [(htraj N).2.2.2.2, hsel N]; exact (htraj N).2.2.1 x hx⟩
  ext c; rw [cutsAdded_def, Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩⟩
  · rw [(htraj N).1, List.mem_map] at hN; obtain ⟨k, _, rfl⟩ := hN; exact ⟨k, rfl⟩
  · subst hn; rw [(htraj (n + 1)).1, List.mem_map]
    exact ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), rfl⟩

/-- Exact solvability characterization on `d ∈ [0, 1]` and `0 ≤ a ≤ maxA d`: the pure cutting-plane
process solves `mipInstance a d` to integer optimality iff `lam ∈ lambdaInterval a d`. -/
theorem solvesToIntOptimality_iff_mem_lambdaInterval {a d lam : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d)
    {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) :
    SolvesToIntOptimality a d lam eps ↔ lam ∈ lambdaInterval a d := by
  refine ⟨fun hsol ↦ ?_, fun hlam ↦ (cutsAdded_eq_goodCut_singleton hd ha₀ ha₁ hlam eps).2.1⟩
  rw [mem_lambdaInterval_iff]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact (cutsAdded_eq_range_objParalCut hd ha₀ ha₁ (lt_of_not_ge hlt) heps).1 hsol
  · by_contra hgt
    exact (cutsAdded_eq_range_intSupCut hd ha₀ ha₁ (lt_of_not_ge hgt) heps).1 hsol

/-- Infinite-round limit non-optimality: whenever `d ∈ [0, 1]`, `0 ≤ a ≤ maxA d`, and
`lam ∉ lambdaInterval a d`, `persistentFracPoint` remains in the intersection of all rounds' LP
relaxations while strictly outperforming every mixed-integer feasible solution. -/
theorem persistentFracPoint_mem_iInter_cuttingPlane {a d lam : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ maxA d)
    (hlam : lam ∉ lambdaInterval a d) {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps) :
    persistentFracPoint ∈ ⋂ N : ℕ, (cuttingPlaneRoundMIP a d lam eps N).lpFeasibleSet ∧
      ∀ y ∈ (mipInstance a d).intFeasibleSet,
        mipObj a d ⬝ᵥ persistentFracPoint < mipObj a d ⬝ᵥ y := by
  refine ⟨Set.mem_iInter.mpr fun N ↦ ?_,
    fun y hy ↦ mipObj_persistentFracPoint_lt_intFeasible ha₀ hd.1 hy⟩
  rw [cuttingPlaneRoundMIP_def, addCuts_lpFeasibleSet, Set.mem_sep_iff]
  refine ⟨persistentFracPoint_mem_lpFeasibleSet a d, fun c hc ↦ ?_⟩
  have hmem : c ∈ cutsAdded a d lam eps := ⟨N, hc⟩
  have hcases : lam < lambdaLb a d ∨ lambdaUb a d < lam := by
    rw [mem_lambdaInterval_iff, not_and_or] at hlam
    rcases hlam with h1 | h2 <;> [exact Or.inl (lt_of_not_ge h1); exact Or.inr (lt_of_not_ge h2)]
  rcases hcases with hlt | hgt
  · rw [(cutsAdded_eq_range_objParalCut hd ha₀ ha₁ hlt heps).2.1] at hmem
    obtain ⟨n, rfl⟩ := hmem
    exact persistentFracPoint_mem_objParalCut_halfspace
      (by linarith [eps_lt_one_tenth_of_isValidEpsSeq heps n])
  · rw [(cutsAdded_eq_range_intSupCut hd ha₀ ha₁ hgt heps).2.1] at hmem
    obtain ⟨n, rfl⟩ := hmem
    exact persistentFracPoint_mem_intSupCut_halfspace
      (by linarith [eps_lt_one_tenth_of_isValidEpsSeq heps n])

end CuttingPlaneProcess

end Papers.arxiv_2202_10962

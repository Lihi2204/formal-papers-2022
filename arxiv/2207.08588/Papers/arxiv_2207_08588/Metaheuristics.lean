/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asil Koc, Tho Le-Ngoc, "Nature-Inspired
   Intelligent {\alpha}-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
   Multiple-Output Systems", arXiv:2207.08588 (v1), https://arxiv.org/abs/2207.08588. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08588.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nature-Inspired Metaheuristic Solvers for Digital Baseband Precoding

Formalization of Section IV.B.1–IV.B.5 and Algorithms 1–5 (`\label{alg_PSO}`–`\label{alg_FA}`)
of Asil Koc and Tho Le-Ngoc, *Nature-Inspired Intelligent $\alpha$-Fair Hybrid Precoding in
Multiuser Massive Multiple-Input Multiple-Output Systems* (`arXiv:2207.08588v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08588.unitBox`, `Papers.arxiv_2207_08588.clipVal`,
  `Papers.arxiv_2207_08588.clipVec`: `[0, 1]^d` feasible search hypercube and coordinatewise
  clipping operator (`L983`, footnote 2 `L1104`).
- `Papers.arxiv_2207_08588.psoInertia`, `Papers.arxiv_2207_08588.psoVelocityUpdate`,
  `Papers.arxiv_2207_08588.psoPositionUpdate`, `Papers.arxiv_2207_08588.psoGBestRun`:
  PSO-$\alpha$HP (`\eqref{eq_PSO_clipping}`–`\eqref{eq_PSO_pbest}`, Alg. 1) with position/velocity
  invariance and personal/global best objective monotonicity.
- `Papers.arxiv_2207_08588.gwoCoeff`, `Papers.arxiv_2207_08588.gwoWolfMove`,
  `Papers.arxiv_2207_08588.gwoTopThree`, `Papers.arxiv_2207_08588.gwoLeadersRun`,
  `Papers.arxiv_2207_08588.gwoBestRun`:
  GWO-$\alpha$HP (`\eqref{eq_GWO_move}`, Alg. 2) with `[0, 1]^d` invariance, current-iteration
  leader ranking, and cumulative best-wolf objective monotonicity.
- `Papers.arxiv_2207_08588.acoKernel`, `Papers.arxiv_2207_08588.acoProb`,
  `Papers.arxiv_2207_08588.acoAvgDist`, `Papers.arxiv_2207_08588.acoAntMove`:
  ACO-$\alpha$HP (`\eqref{eq_ACO_kernel}`–`\eqref{eq_ACO_move}`, Alg. 3) with probability simplex
  and monotonicity properties, small-$\kappa_2$ concentration at the best source, and
  large-$\kappa_2$ uniformization.
- `Papers.arxiv_2207_08588.csLevyStepScale`, `Papers.arxiv_2207_08588.csSigma`,
  `Papers.arxiv_2207_08588.csLevyMove`, `Papers.arxiv_2207_08588.csReplaceMove`,
  `Papers.arxiv_2207_08588.csSelectBest`, `Papers.arxiv_2207_08588.csPopulationRun`:
  CS-$\alpha$HP (`\eqref{eq_CS_move_1}`–`\eqref{eq_CS_move_2}`, Alg. 4) with Mantegna
  positivity and greedy population/best monotonicity.
- `Papers.arxiv_2207_08588.faSqDist`, `Papers.arxiv_2207_08588.faAttractiveness`,
  `Papers.arxiv_2207_08588.faMove`, `Papers.arxiv_2207_08588.faMoveClipped`,
  `Papers.arxiv_2207_08588.faBestRun`:
  FA-$\alpha$HP (`\eqref{eq_FA_move}`, Alg. 5) with attractiveness bounds, zero-noise unclipped
  `[0, 1]^d` convexity invariance, and best-agent monotonicity.

## Source correspondence

- `\eqref{eq_a_best}` & `L983`: `unitBox`, `clipVal`, `clipVec`, `bestOfTwo`, `bestSelect`.
- `\eqref{eq_PSO_clipping}`–`\eqref{eq_PSO_pbest}` & Alg. 1:
  `psoInertia`, `psoVelocityUpdate`, `psoPositionUpdate`, `psoPersonalBestUpdate`,
  `psoGlobalBestSelect`, `psoPosRun`, `psoVelRun`, `psoPBestRun`, `psoGBestRun`.
- `\eqref{eq_GWO_move}` & Alg. 2: `gwoCoeff`, `gwoWolfMove`,
  `gwoTopThree`, `gwoWolvesRun`, `gwoLeadersRun`, `gwoAlphaRun`, `gwoBestRun`.
- `\eqref{eq_ACO_kernel}`–`\eqref{eq_ACO_move}` & Alg. 3:
  `acoKernel`, `acoProb`, `tendsto_acoProb_zero_right_head`,
  `tendsto_acoProb_zero_right_tail`, `tendsto_acoProb_atTop`, `acoAvgDist`, `acoAntMove`,
  `acoBestRun`.
- `\eqref{eq_CS_move_1}`–`\eqref{eq_CS_move_2}` & Alg. 4:
  `csLevyStepScale`, `csSigma`, `csLevyMove`, `csReplaceMove`, `csSelectBest`,
  `csPopulationRun`, `csBestRun`.
- `\eqref{eq_FA_move}` & Alg. 5:
  `faSqDist`, `faAttractiveness`, `faMove`, `faMoveClipped`,
  `faMove_mem_unitBox_of_zero_noise`, `faBestRun`.

## Formalization Notes

None in Section IV.B.1–IV.B.5 or Algorithms 1–5.
-/

public section

namespace Papers.arxiv_2207_08588

open Filter Topology

/-! ### Clipping, unit hypercube, and deterministic selection primitives -/

section ClippingAndSelection

/-- Normalized search-agent hypercube `[0, 1]^d` (`C_6` in `\eqref{eq_obj_3_BB}`). -/
def unitBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `unitBox`. -/
theorem unitBox_def (d : ℕ) : unitBox d = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  rw [unitBox]

/-- Membership criterion for `unitBox`. -/
@[simp]
theorem mem_unitBox_iff {d : ℕ} {v : Fin d → ℝ} :
    v ∈ unitBox d ↔ ∀ k : Fin d, v k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitBox_def, Set.mem_univ_pi]

/-- Scalar clipping function `clip(x, [a, b]) = max(a, min(x, b))` (`L983`). -/
def clipVal (x a b : ℝ) : ℝ := max a (min x b)

/-- Definitional unfolding of `clipVal`. -/
theorem clipVal_def (x a b : ℝ) : clipVal x a b = max a (min x b) := by rw [clipVal]

/-- Clipping maps any `x` into `[a, b]` whenever `a ≤ b`. -/
theorem clipVal_mem_Icc (x : ℝ) {a b : ℝ} (hab : a ≤ b) : clipVal x a b ∈ Set.Icc a b := by
  rw [clipVal_def]; exact ⟨le_max_left a _, max_le hab (min_le_right x b)⟩

/-- Clipping leaves values already in `[a, b]` unchanged. -/
theorem clipVal_eq_self {x a b : ℝ} (hx : x ∈ Set.Icc a b) : clipVal x a b = x := by
  rw [clipVal_def, min_eq_left hx.2, max_eq_right hx.1]

/-- Coordinatewise clipping of a vector `v : Fin d → ℝ` to `[a, b]^d`. -/
def clipVec {d : ℕ} (v : Fin d → ℝ) (a b : ℝ) : Fin d → ℝ := fun k ↦ clipVal (v k) a b

/-- Definitional unfolding of `clipVec`. -/
theorem clipVec_def {d : ℕ} (v : Fin d → ℝ) (a b : ℝ) :
    clipVec v a b = fun k ↦ clipVal (v k) a b := by funext k; rw [clipVec]

/-- Coordinate evaluation of `clipVec`. -/
@[simp]
theorem clipVec_apply {d : ℕ} (v : Fin d → ℝ) (a b : ℝ) (k : Fin d) :
    clipVec v a b k = clipVal (v k) a b := by rw [clipVec_def]

/-- Coordinatewise clipping maps every coordinate into `[a, b]` whenever `a ≤ b`. -/
theorem clipVec_mem_Icc {d : ℕ} (v : Fin d → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∀ k : Fin d, clipVec v a b k ∈ Set.Icc a b := fun k ↦ by
  rw [clipVec_apply]; exact clipVal_mem_Icc (v k) hab

/-- Coordinatewise `[0, 1]` clipping maps any vector into `unitBox d`. -/
theorem clipVec_mem_unitBox {d : ℕ} (v : Fin d → ℝ) : clipVec v 0 1 ∈ unitBox d :=
  mem_unitBox_iff.mpr (clipVec_mem_Icc v zero_le_one)

/-- Coordinatewise `[0, 1]` clipping fixes vectors already in `unitBox d`. -/
theorem clipVec_eq_self_of_mem_unitBox {d : ℕ} {v : Fin d → ℝ} (hv : v ∈ unitBox d) :
    clipVec v 0 1 = v := by
  ext k; rw [clipVec_apply]; exact clipVal_eq_self (mem_unitBox_iff.mp hv k)

/-- Pairwise objective-maximizing selector. -/
def bestOfTwo {α β : Type*} [LinearOrder β] (obj : α → β) (x y : α) : α :=
  if obj x < obj y then y else x

/-- Definitional unfolding of `bestOfTwo`. -/
theorem bestOfTwo_def {α β : Type*} [LinearOrder β] (obj : α → β) (x y : α) :
    bestOfTwo obj x y = if obj x < obj y then y else x := by rw [bestOfTwo]

/-- `bestOfTwo` never decreases the objective of its first argument. -/
theorem le_obj_bestOfTwo_left {α β : Type*} [LinearOrder β] (obj : α → β) (x y : α) :
    obj x ≤ obj (bestOfTwo obj x y) := by
  rw [bestOfTwo_def]
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl

/-- `bestOfTwo` achieves at least the objective of its second argument. -/
theorem le_obj_bestOfTwo_right {α β : Type*} [LinearOrder β] (obj : α → β) (x y : α) :
    obj y ≤ obj (bestOfTwo obj x y) := by
  rw [bestOfTwo_def]
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp h

/-- `bestOfTwo` returns either `x` or `y`. -/
theorem bestOfTwo_eq_left_or_right {α β : Type*} [LinearOrder β] (obj : α → β) (x y : α) :
    bestOfTwo obj x y = x ∨ bestOfTwo obj x y = y := by
  rw [bestOfTwo_def]; split_ifs <;> simp

/-- Predicate preservation for `bestOfTwo`. -/
theorem bestOfTwo_prop {α β : Type*} [LinearOrder β] (obj : α → β) (P : α → Prop)
    {x y : α} (hx : P x) (hy : P y) : P (bestOfTwo obj x y) := by
  rcases bestOfTwo_eq_left_or_right obj x y with h | h <;> rwa [h]

/-- Deterministic finite-population maximizer starting from incumbent `init`. -/
def bestSelect {α β : Type*} [LinearOrder β] (obj : α → β) (init : α) :
    ∀ {n : ℕ}, (Fin n → α) → α
  | 0, _ => init
  | _ + 1, f => bestOfTwo obj (bestSelect obj init (Fin.init f)) (f (Fin.last _))

/-- Definitional unfolding of `bestSelect` at zero candidates. -/
theorem bestSelect_zero {α β : Type*} [LinearOrder β] (obj : α → β) (init : α)
    (f : Fin 0 → α) : bestSelect obj init f = init := by rw [bestSelect]

/-- Definitional recursion of `bestSelect` on `n + 1` candidates. -/
theorem bestSelect_succ {n : ℕ} {α β : Type*} [LinearOrder β] (obj : α → β) (init : α)
    (f : Fin (n + 1) → α) :
    bestSelect obj init f =
      bestOfTwo obj (bestSelect obj init (Fin.init f)) (f (Fin.last n)) := by rw [bestSelect]

/-- `bestSelect` achieves at least the objective of its incumbent `init`. -/
theorem le_obj_bestSelect_init {α β : Type*} [LinearOrder β] (obj : α → β) (init : α) :
    ∀ {n : ℕ} (f : Fin n → α), obj init ≤ obj (bestSelect obj init f)
  | 0, f => by rw [bestSelect_zero]
  | _ + 1, f => by
    rw [bestSelect_succ]
    exact le_trans (le_obj_bestSelect_init obj init (Fin.init f))
      (le_obj_bestOfTwo_left obj _ _)

/-- `bestSelect` achieves at least the objective of every candidate `f i`. -/
theorem le_obj_bestSelect {α β : Type*} [LinearOrder β] (obj : α → β) (init : α) :
    ∀ {n : ℕ} (f : Fin n → α) (i : Fin n), obj (f i) ≤ obj (bestSelect obj init f)
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    rw [bestSelect_succ]
    refine Fin.lastCases (le_obj_bestOfTwo_right obj _ _) (fun j ↦ ?_) i
    exact le_trans (le_obj_bestSelect obj init (Fin.init f) j) (le_obj_bestOfTwo_left obj _ _)

/-- Predicate preservation for `bestSelect`. -/
theorem bestSelect_prop {α β : Type*} [LinearOrder β] (obj : α → β) (P : α → Prop)
    (init : α) : ∀ {n : ℕ} (f : Fin n → α), P init → (∀ i, P (f i)) → P (bestSelect obj init f)
  | 0, f, hinit, _ => by rwa [bestSelect_zero]
  | _ + 1, f, hinit, hf => by
    rw [bestSelect_succ]
    exact bestOfTwo_prop obj P
      (bestSelect_prop obj P init (Fin.init f) hinit fun j ↦ hf j.castSucc) (hf (Fin.last _))

/-- Pointwise monotonicity of `bestSelect` with respect to objective values. -/
theorem bestSelect_mono {n : ℕ} {α β : Type*} [LinearOrder β] (obj : α → β)
    {init₁ init₂ : α} (hinit : obj init₁ ≤ obj init₂)
    {f g : Fin n → α} (hfg : ∀ i, obj (f i) ≤ obj (g i)) :
    obj (bestSelect obj init₁ f) ≤ obj (bestSelect obj init₂ g) := by
  induction n with
  | zero => rw [bestSelect_zero, bestSelect_zero]; exact hinit
  | succ m ih =>
    rw [bestSelect_succ, bestSelect_succ]
    rcases bestOfTwo_eq_left_or_right obj
        (bestSelect obj init₁ (Fin.init f)) (f (Fin.last m)) with hf | hf
    · rw [hf]; exact le_trans (ih fun j ↦ hfg j.castSucc) (le_obj_bestOfTwo_left obj _ _)
    · rw [hf]; exact le_trans (hfg (Fin.last m)) (le_obj_bestOfTwo_right obj _ _)

/-- Deterministic finite-population maximizer over a nonempty indexed family `Fin n → α`. -/
def bestSelectNonempty {n : ℕ} [NeZero n] {α β : Type*} [LinearOrder β] (obj : α → β)
    (f : Fin n → α) : α :=
  bestSelect obj (f 0) f

/-- Definitional unfolding of `bestSelectNonempty`. -/
theorem bestSelectNonempty_def {n : ℕ} [NeZero n] {α β : Type*} [LinearOrder β]
    (obj : α → β) (f : Fin n → α) :
    bestSelectNonempty obj f = bestSelect obj (f 0) f := by rw [bestSelectNonempty]

/-- `bestSelectNonempty` achieves at least the objective of every candidate `f i`. -/
theorem le_obj_bestSelectNonempty {n : ℕ} [NeZero n] {α β : Type*} [LinearOrder β]
    (obj : α → β) (f : Fin n → α) (i : Fin n) :
    obj (f i) ≤ obj (bestSelectNonempty obj f) := by
  rw [bestSelectNonempty_def]; exact le_obj_bestSelect obj (f 0) f i

/-- Predicate preservation for `bestSelectNonempty`. -/
theorem bestSelectNonempty_prop {n : ℕ} [NeZero n] {α β : Type*} [LinearOrder β]
    (obj : α → β) (P : α → Prop) (f : Fin n → α) (hf : ∀ i, P (f i)) :
    P (bestSelectNonempty obj f) := by
  rw [bestSelectNonempty_def]; exact bestSelect_prop obj P (f 0) f (hf 0) hf

/-- Pointwise monotonicity of `bestSelectNonempty` with respect to objective values. -/
theorem bestSelectNonempty_mono {n : ℕ} [NeZero n] {α β : Type*} [LinearOrder β]
    (obj : α → β) {f g : Fin n → α} (hfg : ∀ i, obj (f i) ≤ obj (g i)) :
    obj (bestSelectNonempty obj f) ≤ obj (bestSelectNonempty obj g) := by
  rw [bestSelectNonempty_def, bestSelectNonempty_def]; exact bestSelect_mono obj (hfg 0) hfg

private def insertDesc {α β : Type*} [LinearOrder β] (obj : α → β) (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys => if obj y < obj x then x :: y :: ys else y :: insertDesc obj x ys

private lemma mem_insertDesc {α β : Type*} [LinearOrder β] (obj : α → β) (x z : α) :
    ∀ xs : List α, z ∈ insertDesc obj x xs ↔ z = x ∨ z ∈ xs
  | [] => by simp [insertDesc]
  | y :: ys => by
    rw [insertDesc]; split_ifs
    · simp
    · simp [mem_insertDesc obj x z ys, or_left_comm]

private lemma length_insertDesc {α β : Type*} [LinearOrder β] (obj : α → β) (x : α) :
    ∀ xs : List α, (insertDesc obj x xs).length = xs.length + 1
  | [] => rfl
  | y :: ys => by
    rw [insertDesc]; split_ifs
    · rfl
    · simp [length_insertDesc obj x ys]

private lemma pairwise_insertDesc {α β : Type*} [LinearOrder β] (obj : α → β) (x : α) :
    ∀ {xs : List α}, xs.Pairwise (fun a b ↦ obj b ≤ obj a) →
      (insertDesc obj x xs).Pairwise (fun a b ↦ obj b ≤ obj a)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hxs => by
    rw [insertDesc]
    have hy_tail := (List.pairwise_cons.mp hxs).1
    have hys := (List.pairwise_cons.mp hxs).2
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hxs⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact le_of_lt hlt
      · exact le_trans (hy_tail z hzy) (le_of_lt hlt)
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, pairwise_insertDesc obj x hys⟩
      rcases (mem_insertDesc obj x z ys).mp hz with rfl | hzy
      · exact not_lt.mp hlt
      · exact hy_tail z hzy

private def sortDescList {α β : Type*} [LinearOrder β] (obj : α → β) (xs : List α) : List α :=
  xs.foldr (insertDesc obj) []

private lemma mem_sortDescList {α β : Type*} [LinearOrder β] (obj : α → β) (z : α) :
    ∀ xs : List α, z ∈ sortDescList obj xs ↔ z ∈ xs
  | [] => by simp [sortDescList]
  | y :: ys => by
    change z ∈ insertDesc obj y (sortDescList obj ys) ↔ z ∈ y :: ys
    rw [mem_insertDesc, mem_sortDescList obj z ys, List.mem_cons]

private lemma length_sortDescList {α β : Type*} [LinearOrder β] (obj : α → β) :
    ∀ xs : List α, (sortDescList obj xs).length = xs.length
  | [] => rfl
  | y :: ys => by
    change (insertDesc obj y (sortDescList obj ys)).length = (y :: ys).length
    rw [length_insertDesc, length_sortDescList obj ys, List.length_cons]

private lemma pairwise_sortDescList {α β : Type*} [LinearOrder β] (obj : α → β) :
    ∀ xs : List α, (sortDescList obj xs).Pairwise (fun a b ↦ obj b ≤ obj a)
  | [] => List.Pairwise.nil
  | y :: ys => by
    change (insertDesc obj y (sortDescList obj ys)).Pairwise (fun a b ↦ obj b ≤ obj a)
    exact pairwise_insertDesc obj y (pairwise_sortDescList obj ys)

private def listGet {α : Type*} : List α → ℕ → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => listGet xs k d

private lemma listGet_zero_ge_of_pairwise {α β : Type*} [LinearOrder β] (obj : α → β)
    {xs : List α} (hp : xs.Pairwise (fun a b ↦ obj b ≤ obj a)) (d : α)
    {z : α} (hz : z ∈ xs) :
    obj z ≤ obj (listGet xs 0 d) := by
  cases xs with
  | nil => simp at hz
  | cons a rest =>
    rw [listGet]
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 z hzr

private lemma listGet_mem {α : Type*} :
    ∀ (xs : List α) (k : ℕ) (d : α), k < xs.length → listGet xs k d ∈ xs
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | x :: _, 0, _, _ => by simp [listGet]
  | _ :: xs, k + 1, d, hk => by
    rw [listGet]
    exact List.mem_cons_of_mem _ (listGet_mem xs k d (Nat.lt_of_succ_lt_succ hk))

private lemma listGet_antitone_of_pairwise {α β : Type*} [LinearOrder β] (obj : α → β) :
    ∀ {xs : List α}, xs.Pairwise (fun a b ↦ obj b ≤ obj a) → ∀ (d : α) {i j : ℕ},
      i ≤ j → j < xs.length → obj (listGet xs j d) ≤ obj (listGet xs i d)
  | [], _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, 0, _, _ => le_rfl
  | _ :: xs, hp, d, 0, j + 1, _, hj => by
    rw [listGet, listGet]
    exact (List.pairwise_cons.mp hp).1 _ (listGet_mem xs j d (Nat.lt_of_succ_lt_succ hj))
  | _ :: xs, hp, d, i + 1, j + 1, hij, hj => by
    rw [listGet, listGet]
    exact listGet_antitone_of_pairwise obj (List.pairwise_cons.mp hp).2 d
      (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)

end ClippingAndSelection

/-! ### Section IV.B.1: PSO-$\alpha$HP (`\eqref{eq_PSO_clipping}`–`\eqref{eq_PSO_pbest}`,
Alg. 1) -/

section PSO

/-- Decreasing PSO inertia weight `\kappa_q^{PSO} = 1 - (q - 1) / Q` (`L1027`). -/
noncomputable def psoInertia (Q q : ℕ) : ℝ :=
  1 - ((q : ℝ) - 1) / Q

/-- Definitional unfolding of `psoInertia`. -/
theorem psoInertia_def (Q q : ℕ) : psoInertia Q q = 1 - ((q : ℝ) - 1) / Q := by rw [psoInertia]

/-- For `0 < Q` and `1 ≤ q ≤ Q + 1`, `psoInertia Q q` lies in `[0, 1]`. -/
theorem psoInertia_mem_Icc {Q q : ℕ} (hQ : 0 < Q) (hq1 : 1 ≤ q) (hq2 : q ≤ Q + 1) :
    psoInertia Q q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [psoInertia_def]
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have h2 : (q : ℝ) ≤ Q + 1 := by exact_mod_cast hq2
  have hdiv_le : ((q : ℝ) - 1) / Q ≤ 1 := (div_le_one hQr).mpr (by linarith)
  exact ⟨by linarith, by linarith [div_nonneg (by linarith : 0 ≤ (q : ℝ) - 1) hQr.le]⟩

/-- `psoInertia Q` is antitone (non-increasing) in the iteration index `q`. -/
theorem psoInertia_antitone (Q : ℕ) : Antitone (psoInertia Q) := fun q₁ q₂ hq ↦ by
  rw [psoInertia_def, psoInertia_def]
  have hq' : (q₁ : ℝ) ≤ q₂ := Nat.cast_le.mpr hq
  have hdiv : ((q₁ : ℝ) - 1) / Q ≤ ((q₂ : ℝ) - 1) / Q :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg Q)
  linarith

/-- PSO velocity update `\eqref{eq_PSO_velocity}` clipped to `[vMin, vMax]^d`. -/
def psoVelocityUpdate {d : ℕ} (κ : ℝ) (w₁ w₂ pos vel pbest gbest : Fin d → ℝ)
    (vMin vMax : ℝ) : Fin d → ℝ :=
  clipVec
    (fun v ↦ κ * vel v + w₁ v * (gbest v - pos v) + w₂ v * (pbest v - pos v))
    vMin vMax

/-- Definitional unfolding of `psoVelocityUpdate`. -/
theorem psoVelocityUpdate_def {d : ℕ} (κ : ℝ) (w₁ w₂ pos vel pbest gbest : Fin d → ℝ)
    (vMin vMax : ℝ) :
    psoVelocityUpdate κ w₁ w₂ pos vel pbest gbest vMin vMax =
      clipVec
        (fun v ↦ κ * vel v + w₁ v * (gbest v - pos v) + w₂ v * (pbest v - pos v))
        vMin vMax := by
  rw [psoVelocityUpdate]

/-- Updated PSO velocity coordinates always lie in `[vMin, vMax]` when `vMin ≤ vMax`. -/
theorem psoVelocityUpdate_mem_bounds {d : ℕ} (κ : ℝ)
    (w₁ w₂ pos vel pbest gbest : Fin d → ℝ) {vMin vMax : ℝ} (hv : vMin ≤ vMax) (v : Fin d) :
    psoVelocityUpdate κ w₁ w₂ pos vel pbest gbest vMin vMax v ∈ Set.Icc vMin vMax := by
  rw [psoVelocityUpdate_def]; exact clipVec_mem_Icc _ hv v

/-- PSO position update `\eqref{eq_PSO_clipping}` clipped to `[0, 1]^d`. -/
def psoPositionUpdate {d : ℕ} (pos vel : Fin d → ℝ) : Fin d → ℝ :=
  clipVec (fun v ↦ pos v + vel v) 0 1

/-- Definitional unfolding of `psoPositionUpdate`. -/
theorem psoPositionUpdate_def {d : ℕ} (pos vel : Fin d → ℝ) :
    psoPositionUpdate pos vel = clipVec (fun v ↦ pos v + vel v) 0 1 := by rw [psoPositionUpdate]

/-- Updated PSO positions always lie in `unitBox d`. -/
theorem psoPositionUpdate_mem_unitBox {d : ℕ} (pos vel : Fin d → ℝ) :
    psoPositionUpdate pos vel ∈ unitBox d := by
  rw [psoPositionUpdate_def]; exact clipVec_mem_unitBox _

/-- PSO personal-best update `\eqref{eq_PSO_pbest}`. -/
def psoPersonalBestUpdate {α β : Type*} [LinearOrder β] (obj : α → β) (pbest pos : α) :
    α :=
  bestOfTwo obj pbest pos

/-- Definitional unfolding of `psoPersonalBestUpdate`. -/
theorem psoPersonalBestUpdate_def {α β : Type*} [LinearOrder β] (obj : α → β)
    (pbest pos : α) :
    psoPersonalBestUpdate obj pbest pos = bestOfTwo obj pbest pos := by rw [psoPersonalBestUpdate]

/-- PSO global-best selection `\eqref{eq_PSO_gbest}` across current positions and incumbent. -/
def psoGlobalBestSelect {N_S : ℕ} {α β : Type*} [LinearOrder β] (obj : α → β) (gbest : α)
    (pos : Fin N_S → α) : α :=
  bestSelect obj gbest pos

/-- Definitional unfolding of `psoGlobalBestSelect`. -/
theorem psoGlobalBestSelect_def {N_S : ℕ} {α β : Type*} [LinearOrder β] (obj : α → β)
    (gbest : α) (pos : Fin N_S → α) :
    psoGlobalBestSelect obj gbest pos = bestSelect obj gbest pos := by rw [psoGlobalBestSelect]

private def psoStepTuple {N_S d : ℕ} {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℝ) (w₁ w₂ : Fin N_S → Fin d → ℝ) (vMin vMax : ℝ)
    (st : (Fin N_S → Fin d → ℝ) × (Fin N_S → Fin d → ℝ) ×
      (Fin N_S → Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin N_S → Fin d → ℝ) × (Fin N_S → Fin d → ℝ) ×
      (Fin N_S → Fin d → ℝ) × (Fin d → ℝ) :=
  let (pos, vel, pbest, gbest) := st
  let vel' := fun i ↦
    psoVelocityUpdate κ (w₁ i) (w₂ i) (pos i) (vel i) (pbest i) gbest vMin vMax
  let pos' := fun i ↦ psoPositionUpdate (pos i) (vel' i)
  let pbest' := fun i ↦ psoPersonalBestUpdate obj (pbest i) (pos' i)
  let gbest' := psoGlobalBestSelect obj gbest pos'
  (pos', vel', pbest', gbest')

private def psoTupleRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) :
    ℕ → (Fin N_S → Fin d → ℝ) × (Fin N_S → Fin d → ℝ) ×
      (Fin N_S → Fin d → ℝ) × (Fin d → ℝ)
  | 0 => (pos0, vel0, pos0, bestSelectNonempty obj pos0)
  | q + 1 =>
    psoStepTuple obj (κ (q + 1)) (w₁ q) (w₂ q) vMin vMax
      (psoTupleRun obj κ w₁ w₂ vMin vMax pos0 vel0 q)

/-- Particle positions along Algorithm 1 at iteration `q`. -/
def psoPosRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (q : ℕ) :
    Fin N_S → Fin d → ℝ :=
  (psoTupleRun obj κ w₁ w₂ vMin vMax pos0 vel0 q).1

/-- Particle velocities along Algorithm 1 at iteration `q`. -/
def psoVelRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (q : ℕ) :
    Fin N_S → Fin d → ℝ :=
  (psoTupleRun obj κ w₁ w₂ vMin vMax pos0 vel0 q).2.1

/-- Personal-best positions along Algorithm 1 at iteration `q`. -/
def psoPBestRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (q : ℕ) :
    Fin N_S → Fin d → ℝ :=
  (psoTupleRun obj κ w₁ w₂ vMin vMax pos0 vel0 q).2.2.1

/-- Global-best position along Algorithm 1 at iteration `q`. -/
def psoGBestRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (q : ℕ) :
    Fin d → ℝ :=
  (psoTupleRun obj κ w₁ w₂ vMin vMax pos0 vel0 q).2.2.2

/-- After every Algorithm 1 iteration `q + 1`, all PSO positions lie in `unitBox d`. -/
theorem psoPosRun_succ_mem_unitBox {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (q : ℕ) (i : Fin N_S) :
    psoPosRun obj κ w₁ w₂ vMin vMax pos0 vel0 (q + 1) i ∈ unitBox d :=
  psoPositionUpdate_mem_unitBox _ _

/-- After every Algorithm 1 iteration `q + 1`, all PSO velocities lie in `[vMin, vMax]^d`. -/
theorem psoVelRun_succ_mem_bounds {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    {vMin vMax : ℝ} (hv : vMin ≤ vMax) (pos0 vel0 : Fin N_S → Fin d → ℝ)
    (q : ℕ) (i : Fin N_S) (v : Fin d) :
    psoVelRun obj κ w₁ w₂ vMin vMax pos0 vel0 (q + 1) i v ∈ Set.Icc vMin vMax :=
  psoVelocityUpdate_mem_bounds _ _ _ _ _ _ _ hv v

/-- Each particle's personal-best objective is monotone non-decreasing along Algorithm 1. -/
theorem psoPersonalBest_monotone {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (i : Fin N_S) :
    Monotone (fun q ↦ obj (psoPBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q i)) := by
  refine monotone_nat_of_le_succ fun q ↦ ?_
  change obj (psoPBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q i) ≤
    obj (psoPersonalBestUpdate obj
      (psoPBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q i) _)
  rw [psoPersonalBestUpdate_def]
  exact le_obj_bestOfTwo_left obj _ _

/-- The PSO global-best objective is monotone non-decreasing across iterations of Algorithm 1. -/
theorem psoGlobalBest_monotone {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) :
    Monotone (fun q ↦ obj (psoGBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q)) := by
  refine monotone_nat_of_le_succ fun q ↦ ?_
  change obj (psoGBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q) ≤
    obj (psoGlobalBestSelect obj (psoGBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q) _)
  rw [psoGlobalBestSelect_def]
  exact le_obj_bestSelect_init obj _ _

/-- At every iteration `q`, `psoGBestRun` achieves at least the objective of every particle. -/
theorem le_obj_psoGlobalBest {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (q : ℕ) (i : Fin N_S) :
    obj (psoPosRun obj κ w₁ w₂ vMin vMax pos0 vel0 q i) ≤
      obj (psoGBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q) := by
  cases q with
  | zero =>
    change obj (pos0 i) ≤ obj (bestSelectNonempty obj pos0)
    exact le_obj_bestSelectNonempty obj pos0 i
  | succ q =>
    change obj (psoPosRun obj κ w₁ w₂ vMin vMax pos0 vel0 (q + 1) i) ≤
      obj (psoGlobalBestSelect obj
        (psoGBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 q)
        (psoPosRun obj κ w₁ w₂ vMin vMax pos0 vel0 (q + 1)))
    rw [psoGlobalBestSelect_def]
    exact le_obj_bestSelect obj _ _ i

/-- At iteration `0`, `psoGBestRun` achieves at least the objective of every initial particle. -/
theorem le_obj_psoGlobalBest_zero {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) (i : Fin N_S) :
    obj (pos0 i) ≤ obj (psoGBestRun obj κ w₁ w₂ vMin vMax pos0 vel0 0) := by
  rw [psoGBestRun, psoTupleRun]
  exact le_obj_bestSelectNonempty obj pos0 i

/-- Specialization of Algorithm 1 global-best monotonicity to the `\alpha`-fairness hybrid
precoding objective `hpAlphaFairObj` via any search-agent precoder decoder. -/
theorem psoGlobalBest_hpAlphaFairObj_monotone {M N_RF K N_S d : ℕ} [NeZero N_S] (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ) (σSq : ℝ)
    (decode : (Fin d → ℝ) → Fin K → EuclideanSpace ℂ (Fin N_RF))
    (κ : ℕ → ℝ) (w₁ w₂ : ℕ → Fin N_S → Fin d → ℝ)
    (vMin vMax : ℝ) (pos0 vel0 : Fin N_S → Fin d → ℝ) :
    Monotone (fun q ↦ hpAlphaFairObj α h F
      (decode (psoGBestRun (fun a ↦ hpAlphaFairObj α h F (decode a) σSq)
        κ w₁ w₂ vMin vMax pos0 vel0 q)) σSq) :=
  psoGlobalBest_monotone (fun a ↦ hpAlphaFairObj α h F (decode a) σSq)
    κ w₁ w₂ vMin vMax pos0 vel0

end PSO

/-! ### Section IV.B.2: GWO-$\alpha$HP (`\eqref{eq_GWO_move}`, Alg. 2) -/

section GWO

/-- Decreasing GWO exploration/exploitation coefficient `\kappa_q^{GWO} = 2 - (2q - 2) / Q`
(`L1135`). -/
noncomputable def gwoCoeff (Q q : ℕ) : ℝ :=
  2 - (2 * (q : ℝ) - 2) / Q

/-- Definitional unfolding of `gwoCoeff`. -/
theorem gwoCoeff_def (Q q : ℕ) : gwoCoeff Q q = 2 - (2 * (q : ℝ) - 2) / Q := by rw [gwoCoeff]

/-- For `0 < Q` and `1 ≤ q ≤ Q + 1`, `gwoCoeff Q q` lies in `[0, 2]`. -/
theorem gwoCoeff_mem_Icc {Q q : ℕ} (hQ : 0 < Q) (hq1 : 1 ≤ q) (hq2 : q ≤ Q + 1) :
    gwoCoeff Q q ∈ Set.Icc (0 : ℝ) 2 := by
  rw [gwoCoeff_def]
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have h2 : (q : ℝ) ≤ Q + 1 := by exact_mod_cast hq2
  have hdiv_le : (2 * (q : ℝ) - 2) / Q ≤ 2 := (div_le_iff₀ hQr).mpr (by linarith)
  exact ⟨by linarith, by linarith [div_nonneg (by linarith : 0 ≤ 2 * (q : ℝ) - 2) hQr.le]⟩

/-- `gwoCoeff Q` is antitone (non-increasing) in the iteration index `q`. -/
theorem gwoCoeff_antitone (Q : ℕ) : Antitone (gwoCoeff Q) := fun q₁ q₂ hq ↦ by
  rw [gwoCoeff_def, gwoCoeff_def]
  have hq' : (q₁ : ℝ) ≤ q₂ := Nat.cast_le.mpr hq
  have hdiv : (2 * (q₁ : ℝ) - 2) / Q ≤ (2 * (q₂ : ℝ) - 2) / Q :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg Q)
  linarith

/-- GWO wolf position update `\eqref{eq_GWO_move}` clipped to `[0, 1]^d` per footnote 2
(`L1104`). -/
noncomputable def gwoWolfMove {d : ℕ} (leaders w₁ w₂ : Fin 3 → Fin d → ℝ)
    (pos : Fin d → ℝ) : Fin d → ℝ :=
  clipVec
    (fun v ↦ (∑ j : Fin 3, (leaders j v - w₁ j v * |w₂ j v * leaders j v - pos v|)) / 3)
    0 1

/-- Definitional unfolding of `gwoWolfMove`. -/
theorem gwoWolfMove_def {d : ℕ} (leaders w₁ w₂ : Fin 3 → Fin d → ℝ) (pos : Fin d → ℝ) :
    gwoWolfMove leaders w₁ w₂ pos = clipVec (fun v ↦
      (∑ j : Fin 3, (leaders j v - w₁ j v * |w₂ j v * leaders j v - pos v|)) / 3) 0 1 := by
  rw [gwoWolfMove]

/-- Updated GWO wolf positions always lie in `unitBox d`. -/
theorem gwoWolfMove_mem_unitBox {d : ℕ} (leaders w₁ w₂ : Fin 3 → Fin d → ℝ)
    (pos : Fin d → ℝ) :
    gwoWolfMove leaders w₁ w₂ pos ∈ unitBox d := by
  rw [gwoWolfMove_def]; exact clipVec_mem_unitBox _

/-- Deterministic selection of the top three leader positions `(α, β, δ)` from a nonempty
wolf population sorted in descending objective order. -/
def gwoTopThree {N_S : ℕ} [NeZero N_S] {α β : Type*} [LinearOrder β] (obj : α → β)
    (wolves : Fin N_S → α) : Fin 3 → α :=
  let sorted := sortDescList obj (List.ofFn wolves)
  fun j ↦ listGet sorted j.val (wolves 0)

/-- The first leader `gwoTopThree obj wolves 0` achieves at least the objective of every
wolf in `wolves`. -/
theorem le_obj_gwoTopThree_zero {N_S : ℕ} [NeZero N_S] {α β : Type*} [LinearOrder β]
    (obj : α → β) (wolves : Fin N_S → α) (i : Fin N_S) :
    obj (wolves i) ≤ obj (gwoTopThree obj wolves 0) := by
  rw [gwoTopThree]
  refine listGet_zero_ge_of_pairwise obj (pairwise_sortDescList obj _) (wolves 0) ?_
  rw [mem_sortDescList, List.mem_ofFn]; exact ⟨i, rfl⟩

/-- When `3 ≤ N_S`, `gwoTopThree obj wolves` is ordered descending (`α ≥ β ≥ δ` in objective
value). -/
theorem gwoTopThree_antitone {N_S : ℕ} [NeZero N_S] (hN : 3 ≤ N_S) {α β : Type*}
    [LinearOrder β] (obj : α → β) (wolves : Fin N_S → α) :
    Antitone (fun j ↦ obj (gwoTopThree obj wolves j)) := by
  intro j₁ j₂ hj; rw [gwoTopThree]
  have hlen : (sortDescList obj (List.ofFn wolves)).length = N_S := by
    rw [length_sortDescList, List.length_ofFn]
  have hj2 : j₂.val < (sortDescList obj (List.ofFn wolves)).length :=
    lt_of_lt_of_le j₂.isLt (hlen.symm ▸ hN)
  exact listGet_antitone_of_pairwise obj (pairwise_sortDescList obj _) (wolves 0)
    (Fin.val_le_of_le hj) hj2

private noncomputable def gwoTupleRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) :
    ℕ → (Fin N_S → Fin d → ℝ) × (Fin 3 → Fin d → ℝ) × (Fin d → ℝ)
  | 0 => let top0 := gwoTopThree obj wolves0; (wolves0, top0, top0 0)
  | q + 1 =>
    let st := gwoTupleRun obj w₁ w₂ wolves0 q
    let wolves' := fun i ↦ gwoWolfMove st.2.1 (w₁ q i) (w₂ q i) (st.1 i)
    (wolves', gwoTopThree obj wolves', bestSelect obj st.2.2 wolves')

/-- Wolf population along Algorithm 2 at iteration `q`. -/
noncomputable def gwoWolvesRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) : Fin N_S → Fin d → ℝ :=
  (gwoTupleRun obj w₁ w₂ wolves0 q).1

/-- Current-iteration leader triple `(α, β, δ)` along Algorithm 2 at
iteration `q`, equal to `gwoTopThree` of the iteration-`q` wolf population. -/
noncomputable def gwoLeadersRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) : Fin 3 → Fin d → ℝ :=
  (gwoTupleRun obj w₁ w₂ wolves0 q).2.1

/-- Current-iteration alpha-wolf position `a_{wolf,1}^{(q)}` along Algorithm 2 at iteration `q`. -/
noncomputable def gwoAlphaRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) : Fin d → ℝ :=
  gwoLeadersRun obj w₁ w₂ wolves0 q 0

/-- Cumulative best wolf position `\eqref{eq_a_best}` across iterations `0` through `q` of
Algorithm 2. -/
noncomputable def gwoBestRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) : Fin d → ℝ :=
  (gwoTupleRun obj w₁ w₂ wolves0 q).2.2

/-- After every Algorithm 2 iteration `q + 1`, all wolf positions lie in `unitBox d`. -/
theorem gwoWolvesRun_succ_mem_unitBox {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) (i : Fin N_S) :
    gwoWolvesRun obj w₁ w₂ wolves0 (q + 1) i ∈ unitBox d :=
  gwoWolfMove_mem_unitBox _ _ _ _

/-- At every iteration `q`, `gwoLeadersRun` equals `gwoTopThree` of the current wolf population
`gwoWolvesRun`. -/
theorem gwoLeadersRun_eq_gwoTopThree {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) :
    gwoLeadersRun obj w₁ w₂ wolves0 q =
      gwoTopThree obj (gwoWolvesRun obj w₁ w₂ wolves0 q) := by
  cases q <;> rfl

/-- When `3 ≤ N_S`, the current leader triple `gwoLeadersRun` at every iteration `q` is
ordered descending (`α ≥ β ≥ δ` in objective value). -/
theorem gwoLeadersRun_antitone {N_S d : ℕ} [NeZero N_S] (hN : 3 ≤ N_S) {β : Type*}
    [LinearOrder β] (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) :
    Antitone (fun j ↦ obj (gwoLeadersRun obj w₁ w₂ wolves0 q j)) := by
  rw [gwoLeadersRun_eq_gwoTopThree]; exact gwoTopThree_antitone hN obj _

/-- At every iteration `q`, `gwoAlphaRun` achieves at least the objective of every wolf in the
current population `gwoWolvesRun`. -/
theorem le_obj_gwoAlphaRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) (i : Fin N_S) :
    obj (gwoWolvesRun obj w₁ w₂ wolves0 q i) ≤ obj (gwoAlphaRun obj w₁ w₂ wolves0 q) := by
  rw [gwoAlphaRun, gwoLeadersRun_eq_gwoTopThree]; exact le_obj_gwoTopThree_zero obj _ i

/-- The cumulative best-wolf objective along Algorithm 2 (`\eqref{eq_a_best}`) is monotone
non-decreasing across iterations `q`. -/
theorem gwoBest_monotone {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) :
    Monotone (fun q ↦ obj (gwoBestRun obj w₁ w₂ wolves0 q)) :=
  monotone_nat_of_le_succ fun q ↦ le_obj_bestSelect_init obj (gwoBestRun obj w₁ w₂ wolves0 q) _

/-- At every iteration `q`, `gwoBestRun` achieves at least the objective of every wolf in the
current population `gwoWolvesRun`. -/
theorem le_obj_gwoBestRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (q : ℕ) (i : Fin N_S) :
    obj (gwoWolvesRun obj w₁ w₂ wolves0 q i) ≤ obj (gwoBestRun obj w₁ w₂ wolves0 q) := by
  cases q with
  | zero =>
    rw [gwoBestRun, gwoTupleRun, gwoWolvesRun, gwoTupleRun]; exact le_obj_gwoTopThree_zero obj _ i
  | succ q =>
    change obj (gwoWolvesRun obj w₁ w₂ wolves0 (q + 1) i) ≤ obj (bestSelect obj _ _)
    exact le_obj_bestSelect obj _ _ i

/-- At iteration `0`, `gwoBestRun` achieves at least the objective of every initial wolf. -/
theorem le_obj_gwoBestRun_zero {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (w₁ w₂ : ℕ → Fin N_S → Fin 3 → Fin d → ℝ)
    (wolves0 : Fin N_S → Fin d → ℝ) (i : Fin N_S) :
    obj (wolves0 i) ≤ obj (gwoBestRun obj w₁ w₂ wolves0 0) :=
  le_obj_gwoBestRun obj w₁ w₂ wolves0 0 i

end GWO

/-! ### Section IV.B.3: ACO-$\alpha$HP (`\eqref{eq_ACO_kernel}`–`\eqref{eq_ACO_move}`, Alg. 3) -/

section ACO

/-- ACO Gaussian pheromone kernel `\Upsilon_j^{ACO}` (`\eqref{eq_ACO_kernel}`, 0-indexed
`j : Fin k1` corresponding to `(j + 1) - 1 = j`). -/
noncomputable def acoKernel (k1 : ℕ) (k2 : ℝ) (j : Fin k1) : ℝ :=
  (1 / ((k1 : ℝ) * k2 * Real.sqrt (2 * Real.pi))) *
    Real.exp (-(1 / 2) * ((j : ℝ) ^ 2 / ((k1 : ℝ) * k2) ^ 2))

/-- Definitional unfolding of `acoKernel`. -/
theorem acoKernel_def (k1 : ℕ) (k2 : ℝ) (j : Fin k1) :
    acoKernel k1 k2 j =
      (1 / ((k1 : ℝ) * k2 * Real.sqrt (2 * Real.pi))) *
        Real.exp (-(1 / 2) * ((j : ℝ) ^ 2 / ((k1 : ℝ) * k2) ^ 2)) := by
  rw [acoKernel]

/-- Strict positivity of `acoKernel` when `0 < k1` and `0 < k2`. -/
theorem acoKernel_pos {k1 : ℕ} (hk1 : 0 < k1) {k2 : ℝ} (hk2 : 0 < k2) (j : Fin k1) :
    0 < acoKernel k1 k2 j := by
  rw [acoKernel_def]
  have hk1r : (0 : ℝ) < k1 := Nat.cast_pos.mpr hk1
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpre : 0 < 1 / ((k1 : ℝ) * k2 * Real.sqrt (2 * Real.pi)) := by positivity
  exact mul_pos hpre (Real.exp_pos _)

/-- `acoKernel k1 k2` is antitone in the rank `j` when `0 < k2`. -/
theorem acoKernel_antitone (k1 : ℕ) {k2 : ℝ} (hk2 : 0 < k2) :
    Antitone (acoKernel k1 k2) := by
  intro i j hij
  rw [acoKernel_def, acoKernel_def]
  have hpre : 0 ≤ 1 / ((k1 : ℝ) * k2 * Real.sqrt (2 * Real.pi)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpre
  rw [Real.exp_le_exp]
  have hi : (i : ℝ) ≤ j := Nat.cast_le.mpr (Fin.val_le_of_le hij)
  have hsq : (i : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) i.val]) hi
  have hdiv : (i : ℝ) ^ 2 / ((k1 : ℝ) * k2) ^ 2 ≤ (j : ℝ) ^ 2 / ((k1 : ℝ) * k2) ^ 2 :=
    div_le_div_of_nonneg_right hsq (sq_nonneg _)
  linarith

/-- ACO food-source selection probability `\mathcal{P}_j^{ACO}` (`\eqref{eq_ACO_prob}`). -/
noncomputable def acoProb (k1 : ℕ) (k2 : ℝ) (j : Fin k1) : ℝ :=
  acoKernel k1 k2 j / ∑ c : Fin k1, acoKernel k1 k2 c

/-- Definitional unfolding of `acoProb`. -/
theorem acoProb_def (k1 : ℕ) (k2 : ℝ) (j : Fin k1) :
    acoProb k1 k2 j = acoKernel k1 k2 j / ∑ c : Fin k1, acoKernel k1 k2 c := by
  rw [acoProb]

/-- Strict positivity of `acoProb` when `0 < k1` and `0 < k2`. -/
theorem acoProb_pos {k1 : ℕ} (hk1 : 0 < k1) {k2 : ℝ} (hk2 : 0 < k2) (j : Fin k1) :
    0 < acoProb k1 k2 j := by
  rw [acoProb_def]
  have hsum : 0 < ∑ c : Fin k1, acoKernel k1 k2 c :=
    Finset.sum_pos (fun c _ ↦ acoKernel_pos hk1 hk2 c)
      ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
  exact div_pos (acoKernel_pos hk1 hk2 j) hsum

/-- `acoProb` lies in `[0, 1]` whenever `0 < k1` and `0 < k2` (`\eqref{eq_ACO_prob}`). -/
theorem acoProb_mem_Icc {k1 : ℕ} (hk1 : 0 < k1) {k2 : ℝ} (hk2 : 0 < k2) (j : Fin k1) :
    acoProb k1 k2 j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(acoProb_pos hk1 hk2 j).le, ?_⟩
  rw [acoProb_def]
  have hle : acoKernel k1 k2 j ≤ ∑ c : Fin k1, acoKernel k1 k2 c :=
    Finset.single_le_sum (fun c _ ↦ (acoKernel_pos hk1 hk2 c).le) (Finset.mem_univ j)
  have hsum : 0 < ∑ c : Fin k1, acoKernel k1 k2 c :=
    Finset.sum_pos (fun c _ ↦ acoKernel_pos hk1 hk2 c) ⟨j, Finset.mem_univ j⟩
  exact (div_le_one hsum).mpr hle

/-- ACO selection probabilities sum to `1` whenever `0 < k1` and `0 < k2`. -/
theorem sum_acoProb_eq_one {k1 : ℕ} (hk1 : 0 < k1) {k2 : ℝ} (hk2 : 0 < k2) :
    ∑ j : Fin k1, acoProb k1 k2 j = 1 := by
  simp_rw [acoProb_def, ← Finset.sum_div]
  have hsum : ∑ c : Fin k1, acoKernel k1 k2 c ≠ 0 :=
    (Finset.sum_pos (fun c _ ↦ acoKernel_pos hk1 hk2 c)
      ⟨⟨0, hk1⟩, Finset.mem_univ _⟩).ne'
  exact div_self hsum

/-- `acoProb k1 k2` is antitone in the rank `j` (higher-ranked sources have higher
probability) whenever `0 < k2`. -/
theorem acoProb_antitone (k1 : ℕ) {k2 : ℝ} (hk2 : 0 < k2) :
    Antitone (acoProb k1 k2) := by
  intro i j hij
  rw [acoProb_def, acoProb_def]
  rcases Nat.eq_zero_or_pos k1 with rfl | hk1
  · exact Fin.elim0 i
  · have hsum : 0 ≤ ∑ c : Fin k1, acoKernel k1 k2 c :=
      Finset.sum_nonneg fun c _ ↦ (acoKernel_pos hk1 hk2 c).le
    exact div_le_div_of_nonneg_right (acoKernel_antitone k1 hk2 hij) hsum

/-- Cancelled exponential ratio form of `acoProb` for `0 < k1` and `k2 ≠ 0`. -/
theorem acoProb_eq_div_sum_exp {k1 : ℕ} (hk1 : 0 < k1) {k2 : ℝ} (hk2 : k2 ≠ 0)
    (j : Fin k1) :
    acoProb k1 k2 j =
      Real.exp (-(j : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)) /
        ∑ c : Fin k1, Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)) := by
  rw [acoProb_def]
  simp_rw [acoKernel_def]
  have hpre_ne : 1 / ((k1 : ℝ) * k2 * Real.sqrt (2 * Real.pi)) ≠ 0 := by
    have hk1r : (k1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk1.ne'
    have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero hk1r hk2) hsqrt)
  rw [← Finset.mul_sum]
  have hexp : ∀ c : Fin k1,
      -(1 / 2) * ((c : ℝ) ^ 2 / ((k1 : ℝ) * k2) ^ 2) =
        -(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2) := fun c ↦ by ring
  simp_rw [hexp]
  exact mul_div_mul_left _ _ hpre_ne

private lemma tendsto_exp_neg_sq_div_zero_right (k1 : ℕ) (hk1 : 0 < k1) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k2 : ℝ ↦ Real.exp (-(m : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  rw [tendsto_atBot]
  intro b
  have hk1r : (0 : ℝ) < k1 := Nat.cast_pos.mpr hk1
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
      (∀ k2 ∈ Set.Ioo (0 : ℝ) δ, -(m : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2) ≤ b) := by
    let C : ℝ := max 1 (-b)
    let δ : ℝ := Real.sqrt ((m : ℝ) ^ 2 / (2 * (k1 : ℝ) ^ 2 * C))
    refine ⟨δ, Real.sqrt_pos.mpr (by positivity), fun k2 hk2 ↦ ?_⟩
    have hk2_pos : 0 < k2 := hk2.1
    have hk2_sq : k2 ^ 2 < (m : ℝ) ^ 2 / (2 * (k1 : ℝ) ^ 2 * C) := by
      have : k2 ^ 2 < δ ^ 2 := by nlinarith [hk2.1, hk2.2]
      rwa [Real.sq_sqrt (by positivity)] at this
    have hden_pos : 0 < 2 * ((k1 : ℝ) * k2) ^ 2 := by positivity
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 (-b))
    have h1 : 2 * ((k1 : ℝ) * k2) ^ 2 * C < (m : ℝ) ^ 2 := by
      have h2 : k2 ^ 2 * (2 * (k1 : ℝ) ^ 2 * C) < (m : ℝ) ^ 2 :=
        (lt_div_iff₀ (by positivity)).mp hk2_sq
      linarith
    have hle : C ≤ (m : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2) :=
      (le_div_iff₀ hden_pos).mpr (by linarith)
    have hbC : -b ≤ C := le_max_right 1 (-b)
    linarith [neg_div (2 * ((k1 : ℝ) * k2) ^ 2) ((m : ℝ) ^ 2)]
  filter_upwards [Ioo_mem_nhdsGT hδpos] with k2 hk2
  exact hδ k2 hk2

private lemma tendsto_acoProb_denom_zero_right {k1 : ℕ} (hk1 : 0 < k1) :
    Tendsto (fun k2 : ℝ ↦ 1 + ∑ c ∈ (Finset.univ : Finset (Fin k1)).erase ⟨0, hk1⟩,
      Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2))) (𝓝[>] 0) (𝓝 1) := by
  have hsum : Tendsto (fun k2 : ℝ ↦ ∑ c ∈ (Finset.univ : Finset (Fin k1)).erase ⟨0, hk1⟩,
      Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have hts := tendsto_finsetSum ((Finset.univ : Finset (Fin k1)).erase ⟨0, hk1⟩)
      fun c hc ↦ by
        have hc_ne : c.val ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hc).1 (Fin.ext hz)
        exact tendsto_exp_neg_sq_div_zero_right k1 hk1 (Nat.pos_of_ne_zero hc_ne)
    simpa only [Finset.sum_const_zero] using hts
  simpa only [add_zero] using tendsto_const_nhds.add hsum

/-- Small-`\kappa_2` concentration (`L1204`): as `\kappa_2^{ACO} → 0⁺`, the probability of the
best food source (`j = 0`) converges to `1`. -/
theorem tendsto_acoProb_zero_right_head {k1 : ℕ} (hk1 : 0 < k1) :
    Tendsto (fun k2 : ℝ ↦ acoProb k1 k2 ⟨0, hk1⟩) (𝓝[>] 0) (𝓝 1) := by
  have heq : ∀ᶠ k2 in 𝓝[>] (0 : ℝ),
      acoProb k1 k2 ⟨0, hk1⟩ =
        1 / (1 + ∑ c ∈ (Finset.univ : Finset (Fin k1)).erase ⟨0, hk1⟩,
          Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with k2 hk2
    rw [acoProb_eq_div_sum_exp hk1 (ne_of_gt hk2)]
    have hnum : Real.exp (-((⟨0, hk1⟩ : Fin k1) : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)) = 1 := by
      simp
    rw [hnum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k1)), hnum]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  simpa only [Pi.div_def, div_one] using
    (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_acoProb_denom_zero_right hk1) one_ne_zero

/-- Small-`\kappa_2` concentration (`L1204`): as `\kappa_2^{ACO} → 0⁺`, the probability of every
non-best food source (`0 < j.val`) converges to `0`. -/
theorem tendsto_acoProb_zero_right_tail {k1 : ℕ} (hk1 : 0 < k1) {j : Fin k1}
    (hj : 0 < j.val) :
    Tendsto (fun k2 : ℝ ↦ acoProb k1 k2 j) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ᶠ k2 in 𝓝[>] (0 : ℝ),
      acoProb k1 k2 j =
        Real.exp (-(j : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)) /
          (1 + ∑ c ∈ (Finset.univ : Finset (Fin k1)).erase ⟨0, hk1⟩,
            Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with k2 hk2
    rw [acoProb_eq_div_sum_exp hk1 (ne_of_gt hk2),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k1))]
    have h0 : Real.exp (-((⟨0, hk1⟩ : Fin k1) : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)) = 1 := by
      simp
    rw [h0]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  simpa only [Pi.div_def, zero_div] using
    (tendsto_exp_neg_sq_div_zero_right k1 hk1 hj).div
      (tendsto_acoProb_denom_zero_right hk1) one_ne_zero

private lemma tendsto_exp_neg_sq_div_atTop (k1 : ℕ) (hk1 : 0 < k1) (c : Fin k1) :
    Tendsto (fun k2 : ℝ ↦ Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)))
      atTop (𝓝 1) := by
  have hexp0 : (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
  rw [hexp0]
  refine (Real.continuous_exp.tendsto 0).comp ?_
  have hden : Tendsto (fun k2 : ℝ ↦ 2 * ((k1 : ℝ) * k2) ^ 2) atTop atTop := by
    have hk1r : (0 : ℝ) < k1 := Nat.cast_pos.mpr hk1
    have hlin : Tendsto (fun k2 : ℝ ↦ (k1 : ℝ) * k2) atTop atTop :=
      Tendsto.const_mul_atTop hk1r tendsto_id
    have hsq : Tendsto (fun k2 : ℝ ↦ ((k1 : ℝ) * k2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hsq
  exact tendsto_const_nhds.div_atTop hden

/-- Large-`\kappa_2` uniformization (`L1205`): as `\kappa_2^{ACO} → ∞`, every food source
selection probability converges to `1 / \kappa_1^{ACO}`. -/
theorem tendsto_acoProb_atTop {k1 : ℕ} (hk1 : 0 < k1) (j : Fin k1) :
    Tendsto (fun k2 : ℝ ↦ acoProb k1 k2 j) atTop (𝓝 (k1 : ℝ)⁻¹) := by
  have heq : ∀ᶠ k2 in atTop,
      acoProb k1 k2 j =
        Real.exp (-(j : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)) /
          ∑ c : Fin k1, Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with k2 hk2
    exact acoProb_eq_div_sum_exp hk1 (ne_of_gt hk2) j
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hnum := tendsto_exp_neg_sq_div_atTop k1 hk1 j
  have hden : Tendsto (fun k2 : ℝ ↦
      ∑ c : Fin k1, Real.exp (-(c : ℝ) ^ 2 / (2 * ((k1 : ℝ) * k2) ^ 2)))
      atTop (𝓝 (k1 : ℝ)) := by
    have hts := tendsto_finsetSum (Finset.univ : Finset (Fin k1)) fun c _ ↦
      tendsto_exp_neg_sq_div_atTop k1 hk1 c
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using hts
  have hk1_ne : (k1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk1.ne'
  simpa only [Pi.div_def, one_div] using hnum.div hden hk1_ne

/-- ACO average inter-source coordinate distance `\kappa_{j,q,v}^{ACO}` (`L1245`). -/
noncomputable def acoAvgDist {k1 d : ℕ} (archive : Fin k1 → Fin d → ℝ)
    (j : Fin k1) (v : Fin d) : ℝ :=
  (∑ c : Fin k1, |archive j v - archive c v|) / ((k1 : ℝ) - 1)

/-- Definitional unfolding of `acoAvgDist`. -/
theorem acoAvgDist_def {k1 d : ℕ} (archive : Fin k1 → Fin d → ℝ)
    (j : Fin k1) (v : Fin d) :
    acoAvgDist archive j v =
      (∑ c : Fin k1, |archive j v - archive c v|) / ((k1 : ℝ) - 1) := by rw [acoAvgDist]

/-- `acoAvgDist` is always nonnegative. -/
theorem acoAvgDist_nonneg {k1 d : ℕ} (archive : Fin k1 → Fin d → ℝ)
    (j : Fin k1) (v : Fin d) :
    0 ≤ acoAvgDist archive j v := by
  rw [acoAvgDist_def]
  rcases Nat.lt_trichotomy k1 1 with hk | rfl | hk
  · have hk0 : k1 = 0 := Nat.lt_one_iff.mp hk; subst hk0; simp
  · simp
  · have hden : 0 < (k1 : ℝ) - 1 := by
      have : (1 : ℝ) < k1 := by exact_mod_cast hk
      linarith
    exact div_nonneg (Finset.sum_nonneg fun c _ ↦ abs_nonneg _) hden.le

/-- ACO ant position update `\eqref{eq_ACO_move}` clipped to `[0, 1]^d` per footnote 2
(`L1104`). -/
noncomputable def acoAntMove {k1 d : ℕ} (archive : Fin k1 → Fin d → ℝ)
    (j : Fin k1) (w : ℝ) : Fin d → ℝ :=
  clipVec (fun v ↦ archive j v + w * acoAvgDist archive j v) 0 1

/-- Definitional unfolding of `acoAntMove`. -/
theorem acoAntMove_def {k1 d : ℕ} (archive : Fin k1 → Fin d → ℝ)
    (j : Fin k1) (w : ℝ) :
    acoAntMove archive j w =
      clipVec (fun v ↦ archive j v + w * acoAvgDist archive j v) 0 1 := by rw [acoAntMove]

/-- Updated ACO ant positions always lie in `unitBox d`. -/
theorem acoAntMove_mem_unitBox {k1 d : ℕ} (archive : Fin k1 → Fin d → ℝ)
    (j : Fin k1) (w : ℝ) :
    acoAntMove archive j w ∈ unitBox d := by
  rw [acoAntMove_def]; exact clipVec_mem_unitBox _

/-- Deterministic selection of the top `k1` archive positions sorted in descending objective
order, padding with `fallback` if fewer than `k1` candidates are provided. -/
def acoArchiveSelect (k1 : ℕ) {α β : Type*} [LinearOrder β] (obj : α → β)
    (cands : List α) (fallback : α) : Fin k1 → α :=
  let sorted := sortDescList obj cands
  fun j ↦ listGet sorted j.val fallback

/-- For every candidate `z ∈ cands`, `acoArchiveSelect` places at index `0` an element with
objective at least `obj z`. -/
theorem le_obj_acoArchiveSelect_zero {k1 : ℕ} [NeZero k1] {α β : Type*} [LinearOrder β]
    (obj : α → β) (cands : List α) (fallback : α) {z : α} (hz : z ∈ cands) :
    obj z ≤ obj (acoArchiveSelect k1 obj cands fallback 0) := by
  rw [acoArchiveSelect]
  refine listGet_zero_ge_of_pairwise obj (pairwise_sortDescList obj _) fallback ?_
  rwa [mem_sortDescList]

private noncomputable def acoTupleRun {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1]
    {β : Type*} [LinearOrder β] (obj : (Fin d → ℝ) → β)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) :
    ℕ → (Fin N_S → Fin d → ℝ) × (Fin k1 → Fin d → ℝ)
  | 0 => (initAnts, acoArchiveSelect k1 obj (List.ofFn initAnts) (initAnts 0))
  | q + 1 =>
    let (_, arch) := acoTupleRun obj choice w initAnts q
    let ants' := fun i ↦ acoAntMove arch (choice q i) (w q i)
    let arch' := acoArchiveSelect k1 obj (List.ofFn arch ++ List.ofFn ants') (ants' 0)
    (ants', arch')

/-- Ant positions along Algorithm 3 at iteration `q`. -/
noncomputable def acoAntsRun {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1]
    {β : Type*} [LinearOrder β] (obj : (Fin d → ℝ) → β)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) (q : ℕ) : Fin N_S → Fin d → ℝ :=
  (acoTupleRun obj choice w initAnts q).1

/-- Archived top-`k1` food sources along Algorithm 3 at iteration `q`. -/
noncomputable def acoArchiveRun {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1]
    {β : Type*} [LinearOrder β] (obj : (Fin d → ℝ) → β)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) (q : ℕ) : Fin k1 → Fin d → ℝ :=
  (acoTupleRun obj choice w initAnts q).2

/-- Best archived ant position `a_{ant,1}^{(q)}` along Algorithm 3. -/
noncomputable def acoBestRun {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1]
    {β : Type*} [LinearOrder β] (obj : (Fin d → ℝ) → β)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) (q : ℕ) : Fin d → ℝ :=
  acoArchiveRun obj choice w initAnts q 0

/-- After every Algorithm 3 iteration `q + 1`, all ant positions lie in `unitBox d`. -/
theorem acoAntsRun_succ_mem_unitBox {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1]
    {β : Type*} [LinearOrder β] (obj : (Fin d → ℝ) → β)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) (q : ℕ) (i : Fin N_S) :
    acoAntsRun obj choice w initAnts (q + 1) i ∈ unitBox d :=
  acoAntMove_mem_unitBox _ _ _

/-- After every Algorithm 3 iteration `q + 1`, the `k1` archived food sources are ordered
descending by objective value. -/
theorem acoArchiveRun_succ_antitone {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1]
    {β : Type*} [LinearOrder β] (obj : (Fin d → ℝ) → β)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) (q : ℕ) :
    Antitone (fun j ↦ obj (acoArchiveRun obj choice w initAnts (q + 1) j)) := by
  intro j₁ j₂ hj
  change obj (acoArchiveSelect k1 obj _ _ j₂) ≤ obj (acoArchiveSelect k1 obj _ _ j₁)
  rw [acoArchiveSelect]
  have hlen : k1 ≤ (sortDescList obj
      (List.ofFn (acoArchiveRun obj choice w initAnts q) ++
        List.ofFn (acoAntsRun obj choice w initAnts (q + 1)))).length := by
    rw [length_sortDescList, List.length_append, List.length_ofFn, List.length_ofFn]
    exact Nat.le_add_right k1 N_S
  exact listGet_antitone_of_pairwise obj (pairwise_sortDescList obj _) _
    (Fin.val_le_of_le hj) (lt_of_lt_of_le j₂.isLt hlen)

/-- The best-ant objective is monotone non-decreasing across iterations of Algorithm 3. -/
theorem acoBest_monotone {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1]
    {β : Type*} [LinearOrder β] (obj : (Fin d → ℝ) → β)
    (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) :
    Monotone (fun q ↦ obj (acoBestRun obj choice w initAnts q)) := by
  refine monotone_nat_of_le_succ fun q ↦ ?_
  change obj (acoArchiveRun obj choice w initAnts q 0) ≤
    obj (acoArchiveSelect k1 obj
      (List.ofFn (acoArchiveRun obj choice w initAnts q) ++
        List.ofFn (acoAntsRun obj choice w initAnts (q + 1))) _ 0)
  refine le_obj_acoArchiveSelect_zero obj _ _ ?_
  exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨0, rfl⟩)

/-- At iteration `0`, `acoBestRun` achieves at least the objective of every initial ant. -/
theorem le_obj_acoBestRun_zero {N_S k1 d : ℕ} [NeZero N_S] [NeZero k1] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (choice : ℕ → Fin N_S → Fin k1) (w : ℕ → Fin N_S → ℝ)
    (initAnts : Fin N_S → Fin d → ℝ) (i : Fin N_S) :
    obj (initAnts i) ≤ obj (acoBestRun obj choice w initAnts 0) := by
  rw [acoBestRun, acoArchiveRun, acoTupleRun]
  exact le_obj_acoArchiveSelect_zero obj _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end ACO

/-! ### Section IV.B.4: CS-$\alpha$HP (`\eqref{eq_CS_move_1}`–`\eqref{eq_CS_move_2}`, Alg. 4) -/

section CS

/-- Lévy-flight step prefactor `(k2 / π) * Γ(k2) * sin(k2 * π / 2)` (`\eqref{eq_CS_move_1}`). -/
noncomputable def csLevyStepScale (k2 : ℝ) : ℝ :=
  (k2 / Real.pi) * Real.Gamma k2 * Real.sin (k2 * Real.pi / 2)

/-- Definitional unfolding of `csLevyStepScale`. -/
theorem csLevyStepScale_def (k2 : ℝ) :
    csLevyStepScale k2 = (k2 / Real.pi) * Real.Gamma k2 * Real.sin (k2 * Real.pi / 2) := by
  rw [csLevyStepScale]

/-- Strict positivity of `csLevyStepScale k2` on the Lévy exponent regime `k2 ∈ (0, 2)`. -/
theorem csLevyStepScale_pos {k2 : ℝ} (hk2_0 : 0 < k2) (hk2_2 : k2 < 2) :
    0 < csLevyStepScale k2 := by
  rw [csLevyStepScale_def]
  have hgam : 0 < Real.Gamma k2 := Real.Gamma_pos_of_pos hk2_0
  have hsin : 0 < Real.sin (k2 * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hpre : 0 < k2 / Real.pi := div_pos hk2_0 Real.pi_pos
  exact mul_pos (mul_pos hpre hgam) hsin

/-- Mantegna Gaussian scale parameter `\sigma` (`L1314–1326`) for Lévy exponent `k2`. -/
noncomputable def csSigma (k2 : ℝ) : ℝ :=
  ((Real.Gamma (1 + k2) / (k2 * Real.Gamma ((k2 + 1) / 2))) *
    (Real.sin (k2 * Real.pi / 2) / (2 : ℝ) ^ ((k2 - 1) / 2))) ^ (1 / k2)

/-- Definitional unfolding of `csSigma`. -/
theorem csSigma_def (k2 : ℝ) :
    csSigma k2 =
      ((Real.Gamma (1 + k2) / (k2 * Real.Gamma ((k2 + 1) / 2))) *
        (Real.sin (k2 * Real.pi / 2) / (2 : ℝ) ^ ((k2 - 1) / 2))) ^ (1 / k2) := by rw [csSigma]

/-- Strict positivity of Mantegna's scale `csSigma k2` for `k2 ∈ (0, 2)`. -/
theorem csSigma_pos {k2 : ℝ} (hk2_0 : 0 < k2) (hk2_2 : k2 < 2) :
    0 < csSigma k2 := by
  rw [csSigma_def]
  have hg1 : 0 < Real.Gamma (1 + k2) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma ((k2 + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (k2 * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hpow : 0 < (2 : ℝ) ^ ((k2 - 1) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hbase : 0 < (Real.Gamma (1 + k2) / (k2 * Real.Gamma ((k2 + 1) / 2))) *
      (Real.sin (k2 * Real.pi / 2) / (2 : ℝ) ^ ((k2 - 1) / 2)) :=
    mul_pos (div_pos hg1 (mul_pos hk2_0 hg2)) (div_pos hsin hpow)
  exact Real.rpow_pos_of_pos hbase _

/-- CS Lévy-flight move `\eqref{eq_CS_move_1}` clipped to `[0, 1]^d` per footnote 2
(`L1104`). -/
noncomputable def csLevyMove {d : ℕ} (k2 w₁ : ℝ) (pos : Fin d → ℝ) : Fin d → ℝ :=
  clipVec (fun v ↦ pos v + csLevyStepScale k2 / |w₁| ^ (1 + k2)) 0 1

/-- Definitional unfolding of `csLevyMove`. -/
theorem csLevyMove_def {d : ℕ} (k2 w₁ : ℝ) (pos : Fin d → ℝ) :
    csLevyMove k2 w₁ pos =
      clipVec (fun v ↦ pos v + csLevyStepScale k2 / |w₁| ^ (1 + k2)) 0 1 := by rw [csLevyMove]

/-- `csLevyMove` always lies in `unitBox d`. -/
theorem csLevyMove_mem_unitBox {d : ℕ} (k2 w₁ : ℝ) (pos : Fin d → ℝ) :
    csLevyMove k2 w₁ pos ∈ unitBox d := by rw [csLevyMove_def]; exact clipVec_mem_unitBox _

/-- CS egg-replacement move `\eqref{eq_CS_move_2}` clipped to `[0, 1]^d` per footnote 2
(`L1104`). -/
def csReplaceMove {d : ℕ} (w₄ : ℝ) (pos₁ pos₂ : Fin d → ℝ) : Fin d → ℝ :=
  clipVec (fun v ↦ (1 - w₄) * pos₁ v + w₄ * pos₂ v) 0 1

/-- Definitional unfolding of `csReplaceMove`. -/
theorem csReplaceMove_def {d : ℕ} (w₄ : ℝ) (pos₁ pos₂ : Fin d → ℝ) :
    csReplaceMove w₄ pos₁ pos₂ =
      clipVec (fun v ↦ (1 - w₄) * pos₁ v + w₄ * pos₂ v) 0 1 := by rw [csReplaceMove]

/-- `csReplaceMove` always lies in `unitBox d`. -/
theorem csReplaceMove_mem_unitBox {d : ℕ} (w₄ : ℝ) (pos₁ pos₂ : Fin d → ℝ) :
    csReplaceMove w₄ pos₁ pos₂ ∈ unitBox d := by rw [csReplaceMove_def]; exact clipVec_mem_unitBox _

/-- When `w₄ ∈ [0, 1]` and `pos₁, pos₂ ∈ unitBox d`, `csReplaceMove` requires no active
clipping because it is a convex combination inside `[0, 1]^d`. -/
theorem csReplaceMove_eq_convex {d : ℕ} {w₄ : ℝ} (hw : w₄ ∈ Set.Icc (0 : ℝ) 1)
    {pos₁ pos₂ : Fin d → ℝ} (h₁ : pos₁ ∈ unitBox d) (h₂ : pos₂ ∈ unitBox d) :
    csReplaceMove w₄ pos₁ pos₂ = fun v ↦ (1 - w₄) * pos₁ v + w₄ * pos₂ v := by
  rw [csReplaceMove_def]
  refine clipVec_eq_self_of_mem_unitBox (mem_unitBox_iff.mpr fun v ↦ ?_)
  have hv₁ := mem_unitBox_iff.mp h₁ v
  have hv₂ := mem_unitBox_iff.mp h₂ v
  refine ⟨by nlinarith [hw.1, hw.2, hv₁.1, hv₂.1], by nlinarith [hw.1, hw.2, hv₁.2, hv₂.2]⟩

/-- CS greedy selection among three temporary positions `(c₁, c₂, c₃)` (`L1366–1370`). -/
def csSelectBest {α β : Type*} [LinearOrder β] (obj : α → β) (c₁ c₂ c₃ : α) : α :=
  bestOfTwo obj (bestOfTwo obj c₂ c₁) c₃

/-- Definitional unfolding of `csSelectBest`. -/
theorem csSelectBest_def {α β : Type*} [LinearOrder β] (obj : α → β) (c₁ c₂ c₃ : α) :
    csSelectBest obj c₁ c₂ c₃ = bestOfTwo obj (bestOfTwo obj c₂ c₁) c₃ := by rw [csSelectBest]

/-- `csSelectBest` achieves at least the objective of `c₁`. -/
theorem le_obj_csSelectBest_one {α β : Type*} [LinearOrder β] (obj : α → β) (c₁ c₂ c₃ : α) :
    obj c₁ ≤ obj (csSelectBest obj c₁ c₂ c₃) := by
  rw [csSelectBest_def]
  exact le_trans (le_obj_bestOfTwo_right obj c₂ c₁) (le_obj_bestOfTwo_left obj _ c₃)

/-- `csSelectBest` achieves at least the objective of `c₂`. -/
theorem le_obj_csSelectBest_two {α β : Type*} [LinearOrder β] (obj : α → β) (c₁ c₂ c₃ : α) :
    obj c₂ ≤ obj (csSelectBest obj c₁ c₂ c₃) := by
  rw [csSelectBest_def]
  exact le_trans (le_obj_bestOfTwo_left obj c₂ c₁) (le_obj_bestOfTwo_left obj _ c₃)

/-- `csSelectBest` achieves at least the objective of `c₃`. -/
theorem le_obj_csSelectBest_three {α β : Type*} [LinearOrder β] (obj : α → β) (c₁ c₂ c₃ : α) :
    obj c₃ ≤ obj (csSelectBest obj c₁ c₂ c₃) := by
  rw [csSelectBest_def]; exact le_obj_bestOfTwo_right obj _ c₃

/-- One iteration of Algorithm 4 updating all `N_S` cuckoo nests. -/
noncomputable def csStep {N_S d : ℕ} {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : Fin N_S → ℝ)
    (partner : Fin N_S → Fin N_S) (pop : Fin N_S → Fin d → ℝ) : Fin N_S → Fin d → ℝ :=
  let cs₁ : Fin N_S → Fin d → ℝ := fun i ↦ csLevyMove k2 (w₁ i) (pop i)
  let cs₂ : Fin N_S → Fin d → ℝ := fun i ↦ bestOfTwo obj (pop i) (cs₁ i)
  let cs₃ : Fin N_S → Fin d → ℝ := fun i ↦ csReplaceMove (w₄ i) (cs₂ i) (cs₂ (partner i))
  fun i ↦ csSelectBest obj (cs₁ i) (cs₂ i) (cs₃ i)

/-- Every cuckoo's objective is non-decreasing under `csStep`. -/
theorem le_obj_csStep {N_S d : ℕ} {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : Fin N_S → ℝ)
    (partner : Fin N_S → Fin N_S) (pop : Fin N_S → Fin d → ℝ) (i : Fin N_S) :
    obj (pop i) ≤ obj (csStep obj k2 w₁ w₄ partner pop i) := by
  dsimp [csStep]
  exact le_trans (le_obj_bestOfTwo_left obj (pop i) _) (le_obj_csSelectBest_two obj _ _ _)

/-- Cuckoo population trajectory along Algorithm 4 at iteration `q`. -/
noncomputable def csPopulationRun {N_S d : ℕ} {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : ℕ → Fin N_S → ℝ)
    (partner : ℕ → Fin N_S → Fin N_S) (pop0 : Fin N_S → Fin d → ℝ) :
    ℕ → Fin N_S → Fin d → ℝ
  | 0 => pop0
  | q + 1 => csStep obj k2 (w₁ q) (w₄ q) (partner q)
      (csPopulationRun obj k2 w₁ w₄ partner pop0 q)

/-- Best cuckoo trajectory along Algorithm 4 at iteration `q`. -/
noncomputable def csBestRun {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : ℕ → Fin N_S → ℝ)
    (partner : ℕ → Fin N_S → Fin N_S) (pop0 : Fin N_S → Fin d → ℝ) (q : ℕ) :
    Fin d → ℝ :=
  bestSelectNonempty obj (csPopulationRun obj k2 w₁ w₄ partner pop0 q)

/-- If initial nests lie in `unitBox d`, all cuckoo positions remain in `unitBox d` for all
iterations `q`. -/
theorem csPopulationRun_mem_unitBox {N_S d : ℕ} {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : ℕ → Fin N_S → ℝ)
    (partner : ℕ → Fin N_S → Fin N_S) {pop0 : Fin N_S → Fin d → ℝ}
    (h0 : ∀ i, pop0 i ∈ unitBox d) :
    ∀ q i, csPopulationRun obj k2 w₁ w₄ partner pop0 q i ∈ unitBox d
  | 0, i => h0 i
  | q + 1, i => by
    have ih := csPopulationRun_mem_unitBox obj k2 w₁ w₄ partner h0 q
    dsimp [csPopulationRun, csStep]; rw [csSelectBest_def]
    refine bestOfTwo_prop obj (· ∈ unitBox d) ?_ (csReplaceMove_mem_unitBox _ _ _)
    exact bestOfTwo_prop obj (· ∈ unitBox d)
      (bestOfTwo_prop obj (· ∈ unitBox d) (ih i) (csLevyMove_mem_unitBox _ _ _))
      (csLevyMove_mem_unitBox _ _ _)

/-- Every cuckoo's objective is monotone non-decreasing across iterations of Algorithm 4. -/
theorem csPopulationRun_obj_monotone {N_S d : ℕ} {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : ℕ → Fin N_S → ℝ)
    (partner : ℕ → Fin N_S → Fin N_S) (pop0 : Fin N_S → Fin d → ℝ) (i : Fin N_S) :
    Monotone (fun q ↦ obj (csPopulationRun obj k2 w₁ w₄ partner pop0 q i)) :=
  monotone_nat_of_le_succ fun q ↦
    le_obj_csStep obj k2 (w₁ q) (w₄ q) (partner q) (csPopulationRun obj k2 w₁ w₄ partner pop0 q) i

/-- The best-cuckoo objective is monotone non-decreasing across iterations of Algorithm 4. -/
theorem csBestRun_obj_monotone {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : ℕ → Fin N_S → ℝ)
    (partner : ℕ → Fin N_S → Fin N_S) (pop0 : Fin N_S → Fin d → ℝ) :
    Monotone (fun q ↦ obj (csBestRun obj k2 w₁ w₄ partner pop0 q)) :=
  monotone_nat_of_le_succ fun q ↦ bestSelectNonempty_mono obj fun i ↦
    csPopulationRun_obj_monotone obj k2 w₁ w₄ partner pop0 i (Nat.le_succ q)

/-- At iteration `0`, `csBestRun` achieves at least the objective of every initial cuckoo. -/
theorem le_obj_csBestRun_zero {N_S d : ℕ} [NeZero N_S] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k2 : ℝ) (w₁ w₄ : ℕ → Fin N_S → ℝ)
    (partner : ℕ → Fin N_S → Fin N_S) (pop0 : Fin N_S → Fin d → ℝ) (i : Fin N_S) :
    obj (pop0 i) ≤ obj (csBestRun obj k2 w₁ w₄ partner pop0 0) := by
  rw [csBestRun, csPopulationRun]; exact le_obj_bestSelectNonempty obj pop0 i

end CS

/-! ### Section IV.B.5: FA-$\alpha$HP (`\eqref{eq_FA_move}`, Alg. 5) -/

section FA

/-- Squared Euclidean distance `\Upsilon_{i,j,q}^{FA} = ‖a_i - a_j‖^2` (`L1449`). -/
def faSqDist {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ v : Fin d, (a v - b v) ^ 2

/-- Definitional unfolding of `faSqDist`. -/
theorem faSqDist_def {d : ℕ} (a b : Fin d → ℝ) :
    faSqDist a b = ∑ v : Fin d, (a v - b v) ^ 2 := by rw [faSqDist]

/-- `faSqDist a b` is always nonnegative. -/
theorem faSqDist_nonneg {d : ℕ} (a b : Fin d → ℝ) : 0 ≤ faSqDist a b := by
  rw [faSqDist_def]; exact Finset.sum_nonneg fun v _ ↦ sq_nonneg _

/-- `faSqDist a a = 0`. -/
@[simp]
theorem faSqDist_self {d : ℕ} (a : Fin d → ℝ) : faSqDist a a = 0 := by rw [faSqDist_def]; simp

/-- Symmetry of `faSqDist`. -/
theorem faSqDist_symm {d : ℕ} (a b : Fin d → ℝ) : faSqDist a b = faSqDist b a := by
  rw [faSqDist_def, faSqDist_def]; refine Finset.sum_congr rfl fun v _ ↦ ?_; ring

/-- Firefly attractiveness factor `exp(-k1 * dSq)` (`\eqref{eq_FA_move}`). -/
noncomputable def faAttractiveness (k1 dSq : ℝ) : ℝ := Real.exp (-k1 * dSq)

/-- Definitional unfolding of `faAttractiveness`. -/
theorem faAttractiveness_def (k1 dSq : ℝ) :
    faAttractiveness k1 dSq = Real.exp (-k1 * dSq) := by rw [faAttractiveness]

/-- Strict positivity of `faAttractiveness`. -/
theorem faAttractiveness_pos (k1 dSq : ℝ) : 0 < faAttractiveness k1 dSq := by
  rw [faAttractiveness_def]; exact Real.exp_pos _

/-- When `0 ≤ k1` and `0 ≤ dSq`, `faAttractiveness k1 dSq ≤ 1`. -/
theorem faAttractiveness_le_one {k1 dSq : ℝ} (hk1 : 0 ≤ k1) (hd : 0 ≤ dSq) :
    faAttractiveness k1 dSq ≤ 1 := by
  rw [faAttractiveness_def, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk1) hd

/-- Unclipped FA firefly move `\eqref{eq_FA_move}` from `ai` toward mating partner `aj`. -/
noncomputable def faMove {d : ℕ} (k1 k2 : ℝ) (q : ℕ) (w ai aj : Fin d → ℝ) : Fin d → ℝ :=
  fun v ↦ ai v + faAttractiveness k1 (faSqDist ai aj) * (aj v - ai v) + k2 ^ q * w v

/-- Definitional unfolding of `faMove`. -/
theorem faMove_def {d : ℕ} (k1 k2 : ℝ) (q : ℕ) (w ai aj : Fin d → ℝ) :
    faMove k1 k2 q w ai aj =
      fun v ↦ ai v + faAttractiveness k1 (faSqDist ai aj) * (aj v - ai v) + k2 ^ q * w v := by
  funext v; rw [faMove]

/-- Clipped FA firefly move to `[0, 1]^d` per footnote 2 (`L1104`). -/
noncomputable def faMoveClipped {d : ℕ} (k1 k2 : ℝ) (q : ℕ) (w ai aj : Fin d → ℝ) : Fin d → ℝ :=
  clipVec (faMove k1 k2 q w ai aj) 0 1

/-- Definitional unfolding of `faMoveClipped`. -/
theorem faMoveClipped_def {d : ℕ} (k1 k2 : ℝ) (q : ℕ) (w ai aj : Fin d → ℝ) :
    faMoveClipped k1 k2 q w ai aj = clipVec (faMove k1 k2 q w ai aj) 0 1 := by
  rw [faMoveClipped]

/-- `faMoveClipped` always lies in `unitBox d`. -/
theorem faMoveClipped_mem_unitBox {d : ℕ} (k1 k2 : ℝ) (q : ℕ) (w ai aj : Fin d → ℝ) :
    faMoveClipped k1 k2 q w ai aj ∈ unitBox d := by
  rw [faMoveClipped_def]; exact clipVec_mem_unitBox _

/-- With zero noise (`w = 0`), `faMove` is an exact convex combination of `ai` and `aj`. -/
theorem faMove_eq_convex_of_zero_noise {d : ℕ} (k1 k2 : ℝ) (q : ℕ) (ai aj : Fin d → ℝ)
    (v : Fin d) :
    faMove k1 k2 q 0 ai aj v =
      (1 - faAttractiveness k1 (faSqDist ai aj)) * ai v +
        faAttractiveness k1 (faSqDist ai aj) * aj v := by
  rw [faMove_def]; simp only [Pi.zero_apply, mul_zero, add_zero]; ring

/-- When `0 ≤ k1`, `w = 0`, and `ai, aj ∈ unitBox d`, unclipped `faMove` remains in `unitBox d`
by convexity without needing clipping. -/
theorem faMove_mem_unitBox_of_zero_noise {d : ℕ} {k1 : ℝ} (hk1 : 0 ≤ k1) (k2 : ℝ) (q : ℕ)
    {ai aj : Fin d → ℝ} (hi : ai ∈ unitBox d) (hj : aj ∈ unitBox d) :
    faMove k1 k2 q 0 ai aj ∈ unitBox d := by
  rw [mem_unitBox_iff]
  intro v
  rw [faMove_eq_convex_of_zero_noise]
  have hγ_pos : 0 < faAttractiveness k1 (faSqDist ai aj) := faAttractiveness_pos _ _
  have hγ_le : faAttractiveness k1 (faSqDist ai aj) ≤ 1 :=
    faAttractiveness_le_one hk1 (faSqDist_nonneg ai aj)
  have hvi := mem_unitBox_iff.mp hi v
  have hvj := mem_unitBox_iff.mp hj v
  exact ⟨by nlinarith [hγ_pos, hγ_le, hvi.1, hvj.1], by nlinarith [hγ_pos, hγ_le, hvi.2, hvj.2]⟩

/-- When `0 ≤ k1`, `k2 = 0`, `0 < q`, and `ai, aj ∈ unitBox d`, unclipped `faMove` remains in
`unitBox d` by convexity without needing clipping. -/
theorem faMove_mem_unitBox_of_zero_damp {d : ℕ} {k1 : ℝ} (hk1 : 0 ≤ k1) {q : ℕ}
    (hq : 0 < q) (w : Fin d → ℝ) {ai aj : Fin d → ℝ}
    (hi : ai ∈ unitBox d) (hj : aj ∈ unitBox d) :
    faMove k1 0 q w ai aj ∈ unitBox d := by
  have heq : faMove k1 0 q w ai aj = faMove k1 0 q 0 ai aj := by
    ext v; rw [faMove_def, faMove_def]
    simp only [zero_pow hq.ne', zero_mul, Pi.zero_apply, mul_zero]
  rw [heq]; exact faMove_mem_unitBox_of_zero_noise hk1 0 q hi hj

/-- When `0 ≤ k1`, `w = 0`, and `ai, aj ∈ unitBox d`, `faMoveClipped` coincides with unclipped
`faMove`. -/
theorem faMoveClipped_eq_of_zero_noise {d : ℕ} {k1 : ℝ} (hk1 : 0 ≤ k1) (k2 : ℝ) (q : ℕ)
    {ai aj : Fin d → ℝ} (hi : ai ∈ unitBox d) (hj : aj ∈ unitBox d) :
    faMoveClipped k1 k2 q 0 ai aj = faMove k1 k2 q 0 ai aj := by
  rw [faMoveClipped_def]
  exact clipVec_eq_self_of_mem_unitBox (faMove_mem_unitBox_of_zero_noise hk1 k2 q hi hj)

private noncomputable def faTupleRun {m d : ℕ} [NeZero m] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k1 k2 : ℝ) (w : ℕ → Fin m → Fin m → Fin d → ℝ)
    (pop0 : Fin m → Fin d → ℝ) : ℕ → (Fin m → Fin d → ℝ) × (Fin d → ℝ)
  | 0 => (pop0, bestSelectNonempty obj pop0)
  | q + 1 =>
    let (pop, best) := faTupleRun obj k1 k2 w pop0 q
    let pop' : Fin m → Fin d → ℝ := fun i ↦
      bestSelectNonempty obj fun j ↦ faMoveClipped k1 k2 (q + 1) (w q i j) (pop i) (pop j)
    (pop', bestSelect obj best pop')

/-- Firefly population along Algorithm 5 at iteration `q`. -/
noncomputable def faFirefliesRun {m d : ℕ} [NeZero m] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k1 k2 : ℝ) (w : ℕ → Fin m → Fin m → Fin d → ℝ)
    (pop0 : Fin m → Fin d → ℝ) (q : ℕ) : Fin m → Fin d → ℝ :=
  (faTupleRun obj k1 k2 w pop0 q).1

/-- Best firefly position along Algorithm 5 at iteration `q`. -/
noncomputable def faBestRun {m d : ℕ} [NeZero m] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k1 k2 : ℝ) (w : ℕ → Fin m → Fin m → Fin d → ℝ)
    (pop0 : Fin m → Fin d → ℝ) (q : ℕ) : Fin d → ℝ :=
  (faTupleRun obj k1 k2 w pop0 q).2

/-- After every Algorithm 5 iteration `q + 1`, all firefly positions lie in `unitBox d`. -/
theorem faFirefliesRun_succ_mem_unitBox {m d : ℕ} [NeZero m] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k1 k2 : ℝ) (w : ℕ → Fin m → Fin m → Fin d → ℝ)
    (pop0 : Fin m → Fin d → ℝ) (q : ℕ) (i : Fin m) :
    faFirefliesRun obj k1 k2 w pop0 (q + 1) i ∈ unitBox d :=
  bestSelectNonempty_prop obj (· ∈ unitBox d) _ fun _ ↦ faMoveClipped_mem_unitBox _ _ _ _ _ _

/-- The best-firefly objective is monotone non-decreasing across iterations of Algorithm 5. -/
theorem faBestRun_obj_monotone {m d : ℕ} [NeZero m] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k1 k2 : ℝ) (w : ℕ → Fin m → Fin m → Fin d → ℝ)
    (pop0 : Fin m → Fin d → ℝ) :
    Monotone (fun q ↦ obj (faBestRun obj k1 k2 w pop0 q)) :=
  monotone_nat_of_le_succ fun q ↦ le_obj_bestSelect_init obj (faBestRun obj k1 k2 w pop0 q) _

/-- At iteration `0`, `faBestRun` achieves at least the objective of every initial firefly. -/
theorem le_obj_faBestRun_zero {m d : ℕ} [NeZero m] {β : Type*} [LinearOrder β]
    (obj : (Fin d → ℝ) → β) (k1 k2 : ℝ) (w : ℕ → Fin m → Fin m → Fin d → ℝ)
    (pop0 : Fin m → Fin d → ℝ) (i : Fin m) :
    obj (pop0 i) ≤ obj (faBestRun obj k1 k2 w pop0 0) := by
  rw [faBestRun, faTupleRun]; exact le_obj_bestSelectNonempty obj pop0 i

end FA

end Papers.arxiv_2207_08588

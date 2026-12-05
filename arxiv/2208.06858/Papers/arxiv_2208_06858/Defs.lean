module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Cooperative Guessing Games, Cube Families, and Hat Conjectures

This module formalizes cooperative guessing games, direct and inductive strategies with their
winning-set-preserving equivalence, uniform winning probabilities, dictator, intersecting, and
balanced monotone families on `{0, 1}^n`, monotonicity and limits, and the three nested open
conjectures (Levine's hat conjecture, its intersecting-family strengthening, and its
balanced-monotone strengthening), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset Filter

section Strategies

/-- A direct strategy for `t` players over `(B, 𝒲)`: each player `i` inspects all hats `j ≠ i`
and chooses a set from `𝒲`. -/
abbrev DirectStrategy (B : Type*) (𝒲 : Finset (Finset B)) (t : ℕ) : Type _ :=
  (i : Fin t) → ({j : Fin t // j ≠ i} → B) → {W : Finset B // W ∈ 𝒲}

/-- The winning set of a direct strategy `f` in `Fin t → B`. -/
noncomputable def DirectStrategy.winningSet {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t : ℕ} (f : DirectStrategy B 𝒲 t) : Finset (Fin t → B) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin t, x i ∈ (f i (fun j ↦ x j.1)).1

/-- Definitional expansion of `DirectStrategy.winningSet`. -/
theorem DirectStrategy.winningSet_def {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t : ℕ} (f : DirectStrategy B 𝒲 t) :
    f.winningSet = Finset.univ.filter fun x ↦ ∀ i : Fin t, x i ∈ (f i (fun j ↦ x j.1)).1 := by
  rfl

/-- Membership characterization for `DirectStrategy.winningSet`. -/
@[simp]
theorem DirectStrategy.mem_winningSet_iff {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t : ℕ} {f : DirectStrategy B 𝒲 t} {x : Fin t → B} :
    x ∈ f.winningSet ↔ ∀ i : Fin t, x i ∈ (f i (fun j ↦ x j.1)).1 := by
  rw [DirectStrategy.winningSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- The finset of all winning sets achievable by direct `t`-player strategies over `(B, 𝒲)`. -/
noncomputable def winningSetFamily (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) : Finset (Finset (Fin t → B)) := by
  classical
  exact (Finset.univ : Finset (DirectStrategy B 𝒲 t)).image DirectStrategy.winningSet

/-- Membership characterization for `winningSetFamily`. -/
@[simp]
theorem mem_winningSetFamily_iff {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t : ℕ} {S : Finset (Fin t → B)} :
    S ∈ winningSetFamily B 𝒲 t ↔ ∃ f : DirectStrategy B 𝒲 t, f.winningSet = S := by
  classical
  change S ∈ (Finset.univ : Finset (DirectStrategy B 𝒲 t)).image
    DirectStrategy.winningSet ↔ _
  simp

/-- Definitional expansion of `winningSetFamily`. -/
theorem winningSetFamily_def (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) :
    (winningSetFamily B 𝒲 t : Set (Finset (Fin t → B))) =
      Set.range (DirectStrategy.winningSet (B := B) (𝒲 := 𝒲) (t := t)) := by
  ext S
  rw [Finset.mem_coe, Set.mem_range, mem_winningSetFamily_iff]

/-- If `𝒲` is nonempty, then `winningSetFamily B 𝒲 t` is nonempty for all `t`. -/
theorem winningSetFamily_nonempty {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} (h𝒲 : 𝒲.Nonempty) (t : ℕ) :
    (winningSetFamily B 𝒲 t).Nonempty := by
  obtain ⟨W₀, hW₀⟩ := h𝒲
  let f : DirectStrategy B 𝒲 t := fun _ _ ↦ ⟨W₀, hW₀⟩
  exact ⟨f.winningSet, mem_winningSetFamily_iff.mpr ⟨f, rfl⟩⟩

/-- When `B` is nonempty, `1 ≤ t`, and `𝒲 = ∅`, no winning sets exist. -/
theorem winningSetFamily_eq_empty_of_empty {B : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] {t : ℕ} (ht : 1 ≤ t) : winningSetFamily B ∅ t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨f, _⟩ := mem_winningSetFamily_iff.mp hS
  obtain ⟨b⟩ := ‹Nonempty B›
  exact Finset.notMem_empty _ (f ⟨0, ht⟩ (fun _ ↦ b)).2

/-- Monotonicity of `winningSetFamily` with respect to inclusion of `𝒲`. -/
theorem winningSetFamily_mono {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲₁ 𝒲₂ : Finset (Finset B)} (hsub : 𝒲₁ ⊆ 𝒲₂) (t : ℕ) :
    winningSetFamily B 𝒲₁ t ⊆ winningSetFamily B 𝒲₂ t := by
  intro S hS
  obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hS
  refine mem_winningSetFamily_iff.mpr ⟨fun i g ↦ ⟨(f i g).1, hsub (f i g).2⟩, ?_⟩
  ext x
  simp

section Inductive

universe u

/-- Inductive strategy for `t` players over `(B, 𝒲)`. -/
@[expose]
def IndStrategy (B : Type u) (𝒲 : Finset (Finset B)) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | 1 => {W : Finset B // W ∈ 𝒲}
  | k + 2 => (B → IndStrategy B 𝒲 (k + 1)) × ((Fin (k + 1) → B) → {W : Finset B // W ∈ 𝒲})

end Inductive

/-- The winning set of an inductive strategy `s` in `Fin t → B`. -/
noncomputable def IndStrategy.winningSet {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} : {t : ℕ} → IndStrategy B 𝒲 t → Finset (Fin t → B)
  | 0, _ => Finset.univ
  | 1, w => Finset.univ.filter fun x ↦ x 0 ∈ w.1
  | k + 2, s =>
    Finset.univ.filter fun x ↦
      Fin.init x ∈ (s.1 (x (Fin.last (k + 1)))).winningSet ∧
        x (Fin.last (k + 1)) ∈ (s.2 (Fin.init x)).1

/-- For `t = 0`, every inductive strategy has `Finset.univ` as its winning set. -/
@[simp]
theorem IndStrategy.winningSet_zero {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} (s : IndStrategy B 𝒲 0) : s.winningSet = Finset.univ := by
  rfl

/-- Definitional expansion of `IndStrategy.winningSet` at `t = 1`. -/
theorem IndStrategy.winningSet_one_def {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} (w : IndStrategy B 𝒲 1) :
    w.winningSet = Finset.univ.filter fun x : Fin 1 → B ↦ x 0 ∈ w.1 := by
  rfl

/-- Membership characterization for `IndStrategy.winningSet` at `t = 1`. -/
@[simp]
theorem IndStrategy.mem_winningSet_one_iff {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {w : IndStrategy B 𝒲 1} {x : Fin 1 → B} :
    x ∈ w.winningSet ↔ x 0 ∈ w.1 := by
  rw [IndStrategy.winningSet_one_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Definitional expansion of `IndStrategy.winningSet` at `t = k + 2`. -/
theorem IndStrategy.winningSet_succ_def {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {k : ℕ} (s : IndStrategy B 𝒲 (k + 2)) :
    s.winningSet =
      Finset.univ.filter fun x : Fin (k + 2) → B ↦
        Fin.init x ∈ (s.1 (x (Fin.last (k + 1)))).winningSet ∧
          x (Fin.last (k + 1)) ∈ (s.2 (Fin.init x)).1 := by
  rfl

/-- Membership characterization for `IndStrategy.winningSet` at `t = k + 2`. -/
@[simp]
theorem IndStrategy.mem_winningSet_succ_iff {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {k : ℕ} {s : IndStrategy B 𝒲 (k + 2)} {x : Fin (k + 2) → B} :
    x ∈ s.winningSet ↔
      Fin.init x ∈ (s.1 (x (Fin.last (k + 1)))).winningSet ∧
        x (Fin.last (k + 1)) ∈ (s.2 (Fin.init x)).1 := by
  rw [IndStrategy.winningSet_succ_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

private theorem fin_one_eq_zero (i : Fin (0 + 1)) : i = 0 :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

private def directToInd {B : Type*} {𝒲 : Finset (Finset B)} :
    (k : ℕ) → DirectStrategy B 𝒲 (k + 1) → IndStrategy B 𝒲 (k + 1)
  | 0, f => f 0 (fun j ↦ (j.2 (fin_one_eq_zero j.1)).elim)
  | k + 1, f =>
    (fun b ↦ directToInd k fun i g ↦
      f i.castSucc fun j' ↦
        if h : j'.1 = Fin.last (k + 1) then b
        else g ⟨Fin.castPred j'.1 h, fun heq ↦ j'.2 (by
          have h1 : j'.1 = (Fin.castPred j'.1 h).castSucc := (Fin.castSucc_castPred j'.1 h).symm
          rw [h1, heq])⟩,
     fun x₁ ↦ f (Fin.last (k + 1)) fun j' ↦ x₁ (Fin.castPred j'.1 j'.2))

private def indToDirect {B : Type*} {𝒲 : Finset (Finset B)} :
    (k : ℕ) → IndStrategy B 𝒲 (k + 1) → DirectStrategy B 𝒲 (k + 1)
  | 0, w => fun _ _ ↦ w
  | k + 1, s => fun p g ↦
    Fin.lastCases
      (motive := fun q ↦ ({j' : Fin (k + 2) // j' ≠ q} → B) → {W : Finset B // W ∈ 𝒲})
      (fun g' ↦ s.2 fun j ↦ g' ⟨j.castSucc, Fin.castSucc_ne_last j⟩)
      (fun i g' ↦
        indToDirect k (s.1 (g' ⟨Fin.last (k + 1), (Fin.castSucc_ne_last i).symm⟩)) i
          fun j ↦ g' ⟨j.1.castSucc, fun heq ↦ j.2 (Fin.castSucc_inj.mp heq)⟩)
      p g

private theorem indToDirect_directToInd {B : Type*} {𝒲 : Finset (Finset B)} :
    ∀ (k : ℕ) (f : DirectStrategy B 𝒲 (k + 1)), indToDirect k (directToInd k f) = f
  | 0, f => by
    funext i g
    have hi : i = 0 := fin_one_eq_zero i
    subst hi
    dsimp only [indToDirect, directToInd]
    congr 1
    funext j
    exact (j.2 (fin_one_eq_zero j.1)).elim
  | k + 1, f => by
    funext p g
    induction p using Fin.lastCases with
    | last =>
      simp only [indToDirect, directToInd, Fin.lastCases_last]
      congr 1
    | cast i =>
      simp only [indToDirect, directToInd, Fin.lastCases_castSucc]
      rw [indToDirect_directToInd k]
      congr 1
      funext j'
      rcases j' with ⟨j', hj'⟩
      induction j' using Fin.lastCases with
      | last =>
        simp only [dite_true]
      | cast j =>
        have hne : j.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last j
        simp only [hne, dite_false]
        congr 1

private theorem directToInd_indToDirect {B : Type*} {𝒲 : Finset (Finset B)} :
    ∀ (k : ℕ) (s : IndStrategy B 𝒲 (k + 1)), directToInd k (indToDirect k s) = s
  | 0, _ => rfl
  | k + 1, (f₁, f₂) => by
    refine Prod.ext (funext fun x ↦ ?_) ?_
    · simp only [directToInd, indToDirect, Fin.lastCases_castSucc, dite_true]
      have hsub :
          (fun i g ↦ indToDirect k (f₁ x) i fun j ↦
            if h : j.1.castSucc = Fin.last (k + 1) then x
            else g ⟨Fin.castPred j.1.castSucc h, fun heq ↦ by
              apply j.2
              rwa [Fin.castPred_castSucc] at heq⟩) =
          indToDirect k (f₁ x) := by
        funext i g
        congr 1
        funext j
        have hne : j.1.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last j.1
        simp only [hne, dite_false]
        congr 1
      rw [hsub]
      exact directToInd_indToDirect k (f₁ x)
    · simp only [directToInd, indToDirect, Fin.lastCases_last]
      funext x₁; congr 1

/-- Canonical equivalence between `(k + 1)`-player direct strategies and inductive strategies. -/
def directIndEquiv {B : Type*} {𝒲 : Finset (Finset B)} (k : ℕ) :
    DirectStrategy B 𝒲 (k + 1) ≃ IndStrategy B 𝒲 (k + 1) where
  toFun := directToInd k
  invFun := indToDirect k
  left_inv := indToDirect_directToInd k
  right_inv := directToInd_indToDirect k

/-- Evaluation of `directIndEquiv 0` on a `1`-player direct strategy. -/
@[simp]
theorem directIndEquiv_zero_apply {B : Type*} {𝒲 : Finset (Finset B)}
    (f : DirectStrategy B 𝒲 1) :
    directIndEquiv 0 f = f 0 (fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim) := by
  rfl

/-- Evaluation of `(directIndEquiv 0).symm` on a `1`-player inductive strategy. -/
@[simp]
theorem directIndEquiv_symm_zero_apply {B : Type*} {𝒲 : Finset (Finset B)}
    (w : IndStrategy B 𝒲 1) (i : Fin 1) (g : {j : Fin 1 // j ≠ i} → B) :
    (directIndEquiv 0).symm w i g = w := by
  rfl

/-- Evaluation of the first component of `directIndEquiv (k + 1) f`. -/
theorem directIndEquiv_succ_fst {B : Type*} {𝒲 : Finset (Finset B)} {k : ℕ}
    (f : DirectStrategy B 𝒲 (k + 2)) (b : B) :
    (directIndEquiv (k + 1) f).1 b =
      directIndEquiv k fun i g ↦
        f i.castSucc fun j' ↦
          if h : j'.1 = Fin.last (k + 1) then b
          else g ⟨Fin.castPred j'.1 h, fun heq ↦ j'.2 (by
            have h1 : j'.1 = (Fin.castPred j'.1 h).castSucc := (Fin.castSucc_castPred j'.1 h).symm
            rw [h1, heq])⟩ := by
  rfl

/-- Evaluation of the second component of `directIndEquiv (k + 1) f`. -/
@[simp]
theorem directIndEquiv_succ_snd {B : Type*} {𝒲 : Finset (Finset B)} {k : ℕ}
    (f : DirectStrategy B 𝒲 (k + 2)) (x₁ : Fin (k + 1) → B) :
    (directIndEquiv (k + 1) f).2 x₁ =
      f (Fin.last (k + 1)) fun j' ↦ x₁ (Fin.castPred j'.1 j'.2) := by
  rfl

/-- `directIndEquiv` preserves winning sets. -/
@[simp]
theorem winningSet_directIndEquiv {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} :
    ∀ (k : ℕ) (f : DirectStrategy B 𝒲 (k + 1)),
      (directIndEquiv k f).winningSet = f.winningSet
  | 0, f => by
    ext x
    rw [IndStrategy.mem_winningSet_one_iff, directIndEquiv_zero_apply,
      DirectStrategy.mem_winningSet_iff]
    constructor
    · intro h i
      have hi : i = 0 := fin_one_eq_zero i
      subst hi
      have harg : (fun j : {j : Fin (0 + 1) // j ≠ 0} ↦ x j.1) =
          fun j ↦ (j.2 (fin_one_eq_zero j.1)).elim := by
        funext j; exact (j.2 (fin_one_eq_zero j.1)).elim
      rwa [harg]
    · intro h
      have h0 := h 0
      have harg : (fun j : {j : Fin (0 + 1) // j ≠ 0} ↦ (j.2 (fin_one_eq_zero j.1)).elim) =
          fun j ↦ x j.1 := by
        funext j; exact (j.2 (fin_one_eq_zero j.1)).elim
      rwa [harg]
  | k + 1, f => by
    ext x
    rw [IndStrategy.mem_winningSet_succ_iff, DirectStrategy.mem_winningSet_iff,
      Fin.forall_fin_succ']
    rw [directIndEquiv_succ_fst, winningSet_directIndEquiv k, DirectStrategy.mem_winningSet_iff,
      directIndEquiv_succ_snd]
    have h1 :
        (∀ i : Fin (k + 1),
          (Fin.init x) i ∈
            (f i.castSucc fun j' ↦
              if h : j'.1 = Fin.last (k + 1) then x (Fin.last (k + 1))
              else (Fin.init x) (Fin.castPred j'.1 h)).1) ↔
          ∀ i : Fin (k + 1), x i.castSucc ∈ (f i.castSucc fun j' ↦ x j'.1).1 := by
      refine forall_congr' fun i ↦ ?_
      have harg :
          (fun j' : {j' : Fin (k + 2) // j' ≠ i.castSucc} ↦
            if h : j'.1 = Fin.last (k + 1) then x (Fin.last (k + 1))
            else (Fin.init x) (Fin.castPred j'.1 h)) = fun j' ↦ x j'.1 := by
        funext j'
        by_cases h : j'.1 = Fin.last (k + 1) <;> simp [h, Fin.init, Fin.castSucc_castPred]
      rw [harg]
      rfl
    have h2 :
        (x (Fin.last (k + 1)) ∈
          (f (Fin.last (k + 1)) fun j' ↦ (Fin.init x) (Fin.castPred j'.1 j'.2)).1) ↔
          x (Fin.last (k + 1)) ∈ (f (Fin.last (k + 1)) fun j' ↦ x j'.1).1 := by
      have harg :
          (fun j' : {j' : Fin (k + 2) // j' ≠ Fin.last (k + 1)} ↦
            (Fin.init x) (Fin.castPred j'.1 j'.2)) = fun j' ↦ x j'.1 := by
        funext j'; simp [Fin.init, Fin.castSucc_castPred]
      rw [harg]
    rw [h1, h2]

/-- The inverse equivalence `(directIndEquiv k).symm` also preserves winning sets. -/
@[simp]
theorem winningSet_directIndEquiv_symm {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} (k : ℕ) (s : IndStrategy B 𝒲 (k + 1)) :
    ((directIndEquiv k).symm s).winningSet = s.winningSet := by
  rw [← winningSet_directIndEquiv k, (directIndEquiv k).apply_symm_apply]

/-- Characterization of `winningSetFamily` at `k + 1` via inductive strategies. -/
theorem mem_winningSetFamily_succ_iff {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {k : ℕ} {S : Finset (Fin (k + 1) → B)} :
    S ∈ winningSetFamily B 𝒲 (k + 1) ↔ ∃ s : IndStrategy B 𝒲 (k + 1), s.winningSet = S := by
  rw [mem_winningSetFamily_iff]
  exact ⟨fun ⟨f, h⟩ ↦ ⟨directIndEquiv k f, h ▸ winningSet_directIndEquiv k f⟩,
    fun ⟨s, h⟩ ↦ ⟨(directIndEquiv k).symm s, h ▸ winningSet_directIndEquiv_symm k s⟩⟩

end Strategies

section Probabilities

/-- The uniform probability of a finite subset `S` inside a finite type `Ω`. -/
noncomputable def unifProb {Ω : Type*} [Fintype Ω] (S : Finset Ω) : ℝ :=
  (S.card : ℝ) / (Fintype.card Ω : ℝ)

/-- Definitional expansion of `unifProb`. -/
theorem unifProb_def {Ω : Type*} [Fintype Ω] (S : Finset Ω) :
    unifProb S = (S.card : ℝ) / (Fintype.card Ω : ℝ) := by
  rfl

/-- Uniform probability is nonnegative. -/
theorem unifProb_nonneg {Ω : Type*} [Fintype Ω] (S : Finset Ω) : 0 ≤ unifProb S := by
  rw [unifProb_def]; positivity

/-- Uniform probability is at most `1`. -/
theorem unifProb_le_one {Ω : Type*} [Fintype Ω] (S : Finset Ω) : unifProb S ≤ 1 := by
  rw [unifProb_def]
  by_cases h : Fintype.card Ω = 0
  · simp [h]
  · rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_le_univ S

/-- Uniform probability is monotone under finset inclusion. -/
theorem unifProb_mono {Ω : Type*} [Fintype Ω] {S₁ S₂ : Finset Ω} (h : S₁ ⊆ S₂) :
    unifProb S₁ ≤ unifProb S₂ := by
  rw [unifProb_def, unifProb_def]
  gcongr

/-- Uniform probability of `Finset.univ` is `1` on nonempty finite types. -/
@[simp]
theorem unifProb_univ {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    unifProb (Finset.univ : Finset Ω) = 1 := by
  rw [unifProb_def, Finset.card_univ]
  exact div_self (by positivity)

/-- Uniform probability of `∅` is `0`. -/
@[simp]
theorem unifProb_empty {Ω : Type*} [Fintype Ω] : unifProb (∅ : Finset Ω) = 0 := by
  simp [unifProb_def]

/-- The maximum success probability of a `t`-player strategy over `(B, 𝒲)`. -/
noncomputable def gameProb (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) : ℝ :=
  sSup (unifProb '' (winningSetFamily B 𝒲 t : Set (Finset (Fin t → B))))

/-- Definitional expansion of `gameProb`. -/
theorem gameProb_def (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) :
    gameProb B 𝒲 t = sSup (unifProb '' (winningSetFamily B 𝒲 t : Set (Finset (Fin t → B)))) := by
  rfl

/-- `gameProb` is always nonnegative. -/
theorem gameProb_nonneg (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) : 0 ≤ gameProb B 𝒲 t := by
  rw [gameProb_def]
  exact Real.sSup_nonneg fun _ ⟨W, _, hW⟩ ↦ hW ▸ unifProb_nonneg W

/-- `gameProb` is always at most `1`. -/
theorem gameProb_le_one (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) : gameProb B 𝒲 t ≤ 1 := by
  rw [gameProb_def]
  exact Real.sSup_le (fun _ ⟨W, _, hW⟩ ↦ hW ▸ unifProb_le_one W) (by norm_num)

private theorem bddAbove_unifProb_winningSetFamily (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) :
    BddAbove (unifProb '' (winningSetFamily B 𝒲 t : Set (Finset (Fin t → B)))) :=
  ⟨1, fun _ ⟨W, _, hW⟩ ↦ hW ▸ unifProb_le_one W⟩

/-- Every winning set has uniform probability at most `gameProb`. -/
theorem unifProb_le_gameProb {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t : ℕ} {W : Finset (Fin t → B)}
    (hW : W ∈ winningSetFamily B 𝒲 t) :
    unifProb W ≤ gameProb B 𝒲 t := by
  rw [gameProb_def]
  exact le_csSup (bddAbove_unifProb_winningSetFamily B 𝒲 t) ⟨W, hW, rfl⟩

/-- When `winningSetFamily B 𝒲 t` is nonempty, some winning set achieves `gameProb`. -/
theorem exists_mem_winningSetFamily_unifProb_eq_gameProb {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t : ℕ} (hne : (winningSetFamily B 𝒲 t).Nonempty) :
    ∃ W ∈ winningSetFamily B 𝒲 t, unifProb W = gameProb B 𝒲 t := by
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image (winningSetFamily B 𝒲 t) unifProb hne
  refine ⟨W, hW, le_antisymm (unifProb_le_gameProb hW) ?_⟩
  rw [gameProb_def]
  exact csSup_le ⟨unifProb W, ⟨W, hW, rfl⟩⟩ fun _ ⟨W', hW', hEq⟩ ↦ hEq ▸ hmax W' hW'

/-- When `𝒲` is nonempty, some winning set achieves `gameProb`. -/
theorem exists_winningSet_unifProb_eq_gameProb {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} (h𝒲 : 𝒲.Nonempty) (t : ℕ) :
    ∃ W ∈ winningSetFamily B 𝒲 t, unifProb W = gameProb B 𝒲 t :=
  exists_mem_winningSetFamily_unifProb_eq_gameProb (winningSetFamily_nonempty h𝒲 t)

/-- When `1 ≤ t` and `𝒲 = ∅`, `gameProb B ∅ t = 0`. -/
theorem gameProb_empty_right (B : Type*) [Fintype B] [DecidableEq B] {t : ℕ} (ht : 1 ≤ t) :
    gameProb B ∅ t = 0 := by
  by_cases hB : Nonempty B
  · rw [gameProb_def, winningSetFamily_eq_empty_of_empty (B := B) ht, Finset.coe_empty,
      Set.image_empty, Real.sSup_empty]
  · rw [not_nonempty_iff] at hB
    rw [gameProb_def]
    have : IsEmpty (Fin t → B) := ⟨fun f ↦ hB.false (f ⟨0, ht⟩)⟩
    have himg : unifProb '' (winningSetFamily B ∅ t : Set (Finset (Fin t → B))) ⊆ {0} := by
      rintro _ ⟨W, _, rfl⟩; simp [unifProb_def]
    exact le_antisymm
      (Real.sSup_le (fun r hr ↦ (Set.mem_singleton_iff.mp (himg hr)).le) (le_refl 0))
      (Real.sSup_nonneg fun r hr ↦ (Set.mem_singleton_iff.mp (himg hr)).ge)

/-- `gameProb` is monotone with respect to enlarging the winning-set family `𝒲`. -/
theorem gameProb_mono_family {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲₁ 𝒲₂ : Finset (Finset B)} (hsub : 𝒲₁ ⊆ 𝒲₂) (t : ℕ) :
    gameProb B 𝒲₁ t ≤ gameProb B 𝒲₂ t := by
  by_cases hne : (winningSetFamily B 𝒲₁ t).Nonempty
  · obtain ⟨W, hW, hEq⟩ := exists_mem_winningSetFamily_unifProb_eq_gameProb hne
    exact hEq ▸ unifProb_le_gameProb (winningSetFamily_mono hsub t hW)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [gameProb_def, hne, Finset.coe_empty, Set.image_empty, Real.sSup_empty]
    exact gameProb_nonneg B 𝒲₂ t

/-- `gameProb` is monotone whenever every set in `𝒲₁` is contained in some set in `𝒲₂`. -/
theorem gameProb_le_of_forall_exists_subset {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲₁ 𝒲₂ : Finset (Finset B)} (hdom : ∀ W ∈ 𝒲₁, ∃ M ∈ 𝒲₂, W ⊆ M) (t : ℕ) :
    gameProb B 𝒲₁ t ≤ gameProb B 𝒲₂ t := by
  by_cases hne : (winningSetFamily B 𝒲₁ t).Nonempty
  · obtain ⟨W, hW, hEq⟩ := exists_mem_winningSetFamily_unifProb_eq_gameProb hne
    obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hW
    classical
    let f' : DirectStrategy B 𝒲₂ t := fun i g ↦
      ⟨(hdom (f i g).1 (f i g).2).choose, (hdom (f i g).1 (f i g).2).choose_spec.1⟩
    have hsub : f.winningSet ⊆ f'.winningSet := by
      intro x hx
      rw [DirectStrategy.mem_winningSet_iff] at hx ⊢
      intro i
      exact (hdom (f i (fun j ↦ x j.1)).1 (f i (fun j ↦ x j.1)).2).choose_spec.2 (hx i)
    rw [← hEq]
    exact (unifProb_mono hsub).trans
      (unifProb_le_gameProb (mem_winningSetFamily_iff.mpr ⟨f', rfl⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [gameProb_def, hne, Finset.coe_empty, Set.image_empty, Real.sSup_empty]
    exact gameProb_nonneg B 𝒲₂ t

private theorem gameProb_succ_le (B : Type*) [Fintype B] [DecidableEq B]
    (𝒲 : Finset (Finset B)) (t : ℕ) :
    gameProb B 𝒲 (t + 1) ≤ gameProb B 𝒲 t := by
  by_cases hne : (winningSetFamily B 𝒲 (t + 1)).Nonempty
  · obtain ⟨W, hW, hEq⟩ := exists_mem_winningSetFamily_unifProb_eq_gameProb hne
    obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hW
    by_cases hB : Nonempty B
    · have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by positivity
      let fb : B → DirectStrategy B 𝒲 t := fun b i g ↦
        f i.castSucc fun j' ↦
          if h : j'.1 = Fin.last t then b
          else g ⟨Fin.castPred j'.1 h, fun heq ↦ j'.2 (by
            have h1 : j'.1 = (Fin.castPred j'.1 h).castSucc := (Fin.castSucc_castPred j'.1 h).symm
            rw [h1, heq])⟩
      let e : (Fin (t + 1) → B) ≃ (Fin t → B) × B :=
        { toFun := fun z ↦ (Fin.init z, z (Fin.last t))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := Fin.snoc_init_self
          right_inv := fun _ ↦ Prod.ext (by simp) (by simp) }
      have hcard_le : f.winningSet.card ≤ ∑ b : B, (fb b).winningSet.card := by
        have hsub_prod :
            f.winningSet.map e.toEmbedding ⊆
              Finset.univ.biUnion fun b : B ↦ (fb b).winningSet ×ˢ {b} := by
          intro p hp
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hp
          rw [Finset.mem_biUnion]
          refine ⟨z (Fin.last t), Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, by simp [e]⟩⟩
          rw [DirectStrategy.mem_winningSet_iff] at hz ⊢
          intro i
          have harg :
              (fun j' : {j' : Fin (t + 1) // j' ≠ i.castSucc} ↦ z j'.1) =
                fun j' ↦
                  if h : j'.1 = Fin.last t then z (Fin.last t)
                  else (Fin.init z) (Fin.castPred j'.1 h) := by
            funext j'
            by_cases h : j'.1 = Fin.last t <;> simp [h, Fin.init, Fin.castSucc_castPred]
          dsimp [fb, e]
          rw [← harg]
          exact hz i.castSucc
        calc
          f.winningSet.card = (f.winningSet.map e.toEmbedding).card := (Finset.card_map _).symm
          _ ≤ (Finset.univ.biUnion fun b : B ↦ (fb b).winningSet ×ˢ {b}).card :=
            Finset.card_le_card hsub_prod
          _ ≤ ∑ b : B, ((fb b).winningSet ×ˢ {b}).card := Finset.card_biUnion_le
          _ = ∑ b : B, (fb b).winningSet.card :=
            Finset.sum_congr rfl fun b _ ↦ by simp
      have hcard_dom :
          Fintype.card (Fin (t + 1) → B) = Fintype.card (Fin t → B) * Fintype.card B := by
        simpa using Fintype.card_congr e
      have hprob_sum :
          unifProb f.winningSet ≤
            (∑ b : B, unifProb (fb b).winningSet) / (Fintype.card B : ℝ) := by
        rw [unifProb_def, hcard_dom, Nat.cast_mul]
        have h1 :
            (f.winningSet.card : ℝ) / ((Fintype.card (Fin t → B) : ℝ) * (Fintype.card B : ℝ)) ≤
              (∑ b : B, ((fb b).winningSet.card : ℝ)) /
                ((Fintype.card (Fin t → B) : ℝ) * (Fintype.card B : ℝ)) := by
          gcongr; exact_mod_cast hcard_le
        refine h1.trans_eq ?_
        simp only [unifProb_def, Finset.sum_div, div_div]
      have hprob_each :
          ∑ b : B, unifProb (fb b).winningSet ≤ ∑ _b : B, gameProb B 𝒲 t :=
        Finset.sum_le_sum fun b _ ↦
          unifProb_le_gameProb (mem_winningSetFamily_iff.mpr ⟨fb b, rfl⟩)
      rw [← hEq]
      refine hprob_sum.trans ((div_le_iff₀ hBpos).mpr ?_)
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hprob_each
    · rw [not_nonempty_iff] at hB
      have : IsEmpty (Fin (t + 1) → B) := ⟨fun x ↦ hB.false (x 0)⟩
      have h0 : unifProb f.winningSet = 0 := by simp [unifProb_def, Fintype.card_eq_zero]
      rw [← hEq, h0]
      exact gameProb_nonneg B 𝒲 t
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [gameProb_def, hne, Finset.coe_empty, Set.image_empty, Real.sSup_empty]
    exact gameProb_nonneg B 𝒲 t

/-- `gameProb` is antitone in the number of players `t`. -/
theorem antitone_gameProb (B : Type*) [Fintype B] [DecidableEq B] (𝒲 : Finset (Finset B)) :
    Antitone (gameProb B 𝒲) :=
  antitone_nat_of_succ_le (gameProb_succ_le B 𝒲)

/-- Antitonicity of `gameProb` for `t₁ ≤ t₂`. -/
theorem gameProb_antitone {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    gameProb B 𝒲 t₂ ≤ gameProb B 𝒲 t₁ :=
  antitone_gameProb B 𝒲 h

private theorem gameProb_le_of_prodEquiv {A B' C : Type*}
    [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B'] [Finite C] [Nonempty C]
    (e : B' ≃ A × C) {𝒲₁ : Finset (Finset A)} {𝒲₂ : Finset (Finset B')}
    (hlift : ∀ W ∈ 𝒲₁, (Finset.univ.filter fun b' : B' ↦ (e b').1 ∈ W) ∈ 𝒲₂) (t : ℕ) :
    gameProb A 𝒲₁ t ≤ gameProb B' 𝒲₂ t := by
  let _ : Fintype C := Fintype.ofFinite C
  by_cases hne : (winningSetFamily A 𝒲₁ t).Nonempty
  · obtain ⟨W₀, hW₀, hEq⟩ := exists_mem_winningSetFamily_unifProb_eq_gameProb hne
    obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hW₀
    let f' : DirectStrategy B' 𝒲₂ t := fun i g ↦
      ⟨Finset.univ.filter fun b' : B' ↦ (e b').1 ∈ (f i fun j ↦ (e (g j)).1).1,
        hlift _ (f i _).2⟩
    let E : (Fin t → B') ≃ (Fin t → A) × (Fin t → C) :=
      { toFun := fun z ↦ (fun i ↦ (e (z i)).1, fun i ↦ (e (z i)).2)
        invFun := fun p i ↦ e.symm (p.1 i, p.2 i)
        left_inv := fun z ↦ by funext i; exact e.symm_apply_apply (z i)
        right_inv := fun p ↦ Prod.ext (by funext i; simp) (by funext i; simp) }
    have hmap :
        f'.winningSet.map E.toEmbedding = f.winningSet ×ˢ (Finset.univ : Finset (Fin t → C)) := by
      ext p
      rw [Finset.mem_map, Finset.mem_product]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨?_, Finset.mem_univ _⟩
        rw [DirectStrategy.mem_winningSet_iff] at hz ⊢
        intro i; simpa [f', E] using hz i
      · rintro ⟨hp, _⟩
        refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
        rw [DirectStrategy.mem_winningSet_iff] at hp ⊢
        intro i; simpa [f', E] using hp i
    have hcard_win : f'.winningSet.card = f.winningSet.card * Fintype.card (Fin t → C) := by
      rw [← Finset.card_map E.toEmbedding, hmap, Finset.card_product, Finset.card_univ]
    have hcard_dom :
        Fintype.card (Fin t → B') = Fintype.card (Fin t → A) * Fintype.card (Fin t → C) := by
      simpa using Fintype.card_congr E
    have hCpos : (Fintype.card (Fin t → C) : ℝ) ≠ 0 := by positivity
    have hunif : unifProb f'.winningSet = unifProb f.winningSet := by
      rw [unifProb_def, unifProb_def, hcard_win, hcard_dom, Nat.cast_mul, Nat.cast_mul]
      exact mul_div_mul_right _ _ hCpos
    rw [← hEq, ← hunif]
    exact unifProb_le_gameProb (mem_winningSetFamily_iff.mpr ⟨f', rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [gameProb_def, hne, Finset.coe_empty, Set.image_empty, Real.sSup_empty]
    exact gameProb_nonneg B' 𝒲₂ t

end Probabilities

section CubeFamilies

/-- The `i`-th dictator family on `{0, 1}^n`: all Boolean `n`-tuples with `i`-th bit `true`. -/
def dictSet (n : ℕ) (i : Fin n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ x i = true

/-- Definitional expansion of `dictSet`. -/
theorem dictSet_def (n : ℕ) (i : Fin n) :
    dictSet n i = Finset.univ.filter fun x : Fin n → Bool ↦ x i = true := by
  rfl

/-- Membership characterization for `dictSet`. -/
@[simp]
theorem mem_dictSet_iff {n : ℕ} {i : Fin n} {x : Fin n → Bool} :
    x ∈ dictSet n i ↔ x i = true := by
  rw [dictSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Twice the size of any dictator set is `2 ^ n`. -/
theorem two_mul_card_dictSet {n : ℕ} (i : Fin n) : 2 * (dictSet n i).card = 2 ^ n := by
  let toggle : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x ↦ Function.update x i !(x i)
      invFun := fun x ↦ Function.update x i !(x i)
      left_inv := fun x ↦ by funext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun x ↦ by funext j; by_cases hj : j = i <;> simp [hj] }
  have hdisj : Disjoint (dictSet n i) ((dictSet n i).map toggle.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hxm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxm
    rw [mem_dictSet_iff] at hx hy
    simp [toggle, hy] at hx
  have hunion : dictSet n i ∪ (dictSet n i).map toggle.toEmbedding = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_univ,
      iff_true]
    by_cases hxi : x i = true
    · exact Or.inl (mem_dictSet_iff.mpr hxi)
    · refine Or.inr ⟨toggle x, mem_dictSet_iff.mpr ?_, toggle.apply_symm_apply x⟩
      simp [toggle, Bool.eq_false_iff.mpr hxi]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← Nat.two_mul] at hcard
  exact hcard

/-- The family of all dictator sets on `{0, 1}^n`. -/
def dictFamily (n : ℕ) : Finset (Finset (Fin n → Bool)) :=
  Finset.univ.image (dictSet n)

/-- Definitional expansion of `dictFamily`. -/
theorem dictFamily_def (n : ℕ) : dictFamily n = Finset.univ.image (dictSet n) := by
  rfl

/-- Membership characterization for `dictFamily`. -/
@[simp]
theorem mem_dictFamily_iff {n : ℕ} {W : Finset (Fin n → Bool)} :
    W ∈ dictFamily n ↔ ∃ i : Fin n, dictSet n i = W := by
  simp [dictFamily_def]

/-- `dictFamily 0` is empty. -/
@[simp]
theorem dictFamily_zero : dictFamily 0 = ∅ := by
  ext W; simp

/-- `dictFamily n` is nonempty when `1 ≤ n`. -/
theorem dictFamily_nonempty {n : ℕ} (hn : 1 ≤ n) : (dictFamily n).Nonempty :=
  ⟨dictSet n ⟨0, hn⟩, mem_dictFamily_iff.mpr ⟨⟨0, hn⟩, rfl⟩⟩

/-- Predicate asserting that `W ⊆ {0, 1}^n` is intersecting. -/
def IsIntersectingCube {n : ℕ} (W : Finset (Fin n → Bool)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∃ i : Fin n, x i = true ∧ y i = true

/-- Definitional expansion of `IsIntersectingCube`. -/
theorem isIntersectingCube_def {n : ℕ} (W : Finset (Fin n → Bool)) :
    IsIntersectingCube W ↔ ∀ x ∈ W, ∀ y ∈ W, ∃ i : Fin n, x i = true ∧ y i = true :=
  Iff.rfl

private theorem disjoint_bool_fun_iff {n : ℕ} {x y : Fin n → Bool} :
    Disjoint x y ↔ ∀ i : Fin n, ¬ (x i = true ∧ y i = true) := by
  rw [disjoint_iff]
  constructor
  · intro h i ⟨hxi, hyi⟩
    have := congrFun h i
    simp [hxi, hyi] at this
  · intro h
    funext i
    have hi := h i
    cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- Equivalence between `IsIntersectingCube` and Mathlib's `Set.Intersecting`. -/
theorem isIntersectingCube_iff_set_intersecting {n : ℕ} {W : Finset (Fin n → Bool)} :
    IsIntersectingCube W ↔ (W : Set (Fin n → Bool)).Intersecting := by
  rw [isIntersectingCube_def, Set.Intersecting]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [disjoint_bool_fun_iff]
  push Not
  rfl

/-- The finset of all intersecting families on `{0, 1}^n`. -/
def intersectingFamily (n : ℕ) : Finset (Finset (Fin n → Bool)) :=
  (Finset.univ : Finset (Fin n → Bool)).powerset.filter
    fun W ↦ ∀ x ∈ W, ∀ y ∈ W, ∃ i : Fin n, x i = true ∧ y i = true

private theorem intersectingFamily_eq (n : ℕ) :
    intersectingFamily n =
      (Finset.univ : Finset (Fin n → Bool)).powerset.filter
        fun W ↦ ∀ x ∈ W, ∀ y ∈ W, ∃ i : Fin n, x i = true ∧ y i = true := by
  rfl

/-- Membership characterization for `intersectingFamily`. -/
@[simp]
theorem mem_intersectingFamily_iff {n : ℕ} {W : Finset (Fin n → Bool)} :
    W ∈ intersectingFamily n ↔ IsIntersectingCube W := by
  rw [intersectingFamily_eq, Finset.mem_filter, Finset.mem_powerset,
    and_iff_right (Finset.subset_univ _), isIntersectingCube_def]

/-- Definitional expansion of `intersectingFamily`. -/
theorem intersectingFamily_def (n : ℕ) :
    (intersectingFamily n : Set (Finset (Fin n → Bool))) = {W | IsIntersectingCube W} := by
  ext W; simp

/-- `intersectingFamily n` is always nonempty because `∅` is vacuously intersecting. -/
theorem intersectingFamily_nonempty (n : ℕ) : (intersectingFamily n).Nonempty :=
  ⟨∅, mem_intersectingFamily_iff.mpr fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

/-- `intersectingFamily 0` is the singleton `{∅}`. -/
@[simp]
theorem intersectingFamily_zero : intersectingFamily 0 = {∅} := by
  ext W
  rw [mem_intersectingFamily_iff, Finset.mem_singleton, isIntersectingCube_def]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨i, _⟩ := h x hx x hx
    exact Fin.elim0 i
  · rintro rfl _ hx
    exact (Finset.notMem_empty _ hx).elim

/-- Predicate asserting that `W ⊆ {0, 1}^n` is balanced monotone. -/
def IsBalancedMonotoneCube {n : ℕ} (W : Finset (Fin n → Bool)) : Prop :=
  2 * W.card = 2 ^ n ∧ ∀ x ∈ W, ∀ y : Fin n → Bool, (∀ i, x i ≤ y i) → y ∈ W

/-- Definitional expansion of `IsBalancedMonotoneCube`. -/
theorem isBalancedMonotoneCube_def {n : ℕ} (W : Finset (Fin n → Bool)) :
    IsBalancedMonotoneCube W ↔
      2 * W.card = 2 ^ n ∧ ∀ x ∈ W, ∀ y : Fin n → Bool, (∀ i, x i ≤ y i) → y ∈ W :=
  Iff.rfl

/-- Equivalence between `IsBalancedMonotoneCube` and the half-size `IsUpperSet` form. -/
theorem isBalancedMonotoneCube_iff_isUpperSet {n : ℕ} {W : Finset (Fin n → Bool)} :
    IsBalancedMonotoneCube W ↔
      2 * W.card = Fintype.card (Fin n → Bool) ∧ IsUpperSet (W : Set (Fin n → Bool)) := by
  rw [isBalancedMonotoneCube_def, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact and_congr Iff.rfl ⟨fun h _ _ hxy hx ↦ h _ hx _ hxy, fun h _ hx _ hxy ↦ h hxy hx⟩

/-- The finset of all balanced monotone families on `{0, 1}^n`. -/
def balancedMonotoneFamily (n : ℕ) : Finset (Finset (Fin n → Bool)) :=
  (Finset.univ : Finset (Fin n → Bool)).powerset.filter
    fun W ↦ 2 * W.card = 2 ^ n ∧ ∀ x ∈ W, ∀ y : Fin n → Bool, (∀ i, x i ≤ y i) → y ∈ W

private theorem balancedMonotoneFamily_eq (n : ℕ) :
    balancedMonotoneFamily n =
      (Finset.univ : Finset (Fin n → Bool)).powerset.filter
        fun W ↦ 2 * W.card = 2 ^ n ∧ ∀ x ∈ W, ∀ y : Fin n → Bool, (∀ i, x i ≤ y i) → y ∈ W := by
  rfl

/-- Membership characterization for `balancedMonotoneFamily`. -/
@[simp]
theorem mem_balancedMonotoneFamily_iff {n : ℕ} {W : Finset (Fin n → Bool)} :
    W ∈ balancedMonotoneFamily n ↔ IsBalancedMonotoneCube W := by
  rw [balancedMonotoneFamily_eq, Finset.mem_filter, Finset.mem_powerset,
    and_iff_right (Finset.subset_univ _), isBalancedMonotoneCube_def]

/-- Definitional expansion of `balancedMonotoneFamily`. -/
theorem balancedMonotoneFamily_def (n : ℕ) :
    (balancedMonotoneFamily n : Set (Finset (Fin n → Bool))) =
      {W | IsBalancedMonotoneCube W} := by
  ext W; simp

/-- `balancedMonotoneFamily 0` is empty because `2 ^ 0 = 1` is odd. -/
@[simp]
theorem balancedMonotoneFamily_zero : balancedMonotoneFamily 0 = ∅ := by
  ext W
  simp only [mem_balancedMonotoneFamily_iff, isBalancedMonotoneCube_def, pow_zero,
    Finset.notMem_empty, iff_false, not_and]
  intro hcard; omega

/-- Every dictator set is intersecting. -/
theorem isIntersectingCube_dictSet {n : ℕ} (i : Fin n) : IsIntersectingCube (dictSet n i) :=
  fun _ hx _ hy ↦ ⟨i, mem_dictSet_iff.mp hx, mem_dictSet_iff.mp hy⟩

/-- Every dictator set is balanced monotone. -/
theorem isBalancedMonotoneCube_dictSet {n : ℕ} (i : Fin n) :
    IsBalancedMonotoneCube (dictSet n i) := by
  refine ⟨two_mul_card_dictSet i, fun x hx y hxy ↦ ?_⟩
  rw [mem_dictSet_iff] at hx ⊢
  have hle := hxy i
  rw [hx] at hle
  cases hy : y i
  · exfalso; rw [hy] at hle; exact absurd hle (by decide)
  · rfl

/-- `balancedMonotoneFamily n` is nonempty when `1 ≤ n`. -/
theorem balancedMonotoneFamily_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (balancedMonotoneFamily n).Nonempty :=
  ⟨dictSet n ⟨0, hn⟩, mem_balancedMonotoneFamily_iff.mpr (isBalancedMonotoneCube_dictSet ⟨0, hn⟩)⟩

/-- Every dictator family is an intersecting family. -/
theorem dictFamily_subset_intersectingFamily (n : ℕ) :
    dictFamily n ⊆ intersectingFamily n := by
  intro W hW
  obtain ⟨i, rfl⟩ := mem_dictFamily_iff.mp hW
  exact mem_intersectingFamily_iff.mpr (isIntersectingCube_dictSet i)

private theorem nontrivial_cube {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Fin n → Bool) := by
  refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun heq ↦ ?_⟩⟩
  have := congrFun heq ⟨0, hn⟩
  simp at this

/-- Every maximal intersecting family in `{0, 1}^n` (`1 ≤ n`) is balanced monotone. -/
theorem isBalancedMonotoneCube_of_maximal_intersecting {n : ℕ} (hn : 1 ≤ n)
    {M : Finset (Fin n → Bool)} (hM : IsIntersectingCube M)
    (hmax : ∀ T : Finset (Fin n → Bool), IsIntersectingCube T → M ⊆ T → M = T) :
    IsBalancedMonotoneCube M := by
  have : Nontrivial (Fin n → Bool) := nontrivial_cube hn
  have hM' : (M : Set (Fin n → Bool)).Intersecting :=
    isIntersectingCube_iff_set_intersecting.mp hM
  have hmax' :
      ∀ T : Finset (Fin n → Bool), (T : Set (Fin n → Bool)).Intersecting → M ⊆ T → M = T :=
    fun T hT hMT ↦ hmax T (isIntersectingCube_iff_set_intersecting.mpr hT) hMT
  exact isBalancedMonotoneCube_iff_isUpperSet.mpr
    ⟨(Set.Intersecting.is_max_iff_card_eq hM').mp hmax', hM'.isUpperSet' hmax'⟩

/-- Every intersecting family in `{0, 1}^n` (`1 ≤ n`) extends to a maximal intersecting family,
which is balanced monotone. -/
theorem exists_maximal_intersecting_superset {n : ℕ} (hn : 1 ≤ n)
    {W : Finset (Fin n → Bool)} (hW : IsIntersectingCube W) :
    ∃ M : Finset (Fin n → Bool),
      W ⊆ M ∧ IsIntersectingCube M ∧ (∀ T, IsIntersectingCube T → M ⊆ T → M = T) ∧
        IsBalancedMonotoneCube M := by
  have : Nontrivial (Fin n → Bool) := nontrivial_cube hn
  have hW' : (W : Set (Fin n → Bool)).Intersecting :=
    isIntersectingCube_iff_set_intersecting.mp hW
  obtain ⟨M, hWM, hcard, hM'⟩ := hW'.exists_card_eq
  have hM : IsIntersectingCube M := isIntersectingCube_iff_set_intersecting.mpr hM'
  have hmax : ∀ T : Finset (Fin n → Bool), IsIntersectingCube T → M ⊆ T → M = T :=
    fun T hT hMT ↦ (Set.Intersecting.is_max_iff_card_eq hM').mpr hcard T
      (isIntersectingCube_iff_set_intersecting.mp hT) hMT
  exact ⟨M, hWM, hM, hmax, isBalancedMonotoneCube_of_maximal_intersecting hn hM hmax⟩

end CubeFamilies

section CubeProbabilities

/-- Finite-cube optimal winning probability for the dictator game (`p_{dict}(t, n)`). -/
noncomputable def pDictFin (t n : ℕ) : ℝ :=
  gameProb (Fin n → Bool) (dictFamily n) t

/-- Finite-cube optimal winning probability for intersecting families
(`p_{intersecting}(t, n)`). -/
noncomputable def pIntersectingFin (t n : ℕ) : ℝ :=
  gameProb (Fin n → Bool) (intersectingFamily n) t

/-- Finite-cube optimal winning probability for balanced monotone families
(`p_{monotone}(t, n)`). -/
noncomputable def pMonotoneFin (t n : ℕ) : ℝ :=
  gameProb (Fin n → Bool) (balancedMonotoneFamily n) t

/-- Asymptotic winning probability `p_{dict}(t)` in Levine's hat problem. -/
noncomputable def pDict (t : ℕ) : ℝ := sSup (Set.range (pDictFin t))

/-- Asymptotic winning probability `p_{intersecting}(t)` for intersecting families. -/
noncomputable def pIntersecting (t : ℕ) : ℝ := sSup (Set.range (pIntersectingFin t))

/-- Asymptotic winning probability `p_{monotone}(t)` for balanced monotone families. -/
noncomputable def pMonotone (t : ℕ) : ℝ := sSup (Set.range (pMonotoneFin t))

/-- Definitional expansion of `pDictFin`. -/
theorem pDictFin_def (t n : ℕ) : pDictFin t n = gameProb (Fin n → Bool) (dictFamily n) t := by
  rfl

/-- Definitional expansion of `pIntersectingFin`. -/
theorem pIntersectingFin_def (t n : ℕ) :
    pIntersectingFin t n = gameProb (Fin n → Bool) (intersectingFamily n) t := by
  rfl

/-- Definitional expansion of `pMonotoneFin`. -/
theorem pMonotoneFin_def (t n : ℕ) :
    pMonotoneFin t n = gameProb (Fin n → Bool) (balancedMonotoneFamily n) t := by
  rfl

/-- Definitional expansion of `pDict`. -/
theorem pDict_def (t : ℕ) : pDict t = sSup (Set.range (pDictFin t)) := by rfl

/-- Definitional expansion of `pIntersecting`. -/
theorem pIntersecting_def (t : ℕ) : pIntersecting t = sSup (Set.range (pIntersectingFin t)) := by
  rfl

/-- Definitional expansion of `pMonotone`. -/
theorem pMonotone_def (t : ℕ) : pMonotone t = sSup (Set.range (pMonotoneFin t)) := by rfl

/-- `pDictFin t n` is nonnegative. -/
theorem pDictFin_nonneg (t n : ℕ) : 0 ≤ pDictFin t n := gameProb_nonneg _ _ _

/-- `pDictFin t n` is at most `1`. -/
theorem pDictFin_le_one (t n : ℕ) : pDictFin t n ≤ 1 := gameProb_le_one _ _ _

/-- `pIntersectingFin t n` is nonnegative. -/
theorem pIntersectingFin_nonneg (t n : ℕ) : 0 ≤ pIntersectingFin t n := gameProb_nonneg _ _ _

/-- `pIntersectingFin t n` is at most `1`. -/
theorem pIntersectingFin_le_one (t n : ℕ) : pIntersectingFin t n ≤ 1 := gameProb_le_one _ _ _

/-- `pMonotoneFin t n` is nonnegative. -/
theorem pMonotoneFin_nonneg (t n : ℕ) : 0 ≤ pMonotoneFin t n := gameProb_nonneg _ _ _

/-- `pMonotoneFin t n` is at most `1`. -/
theorem pMonotoneFin_le_one (t n : ℕ) : pMonotoneFin t n ≤ 1 := gameProb_le_one _ _ _

private def cubeDropEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv _ := Prod.ext (by simp) (by simp)

/-- `pDictFin t n` is monotone in `n`. -/
theorem monotone_pDictFin (t : ℕ) : Monotone (pDictFin t) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [pDictFin_def, pDictFin_def]
  refine gameProb_le_of_prodEquiv (cubeDropEquiv n) (fun W hW ↦ ?_) t
  obtain ⟨i, rfl⟩ := mem_dictFamily_iff.mp hW
  exact mem_dictFamily_iff.mpr ⟨i.castSucc, by ext y; simp [cubeDropEquiv, Fin.init]⟩

/-- `pIntersectingFin t n` is monotone in `n`. -/
theorem monotone_pIntersectingFin (t : ℕ) : Monotone (pIntersectingFin t) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [pIntersectingFin_def, pIntersectingFin_def]
  refine gameProb_le_of_prodEquiv (cubeDropEquiv n) (fun W hW ↦ ?_) t
  rw [mem_intersectingFamily_iff, isIntersectingCube_def] at hW ⊢
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  obtain ⟨i, hxi, hyi⟩ := hW _ hx.2 _ hy.2
  exact ⟨i.castSucc, hxi, hyi⟩

/-- `pMonotoneFin t n` is monotone in `n`. -/
theorem monotone_pMonotoneFin (t : ℕ) : Monotone (pMonotoneFin t) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [pMonotoneFin_def, pMonotoneFin_def]
  refine gameProb_le_of_prodEquiv (cubeDropEquiv n) (fun W hW ↦ ?_) t
  rw [mem_balancedMonotoneFamily_iff, isBalancedMonotoneCube_def] at hW ⊢
  refine ⟨?_, ?_⟩
  · let e := cubeDropEquiv n
    let liftW := Finset.univ.filter fun b' : Fin (n + 1) → Bool ↦ (e b').1 ∈ W
    have hmap : liftW.map e.toEmbedding = W ×ˢ (Finset.univ : Finset Bool) := by
      ext p
      simp only [liftW, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, Finset.mem_product, and_true]
      exact ⟨fun ⟨b', hb', hb'eq⟩ ↦ hb'eq ▸ hb',
        fun hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩⟩
    have hcard : liftW.card = W.card * 2 := by
      rw [← Finset.card_map e.toEmbedding, hmap, Finset.card_product, Finset.card_univ,
        Fintype.card_bool]
    change 2 * liftW.card = 2 ^ (n + 1)
    rw [hcard, pow_succ]
    linarith [hW.1]
  · intro x hx y hxy
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)] at hx ⊢
    exact hW.2 (cubeDropEquiv n x).1 hx (cubeDropEquiv n y).1 fun i ↦ hxy i.castSucc

/-- `pDictFin t n` converges to `pDict t` as `n → ∞`. -/
theorem tendsto_pDictFin (t : ℕ) : Filter.Tendsto (pDictFin t) Filter.atTop (nhds (pDict t)) := by
  rw [pDict_def]
  exact tendsto_atTop_ciSup (monotone_pDictFin t) ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ pDictFin_le_one t n⟩

/-- `pIntersectingFin t n` converges to `pIntersecting t` as `n → ∞`. -/
theorem tendsto_pIntersectingFin (t : ℕ) :
    Filter.Tendsto (pIntersectingFin t) Filter.atTop (nhds (pIntersecting t)) := by
  rw [pIntersecting_def]
  exact tendsto_atTop_ciSup (monotone_pIntersectingFin t)
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ pIntersectingFin_le_one t n⟩

/-- `pMonotoneFin t n` converges to `pMonotone t` as `n → ∞`. -/
theorem tendsto_pMonotoneFin (t : ℕ) :
    Filter.Tendsto (pMonotoneFin t) Filter.atTop (nhds (pMonotone t)) := by
  rw [pMonotone_def]
  exact tendsto_atTop_ciSup (monotone_pMonotoneFin t)
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ pMonotoneFin_le_one t n⟩

/-- `pDictFin t n ≤ pDict t` for all `t, n`. -/
theorem pDictFin_le_pDict (t n : ℕ) : pDictFin t n ≤ pDict t :=
  le_csSup ⟨1, fun _ ⟨m, hm⟩ ↦ hm ▸ pDictFin_le_one t m⟩ ⟨n, rfl⟩

/-- `pIntersectingFin t n ≤ pIntersecting t` for all `t, n`. -/
theorem pIntersectingFin_le_pIntersecting (t n : ℕ) : pIntersectingFin t n ≤ pIntersecting t :=
  le_csSup ⟨1, fun _ ⟨m, hm⟩ ↦ hm ▸ pIntersectingFin_le_one t m⟩ ⟨n, rfl⟩

/-- `pMonotoneFin t n ≤ pMonotone t` for all `t, n`. -/
theorem pMonotoneFin_le_pMonotone (t n : ℕ) : pMonotoneFin t n ≤ pMonotone t :=
  le_csSup ⟨1, fun _ ⟨m, hm⟩ ↦ hm ▸ pMonotoneFin_le_one t m⟩ ⟨n, rfl⟩

/-- `pDict t` is nonnegative. -/
theorem pDict_nonneg (t : ℕ) : 0 ≤ pDict t :=
  (pDictFin_nonneg t 0).trans (pDictFin_le_pDict t 0)

/-- `pDict t` is at most `1`. -/
theorem pDict_le_one (t : ℕ) : pDict t ≤ 1 :=
  csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ hn ▸ pDictFin_le_one t n

/-- `pIntersecting t` is nonnegative. -/
theorem pIntersecting_nonneg (t : ℕ) : 0 ≤ pIntersecting t :=
  (pIntersectingFin_nonneg t 0).trans (pIntersectingFin_le_pIntersecting t 0)

/-- `pIntersecting t` is at most `1`. -/
theorem pIntersecting_le_one (t : ℕ) : pIntersecting t ≤ 1 :=
  csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ hn ▸ pIntersectingFin_le_one t n

/-- `pMonotone t` is nonnegative. -/
theorem pMonotone_nonneg (t : ℕ) : 0 ≤ pMonotone t :=
  (pMonotoneFin_nonneg t 0).trans (pMonotoneFin_le_pMonotone t 0)

/-- `pMonotone t` is at most `1`. -/
theorem pMonotone_le_one (t : ℕ) : pMonotone t ≤ 1 :=
  csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ hn ▸ pMonotoneFin_le_one t n

/-- `pDictFin t n` is antitone in `t`. -/
theorem antitone_pDictFin (n : ℕ) : Antitone (fun t ↦ pDictFin t n) :=
  fun _ _ h ↦ gameProb_antitone h

/-- `pIntersectingFin t n` is antitone in `t`. -/
theorem antitone_pIntersectingFin (n : ℕ) : Antitone (fun t ↦ pIntersectingFin t n) :=
  fun _ _ h ↦ gameProb_antitone h

/-- `pMonotoneFin t n` is antitone in `t`. -/
theorem antitone_pMonotoneFin (n : ℕ) : Antitone (fun t ↦ pMonotoneFin t n) :=
  fun _ _ h ↦ gameProb_antitone h

/-- Antitonicity of `pDictFin` in `t`. -/
theorem pDictFin_antitone {t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) : pDictFin t₂ n ≤ pDictFin t₁ n :=
  antitone_pDictFin n h

/-- Antitonicity of `pIntersectingFin` in `t`. -/
theorem pIntersectingFin_antitone {t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) :
    pIntersectingFin t₂ n ≤ pIntersectingFin t₁ n :=
  antitone_pIntersectingFin n h

/-- Antitonicity of `pMonotoneFin` in `t`. -/
theorem pMonotoneFin_antitone {t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) :
    pMonotoneFin t₂ n ≤ pMonotoneFin t₁ n :=
  antitone_pMonotoneFin n h

/-- `pDict` is antitone in `t`. -/
theorem antitone_pDict : Antitone pDict := fun t₁ _ h ↦
  csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦
    hn ▸ (pDictFin_antitone h).trans (pDictFin_le_pDict t₁ n)

/-- `pIntersecting` is antitone in `t`. -/
theorem antitone_pIntersecting : Antitone pIntersecting := fun t₁ _ h ↦
  csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦
    hn ▸ (pIntersectingFin_antitone h).trans (pIntersectingFin_le_pIntersecting t₁ n)

/-- `pMonotone` is antitone in `t`. -/
theorem antitone_pMonotone : Antitone pMonotone := fun t₁ _ h ↦
  csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦
    hn ▸ (pMonotoneFin_antitone h).trans (pMonotoneFin_le_pMonotone t₁ n)

/-- Antitonicity of `pDict` in `t`. -/
theorem pDict_antitone {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : pDict t₂ ≤ pDict t₁ := antitone_pDict h

/-- Antitonicity of `pIntersecting` in `t`. -/
theorem pIntersecting_antitone {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : pIntersecting t₂ ≤ pIntersecting t₁ :=
  antitone_pIntersecting h

/-- Antitonicity of `pMonotone` in `t`. -/
theorem pMonotone_antitone {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : pMonotone t₂ ≤ pMonotone t₁ :=
  antitone_pMonotone h

/-- `pDictFin t n ≤ pIntersectingFin t n` for all `t, n`. -/
theorem pDictFin_le_pIntersectingFin (t n : ℕ) : pDictFin t n ≤ pIntersectingFin t n :=
  gameProb_mono_family (dictFamily_subset_intersectingFamily n) t

/-- `pIntersectingFin t n ≤ pMonotoneFin t n` for all `1 ≤ n`. -/
theorem pIntersectingFin_le_pMonotoneFin {t n : ℕ} (hn : 1 ≤ n) :
    pIntersectingFin t n ≤ pMonotoneFin t n := by
  refine gameProb_le_of_forall_exists_subset (fun W hW ↦ ?_) t
  obtain ⟨M, hWM, _, _, hMbal⟩ :=
    exists_maximal_intersecting_superset hn (mem_intersectingFamily_iff.mp hW)
  exact ⟨M, mem_balancedMonotoneFamily_iff.mpr hMbal, hWM⟩

/-- `pDict t ≤ pIntersecting t` for all `t`. -/
theorem pDict_le_pIntersecting (t : ℕ) : pDict t ≤ pIntersecting t :=
  csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦
    hn ▸ (pDictFin_le_pIntersectingFin t n).trans (pIntersectingFin_le_pIntersecting t n)

/-- `pIntersecting t ≤ pMonotone t` for all `t`. -/
theorem pIntersecting_le_pMonotone (t : ℕ) : pIntersecting t ≤ pMonotone t := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_
  rw [← hn]
  exact (monotone_pIntersectingFin t (Nat.le_succ n)).trans
    ((pIntersectingFin_le_pMonotoneFin (Nat.succ_pos n)).trans (pMonotoneFin_le_pMonotone t _))

/-- For `n = 0` and `t ≥ 1`, `pDictFin t 0 = 0`. -/
theorem pDictFin_zero_right {t : ℕ} (ht : 1 ≤ t) : pDictFin t 0 = 0 := by
  rw [pDictFin_def, dictFamily_zero]; exact gameProb_empty_right _ ht

/-- For `n = 0` and `t ≥ 1`, `pIntersectingFin t 0 = 0`. -/
theorem pIntersectingFin_zero_right {t : ℕ} (ht : 1 ≤ t) : pIntersectingFin t 0 = 0 := by
  rw [pIntersectingFin_def, gameProb_def]
  have hsub : ∀ W ∈ winningSetFamily (Fin 0 → Bool) (intersectingFamily 0) t, W = ∅ := by
    intro W hW
    obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hW
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [DirectStrategy.mem_winningSet_iff] at hx
    have hcube := mem_intersectingFamily_iff.mp (f ⟨0, ht⟩ fun j ↦ x j.1).2
    obtain ⟨i, _⟩ := hcube (x ⟨0, ht⟩) (hx ⟨0, ht⟩) (x ⟨0, ht⟩) (hx ⟨0, ht⟩)
    exact Fin.elim0 i
  exact le_antisymm
    (Real.sSup_le (fun _ ⟨W, hW, h⟩ ↦ h ▸ (hsub W hW ▸ unifProb_empty).le) (le_refl 0))
    (Real.sSup_nonneg fun _ ⟨W, _, h⟩ ↦ h ▸ unifProb_nonneg W)

/-- For `n = 0` and `t ≥ 1`, `pMonotoneFin t 0 = 0`. -/
theorem pMonotoneFin_zero_right {t : ℕ} (ht : 1 ≤ t) : pMonotoneFin t 0 = 0 := by
  rw [pMonotoneFin_def, balancedMonotoneFamily_zero]; exact gameProb_empty_right _ ht

private theorem card_winningSet_one {B : Type*} [Fintype B] [DecidableEq B]
    {𝒲 : Finset (Finset B)} (f : DirectStrategy B 𝒲 1) :
    f.winningSet.card = (f 0 fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim).1.card := by
  let e : (Fin 1 → B) ≃ B :=
    { toFun := fun x ↦ x 0
      invFun := fun b _ ↦ b
      left_inv := fun x ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl }
  have hmap :
      f.winningSet.map e.toEmbedding =
        (f 0 fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim).1 := by
    ext b
    simp only [Finset.mem_map, DirectStrategy.mem_winningSet_iff, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have harg : (fun j : {j : Fin 1 // j ≠ 0} ↦ x j.1) =
          fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim := by
        funext j; exact (j.2 (Subsingleton.elim j.1 0)).elim
      have h0 := hx 0
      rw [harg] at h0
      exact h0
    · intro hb
      refine ⟨fun _ ↦ b, fun i ↦ ?_, rfl⟩
      rw [Subsingleton.elim i 0]
      have harg : (fun j : {j : Fin 1 // j ≠ 0} ↦ b) =
          fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim := by
        funext j; exact (j.2 (Subsingleton.elim j.1 0)).elim
      rwa [harg]
  rw [← Finset.card_map e.toEmbedding, hmap]

private theorem pMonotoneFin_one_le_half {n : ℕ} (hn : 1 ≤ n) : pMonotoneFin 1 n ≤ 1 / 2 := by
  obtain ⟨W, hW, hEq⟩ :=
    exists_winningSet_unifProb_eq_gameProb (balancedMonotoneFamily_nonempty hn) 1
  obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hW
  rw [pMonotoneFin_def, ← hEq, unifProb_def, card_winningSet_one f]
  let g₀ : {j : Fin 1 // j ≠ 0} → Fin n → Bool := fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim
  have hbal := (mem_balancedMonotoneFamily_iff.mp (f 0 g₀).2).1
  have hdom : Fintype.card (Fin 1 → Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hdom, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : (2 : ℝ) * ((f 0 g₀).1.card : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hbal
  linarith

private theorem half_le_pDictFin_one {n : ℕ} (hn : 1 ≤ n) : 1 / 2 ≤ pDictFin 1 n := by
  let f : DirectStrategy (Fin n → Bool) (dictFamily n) 1 :=
    fun _ _ ↦ ⟨dictSet n ⟨0, hn⟩, mem_dictFamily_iff.mpr ⟨⟨0, hn⟩, rfl⟩⟩
  refine le_trans ?_
    (unifProb_le_gameProb (mem_winningSetFamily_iff.mpr ⟨f, rfl⟩))
  rw [unifProb_def, card_winningSet_one f]
  have hdom : Fintype.card (Fin 1 → Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hdom, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : (2 : ℝ) * ((dictSet n ⟨0, hn⟩).card : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_dictSet ⟨0, hn⟩
  dsimp [f]; linarith

/-- For `1 ≤ n`, `pDictFin 1 n = 1 / 2`. -/
theorem pDictFin_one_eq_half {n : ℕ} (hn : 1 ≤ n) : pDictFin 1 n = 1 / 2 :=
  le_antisymm ((pDictFin_le_pIntersectingFin 1 n).trans
    ((pIntersectingFin_le_pMonotoneFin hn).trans (pMonotoneFin_one_le_half hn)))
    (half_le_pDictFin_one hn)

/-- For `1 ≤ n`, `pIntersectingFin 1 n = 1 / 2`. -/
theorem pIntersectingFin_one_eq_half {n : ℕ} (hn : 1 ≤ n) : pIntersectingFin 1 n = 1 / 2 :=
  le_antisymm ((pIntersectingFin_le_pMonotoneFin hn).trans (pMonotoneFin_one_le_half hn))
    ((pDictFin_one_eq_half hn).symm.trans_le (pDictFin_le_pIntersectingFin 1 n))

/-- For `1 ≤ n`, `pMonotoneFin 1 n = 1 / 2`. -/
theorem pMonotoneFin_one_eq_half {n : ℕ} (hn : 1 ≤ n) : pMonotoneFin 1 n = 1 / 2 :=
  le_antisymm (pMonotoneFin_one_le_half hn)
    ((pIntersectingFin_one_eq_half hn).symm.trans_le (pIntersectingFin_le_pMonotoneFin hn))

/-- `pDict 1 = 1 / 2`. -/
theorem pDict_one : pDict 1 = 1 / 2 := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨n, rfl⟩
    rcases n with _ | n
    · rw [pDictFin_zero_right (le_refl 1)]; norm_num
    · rw [pDictFin_one_eq_half (Nat.succ_pos n)]
  · rw [← pDictFin_one_eq_half (le_refl 1)]
    exact pDictFin_le_pDict 1 1

/-- `pIntersecting 1 = 1 / 2`. -/
theorem pIntersecting_one : pIntersecting 1 = 1 / 2 := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨n, rfl⟩
    rcases n with _ | n
    · rw [pIntersectingFin_zero_right (le_refl 1)]; norm_num
    · rw [pIntersectingFin_one_eq_half (Nat.succ_pos n)]
  · rw [← pIntersectingFin_one_eq_half (le_refl 1)]
    exact pIntersectingFin_le_pIntersecting 1 1

/-- `pMonotone 1 = 1 / 2`. -/
theorem pMonotone_one : pMonotone 1 = 1 / 2 := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨n, rfl⟩
    rcases n with _ | n
    · rw [pMonotoneFin_zero_right (le_refl 1)]; norm_num
    · rw [pMonotoneFin_one_eq_half (Nat.succ_pos n)]
  · rw [← pMonotoneFin_one_eq_half (le_refl 1)]
    exact pMonotoneFin_le_pMonotone 1 1

/-- Nontrivial finite witness: `pDictFin 1 1 = 1 / 2`. -/
theorem pDictFin_one_one : pDictFin 1 1 = 1 / 2 := pDictFin_one_eq_half (le_refl 1)

/-- Nontrivial finite witness: `pIntersectingFin 2 1 = 1 / 4`. -/
theorem pIntersectingFin_two_one : pIntersectingFin 2 1 = 1 / 4 := by
  let topVec : Fin 1 → Bool := fun _ ↦ true
  have hsub_top :
      ∀ {W : Finset (Fin 1 → Bool)}, W ∈ intersectingFamily 1 → ∀ v ∈ W, v = topVec := by
    intro W hW v hv
    obtain ⟨i, hvi, _⟩ := (mem_intersectingFamily_iff.mp hW) v hv v hv
    funext j; rw [Subsingleton.elim j i]; exact hvi
  have hle : pIntersectingFin 2 1 ≤ 1 / 4 := by
    obtain ⟨S, hS, hEq⟩ :=
      exists_winningSet_unifProb_eq_gameProb (intersectingFamily_nonempty 1) 2
    obtain ⟨f, rfl⟩ := mem_winningSetFamily_iff.mp hS
    rw [pIntersectingFin_def, ← hEq, unifProb_def]
    have hwin_sub : f.winningSet ⊆ {fun _ : Fin 2 ↦ topVec} := by
      intro x hx
      rw [Finset.mem_singleton]
      rw [DirectStrategy.mem_winningSet_iff] at hx
      funext i
      exact hsub_top (f i _).2 (x i) (hx i)
    have hcard_le : f.winningSet.card ≤ 1 := (Finset.card_le_card hwin_sub).trans (by simp)
    have hdom : Fintype.card (Fin 2 → Fin 1 → Bool) = 4 := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hdom]
    have hleR : (f.winningSet.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
    linarith
  have hge : 1 / 4 ≤ pIntersectingFin 2 1 := by
    let f : DirectStrategy (Fin 1 → Bool) (intersectingFamily 1) 2 :=
      fun _ _ ↦ ⟨{topVec}, mem_intersectingFamily_iff.mpr fun x hx y hy ↦ by
        rw [Finset.mem_singleton] at hx hy
        exact ⟨0, by simp [hx, topVec], by simp [hy, topVec]⟩⟩
    refine le_trans ?_ (unifProb_le_gameProb (mem_winningSetFamily_iff.mpr ⟨f, rfl⟩))
    rw [unifProb_def]
    have hwin_eq : f.winningSet = {fun _ : Fin 2 ↦ topVec} := by
      ext x
      rw [DirectStrategy.mem_winningSet_iff, Finset.mem_singleton, funext_iff]
      simp [f]
    have hdom : Fintype.card (Fin 2 → Fin 1 → Bool) = 4 := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hwin_eq, Finset.card_singleton, hdom]
    norm_num
  exact le_antisymm hle hge

end CubeProbabilities

section Conjectures

/-- Levine's hat conjecture: `pDict t` tends to `0` as `t → ∞`. -/
def LevineHatConjecture : Prop := Filter.Tendsto pDict Filter.atTop (nhds 0)

/-- Definitional expansion of `LevineHatConjecture`. -/
theorem levineHatConjecture_def :
    LevineHatConjecture = Filter.Tendsto pDict Filter.atTop (nhds 0) := by
  rfl

/-- Characterization of `LevineHatConjecture`. -/
theorem levineHatConjecture_iff :
    LevineHatConjecture ↔ Filter.Tendsto pDict Filter.atTop (nhds 0) :=
  Iff.rfl

/-- The intersecting-family hat conjecture: `pIntersecting t` tends to `0` as `t → ∞`. -/
def KneserHatConjecture : Prop := Filter.Tendsto pIntersecting Filter.atTop (nhds 0)

/-- Definitional expansion of `KneserHatConjecture`. -/
theorem kneserHatConjecture_def :
    KneserHatConjecture = Filter.Tendsto pIntersecting Filter.atTop (nhds 0) := by
  rfl

/-- Characterization of `KneserHatConjecture`. -/
theorem kneserHatConjecture_iff :
    KneserHatConjecture ↔ Filter.Tendsto pIntersecting Filter.atTop (nhds 0) :=
  Iff.rfl

/-- The balanced-monotone hat conjecture: `pMonotone t` tends to `0` as `t → ∞`. -/
def MonotoneHatConjecture : Prop := Filter.Tendsto pMonotone Filter.atTop (nhds 0)

/-- Definitional expansion of `MonotoneHatConjecture`. -/
theorem monotoneHatConjecture_def :
    MonotoneHatConjecture = Filter.Tendsto pMonotone Filter.atTop (nhds 0) := by
  rfl

/-- Characterization of `MonotoneHatConjecture`. -/
theorem monotoneHatConjecture_iff :
    MonotoneHatConjecture ↔ Filter.Tendsto pMonotone Filter.atTop (nhds 0) :=
  Iff.rfl

/-- `MonotoneHatConjecture` implies `KneserHatConjecture`. -/
theorem monotoneHatConjecture_imp_kneserHatConjecture :
    MonotoneHatConjecture → KneserHatConjecture := by
  intro h
  rw [monotoneHatConjecture_iff] at h
  rw [kneserHatConjecture_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    pIntersecting_nonneg pIntersecting_le_pMonotone

/-- `KneserHatConjecture` implies `LevineHatConjecture`. -/
theorem kneserHatConjecture_imp_levineHatConjecture :
    KneserHatConjecture → LevineHatConjecture := by
  intro h
  rw [kneserHatConjecture_iff] at h
  rw [levineHatConjecture_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    pDict_nonneg pDict_le_pIntersecting

end Conjectures

end Papers.arxiv_2208_06858

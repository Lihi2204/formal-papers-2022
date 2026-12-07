module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2202_14008.CarnotDefs
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.VectorField
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Commutator Pullback Jets for Smooth Hörmander Vector Fields

Lie brackets, formal bracket trees (`BracketWord`), the step-`r` Hörmander condition
(`SatisfiesHormanderStep`), bivariate diagonal Leibniz calculus, iterated pullback jets
(`HasFlowJet`), and subunit horizontal curve realization for formal iterated commutator flows.

## Main declarations

- `vecFieldBracket`, `BracketWord`, `BracketWord.length`,
  `BracketWord.eval`, `SatisfiesHormanderStep`.
- `HasFlowJet`, `wordFlow`, `wordSteps`,
  `hasFlowJet_wordFlow`, `isSubunitReachable_wordFlow`,
  `contDiff_iteratedDeriv_param`.

## Source correspondence

- `main.tex` (`arXiv:2202.14008v1`), Section 2.2, lines 253–269.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Nat NNReal

namespace Papers.arxiv_2202_14008

/-! ### 1. Lie Brackets, Formal Bracket Trees, and the Hörmander Condition -/

section LieBracketDefs

variable {m n : ℕ}

/-- Lie bracket of two vector fields `Y, Z : ℝⁿ → ℝⁿ` at `x`:
`[Y, Z](x) = fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x)`. -/
@[expose] noncomputable def vecFieldBracket
    (Y Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x)

lemma vecFieldBracket_def (Y Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecFieldBracket Y Z x = fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x) := rfl

@[simp, grind =]
lemma vecFieldBracket_apply (Y Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecFieldBracket Y Z x = fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x) := rfl

/-- If `Y` and `Z` are `C^∞` on an open set `U`, then `vecFieldBracket Y Z` is `C^∞` on `U`. -/
lemma contDiffOn_vecFieldBracket {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Y Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY : ContDiffOn ℝ ∞ Y U) (hZ : ContDiffOn ℝ ∞ Z U) :
    ContDiffOn ℝ ∞ (vecFieldBracket Y Z) U :=
  ((hZ.fderiv_of_isOpen hU (by simp)).clm_apply hY).sub
    ((hY.fderiv_of_isOpen hU (by simp)).clm_apply hZ)

/-- If `Y` and `Z` are globally `C^∞`, then `vecFieldBracket Y Z` is globally `C^∞`. -/
lemma contDiff_vecFieldBracket {Y Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (vecFieldBracket Y Z) :=
  contDiffOn_univ.mp (contDiffOn_vecFieldBracket isOpen_univ hY.contDiffOn hZ.contDiffOn)

/-- Formal binary tree of iterated Lie brackets of vector field indices in `Fin m`. -/
inductive BracketWord (m : ℕ) where
  | gen (j : Fin m) : BracketWord m
  | bracket (a b : BracketWord m) : BracketWord m
  deriving DecidableEq

/-- Number of generator leaves in a formal Lie bracket word. -/
@[expose] def BracketWord.length {m : ℕ} : BracketWord m → ℕ
  | .gen _ => 1
  | .bracket a b => a.length + b.length

@[simp, grind =]
lemma BracketWord.length_gen {m : ℕ} (j : Fin m) : (BracketWord.gen j).length = 1 := rfl

@[simp, grind =]
lemma BracketWord.length_bracket {m : ℕ} (a b : BracketWord m) :
    (BracketWord.bracket a b).length = a.length + b.length := rfl

lemma BracketWord.length_pos {m : ℕ} (w : BracketWord m) : 1 ≤ w.length := by
  induction w with
  | gen j => simp
  | bracket a b ha hb => simp; omega

/-- Evaluation of a formal Lie bracket word on a family of vector fields `X`. -/
@[expose] noncomputable def BracketWord.eval
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    BracketWord m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  | .gen j => X j
  | .bracket a b => vecFieldBracket (a.eval X) (b.eval X)

@[simp, grind =]
lemma BracketWord.eval_gen (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin m) : (BracketWord.gen j).eval X = X j := rfl

@[simp, grind =]
lemma BracketWord.eval_bracket (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a b : BracketWord m) :
    (BracketWord.bracket a b).eval X = vecFieldBracket (a.eval X) (b.eval X) := rfl

/-- Evaluating a formal bracket word on `C^∞(U)` vector fields yields a `C^∞(U)` vector field. -/
lemma BracketWord.eval_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ j, ContDiffOn ℝ ∞ (X j) U) (w : BracketWord m) :
    ContDiffOn ℝ ∞ (w.eval X) U := by
  induction w with
  | gen j => exact hX j
  | bracket a b ha hb => exact contDiffOn_vecFieldBracket hU ha hb

/-- Evaluating a formal bracket word on globally `C^∞` vector fields yields a globally `C^∞`
vector field. -/
lemma BracketWord.eval_contDiff
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ j, ContDiff ℝ ∞ (X j)) (w : BracketWord m) :
    ContDiff ℝ ∞ (w.eval X) :=
  contDiffOn_univ.mp (w.eval_contDiffOn isOpen_univ fun j ↦ (hX j).contDiffOn)

/-- Step-`r` Hörmander bracket-generating condition on `U`: `1 ≤ r`, each `X_j` is `C^∞` on `U`,
and at every `x ∈ U`, the iterated Lie brackets of length at most `r` span `ℝⁿ`. -/
@[expose] def SatisfiesHormanderStep
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ) : Prop :=
  1 ≤ r ∧ (∀ j, ContDiffOn ℝ ∞ (X j) U) ∧
    ∀ x ∈ U, Submodule.span ℝ {v | ∃ w : BracketWord m, w.length ≤ r ∧ v = w.eval X x} = ⊤

lemma satisfiesHormanderStep_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ) :
    SatisfiesHormanderStep X U r =
      (1 ≤ r ∧ (∀ j, ContDiffOn ℝ ∞ (X j) U) ∧
        ∀ x ∈ U, Submodule.span ℝ {v | ∃ w : BracketWord m, w.length ≤ r ∧ v = w.eval X x} = ⊤) :=
  rfl

@[simp, grind =]
lemma satisfiesHormanderStep_iff
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ) :
    SatisfiesHormanderStep X U r ↔
      1 ≤ r ∧ (∀ j, ContDiffOn ℝ ∞ (X j) U) ∧
        ∀ x ∈ U, Submodule.span ℝ {v | ∃ w : BracketWord m, w.length ≤ r ∧ v = w.eval X x} = ⊤ :=
  Iff.rfl

end LieBracketDefs

/-! ### 2. Bivariate Diagonal Leibniz Rule and Commutator Pullback Jets -/

/-- Smoothness of `(s, x) ↦ iteratedDeriv j (fun u ↦ H (u, x)) s` for `C^∞` `H : ℝ × F → G`. -/
lemma contDiff_iteratedDeriv_param {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {H : ℝ × F → G} (hH : ContDiff ℝ ∞ H) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × F ↦ iteratedDeriv j (fun u ↦ H (u, p.2)) p.1) := by
  induction j with
  | zero => exact hH
  | succ j ih =>
    have hfun : (fun p : ℝ × F ↦ iteratedDeriv (j + 1) (fun u ↦ H (u, p.2)) p.1) =
        fun p : ℝ × F ↦ fderiv ℝ (fun q : ℝ × F ↦ iteratedDeriv j (fun u ↦ H (u, q.2)) q.1) p
          (1, 0) := by
      ext p; rw [iteratedDeriv_succ]
      exact (TauCeti.hasDerivAt_slice_left (ih.differentiable (by simp) p)).deriv
    rw [hfun]; exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_iteratedDeriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × ℝ → E} (hH : ContDiff ℝ ∞ H) (i : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv i (fun τ ↦ H (p.1, τ)) p.2) :=
  (contDiff_iteratedDeriv_param (hH.comp (contDiff_snd.prodMk contDiff_fst)) i).comp
    (contDiff_snd.prodMk contDiff_fst)

section BivariateLeibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma deriv_iteratedDeriv_fst {H : ℝ × ℝ → E} (hH : ContDiff ℝ ∞ H) (k : ℕ) (s₀ : ℝ) :
    deriv (fun t ↦ iteratedDeriv k (fun s ↦ H (s, t)) s₀) =
      fun t ↦ iteratedDeriv k (fun s ↦ deriv (fun τ ↦ H (s, τ)) t) s₀ := by
  induction k generalizing H s₀ with
  | zero => ext t; simp
  | succ k ih =>
    ext t₀
    have hcomm : deriv (fun t ↦ deriv (fun s ↦ iteratedDeriv k (fun u ↦ H (u, t)) s) s₀) t₀ =
        deriv (fun s ↦ deriv (fun t ↦ iteratedDeriv k (fun u ↦ H (u, t)) s) t₀) s₀ :=
      deriv_deriv_comm (((contDiff_iteratedDeriv_param hH k).comp
        (contDiff_snd.prodMk contDiff_fst)).contDiffAt.of_le (by simp))
    have hfun_eq : (fun t ↦ iteratedDeriv (k + 1) (fun s ↦ H (s, t)) s₀) =
        fun t ↦ deriv (fun s ↦ iteratedDeriv k (fun u ↦ H (u, t)) s) s₀ := by
      ext t; rw [iteratedDeriv_succ]
    rw [hfun_eq, hcomm, iteratedDeriv_succ]; congr 1; ext s; exact congrFun (ih hH s) t₀

private lemma iteratedDeriv_iteratedDeriv_fst {H : ℝ × ℝ → E} (hH : ContDiff ℝ ∞ H) (m j : ℕ)
    (s₀ : ℝ) :
    iteratedDeriv m (fun t ↦ iteratedDeriv j (fun u ↦ H (u, t)) s₀) =
      fun t ↦ iteratedDeriv j (fun u ↦ iteratedDeriv m (fun τ ↦ H (u, τ)) t) s₀ := by
  induction m generalizing H with
  | zero => ext t; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih hH, deriv_iteratedDeriv_fst (contDiff_iteratedDeriv_snd hH m) j s₀]
    ext t; congr 1; ext u; dsimp only; rw [← iteratedDeriv_succ]

private lemma iteratedDeriv_diag_eq_sum {H : ℝ × ℝ → E} (hH : ContDiff ℝ ∞ H) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun u ↦ H (u, u)) s =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) •
        iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H (u, v)) s) s := by
  induction k generalizing H s with
  | zero => simp
  | succ k ih =>
    have hfun : ∀ r : ℝ, deriv (fun u ↦ H (u, u)) r =
        deriv (fun u ↦ H (u, r)) r + deriv (fun v ↦ H (r, v)) r := fun r ↦ by
      have hd : HasDerivAt (fun u ↦ H (u, u)) (fderiv ℝ H (r, r) (1, 1)) r :=
        ((hH.differentiable (by simp) (r, r)).hasFDerivAt.comp (f := fun u : ℝ ↦ (u, u)) r
          ((hasFDerivAt_id r).prodMk (hasFDerivAt_id r))).hasDerivAt
      have h1 := (TauCeti.hasDerivAt_slice_left (hH.differentiable (by simp) (r, r))).deriv.symm
      have h2 := (TauCeti.hasDerivAt_slice_right (hH.differentiable (by simp) (r, r))).deriv.symm
      rw [hd.deriv, show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add, h1, h2]
    let H₁ : ℝ × ℝ → E := fun p ↦ deriv (fun u ↦ H (u, p.2)) p.1
    let H₂ : ℝ × ℝ → E := fun p ↦ deriv (fun v ↦ H (p.1, v)) p.2
    have hH₁ : ContDiff ℝ ∞ H₁ := by
      simpa [H₁, iteratedDeriv_one] using contDiff_iteratedDeriv_param hH 1
    have hH₂ : ContDiff ℝ ∞ H₂ := by
      simpa [H₂, iteratedDeriv_one] using contDiff_iteratedDeriv_snd hH 1
    have hiter1 : iteratedDeriv (k + 1) (fun u ↦ H (u, u)) s =
        iteratedDeriv k (fun r ↦ H₁ (r, r)) s + iteratedDeriv k (fun r ↦ H₂ (r, r)) s := by
      rw [iteratedDeriv_succ', show deriv (fun u ↦ H (u, u)) =
          (fun r ↦ H₁ (r, r)) + (fun r ↦ H₂ (r, r)) from funext hfun]
      exact iteratedDeriv_add
        ((hH₁.comp (contDiff_id.prodMk contDiff_id)).contDiffAt.of_le (by simp))
        ((hH₂.comp (contDiff_id.prodMk contDiff_id)).contDiffAt.of_le (by simp))
    rw [hiter1, ih hH₁ s, ih hH₂ s]
    let T : ℕ → E := fun j ↦
      iteratedDeriv j (fun u ↦ iteratedDeriv (k + 1 - j) (fun v ↦ H (u, v)) s) s
    have hterm1 : ∀ j ∈ Finset.range (k + 1),
        iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H₁ (u, v)) s) s =
          iteratedDeriv (j + 1) (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H (u, v)) s) s := by
      intro j _
      dsimp only [H₁]
      have heq : (fun u ↦ iteratedDeriv (k - j) (fun v ↦ deriv (fun w ↦ H (w, v)) u) s) =
          deriv (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H (u, v)) s) := by
        ext u; exact (congrFun (deriv_iteratedDeriv_fst
          (hH.comp (contDiff_snd.prodMk contDiff_fst)) (k - j) s) u).symm
      rw [heq, ← iteratedDeriv_succ']
    have hterm2 : ∀ j ∈ Finset.range (k + 1),
        iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H₂ (u, v)) s) s = T j := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      dsimp only [H₂, T]; rw [hsub]; congr 1; ext u; rw [iteratedDeriv_succ']
    have hsum1 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) •
            iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H₁ (u, v)) s) s =
        (∑ i ∈ Finset.range k, (k.choose i : ℝ) • T (i + 1)) + T (k + 1) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hterm1 j hj], Finset.sum_range_succ]
      simp [T, Nat.choose_self]
    have hsum2 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) •
            iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H₂ (u, v)) s) s =
        T 0 + ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) • T (i + 1) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hterm2 j hj], Finset.sum_range_succ', add_comm]
      simp
    have h3 : ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) • T j =
        T 0 + (∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) • T (i + 1)) + T (k + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul]; abel
    have hmid : ∑ i ∈ Finset.range k, (k.choose i : ℝ) • T (i + 1) +
          ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) • T (i + 1) =
        ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) • T (i + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]
    change (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) •
          iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H₁ (u, v)) s) s) +
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) •
          iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H₂ (u, v)) s) s) =
      ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) • T j
    rw [hsum1, hsum2, h3, ← hmid]; abel

end BivariateLeibniz

/-- A smooth map `phi : ℝ → ℝⁿ → ℝⁿ` has a pullback jet of order `d` with field `V` if
`(s, x) ↦ phi s x` is `C^∞`, `phi 0 x = x`, derivatives of `f (phi s x)` at `s = 0` vanish for
`1 ≤ k < d`, and the `d`-th derivative equals `d! * fderiv ℝ f x (V x)`. -/
structure HasFlowJet {n : ℕ} (d : ℕ)
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (phi : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry phi)
  init : ∀ x, phi 0 x = x
  vanish : ∀ ⦃f : EuclideanSpace ℝ (Fin n) → ℝ⦄, ContDiff ℝ ∞ f → ∀ x, ∀ ⦃k : ℕ⦄, 1 ≤ k → k < d →
    iteratedDeriv k (fun s ↦ f (phi s x)) 0 = 0
  leading : ∀ ⦃f : EuclideanSpace ℝ (Fin n) → ℝ⦄, ContDiff ℝ ∞ f → ∀ x,
    iteratedDeriv d (fun s ↦ f (phi s x)) 0 = (d ! : ℝ) * fderiv ℝ f x (V x)

section FlowJets

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma fderiv_iteratedDeriv_param {g : ℝ × Euc n → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ)
    (s₀ : ℝ) (x v : Euc n) :
    fderiv ℝ (fun y ↦ iteratedDeriv k (fun s ↦ g (s, y)) s₀) x v =
      iteratedDeriv k (fun s ↦ fderiv ℝ (fun y ↦ g (s, y)) x v) s₀ := by
  let H : ℝ × ℝ → ℝ := fun p ↦ g (p.1, x + p.2 • v)
  have hH : ContDiff ℝ ∞ H :=
    hg.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const)))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL : deriv (fun t ↦ iteratedDeriv k (fun s ↦ H (s, t)) s₀) 0 =
      fderiv ℝ (fun y ↦ iteratedDeriv k (fun s ↦ g (s, y)) s₀) x v := by
    have hcd : ContDiff ℝ ∞ (fun y : Euc n ↦ iteratedDeriv k (fun s ↦ g (s, y)) s₀) :=
      (contDiff_iteratedDeriv_param hg k).comp (contDiff_const.prodMk contDiff_id)
    have hd : HasFDerivAt (fun y ↦ iteratedDeriv k (fun s ↦ g (s, y)) s₀)
        (fderiv ℝ (fun y ↦ iteratedDeriv k (fun s ↦ g (s, y)) s₀) x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hcd.differentiable (by simp) x).hasFDerivAt
    simpa [H, Function.comp_def] using (hd.comp_hasDerivAt (0 : ℝ) hline).deriv
  have hR : (fun s ↦ deriv (fun τ ↦ H (s, τ)) 0) =
      fun s ↦ fderiv ℝ (fun y ↦ g (s, y)) x v := by
    ext s
    have hgs : ContDiff ℝ ∞ (fun y : Euc n ↦ g (s, y)) :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    have hd : HasFDerivAt (fun y ↦ g (s, y))
        (fderiv ℝ (fun y ↦ g (s, y)) x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hgs.differentiable (by simp) x).hasFDerivAt
    simpa [H, Function.comp_def] using (hd.comp_hasDerivAt (0 : ℝ) hline).deriv
  rw [← hL, congrFun (deriv_iteratedDeriv_fst hH k s₀) 0, hR]

private lemma flowJet_comp_expansion {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Euc n → Euc n} (hB : ContDiff ℝ ∞ B) {phi psi : ℝ → Euc n → Euc n}
    (hphi : HasFlowJet a A phi) (hpsi : HasFlowJet b B psi) {f : Euc n → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Euc n) :
    (∀ k : ℕ, 1 ≤ k → k < a + b →
      iteratedDeriv k (fun s ↦ f (psi s (phi s x))) 0 =
        iteratedDeriv k (fun s ↦ f (phi s x)) 0 + iteratedDeriv k (fun s ↦ f (psi s x)) 0) ∧
    iteratedDeriv (a + b) (fun s ↦ f (psi s (phi s x))) 0 =
      iteratedDeriv (a + b) (fun s ↦ f (phi s x)) 0 +
      iteratedDeriv (a + b) (fun s ↦ f (psi s x)) 0 +
      ((a + b)! : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ f y (B y)) x (A x) := by
  let g : ℝ × Euc n → ℝ := fun p ↦ f (psi p.1 p.2)
  have hg : ContDiff ℝ ∞ g := hf.comp hpsi.smooth
  let H : ℝ × ℝ → ℝ := fun p ↦ g (p.1, phi p.2 x)
  have hH : ContDiff ℝ ∞ H :=
    hg.comp (contDiff_fst.prodMk (hphi.smooth.comp (contDiff_snd.prodMk contDiff_const)))
  have hcross_vanish : ∀ k j : ℕ, 1 ≤ j → j < k → (k - j < a ∨ j < b) →
      iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H (u, v)) 0) 0 = 0 := by
    intro k j hj1 hjk hor
    rcases hor with hka | hjb
    · have hzero : (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H (u, v)) 0) = fun _ ↦ 0 := by
        ext u; exact hphi.vanish (hg.comp (contDiff_const.prodMk contDiff_id)) x (by omega) hka
      rw [hzero, iteratedDeriv_const]; simp [Nat.one_le_iff_ne_zero.mp hj1]
    · have hcomm := congrFun (iteratedDeriv_iteratedDeriv_fst hH (k - j) j 0) 0
      rw [← hcomm]
      have hzero : (fun u ↦ iteratedDeriv j (fun τ ↦ g (τ, phi u x)) 0) = fun _ ↦ 0 := by
        ext u; exact hpsi.vanish hf (phi u x) hj1 hjb
      rw [hzero, iteratedDeriv_const]; simp [Nat.one_le_iff_ne_zero.mp (show 1 ≤ k - j by omega)]
  have hcross_ab : iteratedDeriv b (fun u ↦ iteratedDeriv a (fun v ↦ H (u, v)) 0) 0 =
      (a ! : ℝ) * (b ! : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ f y (B y)) x (A x) := by
    have hlead_phi : (fun u ↦ iteratedDeriv a (fun v ↦ H (u, v)) 0) =
        fun u ↦ (a ! : ℝ) * fderiv ℝ (fun y ↦ g (u, y)) x (A x) := by
      ext u; exact hphi.leading (hg.comp (contDiff_const.prodMk contDiff_id)) x
    rw [hlead_phi, iteratedDeriv_const_mul_field, ← fderiv_iteratedDeriv_param hg b 0 x (A x)]
    have hlead_psi : (fun y ↦ iteratedDeriv b (fun s ↦ g (s, y)) 0) =
        fun y ↦ (b ! : ℝ) * fderiv ℝ f y (B y) := by ext y; exact hpsi.leading hf y
    rw [hlead_psi, fderiv_const_mul
      (((hf.fderiv_right (by simp)).clm_apply hB).differentiable (by simp) x),
      smul_apply, smul_eq_mul]; ring
  have hsplit : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun s ↦ f (psi s (phi s x))) 0 =
      iteratedDeriv k (fun s ↦ f (phi s x)) 0 + iteratedDeriv k (fun s ↦ f (psi s x)) 0 +
        ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) *
          iteratedDeriv j (fun u ↦ iteratedDeriv (k - j) (fun v ↦ H (u, v)) 0) 0 := by
    intro k hk1
    have hdiag := iteratedDeriv_diag_eq_sum hH k 0
    simp only [H, g, smul_eq_mul] at hdiag ⊢
    rw [hdiag, Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul]
    have hIco : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    simp only [iteratedDeriv_zero, hpsi.init, hphi.init]; ring
  refine ⟨fun k hk1 hkab ↦ ?_, ?_⟩
  · rw [hsplit k hk1, Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; rw [hcross_vanish k j hj.1 hj.2 (by omega), mul_zero], add_zero]
  · rw [hsplit (a + b) (by omega),
      Finset.sum_eq_single_of_mem b (Finset.mem_Ico.mpr ⟨hb, by omega⟩) fun j hj hne ↦ by
        rw [Finset.mem_Ico] at hj; rw [hcross_vanish (a + b) j hj.1 hj.2 (by omega), mul_zero],
      Nat.add_sub_cancel, hcross_ab]
    have hchoose : ((a + b).choose b : ℝ) * (a ! : ℝ) * (b ! : ℝ) = ((a + b)! : ℝ) := by
      have hc : (a + b).choose b * a ! * b ! = (a + b)! := by
        simpa [Nat.choose_symm_add] using Nat.add_choose_mul_factorial_mul_factorial a b
      exact_mod_cast hc
    calc iteratedDeriv (a + b) (fun s ↦ f (phi s x)) 0 +
          iteratedDeriv (a + b) (fun s ↦ f (psi s x)) 0 +
          ((a + b).choose b : ℝ) *
            ((a ! : ℝ) * (b ! : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ f y (B y)) x (A x))
      _ = iteratedDeriv (a + b) (fun s ↦ f (phi s x)) 0 +
          iteratedDeriv (a + b) (fun s ↦ f (psi s x)) 0 +
          (((a + b).choose b : ℝ) * (a ! : ℝ) * (b ! : ℝ)) *
            fderiv ℝ (fun y ↦ fderiv ℝ f y (B y)) x (A x) := by ring
      _ = _ := by rw [hchoose]

private lemma hasFlowJet_commutator {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {A B : Euc n → Euc n} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {phiPos phiNeg psiPos psiNeg : ℝ → Euc n → Euc n}
    (hphiP : HasFlowJet a A phiPos) (hphiN : HasFlowJet a (-A) phiNeg)
    (hpsiP : HasFlowJet b B psiPos) (hpsiN : HasFlowJet b (-B) psiNeg)
    (hphi_inv : ∀ s y, phiPos s (phiNeg s y) = y)
    (hpsi_inv : ∀ s y, psiPos s (psiNeg s y) = y) :
    HasFlowJet (a + b) (vecFieldBracket A B)
      (fun s x ↦ psiNeg s (phiNeg s (psiPos s (phiPos s x)))) := by
  let eta : ℝ → Euc n → Euc n := fun s x ↦ psiNeg s (phiNeg s (psiPos s (phiPos s x)))
  let chi : ℝ → Euc n → Euc n := fun s x ↦ phiPos s (psiPos s x)
  let zeta : ℝ → Euc n → Euc n := fun s x ↦ psiPos s (phiPos s x)
  have heta_smooth : ContDiff ℝ ∞ (Function.uncurry eta) :=
    hpsiN.smooth.comp (contDiff_fst.prodMk (hphiN.smooth.comp (contDiff_fst.prodMk
      (hpsiP.smooth.comp (contDiff_fst.prodMk hphiP.smooth)))))
  have heta_init : ∀ x, eta 0 x = x := fun x ↦ by
    simp [eta, hphiP.init, hpsiP.init, hphiN.init, hpsiN.init]
  have hchi_split : ∀ (k : ℕ), 1 ≤ k → ∀ (f : Euc n → ℝ), ContDiff ℝ ∞ f → ∀ x,
      (∀ m, 1 ≤ m → m < k → ∀ g : Euc n → ℝ, ContDiff ℝ ∞ g →
        iteratedDeriv m (fun s ↦ g (eta s x)) 0 = 0) →
      iteratedDeriv k (fun s ↦ f (eta s x)) 0 + iteratedDeriv k (fun s ↦ f (chi s x)) 0 =
        iteratedDeriv k (fun s ↦ f (zeta s x)) 0 := by
    intro k hk1 f hf x hvan
    have hH_chi : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ f (chi p.1 (eta p.2 x))) :=
      hf.comp ((hphiP.smooth.comp (contDiff_fst.prodMk hpsiP.smooth)).comp
        (contDiff_fst.prodMk (heta_smooth.comp (contDiff_snd.prodMk contDiff_const))))
    have hdiag := iteratedDeriv_diag_eq_sum hH_chi k 0
    have h_eq : (fun s ↦ f (chi s (eta s x))) = fun s ↦ f (zeta s x) := by
      ext s; simp only [chi, eta, zeta, hpsi_inv, hphi_inv]
    have hg : ∀ u, ContDiff ℝ ∞ (fun y ↦ f (chi u y)) := fun u ↦
      hf.comp ((hphiP.smooth.comp (contDiff_const.prodMk hpsiP.smooth)).comp
        (contDiff_const.prodMk contDiff_id))
    have hLHS : iteratedDeriv k (fun s ↦ f (chi s (eta s x))) 0 =
        iteratedDeriv k (fun s ↦ f (zeta s x)) 0 := by rw [h_eq]
    rw [hdiag, Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_smul] at hLHS
    have hIco : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, one_smul,
      Nat.sub_zero, Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hzero : (fun u ↦ iteratedDeriv (k - j) (fun v ↦ f (chi u (eta v x))) 0) =
            fun _ ↦ 0 := by ext u; exact hvan (k - j) (by omega) (by omega) _ (hg u)
        rw [hzero, iteratedDeriv_const]; simp [Nat.one_le_iff_ne_zero.mp hj.1], add_zero] at hLHS
    simpa [chi, hphiP.init, hpsiP.init, heta_init] using hLHS
  have hvanish_all : ∀ k : ℕ, 1 ≤ k → k < a + b →
      ∀ (f : Euc n → ℝ), ContDiff ℝ ∞ f → ∀ x, iteratedDeriv k (fun s ↦ f (eta s x)) 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkab f hf x
      have hLHS := hchi_split k hk1 f hf x fun m hm1 hmk g hg ↦ ih m hmk hm1 (by omega) g hg x
      have hchi_exp := (flowJet_comp_expansion hb ha hA hpsiP hphiP hf x).1 k hk1 (by omega)
      have hzeta_exp := (flowJet_comp_expansion ha hb hB hphiP hpsiP hf x).1 k hk1 hkab
      dsimp only [chi, zeta] at hLHS; linarith
  refine ⟨heta_smooth, heta_init, fun f hf x k hk1 hkab ↦ hvanish_all k hk1 hkab f hf x, ?_⟩
  intro f hf x
  have hLHS := hchi_split (a + b) (by omega) f hf x
    fun m hm1 hmk g hg ↦ hvanish_all m hm1 hmk g hg x
  have hchi_exp := (flowJet_comp_expansion hb ha hA hpsiP hphiP hf x).2
  have hzeta_exp := (flowJet_comp_expansion ha hb hB hphiP hpsiP hf x).2
  have hschwarz : fderiv ℝ (fun y ↦ fderiv ℝ f y (B y)) x (A x) -
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A y)) x (B x) = fderiv ℝ f x (vecFieldBracket A B x) := by
    rw [vecFieldBracket_apply]
    exact (VectorField.fderiv_apply_lieBracket (n := (∞ : ℕ∞ω)) (hf.contDiffAt.of_le (by simp))
      (by simp) (hA.differentiable (by simp) x) (hB.differentiable (by simp) x)).symm
  have hdiff : iteratedDeriv (a + b) (fun s ↦ f (eta s x)) 0 =
      ((a + b)! : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ f y (B y)) x (A x) -
        ((a + b)! : ℝ) * fderiv ℝ (fun y ↦ fderiv ℝ f y (A y)) x (B x) := by
    dsimp only [chi, zeta] at hLHS hchi_exp hzeta_exp
    rw [add_comm b a] at hchi_exp; linarith [hLHS, hchi_exp, hzeta_exp]
  rw [hdiff, ← mul_sub, hschwarz]

private lemma hasFlowJet_globalSolution {V : Euc n → Euc n} {K : ℝ≥0}
    (hV : ContDiff ℝ ∞ V) (hK : LipschitzWith K V) :
    HasFlowJet 1 V (fun s x ↦ ODE.globalSolution V hK x s) ∧
    HasFlowJet 1 (-V) (fun s x ↦ ODE.globalSolution V hK x (-s)) := by
  have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = (∞ : ℕ∞ω) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hsol_cd : ContDiff ℝ ∞ (fun p : Euc n × ℝ ↦ ODE.globalSolution V hK p.1 p.2) := by
    simpa [htop] using ODE.contDiff_globalSolution (n := ⊤) V hK (by simpa [htop] using hV)
  refine ⟨⟨hsol_cd.comp (contDiff_snd.prodMk contDiff_fst),
      fun x ↦ ODE.globalSolution_zero V hK x, fun _ _ _ _ hk1 hlt ↦ by omega, ?_⟩,
    ⟨hsol_cd.comp (contDiff_snd.prodMk contDiff_fst.neg),
      fun x ↦ by simp [ODE.globalSolution_zero], fun _ _ _ _ hk1 hlt ↦ by omega, ?_⟩⟩
  · intro f hf x
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul]
    have hd_f : HasFDerivAt f (fderiv ℝ f x) (ODE.globalSolution V hK x 0) := by
      rw [ODE.globalSolution_zero]; exact (hf.differentiable (by simp) x).hasFDerivAt
    have hd_sol := ODE.hasDerivAt_globalSolution V hK x 0
    rw [ODE.globalSolution_zero] at hd_sol
    simpa [Function.comp_def] using (hd_f.comp_hasDerivAt 0 hd_sol).deriv
  · intro f hf x
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, Pi.neg_apply, map_neg]
    have hd_f : HasFDerivAt f (fderiv ℝ f x) (ODE.globalSolution V hK x (-0)) := by
      simp only [neg_zero, ODE.globalSolution_zero]
      exact (hf.differentiable (by simp) x).hasFDerivAt
    have hd_sol : HasDerivAt (fun s : ℝ ↦ ODE.globalSolution V hK x (-s)) (-V x) 0 := by
      have h1 := ODE.hasDerivAt_globalSolution V hK x (-0)
      simpa [Function.comp_def, ODE.globalSolution_zero] using
        h1.scomp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
    simpa [Function.comp_def, map_neg] using (hd_f.comp_hasDerivAt 0 hd_sol).deriv

/-- Positive and negative formal commutator flows associated to a bracket tree `w`. -/
noncomputable def wordFlow {m : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {K : ℝ≥0} (hK : ∀ j, LipschitzWith K (Y j)) :
    BracketWord m → (ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ×
      (ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  | .gen j =>
    (fun s x ↦ ODE.globalSolution (Y j) (hK j) x s,
     fun s x ↦ ODE.globalSolution (Y j) (hK j) x (-s))
  | .bracket a b =>
    let fa := wordFlow Y hK a
    let fb := wordFlow Y hK b
    (fun s x ↦ fb.2 s (fa.2 s (fb.1 s (fa.1 s x))),
     fun s x ↦ fa.2 s (fb.2 s (fa.1 s (fb.1 s x))))

/-- Number of elementary flow steps in `wordFlow`. -/
def wordSteps {m : ℕ} : BracketWord m → ℕ
  | .gen _ => 1
  | .bracket a b => 2 * (wordSteps a + wordSteps b)

lemma hasFlowJet_wordFlow {m : ℕ}
    {Y : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hY : ∀ j, ContDiff ℝ ∞ (Y j)) (hK : ∀ j, LipschitzWith K (Y j)) (w : BracketWord m) :
    HasFlowJet w.length (w.eval Y) (wordFlow Y hK w).1 ∧
    HasFlowJet w.length (-(w.eval Y)) (wordFlow Y hK w).2 ∧
    (∀ s y, (wordFlow Y hK w).1 s ((wordFlow Y hK w).2 s y) = y) ∧
    (∀ s y, (wordFlow Y hK w).2 s ((wordFlow Y hK w).1 s y) = y) := by
  induction w with
  | gen j =>
    obtain ⟨hP, hN⟩ := hasFlowJet_globalSolution (hY j) (hK j)
    refine ⟨hP, hN, fun s y ↦ ?_, fun s y ↦ ?_⟩
    · simpa [wordFlow, ODE.globalSolution_zero] using
        (ODE.globalSolution_add (Y j) (hK j) y (-s) s).symm
    · simpa [wordFlow, ODE.globalSolution_zero] using
        (ODE.globalSolution_add (Y j) (hK j) y s (-s)).symm
  | bracket a b iha ihb =>
    obtain ⟨haP, haN, ha_inv1, ha_inv2⟩ := iha
    obtain ⟨hbP, hbN, hb_inv1, hb_inv2⟩ := ihb
    have hcommAB := hasFlowJet_commutator a.length_pos b.length_pos (a.eval_contDiff hY)
      (b.eval_contDiff hY) haP haN hbP hbN ha_inv1 hb_inv1
    have hcommBA := hasFlowJet_commutator b.length_pos a.length_pos (b.eval_contDiff hY)
      (a.eval_contDiff hY) hbP hbN haP haN hb_inv1 ha_inv1
    have hneg_bracket : vecFieldBracket (b.eval Y) (a.eval Y) =
        -(vecFieldBracket (a.eval Y) (b.eval Y)) := by ext x; simp [vecFieldBracket_apply]
    rw [Nat.add_comm b.length a.length, hneg_bracket] at hcommBA
    refine ⟨hcommAB, hcommBA, fun s y ↦ ?_, fun s y ↦ ?_⟩
    · dsimp only [wordFlow]; rw [ha_inv1, hb_inv1, ha_inv2, hb_inv2]
    · dsimp only [wordFlow]; rw [hb_inv1, ha_inv1, hb_inv2, ha_inv2]

private lemma isSubunitReachable_gen {m : ℕ} {X Y : Fin m → Euc n → Euc n} {U : Set (Euc n)}
    {K : ℝ≥0} (hK : ∀ j, LipschitzWith K (Y j)) (hXY : ∀ j, EqOn (Y j) (X j) U)
    (j : Fin m) (s : ℝ) (x : Euc n)
    (hstay : ∀ τ ∈ uIcc 0 s, ODE.globalSolution (Y j) (hK j) x τ ∈ U) :
    ∃ γ : ℝ → Euc n, IsSubunitCurve X U |s| γ ∧ γ 0 = x ∧
      γ |s| = ODE.globalSolution (Y j) (hK j) x s := by
  by_cases hs0 : s = 0
  · subst hs0; rw [abs_zero]
    have hxU : x ∈ U := by simpa [ODE.globalSolution_zero] using hstay 0 left_mem_uIcc
    exact ⟨fun _ ↦ x, isSubunitCurve_const X hxU, rfl, (ODE.globalSolution_zero _ _ x).symm⟩
  · set σ : ℝ := if 0 ≤ s then 1 else -1
    have hσ_abs : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
    have hs_eq : σ * |s| = s := by
      simp only [σ]
      rcases le_or_gt 0 s with hle | hlt
      · simp [hle, abs_of_nonneg hle]
      · simp [not_le.mpr hlt, abs_of_neg hlt]
    let γ : ℝ → Euc n := fun t ↦ ODE.globalSolution (Y j) (hK j) x (σ * t)
    let A : ℝ → EuclideanSpace ℝ (Fin m) := fun _ ↦ σ • EuclideanSpace.single j (1 : ℝ)
    have hmap : ∀ t ∈ Icc 0 |s|, σ * t ∈ uIcc 0 s := fun t ht ↦ by
      rcases le_or_gt 0 s with hle | hlt
      · rw [show σ = 1 from ite_eq_left hle, one_mul, uIcc_of_le hle]
        exact ⟨ht.1, ht.2.trans_eq (abs_of_nonneg hle)⟩
      · rw [show σ = -1 from ite_eq_right (not_le.mpr hlt), neg_one_mul, uIcc_of_ge hlt.le]
        have habs : |s| = -s := abs_of_neg hlt; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (σ • Y j (γ t)) t := fun t ↦ by
      simpa [γ, Function.comp_def, mul_one] using
        (ODE.hasDerivAt_globalSolution (Y j) (hK j) x (σ * t)).scomp t
          ((hasDerivAt_id t).const_mul σ)
    have hγ_cd1 : ContDiff ℝ 1 γ :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun t ↦ (ODE.hasDerivAt_globalSolution _ _ x t).differentiableAt, by
          have heq : deriv (ODE.globalSolution (Y j) (hK j) x) =
              fun t ↦ Y j (ODE.globalSolution (Y j) (hK j) x t) :=
            funext fun t ↦ (ODE.hasDerivAt_globalSolution _ _ x t).deriv
          rw [heq]; exact (hK j).continuous.comp (ODE.continuous_globalSolution_apply _ _ x)⟩).comp
        (contDiff_const.mul contDiff_id)
    refine ⟨γ, ⟨abs_nonneg s, A, ⟨hγ_cd1.contDiffOn.absolutelyContinuousOnInterval,
      fun t ht ↦ hstay (σ * t) (hmap t ht), aestronglyMeasurable_const, ?_⟩, ?_⟩,
      by simp [γ, ODE.globalSolution_zero], by simp [γ, hs_eq]⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hmemU : γ t ∈ U := hstay (σ * t) (hmap t ⟨ht.1.le, ht.2⟩)
      rw [show ∑ i : Fin m, A t i • X i (γ t) = σ • Y j (γ t) by
        simp [A, PiLp.single_apply, ite_smul, hXY j hmemU]]
      exact hγ_deriv t
    · exact Eventually.of_forall fun _ ↦ by simp [A, norm_smul, Real.norm_eq_abs, hσ_abs]

lemma isSubunitReachable_wordFlow {m : ℕ}
    {X Y : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0} {M : ℝ}
    (hM : 0 ≤ M) (hK : ∀ j, LipschitzWith K (Y j))
    (hY_bound : ∀ j z, ‖Y j z‖ ≤ M) (hXY : ∀ j, EqOn (Y j) (X j) U) :
    ∀ (w : BracketWord m) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      (∀ y, ‖y - x‖ ≤ (wordSteps w : ℝ) * M * |s| → y ∈ U) →
      (‖(wordFlow Y hK w).1 s x - x‖ ≤ (wordSteps w : ℝ) * M * |s| ∧
        ∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin n),
          IsSubunitCurve X U ((wordSteps w : ℝ) * |s|) γ₁ ∧
            γ₁ 0 = x ∧ γ₁ ((wordSteps w : ℝ) * |s|) = (wordFlow Y hK w).1 s x) ∧
      (‖(wordFlow Y hK w).2 s x - x‖ ≤ (wordSteps w : ℝ) * M * |s| ∧
        ∃ γ₂ : ℝ → EuclideanSpace ℝ (Fin n),
          IsSubunitCurve X U ((wordSteps w : ℝ) * |s|) γ₂ ∧
            γ₂ 0 = x ∧ γ₂ ((wordSteps w : ℝ) * |s|) = (wordFlow Y hK w).2 s x) := by
  have hgen_dist : ∀ (j : Fin m) (τ : ℝ) (z : Euc n),
      ‖ODE.globalSolution (Y j) (hK j) z τ - z‖ ≤ M * |τ| := fun j τ z ↦ by
    rw [ODE.globalSolution_eq_integral (Y j) (hK j) z τ, add_sub_cancel_left]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
      (C := M) (f := fun u ↦ Y j (ODE.globalSolution (Y j) (hK j) z u)) fun u _ ↦ hY_bound j _
  have hstep2 : ∀ {f₁ f₂ : Euc n → Euc n} {c₁ c₂ s : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ →
      (∀ z, (∀ y, ‖y - z‖ ≤ c₁ * M * |s| → y ∈ U) → ‖f₁ z - z‖ ≤ c₁ * M * |s| ∧
        ∃ γ : ℝ → Euc n, IsSubunitCurve X U (c₁ * |s|) γ ∧ γ 0 = z ∧ γ (c₁ * |s|) = f₁ z) →
      (∀ z, (∀ y, ‖y - z‖ ≤ c₂ * M * |s| → y ∈ U) → ‖f₂ z - z‖ ≤ c₂ * M * |s| ∧
        ∃ γ : ℝ → Euc n, IsSubunitCurve X U (c₂ * |s|) γ ∧ γ 0 = z ∧ γ (c₂ * |s|) = f₂ z) →
      ∀ z, (∀ y, ‖y - z‖ ≤ (c₁ + c₂) * M * |s| → y ∈ U) →
        ‖f₂ (f₁ z) - z‖ ≤ (c₁ + c₂) * M * |s| ∧
          ∃ γ : ℝ → Euc n, IsSubunitCurve X U ((c₁ + c₂) * |s|) γ ∧
            γ 0 = z ∧ γ ((c₁ + c₂) * |s|) = f₂ (f₁ z) := by
    intro f₁ f₂ c₁ c₂ s hc₁ hc₂ hf₁ hf₂ z hball
    have hM_nn : 0 ≤ M * |s| := mul_nonneg hM (abs_nonneg s)
    obtain ⟨hd₁, γ₁, hγ₁, hγ₁0, hγ₁e⟩ := hf₁ z fun y hy ↦ hball y (by nlinarith)
    obtain ⟨hd₂, γ₂, hγ₂, hγ₂0, hγ₂e⟩ := hf₂ (f₁ z) fun y hy ↦ hball y <| by
      have htri := norm_sub_le_norm_sub_add_norm_sub y (f₁ z) z; nlinarith
    have htot : ‖f₂ (f₁ z) - z‖ ≤ (c₁ + c₂) * M * |s| := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (f₂ (f₁ z)) (f₁ z) z; nlinarith
    obtain ⟨γ, hγ, hγ0, hγe⟩ := hγ₁.concat hγ₂ (hγ₁e.trans hγ₂0.symm)
    rw [← add_mul] at hγ hγe
    exact ⟨htot, γ, hγ, hγ0.trans hγ₁0, hγe.trans hγ₂e⟩
  intro w
  induction w with
  | gen j =>
    intro s x hball
    simp only [wordSteps, Nat.cast_one, one_mul, wordFlow] at hball ⊢
    have hstay : ∀ r' : ℝ, |r'| = |s| → ∀ τ ∈ uIcc 0 r', ODE.globalSolution (Y j) (hK j) x τ ∈ U :=
      fun r' hr' τ hτ ↦ hball _ <| by
        have hτr : |τ| ≤ |r'| := by
          rcases le_total 0 r' with h0 | h0
          · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
          · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
        exact (hgen_dist j τ x).trans (mul_le_mul_of_nonneg_left (hr' ▸ hτr) hM)
    obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁s⟩ := isSubunitReachable_gen hK hXY j s x (hstay s rfl)
    obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂s⟩ := isSubunitReachable_gen hK hXY j (-s) x (hstay (-s) (abs_neg s))
    rw [abs_neg] at hγ₂ hγ₂s
    exact ⟨⟨hgen_dist j s x, γ₁, hγ₁, hγ₁0, hγ₁s⟩,
      ⟨by simpa only [abs_neg] using hgen_dist j (-s) x, γ₂, hγ₂, hγ₂0, hγ₂s⟩⟩
  | bracket a b iha ihb =>
    intro s x hball
    have h2ab : ((wordSteps a : ℝ) + (wordSteps b : ℝ)) + ((wordSteps a : ℝ) + (wordSteps b : ℝ)) =
        (wordSteps (BracketWord.bracket a b) : ℝ) := by
      simp only [wordSteps, Nat.cast_mul, Nat.cast_add]; ring
    have h2ba : ((wordSteps b : ℝ) + (wordSteps a : ℝ)) + ((wordSteps b : ℝ) + (wordSteps a : ℝ)) =
        (wordSteps (BracketWord.bracket a b) : ℝ) := by
      simp only [wordSteps, Nat.cast_mul, Nat.cast_add]; ring
    have h1 := hstep2 (add_nonneg (Nat.cast_nonneg (wordSteps a)) (Nat.cast_nonneg (wordSteps b)))
      (add_nonneg (Nat.cast_nonneg (wordSteps a)) (Nat.cast_nonneg (wordSteps b)))
      (hstep2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (fun z hz ↦ (iha s z hz).1) (fun z hz ↦ (ihb s z hz).1))
      (hstep2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (fun z hz ↦ (iha s z hz).2) (fun z hz ↦ (ihb s z hz).2))
      x (by rw [h2ab]; exact hball)
    have h2 := hstep2 (add_nonneg (Nat.cast_nonneg (wordSteps b)) (Nat.cast_nonneg (wordSteps a)))
      (add_nonneg (Nat.cast_nonneg (wordSteps b)) (Nat.cast_nonneg (wordSteps a)))
      (hstep2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (fun z hz ↦ (ihb s z hz).1) (fun z hz ↦ (iha s z hz).1))
      (hstep2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (fun z hz ↦ (ihb s z hz).2) (fun z hz ↦ (iha s z hz).2))
      x (by rw [h2ba]; exact hball)
    rw [h2ab] at h1; rw [h2ba] at h2
    exact ⟨h1, h2⟩

end FlowJets

end Papers.arxiv_2202_14008

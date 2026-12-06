module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14724.GradCombCore

import Mathlib.Tactic.FinCases

/-!
# Examples 7–8 in `GradComb(ℕ)` and the 7-State Derivative Automaton

This module formalizes Examples 7 and 8 and Figure 2 (`main.tex:1018-1154`) from Section 6
(`sec new mon`) of Attou, Mignot, Miklarz, and Nicart, *"Monadic Expressions and their
Derivatives"*, building on `Papers.arxiv_2208_14724.GradCombCore`:

## Main definitions

* `Papers.arxiv_2208_14724.extDistFiniteAutomaton`: the explicit 7-state finite
  `CatAutomaton (KleisliCat (GradComb ℕ)) TwoChar` for Example 7 (`main.tex:1018-1143`).
* `Papers.arxiv_2208_14724.stateGC7`, `Papers.arxiv_2208_14724.stateSeries8`,
  `Papers.arxiv_2208_14724.extDistSinkAutomaton`, `Papers.arxiv_2208_14724.omitSink`: formal
  simulation of the accessible sub-automaton of `derivativeAutomaton` modulo series equivalence
  and sink omission.
* `Papers.arxiv_2208_14724.ThreeChar`, `Papers.arxiv_2208_14724.extDistMulStarC`,
  `Papers.arxiv_2208_14724.extDistMulStarCTerm`: setup for Example 8 (`main.tex:1147-1154`).

## Main results

* `Papers.arxiv_2208_14724.extDistGCExpr_derivWord_aaa_null`,
* `Papers.arxiv_2208_14724.extDistGCExpr_derivWord_aab_null`,
* `Papers.arxiv_2208_14724.extDistFiniteAutomaton_weight`,
* `Papers.arxiv_2208_14724.extDistSinkAutomaton_simulates_derivativeAutomaton`,
* `Papers.arxiv_2208_14724.extDistSinkAutomaton_omitSink_weight`,
* `Papers.arxiv_2208_14724.extDistFiniteAutomaton_state_weight`, and
* `Papers.arxiv_2208_14724.extDistFiniteAutomaton_accessible`: Example 7 (`ex finite deriv`) and
  exact correspondence with the accessible quotient of `derivativeAutomaton`.
* `Papers.arxiv_2208_14724.extDistMulStarC_derivWord_aPow_weight`,
  `Papers.arxiv_2208_14724.extDistMulStarC_derivWord_aPow_eq`,
  `Papers.arxiv_2208_14724.extDistMulStarCTerm_null`,
  `Papers.arxiv_2208_14724.extDistMulStarCTerm_series_infinite`,
  `Papers.arxiv_2208_14724.extDistMulStarC_derivWord_infinite`,
  `Papers.arxiv_2208_14724.extDistMulStarC_derivTerms_infinite`, and
  `Papers.arxiv_2208_14724.extDistMulStarC_derivSeriesTerms_infinite`: Example 8 (`F = E · c*`
  produces infinitely many semantically distinct derivated-term states in `GradComb(ℕ)`).
-/

namespace Papers.arxiv_2208_14724

open CategoryTheory

public section

/-! ## Example 7: `ExtDist` in `GradComb(ℕ)` and Finite 7-State Automaton (`main.tex:1018-1143`) -/

section Example7

/-- Star of `a` in `ProperExpr (GradComb ℕ) TwoChar`. -/
noncomputable def starAGC : ProperExpr (GradComb ℕ) TwoChar :=
  ProperExpr.star (ProperExpr.char TwoChar.a) (ProperExpr.null_char TwoChar.a)

/-- Star of `b` in `ProperExpr (GradComb ℕ) TwoChar`. -/
noncomputable def starBGC : ProperExpr (GradComb ℕ) TwoChar :=
  ProperExpr.star (ProperExpr.char TwoChar.b) (ProperExpr.null_char TwoChar.b)

/-- The `GradComb(ℕ)`-monadic expression
`E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` from Example 7 (`ex finite deriv`,
`main.tex:1020`). -/
noncomputable def extDistGCExpr : ProperExpr (GradComb ℕ) TwoChar :=
  ProperExpr.func (GradComb.liftOp extDist)
    ![ProperExpr.add (ProperExpr.mul starAGC starBGC) (ProperExpr.mul starBGC starAGC),
      ProperExpr.mul starBGC (ProperExpr.mul starAGC starBGC),
      ProperExpr.mul starAGC (ProperExpr.mul starBGC starAGC)]

private theorem gc_star_coeff_const (c : TwoChar) (w : List TwoChar) :
    (FormalSeries.star (ProperExpr.char (M := GradComb ℕ) c).series).coeff w =
      GradComb.const (if ∀ x ∈ w, x = c then 1 else 0) := by
  induction w with
  | nil =>
    rw [FormalSeries.star_coeff_nil]
    simp
  | cons y v ih =>
    rw [FormalSeries.star_coeff_cons, Finset.sum_eq_single 0]
    · simp only [List.take_zero, List.drop_zero, ProperExpr.series_char]
      rw [FormalSeries.char_coeff_cons]
      rw [ProperExpr.series_char] at ih
      by_cases hyc : y = c
      · simp [hyc, ih]
      · simp [hyc]
    · intro i hi hne0
      have hne : v.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [ProperExpr.series_char, FormalSeries.char_coeff_cons]
      simp [hne]
    · intro h; simp at h

private theorem gc_const_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, GradComb.const (S := PUnit.{1}) (f i)) = GradComb.const (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, GradComb.const_add_punit]

private theorem lc_sum_scalar {ι : Type*} (s : Finset ι) (f : ι → LinComb ℕ PUnit.{1}) :
    LinComb.toScalar (∑ i ∈ s, f i) = ∑ i ∈ s, LinComb.toScalar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, LinComb.toScalar_add, ih]

private theorem gc_mul_weight_eq_const (E₁ E₂ : ProperExpr (GradComb ℕ) TwoChar)
    (F₁ F₂ : ProperExpr (LinComb ℕ) TwoChar)
    (h₁ : ∀ u, ProperExpr.weight u E₁ = GradComb.const (LinComb.toScalar (ProperExpr.weight u F₁)))
    (h₂ : ∀ u, ProperExpr.weight u E₂ = GradComb.const (LinComb.toScalar (ProperExpr.weight u F₂)))
    (w : List TwoChar) :
    ProperExpr.weight w (ProperExpr.mul E₁ E₂) =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w (ProperExpr.mul F₁ F₂))) := by
  rw [ProperExpr.weight_mul, ProperExpr.weight_mul, lc_sum_scalar, ← gc_const_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h₁, h₂, LinComb.toScalar_mul, GradComb.const_mul_punit]

private theorem starAGC_weight (w : List TwoChar) :
    ProperExpr.weight w starAGC =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w starA)) := by
  rw [ProperExpr.weight_eq_series_coeff, starAGC, ProperExpr.series_star, gc_star_coeff_const,
    toScalar_starA]

private theorem starBGC_weight (w : List TwoChar) :
    ProperExpr.weight w starBGC =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w starB)) := by
  rw [ProperExpr.weight_eq_series_coeff, starBGC, ProperExpr.series_star, gc_star_coeff_const,
    toScalar_starB]

/-- Exact weight agreement between the `GradComb(ℕ)` and `LinComb(ℕ)` realizations of
`E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` on every word `w : List TwoChar`. -/
theorem extDistGCExpr_weight (w : List TwoChar) :
    ProperExpr.weight w extDistGCExpr =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w extDistExpr)) := by
  rw [extDistGCExpr, ProperExpr.weight_func, extDistExpr_weight_eq]
  have hab : ∀ u, ProperExpr.weight u (ProperExpr.mul starAGC starBGC) =
      GradComb.const (LinComb.toScalar (ProperExpr.weight u (ProperExpr.mul starA starB))) :=
    gc_mul_weight_eq_const starAGC starBGC starA starB starAGC_weight starBGC_weight
  have hba : ∀ u, ProperExpr.weight u (ProperExpr.mul starBGC starAGC) =
      GradComb.const (LinComb.toScalar (ProperExpr.weight u (ProperExpr.mul starB starA))) :=
    gc_mul_weight_eq_const starBGC starAGC starB starA starBGC_weight starAGC_weight
  have hbab : ∀ u, ProperExpr.weight u (ProperExpr.mul starBGC (ProperExpr.mul starAGC starBGC)) =
      GradComb.const (LinComb.toScalar
        (ProperExpr.weight u (ProperExpr.mul starB (ProperExpr.mul starA starB)))) :=
    gc_mul_weight_eq_const _ _ _ _ starBGC_weight hab
  have haba : ∀ u, ProperExpr.weight u (ProperExpr.mul starAGC (ProperExpr.mul starBGC starAGC)) =
      GradComb.const (LinComb.toScalar
        (ProperExpr.weight u (ProperExpr.mul starA (ProperExpr.mul starB starA)))) :=
    gc_mul_weight_eq_const _ _ _ _ starAGC_weight hba
  have harg : (fun i : Fin 3 ↦ ProperExpr.weight w
      (![ProperExpr.add (ProperExpr.mul starAGC starBGC) (ProperExpr.mul starBGC starAGC),
         ProperExpr.mul starBGC (ProperExpr.mul starAGC starBGC),
         ProperExpr.mul starAGC (ProperExpr.mul starBGC starAGC)] i)) =
      fun i ↦ GradComb.const
        (![LinComb.toScalar
             (ProperExpr.weight w
               (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))),
           LinComb.toScalar
             (ProperExpr.weight w (ProperExpr.mul starB (ProperExpr.mul starA starB))),
           LinComb.toScalar
             (ProperExpr.weight w (ProperExpr.mul starA (ProperExpr.mul starB starA)))] i) := by
    funext i; fin_cases i
    · change ProperExpr.weight w
          (ProperExpr.add (ProperExpr.mul starAGC starBGC) (ProperExpr.mul starBGC starAGC)) =
        GradComb.const (LinComb.toScalar (ProperExpr.weight w
          (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))))
      rw [ProperExpr.weight_add, ProperExpr.weight_add, hab, hba,
        LinComb.toScalar_add, GradComb.const_add_punit]
    · exact hbab w
    · exact haba w
  rw [harg, GradComb.liftOp_const]

/-- **Example 7** (`ex finite deriv`, `main.tex:1029-1031`):
`weight_{aaa}(E) = d_{aaa}(E) >>= Null = 3` in `GradComb(ℕ)`. -/
theorem extDistGCExpr_derivWord_aaa_null :
    GradComb.evalAtOne
      (derivWord (gradCombSupport ℕ TwoChar) [.a, .a, .a] extDistGCExpr >>= ProperExpr.null) =
        3 := by
  rw [← weight_eq_derivWord_bind_null, extDistGCExpr_weight, GradComb.evalAtOne_const]
  exact extDistExpr_weight_aaa

/-- **Example 7** (`ex finite deriv`, `main.tex:1032-1033`):
`weight_{aab}(E) = d_{aab}(E) >>= Null = 0` in `GradComb(ℕ)`. -/
theorem extDistGCExpr_derivWord_aab_null :
    GradComb.evalAtOne
      (derivWord (gradCombSupport ℕ TwoChar) [.a, .a, .b] extDistGCExpr >>= ProperExpr.null) =
        0 := by
  rw [← weight_eq_derivWord_bind_null, extDistGCExpr_weight, GradComb.evalAtOne_const]
  exact extDistExpr_weight_aab

/-- Explicit transition step of the 7-state finite `GradComb(ℕ)`-automaton for Example 7. -/
private noncomputable def extDistStep : TwoChar → Fin 7 → GradComb ℕ (Fin 7)
  | .a, ⟨0, _⟩ => GradComb.opAct extDist
      ![GradComb.add (pure 1) (pure 2), pure 1, GradComb.add (pure 5) (pure 2)]
  | .a, ⟨1, _⟩ => pure 1
  | .a, ⟨2, _⟩ => pure 2
  | .a, ⟨3, _⟩ => GradComb.const 0
  | .a, ⟨4, _⟩ => pure 2
  | .a, ⟨5, _⟩ => GradComb.add (pure 5) (pure 2)
  | .a, ⟨6, _⟩ => pure 1
  | .b, ⟨0, _⟩ => GradComb.opAct extDist
      ![GradComb.add (pure 3) (pure 4), GradComb.add (pure 6) (pure 3), pure 4]
  | .b, ⟨1, _⟩ => pure 3
  | .b, ⟨2, _⟩ => GradComb.const 0
  | .b, ⟨3, _⟩ => pure 3
  | .b, ⟨4, _⟩ => pure 4
  | .b, ⟨5, _⟩ => pure 4
  | .b, ⟨6, _⟩ => GradComb.add (pure 6) (pure 3)

/-- The 7-state finite `CatAutomaton (KleisliCat (GradComb ℕ)) TwoChar` for Example 7
(Figure 2, `main.tex:1035-1143`). The states `0, ..., 6` represent:
`0 ↦ E`, `1 ↦ a*b*`, `2 ↦ a*`, `3 ↦ b*`, `4 ↦ b*a*`, `5 ↦ a*b*a*`, `6 ↦ b*a*b*`. -/
noncomputable def extDistFiniteAutomaton :
    CatAutomaton (KleisliCat (GradComb ℕ)) TwoChar
      (KleisliCat.mk (GradComb ℕ) PUnit.{1}) (KleisliCat.mk (GradComb ℕ) (Fin 7))
      (KleisliCat.mk (GradComb ℕ) PUnit.{1}) where
  initMor _ := pure (0 : Fin 7)
  trans c q := extDistStep c q
  finalMor _ := GradComb.const 1

private theorem extDistFiniteAutomaton_trans (c : TwoChar) (q : Fin 7) :
    kleisliEval (extDistFiniteAutomaton.trans c) q = extDistStep c q :=
  kleisliEval_apply (extDistStep c) q

private theorem extDistFiniteAutomaton_init :
    kleisliEval extDistFiniteAutomaton.initMor PUnit.unit = pure (0 : Fin 7) :=
  kleisliEval_apply (fun _ : PUnit.{1} ↦ (pure (0 : Fin 7) : GradComb ℕ (Fin 7))) PUnit.unit

private theorem extDistFiniteAutomaton_final (q : Fin 7) :
    kleisliEval extDistFiniteAutomaton.finalMor q = GradComb.const 1 :=
  kleisliEval_apply (fun _ : Fin 7 ↦ (GradComb.const 1 : GradComb ℕ PUnit.{1})) q

private noncomputable def stateExpr7 : Fin 7 → ProperExpr (LinComb ℕ) TwoChar
  | ⟨0, _⟩ => extDistExpr
  | ⟨1, _⟩ => ProperExpr.mul starA starB
  | ⟨2, _⟩ => starA
  | ⟨3, _⟩ => starB
  | ⟨4, _⟩ => ProperExpr.mul starB starA
  | ⟨5, _⟩ => ProperExpr.mul starA (ProperExpr.mul starB starA)
  | ⟨6, _⟩ => ProperExpr.mul starB (ProperExpr.mul starA starB)

private theorem weight_cons_starA (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) starA) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v starA)
      | .b => 0 := by
  rw [toScalar_starA, toScalar_starA]
  cases c <;> simp

private theorem weight_cons_starB (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) starB) =
      match c with
      | .a => 0
      | .b => LinComb.toScalar (ProperExpr.weight v starB) := by
  rw [toScalar_starB, toScalar_starB]
  cases c <;> simp

private theorem weight_cons_mul_lc (E₁ E₂ : ProperExpr (LinComb ℕ) TwoChar) (c : TwoChar)
    (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) (ProperExpr.mul E₁ E₂)) =
      (∑ i ∈ Finset.range (v.length + 1),
        LinComb.toScalar (ProperExpr.weight (c :: v.take i) E₁) *
          LinComb.toScalar (ProperExpr.weight (v.drop i) E₂)) +
      LinComb.toScalar (ProperExpr.weight [] E₁) *
        LinComb.toScalar (ProperExpr.weight (c :: v) E₂) := by
  rw [ProperExpr.weight_eq_series_coeff, ProperExpr.series_mul,
    FormalSeries.mul_coeff_reverse_split, LinComb.toScalar_add, lc_sum_scalar,
    LinComb.toScalar_mul]
  simp only [← ProperExpr.weight_eq_series_coeff]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ LinComb.toScalar_mul _ _

private theorem weight_nil_starA : LinComb.toScalar (ProperExpr.weight [] starA) = 1 := by
  rw [toScalar_starA]; simp

private theorem weight_nil_starB : LinComb.toScalar (ProperExpr.weight [] starB) = 1 := by
  rw [toScalar_starB]; simp

private theorem weight_cons_ab (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) (ProperExpr.mul starA starB)) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starA starB))
      | .b => LinComb.toScalar (ProperExpr.weight v starB) := by
  rw [weight_cons_mul_lc, weight_nil_starA, one_mul, weight_cons_starB]
  cases c with
  | a =>
    simp only [weight_cons_starA, add_zero]
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm
  | b =>
    simp [weight_cons_starA]

private theorem weight_cons_ba (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar (ProperExpr.weight (c :: v) (ProperExpr.mul starB starA)) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v starA)
      | .b => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starB starA)) := by
  rw [weight_cons_mul_lc, weight_nil_starB, one_mul, weight_cons_starA]
  cases c with
  | a =>
    simp [weight_cons_starB]
  | b =>
    simp only [weight_cons_starB, add_zero]
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm

private theorem weight_cons_aba (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar
      (ProperExpr.weight (c :: v) (ProperExpr.mul starA (ProperExpr.mul starB starA))) =
      match c with
      | .a =>
        LinComb.toScalar
          (ProperExpr.weight v (ProperExpr.mul starA (ProperExpr.mul starB starA))) +
        LinComb.toScalar (ProperExpr.weight v starA)
      | .b => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starB starA)) := by
  rw [weight_cons_mul_lc, weight_nil_starA, one_mul, weight_cons_ba]
  cases c with
  | a =>
    simp only [weight_cons_starA]
    congr 1
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm
  | b =>
    simp [weight_cons_starA]

private theorem weight_cons_bab (c : TwoChar) (v : List TwoChar) :
    LinComb.toScalar
      (ProperExpr.weight (c :: v) (ProperExpr.mul starB (ProperExpr.mul starA starB))) =
      match c with
      | .a => LinComb.toScalar (ProperExpr.weight v (ProperExpr.mul starA starB))
      | .b =>
        LinComb.toScalar
          (ProperExpr.weight v (ProperExpr.mul starB (ProperExpr.mul starA starB))) +
        LinComb.toScalar (ProperExpr.weight v starB) := by
  rw [weight_cons_mul_lc, weight_nil_starB, one_mul, weight_cons_ab]
  cases c with
  | a =>
    simp [weight_cons_starB]
  | b =>
    simp only [weight_cons_starB]
    congr 1
    rw [ProperExpr.weight_mul, lc_sum_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ (LinComb.toScalar_mul _ _).symm

private theorem stateExpr7_nil (q : Fin 7) :
    LinComb.toScalar (ProperExpr.weight [] (stateExpr7 q)) = 1 := by
  fin_cases q
  · rw [stateExpr7, extDistExpr_weight_eq, extDist_apply]
    have h0 : LinComb.toScalar (ProperExpr.weight []
        (ProperExpr.add (ProperExpr.mul starA starB) (ProperExpr.mul starB starA))) = 2 := by
      rw [ProperExpr.weight_add, LinComb.toScalar_add, ProperExpr.weight_mul, ProperExpr.weight_mul]
      simp [weight_nil_starA, weight_nil_starB]
    have h1 : LinComb.toScalar (ProperExpr.weight []
        (ProperExpr.mul starB (ProperExpr.mul starA starB))) = 1 := by
      rw [ProperExpr.weight_mul]
      simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]
    have h2 : LinComb.toScalar (ProperExpr.weight []
        (ProperExpr.mul starA (ProperExpr.mul starB starA))) = 1 := by
      rw [ProperExpr.weight_mul]
      simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]
    rw [h0, h1, h2]
    decide
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB]
  · exact weight_nil_starA
  · exact weight_nil_starB
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB]
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]
  · rw [stateExpr7, ProperExpr.weight_mul]
    simp [weight_nil_starA, weight_nil_starB, ProperExpr.weight_mul]

private theorem extDistFiniteAutomaton_run (w : List TwoChar) (q : Fin 7) :
    kleisliEval (extDistFiniteAutomaton.transWord w ≫ extDistFiniteAutomaton.finalMor) q =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w (stateExpr7 q))) := by
  induction w generalizing q with
  | nil =>
    rw [CatAutomaton.transWord_nil, Category.id_comp, extDistFiniteAutomaton_final, stateExpr7_nil]
  | cons c v ih =>
    rw [CatAutomaton.transWord_cons, Category.assoc, kleisliEval_comp]
    ext φ
    rw [GradComb.eval_bind, GradComb.eval_const]
    have hih : (fun s : Fin 7 ↦
        (kleisliEval (extDistFiniteAutomaton.transWord v ≫ extDistFiniteAutomaton.finalMor) s).eval
          φ) = fun s ↦ LinComb.toScalar (ProperExpr.weight v (stateExpr7 s)) := by
      funext s; rw [ih s, GradComb.eval_const]
    rw [hih, extDistFiniteAutomaton_trans]
    fin_cases q <;> cases c <;> dsimp only [extDistStep, stateExpr7]
    · rw [GradComb.eval_opAct, extDistExpr_weight_eq]
      congr 1; funext i; fin_cases i
      · change (GradComb.add (pure (1 : Fin 7)) (pure 2)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure,
          ProperExpr.weight_add, LinComb.toScalar_add, weight_cons_ab, weight_cons_ba]; rfl
      · change (pure (1 : Fin 7) : GradComb ℕ (Fin 7)).eval _ = _
        rw [GradComb.eval_pure, weight_cons_bab]; rfl
      · change (GradComb.add (pure (5 : Fin 7)) (pure 2)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_aba]; rfl
    · rw [GradComb.eval_opAct, extDistExpr_weight_eq]
      congr 1; funext i; fin_cases i
      · change (GradComb.add (pure (3 : Fin 7)) (pure 4)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure,
          ProperExpr.weight_add, LinComb.toScalar_add, weight_cons_ab, weight_cons_ba]; rfl
      · change (GradComb.add (pure (6 : Fin 7)) (pure 3)).eval _ = _
        rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_bab]; rfl
      · change (pure (4 : Fin 7) : GradComb ℕ (Fin 7)).eval _ = _
        rw [GradComb.eval_pure, weight_cons_aba]; rfl
    · rw [GradComb.eval_pure, weight_cons_ab]
    · rw [GradComb.eval_pure, weight_cons_ab]
    · rw [GradComb.eval_pure, weight_cons_starA]
    · rw [GradComb.eval_const, weight_cons_starA]
    · rw [GradComb.eval_const, weight_cons_starB]
    · rw [GradComb.eval_pure, weight_cons_starB]
    · rw [GradComb.eval_pure, weight_cons_ba]
    · rw [GradComb.eval_pure, weight_cons_ba]
    · rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_aba]
    · rw [GradComb.eval_pure, weight_cons_aba]
    · rw [GradComb.eval_pure, weight_cons_bab]
    · rw [GradComb.eval_add, GradComb.eval_pure, GradComb.eval_pure, weight_cons_bab]

/-- **Example 7** (`ex finite deriv`, Figure 2, `main.tex:1035-1143`): the 7-state finite
`KleisliCat (GradComb ℕ)`-automaton `extDistFiniteAutomaton` recognizes the exact formal series
of `ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` on every word `w : List TwoChar`. -/
theorem extDistFiniteAutomaton_weight (w : List TwoChar) :
    kleisliEval (extDistFiniteAutomaton.weight w) PUnit.unit =
      ProperExpr.weight w extDistGCExpr := by
  rw [CatAutomaton.weight_eq, kleisliEval_comp, extDistFiniteAutomaton_init, pure_bind,
    extDistFiniteAutomaton_run, extDistGCExpr_weight]
  rfl

theorem extDistFiniteAutomaton_evalAtOne_weight (w : List TwoChar) :
    GradComb.evalAtOne (kleisliEval (extDistFiniteAutomaton.weight w) PUnit.unit) =
      LinComb.toScalar (ProperExpr.weight w extDistExpr) := by
  rw [extDistFiniteAutomaton_weight, extDistGCExpr_weight, GradComb.evalAtOne_const]

/-- The 7 non-sink `GradComb(ℕ)` state expressions corresponding to states `0, ..., 6` of
`extDistFiniteAutomaton` and Figure 2 (`main.tex:1035-1143`). -/
noncomputable def stateGC7 : Fin 7 → ProperExpr (GradComb ℕ) TwoChar
  | ⟨0, _⟩ => extDistGCExpr
  | ⟨1, _⟩ => ProperExpr.mul starAGC starBGC
  | ⟨2, _⟩ => starAGC
  | ⟨3, _⟩ => starBGC
  | ⟨4, _⟩ => ProperExpr.mul starBGC starAGC
  | ⟨5, _⟩ => ProperExpr.mul starAGC (ProperExpr.mul starBGC starAGC)
  | ⟨6, _⟩ => ProperExpr.mul starBGC (ProperExpr.mul starAGC starBGC)

/-- Canonical embedding of the 7 non-sink states (`some q`) and the omitted sink state (`none ↦ 0`)
into `SeriesExpr (GradComb ℕ) TwoChar` (`main.tex:1019, 1041`). -/
noncomputable def stateSeries8 : Option (Fin 7) → SeriesExpr (GradComb ℕ) TwoChar
  | some q => SeriesExpr.mk (stateGC7 q)
  | none => 0

private theorem stateGC7_weight (q : Fin 7) (w : List TwoChar) :
    ProperExpr.weight w (stateGC7 q) =
      GradComb.const (LinComb.toScalar (ProperExpr.weight w (stateExpr7 q))) := by
  fin_cases q
  · exact extDistGCExpr_weight w
  · exact gc_mul_weight_eq_const _ _ _ _ starAGC_weight starBGC_weight w
  · exact starAGC_weight w
  · exact starBGC_weight w
  · exact gc_mul_weight_eq_const _ _ _ _ starBGC_weight starAGC_weight w
  · exact gc_mul_weight_eq_const _ _ _ _ starAGC_weight
      (gc_mul_weight_eq_const _ _ _ _ starBGC_weight starAGC_weight) w
  · exact gc_mul_weight_eq_const _ _ _ _ starBGC_weight
      (gc_mul_weight_eq_const _ _ _ _ starAGC_weight starBGC_weight) w

private theorem evalAtOne_stateSeries8 (o : Option (Fin 7)) (w : List TwoChar) :
    GradComb.evalAtOne ((stateSeries8 o).series.coeff w) =
      match o with
      | none => 0
      | some q =>
        GradComb.evalAtOne
          (kleisliEval (extDistFiniteAutomaton.transWord w ≫ extDistFiniteAutomaton.finalMor)
            q) := by
  cases o with
  | none => simp [stateSeries8]
  | some q =>
    dsimp only [stateSeries8]
    rw [SeriesExpr.series_mk, ← ProperExpr.weight_eq_series_coeff, stateGC7_weight,
      extDistFiniteAutomaton_run]

private theorem weight_nil_ab :
    LinComb.toScalar (ProperExpr.weight [] (ProperExpr.mul starA starB)) = 1 := by
  rw [ProperExpr.weight_mul]; simp [weight_nil_starA, weight_nil_starB]

private theorem weight_nil_ba :
    LinComb.toScalar (ProperExpr.weight [] (ProperExpr.mul starB starA)) = 1 := by
  rw [ProperExpr.weight_mul]; simp [weight_nil_starA, weight_nil_starB]

private theorem weight_nil_aba :
    LinComb.toScalar
      (ProperExpr.weight [] (ProperExpr.mul starA (ProperExpr.mul starB starA))) = 1 := by
  rw [ProperExpr.weight_mul, List.length_nil, Finset.sum_range_one, List.take_zero,
    List.drop_zero, LinComb.toScalar_mul, weight_nil_starA, one_mul, weight_nil_ba]

private theorem weight_nil_bab :
    LinComb.toScalar
      (ProperExpr.weight [] (ProperExpr.mul starB (ProperExpr.mul starA starB))) = 1 := by
  rw [ProperExpr.weight_mul, List.length_nil, Finset.sum_range_one, List.take_zero,
    List.drop_zero, LinComb.toScalar_mul, weight_nil_starB, one_mul, weight_nil_ab]

private theorem stateExpr7_sig (q : Fin 7) :
    (LinComb.toScalar (ProperExpr.weight [.a] (stateExpr7 q)),
     LinComb.toScalar (ProperExpr.weight [.b] (stateExpr7 q)),
     LinComb.toScalar (ProperExpr.weight [.a, .b] (stateExpr7 q)),
     LinComb.toScalar (ProperExpr.weight [.a, .a, .a] (stateExpr7 q))) =
    ![(1, 1, 0, 3), (1, 1, 1, 1), (1, 0, 0, 1), (0, 1, 0, 0),
      (1, 1, 0, 1), (2, 1, 1, 4), (1, 2, 1, 1)] q := by
  fin_cases q
  · have h3 := extDistExpr_weight_aaa
    have ha : LinComb.toScalar (ProperExpr.weight [.a] (stateExpr7 0)) = 1 := by
      dsimp only [stateExpr7]
      simp only [extDistExpr_weight_eq, extDist_apply, ProperExpr.weight_add, LinComb.toScalar_add,
        weight_cons_ab, weight_cons_ba, weight_cons_bab, weight_cons_aba,
        weight_nil_ab, weight_nil_starA, weight_nil_aba]
      decide
    have hb : LinComb.toScalar (ProperExpr.weight [.b] (stateExpr7 0)) = 1 := by
      dsimp only [stateExpr7]
      simp only [extDistExpr_weight_eq, extDist_apply, ProperExpr.weight_add, LinComb.toScalar_add,
        weight_cons_ab, weight_cons_ba, weight_cons_bab, weight_cons_aba,
        weight_nil_starB, weight_nil_ba, weight_nil_bab]
      decide
    have hab : LinComb.toScalar (ProperExpr.weight [.a, .b] (stateExpr7 0)) = 0 := by
      dsimp only [stateExpr7]
      simp only [extDistExpr_weight_eq, extDist_apply, ProperExpr.weight_add, LinComb.toScalar_add,
        weight_cons_ab, weight_cons_ba, weight_cons_bab, weight_cons_aba,
        weight_cons_starA, weight_nil_starB, weight_nil_ba]
      decide
    exact Prod.ext ha (Prod.ext hb (Prod.ext hab h3))
  · dsimp only [stateExpr7]
    simp only [weight_cons_ab, weight_nil_starB, weight_nil_ab]; rfl
  · dsimp only [stateExpr7]; simp only [weight_cons_starA, weight_nil_starA]; rfl
  · dsimp only [stateExpr7]; simp only [weight_cons_starB, weight_nil_starB]; rfl
  · dsimp only [stateExpr7]
    simp only [weight_cons_ba, weight_cons_starA, weight_nil_starA, weight_nil_ba]; rfl
  · dsimp only [stateExpr7]
    simp only [weight_cons_aba, weight_cons_starA, weight_nil_starA, weight_nil_ba, weight_nil_aba]
    rfl
  · dsimp only [stateExpr7]
    simp only [weight_cons_bab, weight_cons_ab, weight_nil_starB, weight_nil_ab, weight_nil_bab]
    rfl

/-- All 8 states of `stateSeries8` (the 7 states of Figure 2 plus the sink `0 = SeriesExpr.mk ∅`)
are pairwise distinct modulo series equivalence. -/
theorem stateSeries8_injective : Function.Injective stateSeries8 := by
  have hsep : ∀ (o₁ o₂ : Option (Fin 7)), stateSeries8 o₁ = stateSeries8 o₂ →
      ∀ w : List TwoChar,
        GradComb.evalAtOne ((stateSeries8 o₁).series.coeff w) =
          GradComb.evalAtOne ((stateSeries8 o₂).series.coeff w) := by
    intro o₁ o₂ h w; rw [h]
  intro o₁ o₂ h
  rcases o₁ with _ | q₁ <;> rcases o₂ with _ | q₂
  · rfl
  · have h0 := hsep none (some q₂) h []
    simp only [evalAtOne_stateSeries8, CatAutomaton.transWord_nil, Category.id_comp,
      extDistFiniteAutomaton_final, GradComb.evalAtOne_const] at h0
    omega
  · have h0 := hsep (some q₁) none h []
    simp only [evalAtOne_stateSeries8, CatAutomaton.transWord_nil, Category.id_comp,
      extDistFiniteAutomaton_final, GradComb.evalAtOne_const] at h0
    omega
  · congr 1
    have hw : ∀ w : List TwoChar,
        GradComb.evalAtOne (kleisliEval
          (extDistFiniteAutomaton.transWord w ≫ extDistFiniteAutomaton.finalMor) q₁) =
        GradComb.evalAtOne (kleisliEval
          (extDistFiniteAutomaton.transWord w ≫ extDistFiniteAutomaton.finalMor) q₂) := by
      intro w; simpa only [evalAtOne_stateSeries8] using hsep (some q₁) (some q₂) h w
    have hsig :
        (LinComb.toScalar (ProperExpr.weight [.a] (stateExpr7 q₁)),
         LinComb.toScalar (ProperExpr.weight [.b] (stateExpr7 q₁)),
         LinComb.toScalar (ProperExpr.weight [.a, .b] (stateExpr7 q₁)),
         LinComb.toScalar (ProperExpr.weight [.a, .a, .a] (stateExpr7 q₁))) =
        (LinComb.toScalar (ProperExpr.weight [.a] (stateExpr7 q₂)),
         LinComb.toScalar (ProperExpr.weight [.b] (stateExpr7 q₂)),
         LinComb.toScalar (ProperExpr.weight [.a, .b] (stateExpr7 q₂)),
         LinComb.toScalar (ProperExpr.weight [.a, .a, .a] (stateExpr7 q₂))) := by
      have h1 := hw [.a]; have h2 := hw [.b]; have h3 := hw [.a, .b]; have h4 := hw [.a, .a, .a]
      simp only [extDistFiniteAutomaton_run, GradComb.evalAtOne_const] at h1 h2 h3 h4
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    rw [stateExpr7_sig q₁, stateExpr7_sig q₂] at hsig
    fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | exact absurd hsig (by decide)

/-- Transition function of the 8-state accessible sub-automaton (7 states + sink `none`) of
`derivativeAutomaton (gradCombSupport ℕ TwoChar) extDistGCExpr` modulo series equivalence. -/
private noncomputable def extDistSinkStep : TwoChar → Option (Fin 7) → GradComb ℕ (Option (Fin 7))
  | _, none => GradComb.const 0
  | .a, some ⟨0, _⟩ => GradComb.opAct extDist
      ![GradComb.add (GradComb.add (pure (some 1)) (pure none))
          (GradComb.add (pure none) (pure (some 2))),
        GradComb.add (pure none) (GradComb.add (pure (some 1)) (pure none)),
        GradComb.add (pure (some 5)) (GradComb.add (pure none) (pure (some 2)))]
  | .a, some ⟨1, _⟩ => GradComb.add (pure (some 1)) (pure none)
  | .a, some ⟨2, _⟩ => pure (some 2)
  | .a, some ⟨3, _⟩ => pure none
  | .a, some ⟨4, _⟩ => GradComb.add (pure none) (pure (some 2))
  | .a, some ⟨5, _⟩ => GradComb.add (pure (some 5)) (GradComb.add (pure none) (pure (some 2)))
  | .a, some ⟨6, _⟩ => GradComb.add (pure none) (GradComb.add (pure (some 1)) (pure none))
  | .b, some ⟨0, _⟩ => GradComb.opAct extDist
      ![GradComb.add (GradComb.add (pure none) (pure (some 3)))
          (GradComb.add (pure (some 4)) (pure none)),
        GradComb.add (pure (some 6)) (GradComb.add (pure none) (pure (some 3))),
        GradComb.add (pure none) (GradComb.add (pure (some 4)) (pure none))]
  | .b, some ⟨1, _⟩ => GradComb.add (pure none) (pure (some 3))
  | .b, some ⟨2, _⟩ => pure none
  | .b, some ⟨3, _⟩ => pure (some 3)
  | .b, some ⟨4, _⟩ => GradComb.add (pure (some 4)) (pure none)
  | .b, some ⟨5, _⟩ => GradComb.add (pure none) (GradComb.add (pure (some 4)) (pure none))
  | .b, some ⟨6, _⟩ => GradComb.add (pure (some 6)) (GradComb.add (pure none) (pure (some 3)))

private noncomputable def extDistSinkFinal (o : Option (Fin 7)) : GradComb ℕ PUnit.{1} :=
  Option.elim o (GradComb.const 0) (fun _ ↦ GradComb.const 1)

/-- The 8-state accessible sub-automaton (7 states + sink `none ↦ 0`) of
`derivativeAutomaton (gradCombSupport ℕ TwoChar) extDistGCExpr` modulo `seriesSetoid`. -/
noncomputable def extDistSinkAutomaton :
    CatAutomaton (KleisliCat (GradComb ℕ)) TwoChar
      (KleisliCat.mk (GradComb ℕ) PUnit.{1}) (KleisliCat.mk (GradComb ℕ) (Option (Fin 7)))
      (KleisliCat.mk (GradComb ℕ) PUnit.{1}) where
  initMor _ := pure (some (0 : Fin 7))
  trans c o := extDistSinkStep c o
  finalMor := extDistSinkFinal

private theorem extDistSinkAutomaton_trans (c : TwoChar) (o : Option (Fin 7)) :
    kleisliEval (extDistSinkAutomaton.trans c) o = extDistSinkStep c o :=
  kleisliEval_apply (extDistSinkStep c) o

private theorem extDistSinkAutomaton_init :
    kleisliEval extDistSinkAutomaton.initMor PUnit.unit = pure (some (0 : Fin 7)) :=
  kleisliEval_apply
    (fun _ : PUnit.{1} ↦ (pure (some (0 : Fin 7)) : GradComb ℕ (Option (Fin 7)))) PUnit.unit

private theorem extDistSinkAutomaton_final (o : Option (Fin 7)) :
    kleisliEval extDistSinkAutomaton.finalMor o = extDistSinkFinal o :=
  kleisliEval_apply extDistSinkFinal o

private theorem seriesMk_gradCombToExp_of_map_pure
    (m : GradComb ℕ (ProperExpr (GradComb ℕ) TwoChar))
    (s : SeriesExpr (GradComb ℕ) TwoChar) (hm : SeriesExpr.mk <$> m = pure s) :
    SeriesExpr.mk (gradCombToExp m) = s := by
  apply SeriesExpr.series_injective; apply FormalSeries.ext; funext w
  rw [SeriesExpr.series_mk, ← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp]
  have hmap : (m >>= ProperExpr.weight w) =
      ((SeriesExpr.mk <$> m) >>= fun S : SeriesExpr (GradComb ℕ) TwoChar ↦ S.series.coeff w) := by
    rw [map_eq_pure_bind, bind_assoc]
    congr 1; funext E
    rw [pure_bind, SeriesExpr.series_mk, ← ProperExpr.weight_eq_series_coeff]
  rw [hmap, hm, pure_bind]

private theorem derivChar_starAGC_map (c : TwoChar) :
    SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c starAGC =
      stateSeries8 <$> match c with | .a => pure (some 2) | .b => pure none := by
  rw [starAGC, derivChar_star, derivChar_char]
  cases c <;> simp only [↓reduceIte, reduceCtorEq, gradCombSupport_zero, gradCombSupport_rmul]
  · simp only [map_pure, stateSeries8, stateGC7]
    congr 1; apply SeriesExpr.series_injective; simp only [SeriesExpr.series_mk,
      ProperExpr.series_mul]
    rw [← one_mul starAGC.series]; congr 1
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, pure_bind,
      ProperExpr.weight_eq_series_coeff, ProperExpr.series_eps]
  · simp only [map_pure, stateSeries8]
    congr 1; apply SeriesExpr.series_injective; simp only [SeriesExpr.series_mk,
      ProperExpr.series_mul, SeriesExpr.series_zero]
    have hz : (gradCombToExp (GradComb.const (S := ProperExpr (GradComb ℕ) TwoChar) 0)).series =
        0 := by
      simpa only [gradCombSupport_toExp, gradCombSupport_zero] using
        (gradCombSupport ℕ TwoChar).series_toExp_zero
    rw [hz, zero_mul]

private theorem derivChar_starBGC_map (c : TwoChar) :
    SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c starBGC =
      stateSeries8 <$> match c with | .a => pure none | .b => pure (some 3) := by
  rw [starBGC, derivChar_star, derivChar_char]
  cases c <;> simp only [↓reduceIte, reduceCtorEq, gradCombSupport_zero, gradCombSupport_rmul]
  · simp only [map_pure, stateSeries8]
    congr 1; apply SeriesExpr.series_injective; simp only [SeriesExpr.series_mk,
      ProperExpr.series_mul, SeriesExpr.series_zero]
    have hz : (gradCombToExp (GradComb.const (S := ProperExpr (GradComb ℕ) TwoChar) 0)).series =
        0 := by
      simpa only [gradCombSupport_toExp, gradCombSupport_zero] using
        (gradCombSupport ℕ TwoChar).series_toExp_zero
    rw [hz, zero_mul]
  · simp only [map_pure, stateSeries8, stateGC7]
    congr 1; apply SeriesExpr.series_injective; simp only [SeriesExpr.series_mk,
      ProperExpr.series_mul]
    rw [← one_mul starBGC.series]; congr 1
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, weight_gradCombToExp, pure_bind,
      ProperExpr.weight_eq_series_coeff, ProperExpr.series_eps]

private theorem derivChar_starAGC_a :
    SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .a starAGC =
      pure (stateSeries8 (some 2)) := by
  have h := derivChar_starAGC_map .a; rwa [map_pure] at h

private theorem derivChar_starAGC_b :
    SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .b starAGC =
      pure (stateSeries8 none) := by
  have h := derivChar_starAGC_map .b; rwa [map_pure] at h

private theorem derivChar_starBGC_a :
    SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .a starBGC =
      pure (stateSeries8 none) := by
  have h := derivChar_starBGC_map .a; rwa [map_pure] at h

private theorem derivChar_starBGC_b :
    SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .b starBGC =
      pure (stateSeries8 (some 3)) := by
  have h := derivChar_starBGC_map .b; rwa [map_pure] at h

private theorem derivChar_mul_of_map_pure {E₁ E₂ : ProperExpr (GradComb ℕ) TwoChar}
    {c : TwoChar} {s₁ : SeriesExpr (GradComb ℕ) TwoChar}
    (h1 : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c E₁ = pure s₁)
    (hnull : E₁.null = GradComb.const 1) :
    SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c (ProperExpr.mul E₁ E₂) =
      GradComb.add (pure (s₁ * SeriesExpr.mk E₂))
        (SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c E₂) := by
  rw [derivChar_mul, gradCombSupport_add, gradCombSupport_rmul, hnull,
    gradCombSupport_lsmul_const, gradComb_map_add]
  have h1s : SeriesExpr.mk (gradCombToExp (derivChar (gradCombSupport ℕ TwoChar) c E₁)) = s₁ :=
    seriesMk_gradCombToExp_of_map_pure _ _ h1
  have hlhs : SeriesExpr.mk <$>
      (pure (ProperExpr.mul (gradCombToExp (derivChar (gradCombSupport ℕ TwoChar) c E₁)) E₂) :
        GradComb ℕ (ProperExpr (GradComb ℕ) TwoChar)) = pure (s₁ * SeriesExpr.mk E₂) := by
    rw [map_pure]
    congr 1; apply SeriesExpr.series_injective
    rw [SeriesExpr.series_mk, ProperExpr.series_mul, SeriesExpr.series_mul, ← h1s,
      SeriesExpr.series_mk, SeriesExpr.series_mk]
  have hsc : GradComb.scaleLeft 1 (derivChar (gradCombSupport ℕ TwoChar) c E₂) =
      derivChar (gradCombSupport ℕ TwoChar) c E₂ := by
    ext φ; simp [GradComb.eval_scaleLeft]
  rw [hlhs, hsc]

private theorem starAGC_null : starAGC.null = GradComb.const 1 := by
  rw [starAGC, ProperExpr.null_star]; rfl

private theorem starBGC_null : starBGC.null = GradComb.const 1 := by
  rw [starBGC, ProperExpr.null_star]; rfl

private theorem series_mul_starAGC_starBGC :
    stateSeries8 (some 2) * SeriesExpr.mk starBGC = stateSeries8 (some 1) := by
  apply SeriesExpr.series_injective
  simp [stateSeries8, stateGC7, SeriesExpr.series_mul, SeriesExpr.series_mk,
    ProperExpr.series_mul]

private theorem series_mul_starBGC_starAGC :
    stateSeries8 (some 3) * SeriesExpr.mk starAGC = stateSeries8 (some 4) := by
  apply SeriesExpr.series_injective
  simp [stateSeries8, stateGC7, SeriesExpr.series_mul, SeriesExpr.series_mk,
    ProperExpr.series_mul]

private theorem series_mul_starAGC_ba :
    stateSeries8 (some 2) * SeriesExpr.mk (ProperExpr.mul starBGC starAGC) =
      stateSeries8 (some 5) := by
  apply SeriesExpr.series_injective
  simp [stateSeries8, stateGC7, SeriesExpr.series_mul, SeriesExpr.series_mk,
    ProperExpr.series_mul]

private theorem series_mul_starBGC_ab :
    stateSeries8 (some 3) * SeriesExpr.mk (ProperExpr.mul starAGC starBGC) =
      stateSeries8 (some 6) := by
  apply SeriesExpr.series_injective
  simp [stateSeries8, stateGC7, SeriesExpr.series_mul, SeriesExpr.series_mk,
    ProperExpr.series_mul]

/-- **Example 7 simulation**: `extDistSinkAutomaton` is isomorphic (via the injective embedding
`stateSeries8`) to the accessible sub-automaton of `derivativeAutomaton` on `{stateGC7 q} ∪ {∅}`
modulo series equivalence (`main.tex:1019, 1035-1143`). -/
theorem extDistSinkAutomaton_simulates_derivativeAutomaton :
    (SeriesExpr.mk <$>
        kleisliEval ((derivativeAutomaton (gradCombSupport ℕ TwoChar) extDistGCExpr).initMor)
          PUnit.unit =
      stateSeries8 <$> kleisliEval extDistSinkAutomaton.initMor PUnit.unit) ∧
    (∀ (c : TwoChar) (q : Fin 7),
      SeriesExpr.mk <$>
          kleisliEval ((derivativeAutomaton (gradCombSupport ℕ TwoChar) extDistGCExpr).trans c)
            (stateGC7 q) =
        stateSeries8 <$> kleisliEval (extDistSinkAutomaton.trans c) (some q)) ∧
    (∀ c : TwoChar,
      SeriesExpr.mk <$>
          kleisliEval ((derivativeAutomaton (gradCombSupport ℕ TwoChar) extDistGCExpr).trans c)
            ProperExpr.empty =
        stateSeries8 <$> kleisliEval (extDistSinkAutomaton.trans c) none) ∧
    (∀ q : Fin 7,
      kleisliEval (derivativeAutomaton (gradCombSupport ℕ TwoChar) extDistGCExpr).finalMor
          (stateGC7 q) =
        kleisliEval extDistSinkAutomaton.finalMor (some q)) ∧
    (kleisliEval (derivativeAutomaton (gradCombSupport ℕ TwoChar) extDistGCExpr).finalMor
        ProperExpr.empty =
      kleisliEval extDistSinkAutomaton.finalMor none) := by
  have h2 : ∀ c : TwoChar,
      SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c (stateGC7 2) =
        stateSeries8 <$> extDistSinkStep c (some 2) := fun c ↦ by
    dsimp only [stateGC7, extDistSinkStep]
    cases c <;> exact derivChar_starAGC_map _
  have h3 : ∀ c : TwoChar,
      SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c (stateGC7 3) =
        stateSeries8 <$> extDistSinkStep c (some 3) := fun c ↦ by
    dsimp only [stateGC7, extDistSinkStep]
    cases c <;> exact derivChar_starBGC_map _
  have h1a : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .a (stateGC7 1) =
      stateSeries8 <$> extDistSinkStep .a (some 1) := by
    dsimp only [stateGC7, extDistSinkStep]
    rw [derivChar_mul_of_map_pure derivChar_starAGC_a starAGC_null,
      derivChar_starBGC_map .a, gradComb_map_add]
    simp only [series_mul_starAGC_starBGC, map_pure]
  have h1b : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .b (stateGC7 1) =
      stateSeries8 <$> extDistSinkStep .b (some 1) := by
    dsimp only [stateGC7, extDistSinkStep]
    rw [derivChar_mul_of_map_pure derivChar_starAGC_b starAGC_null,
      derivChar_starBGC_map .b, gradComb_map_add]
    simp only [map_pure, stateSeries8, zero_mul]
  have h4a : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .a (stateGC7 4) =
      stateSeries8 <$> extDistSinkStep .a (some 4) := by
    dsimp only [stateGC7, extDistSinkStep]
    rw [derivChar_mul_of_map_pure derivChar_starBGC_a starBGC_null,
      derivChar_starAGC_map .a, gradComb_map_add]
    simp only [map_pure, stateSeries8, zero_mul]
  have h4b : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .b (stateGC7 4) =
      stateSeries8 <$> extDistSinkStep .b (some 4) := by
    dsimp only [stateGC7, extDistSinkStep]
    rw [derivChar_mul_of_map_pure derivChar_starBGC_b starBGC_null,
      derivChar_starAGC_map .b, gradComb_map_add]
    simp only [series_mul_starBGC_starAGC, map_pure]
  have h5 : ∀ c : TwoChar,
      SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c (stateGC7 5) =
        stateSeries8 <$> extDistSinkStep c (some 5) := fun c ↦ by
    dsimp only [stateGC7, extDistSinkStep]
    cases c
    · rw [derivChar_mul_of_map_pure derivChar_starAGC_a starAGC_null]
      have h4' : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .a
          (ProperExpr.mul starBGC starAGC) = stateSeries8 <$> extDistSinkStep .a (some 4) := h4a
      rw [h4', gradComb_map_add]
      dsimp only [extDistSinkStep]
      simp only [series_mul_starAGC_ba, map_pure]
    · rw [derivChar_mul_of_map_pure derivChar_starAGC_b starAGC_null]
      have h4' : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .b
          (ProperExpr.mul starBGC starAGC) = stateSeries8 <$> extDistSinkStep .b (some 4) := h4b
      rw [h4', gradComb_map_add]
      dsimp only [extDistSinkStep]
      simp only [map_pure, stateSeries8, zero_mul]
  have h6 : ∀ c : TwoChar,
      SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) c (stateGC7 6) =
        stateSeries8 <$> extDistSinkStep c (some 6) := fun c ↦ by
    dsimp only [stateGC7, extDistSinkStep]
    cases c
    · rw [derivChar_mul_of_map_pure derivChar_starBGC_a starBGC_null]
      have h1' : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .a
          (ProperExpr.mul starAGC starBGC) = stateSeries8 <$> extDistSinkStep .a (some 1) := h1a
      rw [h1', gradComb_map_add]
      dsimp only [extDistSinkStep]
      simp only [map_pure, stateSeries8, zero_mul]
    · rw [derivChar_mul_of_map_pure derivChar_starBGC_b starBGC_null]
      have h1' : SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .b
          (ProperExpr.mul starAGC starBGC) = stateSeries8 <$> extDistSinkStep .b (some 1) := h1b
      rw [h1', gradComb_map_add]
      dsimp only [extDistSinkStep]
      simp only [series_mul_starBGC_ab, map_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [extDistSinkAutomaton_init, stateSeries8, stateGC7]
  · intro c q
    rw [derivativeAutomaton_trans, extDistSinkAutomaton_trans]
    fin_cases q
    · cases c
      · dsimp only [stateGC7, extDistSinkStep]
        rw [extDistGCExpr, derivChar_func, gradCombSupport_opAct_liftOp,
          gradComb_map_opAct, gradComb_map_opAct]
        congr 1; funext i; fin_cases i
        · change SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .a
              (ProperExpr.add (stateGC7 1) (stateGC7 4)) =
            stateSeries8 <$> GradComb.add (GradComb.add (pure (some 1)) (pure none))
              (GradComb.add (pure none) (pure (some 2)))
          rw [derivChar_add, gradCombSupport_add, gradComb_map_add, h1a, h4a, ← gradComb_map_add]
          rfl
        · exact h6 .a
        · exact h5 .a
      · dsimp only [stateGC7, extDistSinkStep]
        rw [extDistGCExpr, derivChar_func, gradCombSupport_opAct_liftOp,
          gradComb_map_opAct, gradComb_map_opAct]
        congr 1; funext i; fin_cases i
        · change SeriesExpr.mk <$> derivChar (gradCombSupport ℕ TwoChar) .b
              (ProperExpr.add (stateGC7 1) (stateGC7 4)) =
            stateSeries8 <$> GradComb.add (GradComb.add (pure none) (pure (some 3)))
              (GradComb.add (pure (some 4)) (pure none))
          rw [derivChar_add, gradCombSupport_add, gradComb_map_add, h1b, h4b, ← gradComb_map_add]
          rfl
        · exact h6 .b
        · exact h5 .b
    · cases c <;> first | exact h1a | exact h1b
    · exact h2 c
    · exact h3 c
    · cases c <;> first | exact h4a | exact h4b
    · exact h5 c
    · exact h6 c
  · intro c
    rw [derivativeAutomaton_trans, extDistSinkAutomaton_trans, derivChar_empty,
      gradCombSupport_zero]
    dsimp only [extDistSinkStep]
    rw [gradComb_map_const_zero, gradComb_map_const_zero]
  · intro q
    rw [derivativeAutomaton_finalMor, extDistSinkAutomaton_final,
      ProperExpr.null_eq_weight_nil, stateGC7_weight, stateExpr7_nil]
    rfl
  · rw [derivativeAutomaton_finalMor, extDistSinkAutomaton_final, ProperExpr.null_empty]
    rfl

/-- Sink-omission morphism `Option (Fin 7) → GradComb ℕ (Fin 7)` mapping the sink state `none`
to `GradComb.const 0` and preserving `some q ↦ pure q` (`main.tex:1041`). -/
noncomputable def omitSink : Option (Fin 7) → GradComb ℕ (Fin 7) :=
  fun o ↦ Option.elim o (GradComb.const 0) pure

theorem extDistSinkAutomaton_omitSink_trans (c : TwoChar) (q : Fin 7) :
    (kleisliEval (extDistSinkAutomaton.trans c) (some q) >>= omitSink) =
      kleisliEval (extDistFiniteAutomaton.trans c) q := by
  rw [extDistSinkAutomaton_trans, extDistFiniteAutomaton_trans]
  fin_cases q
  · cases c <;> ext φ
    · simp only [extDistSinkStep, extDistStep, omitSink, GradComb.eval_bind, GradComb.eval_opAct]
      congr 1; funext i; fin_cases i <;> simp [GradComb.eval_add, GradComb.eval_pure]
    · simp only [extDistSinkStep, extDistStep, omitSink, GradComb.eval_bind, GradComb.eval_opAct]
      congr 1; funext i; fin_cases i <;> simp [GradComb.eval_add, GradComb.eval_pure]
  · cases c <;> ext φ <;> simp [extDistSinkStep, extDistStep, omitSink, GradComb.eval_bind,
      GradComb.eval_add, GradComb.eval_pure, GradComb.eval_const]
  · cases c <;> ext φ <;> simp [extDistSinkStep, extDistStep, omitSink,
      GradComb.eval_pure, GradComb.eval_const]
  · cases c <;> ext φ <;> simp [extDistSinkStep, extDistStep, omitSink,
      GradComb.eval_pure, GradComb.eval_const]
  · cases c <;> ext φ <;> simp [extDistSinkStep, extDistStep, omitSink, GradComb.eval_bind,
      GradComb.eval_add, GradComb.eval_pure, GradComb.eval_const]
  · cases c <;> ext φ <;> simp [extDistSinkStep, extDistStep, omitSink, GradComb.eval_bind,
      GradComb.eval_add, GradComb.eval_pure, GradComb.eval_const]
  · cases c <;> ext φ <;> simp [extDistSinkStep, extDistStep, omitSink, GradComb.eval_bind,
      GradComb.eval_add, GradComb.eval_pure, GradComb.eval_const]

theorem extDistSinkAutomaton_omitSink_transWord (w : List TwoChar) (q : Fin 7) :
    (kleisliEval (extDistSinkAutomaton.transWord w) (some q) >>= omitSink) =
      kleisliEval (extDistFiniteAutomaton.transWord w) q := by
  induction w generalizing q with
  | nil =>
    rw [CatAutomaton.transWord_nil, CatAutomaton.transWord_nil, kleisliEval_id, kleisliEval_id,
      pure_bind]
    rfl
  | cons c v ih =>
    rw [CatAutomaton.transWord_cons, kleisliEval_comp, CatAutomaton.transWord_cons,
      kleisliEval_comp, bind_assoc]
    have hstep : (kleisliEval (extDistSinkAutomaton.trans c) (some q) >>= fun o ↦
        kleisliEval (extDistSinkAutomaton.transWord v) o >>= omitSink) =
        ((kleisliEval (extDistSinkAutomaton.trans c) (some q) >>= omitSink) >>=
          kleisliEval (extDistFiniteAutomaton.transWord v)) := by
      ext φ
      rw [GradComb.eval_bind, GradComb.eval_bind, GradComb.eval_bind]
      congr 1; funext o
      rw [← GradComb.eval_bind]
      cases o with
      | none =>
        have hnone : ∀ u : List TwoChar,
            kleisliEval (extDistSinkAutomaton.transWord u) none =
              (GradComb.const 0 : GradComb ℕ (Option (Fin 7))) ∨
            kleisliEval (extDistSinkAutomaton.transWord u) none = pure none := by
          intro u; cases u with
          | nil => right; rw [CatAutomaton.transWord_nil, kleisliEval_id]
          | cons d u' =>
            left
            rw [CatAutomaton.transWord_cons, kleisliEval_comp, extDistSinkAutomaton_trans]
            dsimp only [extDistSinkStep]
            exact gradComb_bind_const_zero _
        rcases hnone v with hv | hv <;> simp [hv, omitSink, GradComb.eval_bind]
      | some r =>
        rw [ih r]
        dsimp only [omitSink]
        rw [Option.elim_some, pure_bind]
    rw [hstep, extDistSinkAutomaton_omitSink_trans]

/-- Exact weight agreement between the 8-state sink-included derivative sub-automaton
`extDistSinkAutomaton` and the 7-state sink-omitted `extDistFiniteAutomaton` on all words. -/
theorem extDistSinkAutomaton_omitSink_weight (w : List TwoChar) :
    kleisliEval (extDistSinkAutomaton.weight w) PUnit.unit =
      kleisliEval (extDistFiniteAutomaton.weight w) PUnit.unit := by
  rw [CatAutomaton.weight_eq, CatAutomaton.weight_eq, kleisliEval_comp, kleisliEval_comp,
    extDistSinkAutomaton_init, extDistFiniteAutomaton_init, pure_bind, pure_bind,
    kleisliEval_comp, kleisliEval_comp]
  have hfin : (kleisliEval (extDistSinkAutomaton.transWord w) (some 0) >>=
      kleisliEval extDistSinkAutomaton.finalMor) =
      ((kleisliEval (extDistSinkAutomaton.transWord w) (some 0) >>= omitSink) >>=
        kleisliEval extDistFiniteAutomaton.finalMor) := by
    rw [bind_assoc]
    congr 1; funext o; cases o <;> simp [omitSink, extDistSinkAutomaton_final, extDistSinkFinal,
      extDistFiniteAutomaton_final, gradComb_bind_const_zero]
  rw [hfin, extDistSinkAutomaton_omitSink_transWord]

/-- Every state `q : Fin 7` of `extDistFiniteAutomaton` computes the exact same word-weight series
as `derivativeAutomaton (gradCombSupport ℕ TwoChar) (stateGC7 q)`. -/
theorem extDistFiniteAutomaton_state_weight (q : Fin 7) (w : List TwoChar) :
    kleisliEval (extDistFiniteAutomaton.transWord w ≫ extDistFiniteAutomaton.finalMor) q =
      kleisliEval ((derivativeAutomaton (gradCombSupport ℕ TwoChar) (stateGC7 q)).weight w)
        PUnit.unit := by
  rw [extDistFiniteAutomaton_run, ← stateGC7_weight, derivativeAutomaton_weight]

/-- Every state `q : Fin 7` in `extDistFiniteAutomaton` is accessible in `0` or `1` steps from
the initial state `0`. -/
theorem extDistFiniteAutomaton_accessible (q : Fin 7) :
    q = 0 ∨ ∃ c : TwoChar,
      (kleisliEval (extDistFiniteAutomaton.trans c) 0).eval (fun r ↦ if r = q then 1 else 0) ≠
        (kleisliEval (extDistFiniteAutomaton.trans c) 0).eval (fun _ ↦ 0) := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr ⟨.a, by
      simp [extDistFiniteAutomaton_trans, extDistStep, extDist_eq, GradComb.eval_pure]⟩
  · exact Or.inr ⟨.a, by
      simp [extDistFiniteAutomaton_trans, extDistStep, extDist_eq, GradComb.eval_pure]⟩
  · exact Or.inr ⟨.b, by
      simp [extDistFiniteAutomaton_trans, extDistStep, extDist_eq, GradComb.eval_pure]⟩
  · exact Or.inr ⟨.b, by
      simp [extDistFiniteAutomaton_trans, extDistStep, extDist_eq, GradComb.eval_pure]⟩
  · exact Or.inr ⟨.a, by
      simp [extDistFiniteAutomaton_trans, extDistStep, extDist_eq, GradComb.eval_pure]⟩
  · exact Or.inr ⟨.b, by
      simp [extDistFiniteAutomaton_trans, extDistStep, extDist_eq, GradComb.eval_pure]⟩

end Example7

/-! ## Example 8: Infinitely Many Derivated Terms for `F = E · c*` (`main.tex:1147-1154`) -/

section Example8

/-- Three-letter alphabet `{a, b, c}` used in Example 8 (`main.tex:1148`). -/
inductive ThreeChar : Type where
  /-- Letter `a`. -/
  | a : ThreeChar
  /-- Letter `b`. -/
  | b : ThreeChar
  /-- Letter `c`. -/
  | c : ThreeChar
deriving DecidableEq

/-- Star of `a` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def starA3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.star (ProperExpr.char ThreeChar.a) (ProperExpr.null_char ThreeChar.a)

/-- Star of `b` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def starB3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.star (ProperExpr.char ThreeChar.b) (ProperExpr.null_char ThreeChar.b)

/-- Star of `c` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def starC3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.star (ProperExpr.char ThreeChar.c) (ProperExpr.null_char ThreeChar.c)

/-- `E = ExtDist(a*b* + b*a*, b*a*b*, a*b*a*)` over `ThreeChar` in `GradComb ℕ`. -/
noncomputable def extDistGC3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.func (GradComb.liftOp extDist)
    ![ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3),
      ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3),
      ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)]

/-- The expression `F = E · c*` of Example 8 (`main.tex:1148`). -/
noncomputable def extDistMulStarC : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.mul extDistGC3 starC3

/-- The `n`-th derivated term `toExp(d_{aⁿ}(E)) · c*` from Example 8 (`main.tex:1151`). -/
noncomputable def extDistMulStarCTerm (n : ℕ) : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.mul
    ((gradCombSupport ℕ ThreeChar).toExp
      (derivWord (gradCombSupport ℕ ThreeChar) (List.replicate n ThreeChar.a) extDistGC3))
    starC3

private theorem gc3_star_coeff_const (ch : ThreeChar) (w : List ThreeChar) :
    (FormalSeries.star (ProperExpr.char (M := GradComb ℕ) ch).series).coeff w =
      GradComb.const (if ∀ x ∈ w, x = ch then 1 else 0) := by
  induction w with
  | nil =>
    rw [FormalSeries.star_coeff_nil]
    simp
  | cons y v ih =>
    rw [FormalSeries.star_coeff_cons, Finset.sum_eq_single 0]
    · simp only [List.take_zero, List.drop_zero, ProperExpr.series_char]
      rw [FormalSeries.char_coeff_cons]
      rw [ProperExpr.series_char] at ih
      by_cases hyc : y = ch
      · simp [hyc, ih]
      · simp [hyc]
    · intro i hi hne0
      have hne : v.take i ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [ProperExpr.series_char, FormalSeries.char_coeff_cons]
      simp [hne]
    · intro h; simp at h

private theorem starC3_weight (w : List ThreeChar) :
    ProperExpr.weight w starC3 = GradComb.const (if ∀ x ∈ w, x = ThreeChar.c then 1 else 0) := by
  rw [ProperExpr.weight_eq_series_coeff, starC3, ProperExpr.series_star, gc3_star_coeff_const]

private theorem starA3_weight (w : List ThreeChar) :
    ProperExpr.weight w starA3 = GradComb.const (if ∀ x ∈ w, x = ThreeChar.a then 1 else 0) := by
  rw [ProperExpr.weight_eq_series_coeff, starA3, ProperExpr.series_star, gc3_star_coeff_const]

private theorem starB3_weight (w : List ThreeChar) :
    ProperExpr.weight w starB3 = GradComb.const (if ∀ x ∈ w, x = ThreeChar.b then 1 else 0) := by
  rw [ProperExpr.weight_eq_series_coeff, starB3, ProperExpr.series_star, gc3_star_coeff_const]

private theorem extDistGC3_weight_aPow (n : ℕ) (hn : 1 ≤ n) :
    ProperExpr.weight (List.replicate n ThreeChar.a) extDistGC3 = GradComb.const n := by
  have hab : ProperExpr.weight (List.replicate n ThreeChar.a) (ProperExpr.mul starA3 starB3) =
      GradComb.const 1 := by
    rw [ProperExpr.weight_mul, List.length_replicate, Finset.sum_eq_single n]
    · simp [starA3_weight, starB3_weight]
    · intro i hi hne
      have hlt : i < n := by have := Finset.mem_range.mp hi; omega
      have hdrop : (List.replicate n ThreeChar.a).drop i = List.replicate (n - i) ThreeChar.a := by
        simp [List.drop_replicate]
      rw [starB3_weight, hdrop]
      have hsub : n - i ≠ 0 := by omega
      simp [hsub]
    · intro h; simp at h
  have hba : ∀ m : ℕ,
      ProperExpr.weight (List.replicate m ThreeChar.a) (ProperExpr.mul starB3 starA3) =
        GradComb.const 1 := by
    intro m
    rw [ProperExpr.weight_mul, List.length_replicate, Finset.sum_eq_single 0]
    · simp [starA3_weight, starB3_weight]
    · intro i hi hne
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htake : (List.replicate m ThreeChar.a).take i = List.replicate i ThreeChar.a := by
        simp [List.take_replicate, Nat.min_eq_left hle]
      rw [starB3_weight, htake]
      simp [hne]
    · intro h; simp at h
  have hbab : ProperExpr.weight (List.replicate n ThreeChar.a)
      (ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3)) = GradComb.const 1 := by
    rw [ProperExpr.weight_mul, List.length_replicate, Finset.sum_eq_single 0]
    · simp [starB3_weight, hab]
    · intro i hi hne
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htake : (List.replicate n ThreeChar.a).take i = List.replicate i ThreeChar.a := by
        simp [List.take_replicate, Nat.min_eq_left hle]
      rw [starB3_weight, htake]
      simp [hne]
    · intro h; simp at h
  have haba : ProperExpr.weight (List.replicate n ThreeChar.a)
      (ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)) = GradComb.const (n + 1) := by
    rw [ProperExpr.weight_mul, List.length_replicate]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ProperExpr.weight ((List.replicate n ThreeChar.a).take i) starA3 *
          ProperExpr.weight ((List.replicate n ThreeChar.a).drop i)
            (ProperExpr.mul starB3 starA3) = GradComb.const 1 := by
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htake : (List.replicate n ThreeChar.a).take i = List.replicate i ThreeChar.a := by
        simp [List.take_replicate, Nat.min_eq_left hle]
      have hdrop : (List.replicate n ThreeChar.a).drop i = List.replicate (n - i) ThreeChar.a := by
        simp [List.drop_replicate]
      rw [htake, hdrop, starA3_weight, hba]
      simp
    rw [Finset.sum_congr rfl hterm, gc_const_sum]
    simp
  rw [extDistGC3, ProperExpr.weight_func]
  have h0 : ProperExpr.weight (List.replicate n ThreeChar.a)
      (ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3)) =
      GradComb.const 2 := by
    rw [ProperExpr.weight_add, hab, hba, ← GradComb.const_add_punit]
  have hvec : (fun i : Fin 3 ↦ ProperExpr.weight (List.replicate n ThreeChar.a)
      (![ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3),
         ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3),
         ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)] i)) =
      fun i ↦ GradComb.const (![2, 1, n + 1] i) := by
    funext i; fin_cases i
    · simpa using h0
    · simpa using hbab
    · simpa using haba
  rw [hvec, GradComb.liftOp_const, extDist_apply]
  congr 1
  omega

/-- **Example 8** (`main.tex:1150-1153`): For every `n : ℕ` and word `w : List ThreeChar`,
`d_{aⁿ}(E · c*)` has the exact same weight as the single derivated term
`toExp(d_{aⁿ}(E)) · c*`. -/
theorem extDistMulStarC_derivWord_aPow_weight (n : ℕ) (w : List ThreeChar) :
    (derivWord (gradCombSupport ℕ ThreeChar) (List.replicate n ThreeChar.a) extDistMulStarC >>=
        ProperExpr.weight w) =
      ProperExpr.weight w (extDistMulStarCTerm n) := by
  rw [← weight_append_eq_derivWord_bind_weight, extDistMulStarC, ProperExpr.weight_mul,
    extDistMulStarCTerm, ProperExpr.weight_mul, List.length_append, List.length_replicate]
  rw [show n + w.length + 1 = n + (w.length + 1) by omega, Finset.sum_range_add]
  have hzero :
      (∑ i ∈ Finset.range n,
        ProperExpr.weight ((List.replicate n ThreeChar.a ++ w).take i) extDistGC3 *
          ProperExpr.weight ((List.replicate n ThreeChar.a ++ w).drop i) starC3) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : i < n := Finset.mem_range.mp hi
    rw [starC3_weight]
    have ha_mem : ThreeChar.a ∈ (List.replicate n ThreeChar.a ++ w).drop i := by
      have hdrop : (List.replicate n ThreeChar.a ++ w).drop i =
          List.replicate (n - i) ThreeChar.a ++ w := by
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
      rw [hdrop, List.mem_append]
      exact Or.inl (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hnot : ¬ ∀ x ∈ (List.replicate n ThreeChar.a ++ w).drop i, x = ThreeChar.c := by
      intro hall
      have := hall ThreeChar.a ha_mem
      exact ThreeChar.noConfusion this
    simp [hnot]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htake : (List.replicate n ThreeChar.a ++ w).take (n + j) =
      List.replicate n ThreeChar.a ++ w.take j := by
    rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp),
      Nat.add_sub_cancel_left]
  have hdrop : (List.replicate n ThreeChar.a ++ w).drop (n + j) = w.drop j := by
    rw [List.drop_append, List.length_replicate, List.drop_of_length_le (by simp),
      Nat.add_sub_cancel_left, List.nil_append]
  rw [htake, hdrop, weight_append_eq_derivWord_bind_weight (gradCombSupport ℕ ThreeChar),
    ← (gradCombSupport ℕ ThreeChar).weight_toExp]

/-- Nullability of the `n`-th derivated term `toExp(d_{aⁿ}(E)) · c*` (`n ≥ 1`) equals `n`
(`main.tex:1151-1153`). -/
theorem extDistMulStarCTerm_null (n : ℕ) (hn : 1 ≤ n) :
    GradComb.evalAtOne (extDistMulStarCTerm n).null = n := by
  rw [ProperExpr.null_eq_weight_nil, extDistMulStarCTerm, ProperExpr.weight_mul]
  simp only [List.length_nil, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    List.take_zero, List.drop_zero, starC3_weight, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, ↓reduceIte, GradComb.const_one_punit, mul_one]
  rw [(gradCombSupport ℕ ThreeChar).weight_toExp,
    ← weight_append_eq_derivWord_bind_weight, List.append_nil, extDistGC3_weight_aPow n hn,
    GradComb.evalAtOne_const]

/-- **Example 8** (`main.tex:1147-1154`): The derivated terms `toExp(d_{aⁿ}(E)) · c*` have
pairwise distinct formal series for all `n ≥ 1`, so `F = E · c*` produces infinitely many
semantically distinct derivated terms even under `GradComb(ℕ)`. -/
theorem extDistMulStarCTerm_series_infinite :
    Set.Infinite (Set.range fun n : ℕ ↦ (extDistMulStarCTerm n).series) := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (extDistMulStarCTerm (n + 1)).series) ?_ ?_
  · intro m n hmn
    have h0 := congrArg (fun S : FormalSeries ThreeChar (GradComb ℕ PUnit.{1}) ↦
      GradComb.evalAtOne (S.coeff [])) hmn
    simp only [← ProperExpr.weight_eq_series_coeff, ← ProperExpr.null_eq_weight_nil,
      extDistMulStarCTerm_null (m + 1) (by omega),
      extDistMulStarCTerm_null (n + 1) (by omega)] at h0
    omega
  · intro n; exact ⟨n + 1, rfl⟩

/-- Corollary of Example 8: the set of word derivatives `{ d_w(E · c*) | w ∈ {a, b, c}* }` in
`GradComb(ℕ)` is infinite (`main.tex:1147-1154`). -/
theorem extDistMulStarC_derivWord_infinite :
    Set.Infinite (Set.range fun w : List ThreeChar ↦
      derivWord (gradCombSupport ℕ ThreeChar) w extDistMulStarC) := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦
      derivWord (gradCombSupport ℕ ThreeChar)
        (List.replicate (n + 1) ThreeChar.a) extDistMulStarC) ?_ ?_
  · intro m n hmn
    have h0 := congrArg (fun d ↦ GradComb.evalAtOne (d >>= ProperExpr.weight [])) hmn
    rw [extDistMulStarC_derivWord_aPow_weight, extDistMulStarC_derivWord_aPow_weight,
      ← ProperExpr.null_eq_weight_nil, ← ProperExpr.null_eq_weight_nil,
      extDistMulStarCTerm_null (m + 1) (by omega),
      extDistMulStarCTerm_null (n + 1) (by omega)] at h0
    omega
  · intro n; exact ⟨List.replicate (n + 1) ThreeChar.a, rfl⟩

/-- Zero-series product `toExp(0) · c*` arising from `d_a(c*)` in Example 8. -/
noncomputable def zeroTerm3 : ProperExpr (GradComb ℕ) ThreeChar :=
  ProperExpr.mul (gradCombToExp (GradComb.const 0)) starC3

private theorem null_gradCombToExp_zero {A : Type} :
    (gradCombToExp (GradComb.const (S := ProperExpr (GradComb ℕ) A) 0)).null =
      GradComb.const 0 := by
  rw [ProperExpr.null_eq_weight_nil, weight_gradCombToExp, gradComb_bind_const_zero]

private theorem zeroTerm3_null : zeroTerm3.null = GradComb.const 0 := by
  rw [zeroTerm3, ProperExpr.null_mul, null_gradCombToExp_zero]
  ext φ; simp

private theorem derivChar_starC3_a :
    derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a starC3 = pure zeroTerm3 := by
  rw [starC3, derivChar_star, derivChar_char]
  simp only [reduceCtorEq, ↓reduceIte, gradCombSupport_zero, gradCombSupport_rmul]
  rfl

private theorem derivChar_zeroTerm3_a :
    derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a zeroTerm3 = pure zeroTerm3 := by
  rw [zeroTerm3, derivChar_mul, gradCombSupport_add, gradCombSupport_rmul,
    derivChar_gradCombToExp, gradComb_bind_const_zero, null_gradCombToExp_zero,
    gradCombSupport_lsmul_const, derivChar_starC3_a]
  ext φ; simp [GradComb.eval_add, GradComb.eval_scaleLeft, GradComb.eval_pure]

private theorem derivChar_extDistMulStarCTerm_a (n : ℕ) :
    ∃ k : ℕ, derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a (extDistMulStarCTerm n) =
      GradComb.add (pure (extDistMulStarCTerm (n + 1)))
        (GradComb.scaleLeft k (pure zeroTerm3)) := by
  have hnull : ∃ c : ℕ,
      (gradCombToExp (derivWord (gradCombSupport ℕ ThreeChar)
        (List.replicate n ThreeChar.a) extDistGC3)).null = GradComb.const c := by
    cases n with
    | zero =>
      refine ⟨1, ?_⟩
      rw [ProperExpr.null_eq_weight_nil, weight_gradCombToExp,
        ← weight_append_eq_derivWord_bind_weight (gradCombSupport ℕ ThreeChar),
        List.append_nil, extDistGC3, ProperExpr.weight_func]
      have h0 : ProperExpr.weight []
          (ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3)) =
          GradComb.const 2 := by
        rw [ProperExpr.weight_add, ProperExpr.weight_mul, ProperExpr.weight_mul]
        ext φ; simp [starA3_weight, starB3_weight]
      have h1 : ProperExpr.weight [] (ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3)) =
          GradComb.const 1 := by
        rw [ProperExpr.weight_mul]
        simp [starA3_weight, starB3_weight, ProperExpr.weight_mul]
      have h2 : ProperExpr.weight [] (ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)) =
          GradComb.const 1 := by
        rw [ProperExpr.weight_mul]
        simp [starA3_weight, starB3_weight, ProperExpr.weight_mul]
      have hvec : (fun i : Fin 3 ↦ ProperExpr.weight []
          (![ProperExpr.add (ProperExpr.mul starA3 starB3) (ProperExpr.mul starB3 starA3),
             ProperExpr.mul starB3 (ProperExpr.mul starA3 starB3),
             ProperExpr.mul starA3 (ProperExpr.mul starB3 starA3)] i)) =
          fun i ↦ GradComb.const (![2, 1, 1] i) := by
        funext i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
      simp only [List.replicate_zero]
      rw [hvec, GradComb.liftOp_const, extDist_apply]
      rfl
    | succ m =>
      refine ⟨m + 1, ?_⟩
      rw [ProperExpr.null_eq_weight_nil, weight_gradCombToExp,
        ← weight_append_eq_derivWord_bind_weight (gradCombSupport ℕ ThreeChar), List.append_nil,
        extDistGC3_weight_aPow (m + 1) (by omega)]
  obtain ⟨k, hk⟩ := hnull
  refine ⟨k, ?_⟩
  rw [extDistMulStarCTerm, derivChar_mul, gradCombSupport_add, gradCombSupport_rmul,
    gradCombSupport_toExp, derivChar_gradCombToExp, hk, gradCombSupport_lsmul_const,
    derivChar_starC3_a]
  have hstep : derivWord (gradCombSupport ℕ ThreeChar) [ThreeChar.a] =
      derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a := by
    have hnil : derivWord (gradCombSupport ℕ ThreeChar) [] = pure :=
      funext (derivWord_nil (gradCombSupport ℕ ThreeChar))
    funext E
    rw [show [ThreeChar.a] = ThreeChar.a :: [] from rfl, derivWord_cons, hnil, bind_pure]
  have hrep : (derivWord (gradCombSupport ℕ ThreeChar) (List.replicate n ThreeChar.a) extDistGC3 >>=
      derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a) =
      derivWord (gradCombSupport ℕ ThreeChar) (List.replicate (n + 1) ThreeChar.a) extDistGC3 := by
    rw [List.replicate_succ', derivWord_append, ← hstep]
  rw [hrep]
  dsimp only [extDistMulStarCTerm]
  rw [gradCombSupport_toExp]

/-- Explicit `GradComb(ℕ)` structure of `d_{a^{n+1}}(E · c*)` in Example 8 (`main.tex:1151`):
it decomposes as `pure (extDistMulStarCTerm (n + 1))` plus `k` copies of the zero-series term
`zeroTerm3`. -/
theorem extDistMulStarC_derivWord_aPow_eq (n : ℕ) :
    ∃ k : ℕ,
      derivWord (gradCombSupport ℕ ThreeChar) (List.replicate (n + 1) ThreeChar.a)
          extDistMulStarC =
        GradComb.add (pure (extDistMulStarCTerm (n + 1)))
          (GradComb.scaleLeft k (pure zeroTerm3)) := by
  have hstep : derivWord (gradCombSupport ℕ ThreeChar) [ThreeChar.a] =
      derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a := by
    have hnil : derivWord (gradCombSupport ℕ ThreeChar) [] = pure :=
      funext (derivWord_nil (gradCombSupport ℕ ThreeChar))
    funext E
    rw [show [ThreeChar.a] = ThreeChar.a :: [] from rfl, derivWord_cons, hnil, bind_pure]
  induction n with
  | zero =>
    have h0 := derivChar_extDistMulStarCTerm_a 0
    have hterm0 : extDistMulStarCTerm 0 =
        ProperExpr.mul (gradCombToExp (pure extDistGC3)) starC3 := by
      simp only [extDistMulStarCTerm, List.replicate_zero, derivWord_nil, gradCombSupport_toExp]
    obtain ⟨k, hk⟩ := h0
    refine ⟨k, ?_⟩
    rw [List.replicate_one, hstep, extDistMulStarC]
    have hdc : derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a
        (ProperExpr.mul extDistGC3 starC3) =
        derivChar (gradCombSupport ℕ ThreeChar) ThreeChar.a (extDistMulStarCTerm 0) := by
      rw [hterm0, derivChar_mul, derivChar_mul, derivChar_gradCombToExp, pure_bind,
        ProperExpr.null_eq_weight_nil, ProperExpr.null_eq_weight_nil, weight_gradCombToExp,
        pure_bind]
    rw [hdc, hk]
  | succ n ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨k₂, hk₂⟩ := derivChar_extDistMulStarCTerm_a (n + 1)
    refine ⟨k₂ + k₁, ?_⟩
    rw [List.replicate_succ', derivWord_append, hk₁, hstep, gradComb_bind_add, pure_bind, hk₂,
      gradComb_bind_scaleLeft, pure_bind, derivChar_zeroTerm3_a]
    ext φ
    simp [GradComb.eval_add, GradComb.eval_scaleLeft, GradComb.eval_pure, Nat.add_assoc, add_mul]

private theorem extDistMulStarCTerm_mem_rep {n : ℕ}
    (r : RawGradComb ℕ (ProperExpr (GradComb ℕ) ThreeChar))
    (hr : GradComb.mk r =
      derivWord (gradCombSupport ℕ ThreeChar) (List.replicate (n + 1) ThreeChar.a)
        extDistMulStarC) :
    ∃ i, extDistMulStarCTerm (n + 1) ∈ (r.args i).toFinsupp.support := by
  classical
  obtain ⟨k, hk⟩ := extDistMulStarC_derivWord_aPow_eq n
  have hne : extDistMulStarCTerm (n + 1) ≠ zeroTerm3 := by
    intro heq
    have hnull := congrArg (fun E ↦ GradComb.evalAtOne (ProperExpr.null E)) heq
    rw [extDistMulStarCTerm_null (n + 1) (by omega), zeroTerm3_null,
      GradComb.evalAtOne_const] at hnull
    omega
  let φ : ProperExpr (GradComb ℕ) ThreeChar → ℕ :=
    fun E ↦ if E = extDistMulStarCTerm (n + 1) then 1 else 0
  have hev1 : evalRaw r φ = 1 := by
    have h := congrArg (fun m : GradComb ℕ _ ↦ m.eval φ) hr
    rw [GradComb.eval_mk] at h
    rw [h, hk, GradComb.eval_add, GradComb.eval_pure, GradComb.eval_scaleLeft, GradComb.eval_pure]
    simp [φ, hne.symm]
  have hev0 : evalRaw r (fun _ ↦ 0) = 0 := by
    have h := congrArg (fun m : GradComb ℕ _ ↦ m.eval (fun _ ↦ 0)) hr
    rw [GradComb.eval_mk] at h
    rw [h, hk, GradComb.eval_add, GradComb.eval_pure, GradComb.eval_scaleLeft, GradComb.eval_pure]
    simp
  by_contra hnot
  push Not at hnot
  have harg : (fun i ↦ (r.args i).toFinsupp.sum fun s c ↦ c * φ s) =
      (fun i ↦ (r.args i).toFinsupp.sum fun _ _ ↦ 0) := by
    funext i
    refine Finsupp.sum_congr fun s hs ↦ ?_
    have hsne : s ≠ extDistMulStarCTerm (n + 1) := fun h ↦ hnot i (h ▸ hs)
    simp [φ, hsne]
  have heq : evalRaw r φ = evalRaw r (fun _ ↦ 0) := by
    rw [evalRaw_eq, evalRaw_eq, harg]
    simp
  omega

/-- **Example 8** (`main.tex:1147-1154`): the set of underlying derivated terms (states)
occurring in the `GradComb(ℕ)`-derivatives `d_w(E · c*)` is infinite. -/
theorem extDistMulStarC_derivTerms_infinite :
    Set.Infinite { T : ProperExpr (GradComb ℕ) ThreeChar |
      ∃ w : List ThreeChar, ∃ i,
        T ∈ ((derivWord (gradCombSupport ℕ ThreeChar) w
          extDistMulStarC).rep.args i).toFinsupp.support } := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ extDistMulStarCTerm (n + 1)) ?_ ?_
  · intro m n hmn
    have hnull := congrArg (fun E ↦ GradComb.evalAtOne (ProperExpr.null E)) hmn
    rw [extDistMulStarCTerm_null (m + 1) (by omega),
      extDistMulStarCTerm_null (n + 1) (by omega)] at hnull
    omega
  · intro n
    refine ⟨List.replicate (n + 1) ThreeChar.a, ?_⟩
    exact extDistMulStarCTerm_mem_rep _ (GradComb.mk_rep _)

/-- **Example 8** (`main.tex:1147-1154`): even modulo series equivalence (`SeriesExpr`) and
independently of quotient representative choice, `F = E · c*` has infinitely many derivated-term
states in `GradComb(ℕ)`. -/
theorem extDistMulStarC_derivSeriesTerms_infinite :
    Set.Infinite { S : SeriesExpr (GradComb ℕ) ThreeChar |
      ∃ w : List ThreeChar,
        ∀ r : RawGradComb ℕ (ProperExpr (GradComb ℕ) ThreeChar),
          GradComb.mk r = derivWord (gradCombSupport ℕ ThreeChar) w extDistMulStarC →
            ∃ i, ∃ T ∈ (r.args i).toFinsupp.support, SeriesExpr.mk T = S } := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ SeriesExpr.mk (extDistMulStarCTerm (n + 1))) ?_ ?_
  · intro m n hmn
    have h0 := congrArg (fun S : SeriesExpr (GradComb ℕ) ThreeChar ↦
      GradComb.evalAtOne (S.series.coeff [])) hmn
    simp only [SeriesExpr.series_mk, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.null_eq_weight_nil, extDistMulStarCTerm_null (m + 1) (by omega),
      extDistMulStarCTerm_null (n + 1) (by omega)] at h0
    omega
  · intro n
    refine ⟨List.replicate (n + 1) ThreeChar.a, fun r hr ↦ ?_⟩
    obtain ⟨i, hi⟩ := extDistMulStarCTerm_mem_rep r hr
    exact ⟨i, extDistMulStarCTerm (n + 1), hi, rfl⟩

end Example8

end

end Papers.arxiv_2208_14724

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason P. Bell and Jeffrey Shallit, "Counterexamples to a Conjecture of Dombi in Additive Number
Theory", arXiv:2212.12473 (2022), https://arxiv.org/abs/2212.12473. Original paper copyright (c)
2022 Jason P. Bell and Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_12473.ExplicitAutomaton

/-!
# Explicit Rank-10 Rational Linear Representation for Dombi's Error Sequence (arXiv:2212.12473)

Verifies under standard Lean axioms that the explicit rank-`10` rational linear representation
`dombiRepE` from Jason P. Bell and Jeffrey Shallit, *"Counterexamples to a Conjecture of Dombi in
Additive Number Theory"* (`arXiv:2212.12473`), evaluates identically to the `28`-state output
automaton `dombiAutE` on all base-`2` words (read most significant digit first) and therefore
computes `(dombiEFormula n : ℚ)`.
-/

public section

namespace Papers.arxiv_2212_12473

open Set TauCeti Matrix

private def fin10Vec (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) (j : Fin 10) : ℤ :=
  match j.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => a9

private def dombiRepStateInt (q : Fin 28) (j : Fin 10) : ℤ :=
  match q.val with
  | 0 => fin10Vec 14 0 0 0 0 0 0 0 0 0 j
  | 1 => fin10Vec 0 14 0 0 0 0 0 0 0 0 j
  | 2 => fin10Vec 0 0 14 0 0 0 0 0 0 0 j
  | 3 => fin10Vec 0 0 0 14 0 0 0 0 0 0 j
  | 4 => fin10Vec 0 0 0 0 14 0 0 0 0 0 j
  | 5 => fin10Vec 0 0 0 0 0 14 0 0 0 0 j
  | 6 => fin10Vec 0 0 0 0 0 0 14 0 0 0 j
  | 7 => fin10Vec 0 0 0 0 0 0 0 14 0 0 j
  | 8 => fin10Vec 0 0 0 0 0 0 0 0 14 0 j
  | 9 => fin10Vec 0 0 0 0 0 0 0 0 0 14 j
  | 10 => fin10Vec 0 0 24 (-32) (-19) 24 30 0 (-5) (-8) j
  | 11 => fin10Vec 0 0 0 (-14) 0 14 0 14 0 0 j
  | 12 => fin10Vec 0 0 (-18) 24 (-12) (-18) 2 0 30 6 j
  | 13 => fin10Vec 0 0 (-6) 22 3 (-48) (-4) 14 3 30 j
  | 14 => fin10Vec 0 0 30 (-26) (-36) 30 20 14 6 (-24) j
  | 15 => fin10Vec 0 0 (-12) 16 6 (-12) (-8) 0 6 18 j
  | 16 => fin10Vec 0 0 36 (-48) (-39) 36 38 0 3 (-12) j
  | 17 => fin10Vec 0 0 6 (-22) (-3) 6 4 14 (-3) 12 j
  | 18 => fin10Vec 0 0 (-12) 30 6 (-54) (-8) 14 6 32 j
  | 19 => fin10Vec 0 0 54 (-58) (-55) 54 36 14 1 (-32) j
  | 20 => fin10Vec 0 0 (-24) 46 12 (-66) (-16) 14 12 36 j
  | 21 => fin10Vec 0 0 30 (-26) (-57) 30 20 14 27 (-24) j
  | 22 => fin10Vec 0 0 12 (-2) (-6) (-30) 8 14 (-6) 24 j
  | 23 => fin10Vec 0 0 (-6) 22 3 (-6) (-4) 14 3 (-12) j
  | 24 => fin10Vec 0 0 (-24) 46 12 (-24) (-16) 14 12 (-6) j
  | 25 => fin10Vec 0 0 66 (-74) (-75) 66 44 14 9 (-36) j
  | 26 => fin10Vec 0 0 (-30) 54 15 (-30) (-20) 14 15 (-4) j
  | _ => fin10Vec 0 0 (-42) 70 21 (-42) (-28) 14 21 0 j

private lemma sum_fin10 (f : Fin 10 → ℤ) :
    (∑ i : Fin 10, f i) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp [Fin.sum_univ_succ]

private lemma dombiRepStateInt_zero :
    ∀ j : Fin 10, dombiRepStateInt 0 j = if j = 0 then 14 else 0 := by
  decide

private lemma dombiRepStateInt_mul_G0 (q : Fin 28) (j : Fin 10) :
    (∑ i : Fin 10, dombiRepStateInt q i * dombiRepG0Int i j) =
      14 * dombiRepStateInt (dombiAutE.step q 0) j := by
  have hlo : ∀ (a : Fin 14) (j : Fin 10),
      (let f := fun i : Fin 10 ↦ dombiRepStateInt ⟨a.1, by omega⟩ i * dombiRepG0Int i j
       f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) =
        14 * dombiRepStateInt (dombiAutE.step ⟨a.1, by omega⟩ 0) j) := by
    decide
  have hhi : ∀ (a : Fin 14) (j : Fin 10),
      (let f := fun i : Fin 10 ↦ dombiRepStateInt ⟨a.1 + 14, by omega⟩ i * dombiRepG0Int i j
       f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) =
        14 * dombiRepStateInt (dombiAutE.step ⟨a.1 + 14, by omega⟩ 0) j) := by
    decide
  rw [sum_fin10]
  rcases q with ⟨q, hq⟩
  rcases lt_or_ge q 14 with h14 | h14
  · exact hlo ⟨q, h14⟩ j
  · have hq' : (⟨q, hq⟩ : Fin 28) = ⟨q - 14 + 14, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hq']
    exact hhi ⟨q - 14, by omega⟩ j

private lemma dombiRepStateInt_mul_G1 (q : Fin 28) (j : Fin 10) :
    (∑ i : Fin 10, dombiRepStateInt q i * dombiRepG1Int i j) =
      14 * dombiRepStateInt (dombiAutE.step q 1) j := by
  have hlo : ∀ (a : Fin 14) (j : Fin 10),
      (let f := fun i : Fin 10 ↦ dombiRepStateInt ⟨a.1, by omega⟩ i * dombiRepG1Int i j
       f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) =
        14 * dombiRepStateInt (dombiAutE.step ⟨a.1, by omega⟩ 1) j) := by
    decide
  have hhi : ∀ (a : Fin 14) (j : Fin 10),
      (let f := fun i : Fin 10 ↦ dombiRepStateInt ⟨a.1 + 14, by omega⟩ i * dombiRepG1Int i j
       f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) =
        14 * dombiRepStateInt (dombiAutE.step ⟨a.1 + 14, by omega⟩ 1) j) := by
    decide
  rw [sum_fin10]
  rcases q with ⟨q, hq⟩
  rcases lt_or_ge q 14 with h14 | h14
  · exact hlo ⟨q, h14⟩ j
  · have hq' : (⟨q, hq⟩ : Fin 28) = ⟨q - 14 + 14, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hq']
    exact hhi ⟨q - 14, by omega⟩ j

private lemma dombiRepStateInt_dot_W (q : Fin 28) :
    (∑ i : Fin 10, dombiRepStateInt q i * dombiRepWInt i) = 14 * dombiAutE.output q := by
  have hall : ∀ q : Fin 28,
      (let f := fun i : Fin 10 ↦ dombiRepStateInt q i * dombiRepWInt i
       f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) =
        14 * dombiAutE.output q) := by
    decide
  rw [sum_fin10]
  exact hall q

private lemma dombiRepE_evalState (z : List (Fin 2)) :
    dombiRepE.evalState z =
      (1 / 14 : ℚ) • fun i ↦ (dombiRepStateInt (dombiAutE.eval z) i : ℚ) := by
  induction z using List.reverseRecOn with
  | nil =>
    ext j
    rw [LinearRep.evalState_nil, DFAO.eval_nil, dombiAutE_start, dombiRepE_init,
      Pi.smul_apply, smul_eq_mul, dombiRepStateInt_zero]
    split_ifs <;> norm_num
  | append_singleton z d ih =>
    rw [LinearRep.evalState_append_singleton, DFAO.eval_append_singleton, ih]
    ext j
    rw [Matrix.vecMul_apply_eq_sum]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmul :
        (∑ i : Fin 10,
          ((1 / 14 : ℚ) * (dombiRepStateInt (dombiAutE.eval z) i : ℚ)) *
            dombiRepE.step d i j) =
          (1 / 14 : ℚ) * (1 / 14 : ℚ) *
            ((∑ i : Fin 10,
              dombiRepStateInt (dombiAutE.eval z) i *
                (if d = 0 then dombiRepG0Int i j else dombiRepG1Int i j) : ℤ) : ℚ) := by
      rw [Int.cast_sum]
      simp only [dombiRepE_step]
      rcases d with ⟨_ | _ | d, hd⟩
      · have hd0 : (⟨0, hd⟩ : Fin 2) = 0 := rfl
        simp only [hd0, ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · have hd1 : (⟨1, hd⟩ : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
        simp only [hd1, ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · omega
    rw [hmul]
    have hstep :
        (∑ i : Fin 10,
          dombiRepStateInt (dombiAutE.eval z) i *
            (if d = 0 then dombiRepG0Int i j else dombiRepG1Int i j)) =
          14 * dombiRepStateInt (dombiAutE.step (dombiAutE.eval z) d) j := by
      rcases d with ⟨_ | _ | d, hd⟩
      · have hd0 : (⟨0, hd⟩ : Fin 2) = 0 := rfl
        simp only [hd0, ↓reduceIte]
        exact dombiRepStateInt_mul_G0 (dombiAutE.eval z) j
      · have hd1' : (⟨1, hd⟩ : Fin 2) = 1 := rfl
        simp only [hd1', one_ne_zero, ↓reduceIte]
        exact dombiRepStateInt_mul_G1 (dombiAutE.eval z) j
      · omega
    rw [hstep, Int.cast_mul, Int.cast_ofNat]
    ring

/-- On every binary word `z` (most significant digit first), `dombiRepE` evaluates to the output
of `dombiAutE`. -/
theorem dombiRepE_eval (z : List (Fin 2)) :
    dombiRepE.eval z = (dombiAutE.output (dombiAutE.eval z) : ℚ) := by
  rw [LinearRep.eval_def, dombiRepE_evalState, dotProduct]
  have hsum :
      (∑ i : Fin 10, ((1 / 14 : ℚ) • fun j ↦ (dombiRepStateInt (dombiAutE.eval z) j : ℚ)) i *
        dombiRepE.out i) =
        (1 / 14 : ℚ) *
          ((∑ i : Fin 10, dombiRepStateInt (dombiAutE.eval z) i * dombiRepWInt i : ℤ) : ℚ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, dombiRepE_out, Int.cast_mul]
    ring
  rw [hsum, dombiRepStateInt_dot_W, Int.cast_mul, Int.cast_ofNat]
  ring

/-- `dombiRepE` computes the rational cast of `dombiEFormula` on every binary word. -/
theorem dombiRepE_computes : dombiRepE.Computes fun n ↦ (dombiEFormula n : ℚ) := by
  rw [LinearRep.computes_iff]
  intro z
  rw [dombiRepE_eval, dombiAutE_output_eval]

end Papers.arxiv_2212_12473

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue
public import Papers.arxiv_2201_09262.ArccosEvenMoments
public import Papers.arxiv_2201_09262.ArcsinSeries
public import Papers.arxiv_2201_09262.CotangentIntegrals

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Odd Variant of Zagier's Formula for Multiple $t$-Values and Murakami's Formula

Formalization of Section 4 (`\label{Section_odd_variant}`, `main.tex`
lines 203–210, 425–440, 515–582) from Li Lai, Cezar Lupu, and Derek Orr, *Elementary proofs of
Zagier's formula for multiple zeta values and its odd variant* (`arXiv:2201.09262`), proved under
standard Lean axioms. All declarations reside in `namespace Papers.arxiv_2201_09262`.

## Main declarations

- **Hoffman multiple $t$-value family**: `hoffmanEvenT`, `hoffmanEvenT_def`, `hoffmanEvenT_zero`,
  `hoffmanEvenT_eq_pi_pow_div_factorial`, `hoffmanEvenT_pos`, `hoffmanT`, `hoffmanT_def`,
  `hoffmanT_zero_zero`, `summable_hoffmanT`, `hoffmanT_pos`, `summable_hoffmanT_decomp`,
  `hoffmanT_eq_tsum_oddArcsinHarmonic_mul_oddTailHarmonic`, `hoffmanT_le_mul`, `hoffmanTCoeff`,
  `hoffmanTCoeff_def`, `hoffmanTCoeff_zero`, `hoffmanTRHS`, `hoffmanTRHS_def`,
  `hoffmanTRHS_zero_zero`, `hoffmanTRHS_eq_sum_riemannZeta_re`.
- **Cotangent integral representation of $T(a, b)$**: `intervalIntegrable_odd_arcsin_arccos`,
  `hoffmanT_eq_integral_arcsin_arccos`, `intervalIntegrable_pow_mul_sub_mul_cot_odd`,
  `hoffmanT_eq_integral_cot`.
- **Evaluation of the cotangent integral and odd variant theorem**:
  `intervalIntegrable_unit_cot_odd`, `integral_unit_cot_eq_hoffmanTRHS`,
  `intervalIntegrable_pow_mul_sub_div_mul_cot_odd`, `integral_cot_eq_hoffmanTRHS`,
  `hoffmanT_eq_hoffmanTRHS`, `murakami_hoffman_t_formula`,
  `murakami_hoffman_t_formula_riemannZeta_re`, `murakami_hoffman_t_formula_riemannZeta`.
- **Murakami's rescaled $K(a, b)$ formula and generating functions**: `murakamiTildeT`,
  `murakamiTildeT_def`, `murakamiTildeT_nil`, `murakamiEvenK`, `murakamiEvenK_def`,
  `murakamiEvenK_zero`, `murakamiEvenK_eq_pi_pow_div_factorial`, `murakamiEvenK_pos`, `murakamiK`,
  `murakamiK_def`, `murakamiK_eq_two_pow_mul_hoffmanT`, `murakamiK_pos`, `murakamiK_le_mul`,
  `murakamiKRHS`, `murakamiKRHS_def`, `murakamiK_eq_murakamiKRHS`, `murakami_K_formula`,
  `murakamiGenFun`, `murakamiGenFun_def`, `murakamiGenFun_zero_left`, `murakamiGenFun_zero_right`,
  `murakamiGenFunRHS`, `murakamiGenFunRHS_def`, `murakamiGenFunRHS_zero_left`,
  `murakamiGenFunRHS_zero_right`, `summable_murakamiGenFun`, `summable_murakamiGenFunRHS`,
  `murakamiGenFun_eq_murakamiGenFunRHS`.

## Source correspondence

`main.tex` (lines 203–210 and Section 4
`\label{Section_odd_variant}`, lines 425–440 and 515–582;
`\label{Equation_Taylor_arcsin_odd_powers}` lives in `ArcsinSeries.lean` and
`\label{Lemma_arccos_even_moments}` lives in `ArccosEvenMoments.lean`):
- `\label{Theorem_odd_variant}` (lines 203–210, 581): `hoffmanEvenT`, `hoffmanT`, `hoffmanTCoeff`,
  `hoffmanTRHS`, `hoffmanT_eq_hoffmanTRHS`, `murakami_hoffman_t_formula`,
  `murakami_hoffman_t_formula_riemannZeta_re`, `murakami_hoffman_t_formula_riemannZeta`.
- Murakami's rescaled $K(a, b)$ formula and generating functions $G(x, y)$ / $\hat{G}(x, y)$
  (lines 427–439): `murakamiTildeT`, `murakamiEvenK`, `murakamiK`, `murakamiKRHS`,
  `murakamiK_eq_murakamiKRHS`, `murakami_K_formula`, `murakamiGenFun`, `murakamiGenFunRHS`,
  `summable_murakamiGenFun`, `summable_murakamiGenFunRHS`, `murakamiGenFun_eq_murakamiGenFunRHS`.
- `\label{Theorem_T(a,b)}` and `\label{Equation_T(a,b)}` (lines 515–546):
  `hoffmanT_eq_tsum_oddArcsinHarmonic_mul_oddTailHarmonic`, `intervalIntegrable_odd_arcsin_arccos`,
  `hoffmanT_eq_integral_arcsin_arccos`, `intervalIntegrable_pow_mul_sub_mul_cot_odd`,
  `hoffmanT_eq_integral_cot`.
- `\label{Theorem_hat_T(a,b)}` (lines 552–578): `intervalIntegrable_unit_cot_odd`,
  `integral_unit_cot_eq_hoffmanTRHS`, `intervalIntegrable_pow_mul_sub_div_mul_cot_odd`,
  `integral_cot_eq_hoffmanTRHS`.

-/

public section

namespace Papers.arxiv_2201_09262

open Filter Finset MeasureTheory MultipleZeta Set

/-! ### 1. Hoffman Multiple $t$-Value Family and Middle-Index Decomposition -/

section HoffmanTFamily

/-- The pure-twos Hoffman multiple $t$-value $T(n) := t(\{2\}^n)$. -/
noncomputable def hoffmanEvenT (n : ℕ) : ℝ := multipleTValue (List.replicate n 2)

/-- Explicit definition of `hoffmanEvenT`. -/
theorem hoffmanEvenT_def (n : ℕ) : hoffmanEvenT n = multipleTValue (List.replicate n 2) := by rfl

/-- At depth zero, `hoffmanEvenT 0` equals $1$. -/
@[simp, grind =]
theorem hoffmanEvenT_zero : hoffmanEvenT 0 = 1 := by
  rw [hoffmanEvenT_def, List.replicate_zero, multipleTValue_nil]

/-- Closed-form evaluation $T(n) = \pi^{2n} / (2^{2n} (2n)!)$ for all $n \in \mathbb{N}$. -/
theorem hoffmanEvenT_eq_pi_pow_div_factorial (n : ℕ) :
    hoffmanEvenT n = Real.pi ^ (2 * n) / ((2 : ℝ) ^ (2 * n) * ((2 * n).factorial : ℝ)) := by
  rw [hoffmanEvenT_def, multipleTValue_replicate_two]

/-- Every pure-twos Hoffman multiple $t$-value $T(n)$ is strictly positive. -/
theorem hoffmanEvenT_pos (n : ℕ) : 0 < hoffmanEvenT n := by
  rw [hoffmanEvenT_eq_pi_pow_div_factorial]; positivity

/-- Hoffman's weight-$(2a + 2b + 3)$ multiple $t$-value $T(a, b) := t(\{2\}^a, 3, \{2\}^b)$. -/
noncomputable def hoffmanT (a b : ℕ) : ℝ :=
  multipleTValue (List.replicate a 2 ++ 3 :: List.replicate b 2)

/-- Explicit definition of `hoffmanT`. -/
theorem hoffmanT_def (a b : ℕ) :
    hoffmanT a b = multipleTValue (List.replicate a 2 ++ 3 :: List.replicate b 2) := by rfl

/-- At $(a, b) = (0, 0)$, `hoffmanT 0 0` equals $t(3)$. -/
@[simp, grind =]
theorem hoffmanT_zero_zero : hoffmanT 0 0 = multipleTValue [3] := by rw [hoffmanT_def]; rfl

private lemma hoffmanTIndex_two_le (a b : ℕ) :
    ∀ c ∈ List.replicate a 2 ++ 3 :: List.replicate b 2, 2 ≤ c := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rw [List.eq_of_mem_replicate h1]
  · rcases List.mem_cons.mp h2 with rfl | h3 <;> [omega; rw [List.eq_of_mem_replicate h3]]

/-- Unconditional summability of the ascending multiple $t$-value series defining `hoffmanT a b`.
-/
theorem summable_hoffmanT (a b : ℕ) :
    Summable (fun u : {u : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length → ℕ //
        StrictMono u} ↦
      ∏ i : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length,
        (1 : ℝ) / ((2 * (u.1 i : ℝ) + 1) ^
          (List.replicate a 2 ++ 3 :: List.replicate b 2)[i])) :=
  (summable_multipleTValue (fun c hc ↦ le_trans (by decide : 1 ≤ 2) (hoffmanTIndex_two_le a b c hc))
    (fun h ↦ hoffmanTIndex_two_le a b _ (List.getLast_mem h))).congr
      fun _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Every Hoffman multiple $t$-value `hoffmanT a b` is strictly positive. -/
theorem hoffmanT_pos (a b : ℕ) : 0 < hoffmanT a b := by
  rw [hoffmanT_def]
  exact multipleTValue_pos
    (fun c hc ↦ le_trans (by decide : 1 ≤ 2) (hoffmanTIndex_two_le a b c hc))
    (fun h ↦ hoffmanTIndex_two_le a b _ (List.getLast_mem h))

private lemma hoffmanTList_length (a b : ℕ) :
    (List.replicate a 2 ++ 3 :: List.replicate b 2).length = (a + 1) + b := by
  rw [List.length_append, List.length_cons, List.length_replicate, List.length_replicate]
  omega

private def hoffmanTCoreEquiv (a b : ℕ) :
    (Σ n : ℕ, {u : Fin a → Fin n // StrictMono u} × {m : Fin b → ℕ // StrictMono m}) ≃
      {w : Fin ((a + 1) + b) → ℕ // StrictMono w} where
  toFun p :=
    ⟨Fin.append (Fin.snoc (fun i ↦ (p.2.1.1 i : ℕ)) p.1) (fun j ↦ p.2.2.1 j + p.1 + 1),
      fun idx₁ idx₂ ↦ by
        refine Fin.addCases (fun x₁ ↦ ?_) (fun j₁ ↦ ?_) idx₁ <;>
          refine Fin.addCases (fun x₂ ↦ ?_) (fun j₂ ↦ ?_) idx₂
        · refine Fin.lastCases ?_ (fun i₁ ↦ ?_) x₁ <;>
            refine Fin.lastCases ?_ (fun i₂ ↦ ?_) x₂ <;> intro hij
          · exact (lt_irrefl _ hij).elim
          · exfalso
            rw [Fin.lt_def] at hij
            simp only [Fin.val_castAdd, Fin.val_last, Fin.val_castSucc] at hij
            exact not_lt_of_ge i₂.2.le hij
          · rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last]
            exact (p.2.1.1 i₁).2
          · rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact p.2.1.2 (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
        · intro _
          rw [Fin.append_left, Fin.append_right]
          refine Fin.lastCases ?_ (fun i₁ ↦ ?_) x₁
          · rw [Fin.snoc_last]; omega
          · rw [Fin.snoc_castSucc]; have := (p.2.1.1 i₁).2; omega
        · intro hij; exfalso; rw [Fin.lt_def] at hij
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hij; have := x₂.2; omega
        · intro hij; rw [Fin.append_right, Fin.append_right]
          have := p.2.2.2
            (show j₁ < j₂ by rw [Fin.lt_def] at hij ⊢; simp only [Fin.val_natAdd] at hij; omega)
          omega⟩
  invFun w :=
    let mid : Fin ((a + 1) + b) := Fin.castAdd b (Fin.last a)
    ⟨w.1 mid,
      ⟨⟨fun i ↦ ⟨w.1 (Fin.castAdd b i.castSucc),
          w.2 (by rw [Fin.lt_def]; simp [mid])⟩,
        fun i₁ i₂ hi ↦ Fin.mk_lt_mk.mpr
          (w.2 (by rw [Fin.lt_def] at hi ⊢; simpa using hi))⟩,
       ⟨fun j ↦ w.1 (Fin.natAdd (a + 1) j) - (w.1 mid + 1), fun j₁ j₂ hj ↦ by
          dsimp only
          have : w.1 mid < w.1 (Fin.natAdd (a + 1) j₁) :=
            w.2 (by
              rw [Fin.lt_def]
              simp only [mid, Fin.val_castAdd, Fin.val_last, Fin.val_natAdd]
              omega)
          have : w.1 (Fin.natAdd (a + 1) j₁) < w.1 (Fin.natAdd (a + 1) j₂) :=
            w.2 (by rw [Fin.lt_def] at hj ⊢; simp only [Fin.val_natAdd]; omega)
          omega⟩⟩⟩
  left_inv p := by
    rcases p with ⟨n, u, m⟩
    have hmid : (Fin.append (Fin.snoc (fun i ↦ (u.1 i : ℕ)) n) (fun j ↦ m.1 j + n + 1))
        (Fin.castAdd b (Fin.last a)) = n := by simp
    refine Sigma.ext hmid (heq_of_cast_eq
      (congrArg (fun k ↦ {u : Fin a → Fin k // StrictMono u} × {m : Fin b → ℕ // StrictMono m})
        hmid) ?_)
    ext i
    · have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
          (q : {u : Fin a → Fin n₁ // StrictMono u} × {m : Fin b → ℕ // StrictMono m}),
          ((cast (congrArg (fun k ↦ {u : Fin a → Fin k // StrictMono u} ×
            {m : Fin b → ℕ // StrictMono m}) hn) q).1.1 i : ℕ) = (q.1.1 i : ℕ) := by
        intro n₁ n₂ hn q; subst hn; rfl
      dsimp only; rw [hcast hmid]; simp
    · have hcast2 : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
          (q : {u : Fin a → Fin n₁ // StrictMono u} × {m : Fin b → ℕ // StrictMono m}),
          (cast (congrArg (fun k ↦ {u : Fin a → Fin k // StrictMono u} ×
            {m : Fin b → ℕ // StrictMono m}) hn) q).2.1 i = q.2.1 i := by
        intro n₁ n₂ hn q; subst hn; rfl
      dsimp only; rw [hcast2 hmid]; simp
  right_inv w := by
    refine Subtype.ext (funext fun idx ↦ ?_); dsimp only
    refine Fin.addCases (fun x ↦ ?_) (fun j ↦ ?_) idx
    · refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp
    · simp only [Fin.append_right]
      have : w.1 (Fin.castAdd b (Fin.last a)) < w.1 (Fin.natAdd (a + 1) j) :=
        w.2 (by rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_last, Fin.val_natAdd]; omega)
      omega

private def hoffmanTSplitEquiv (a b : ℕ) :
    (Σ n : ℕ, {u : Fin a → Fin n // StrictMono u} × {m : Fin b → ℕ // StrictMono m}) ≃
      {w : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length → ℕ // StrictMono w} :=
  (hoffmanTCoreEquiv a b).trans
    { toFun := fun w ↦ ⟨fun i ↦ w.1 (finCongr (hoffmanTList_length a b) i), fun _ _ h ↦ w.2 h⟩
      invFun := fun w ↦ ⟨fun i ↦ w.1 ((finCongr (hoffmanTList_length a b)).symm i),
        fun _ _ h ↦ w.2 h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma prod_hoffmanTSplitEquiv (a b : ℕ)
    (p : Σ n : ℕ, {u : Fin a → Fin n // StrictMono u} × {m : Fin b → ℕ // StrictMono m}) :
    (∏ idx : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length,
        (1 : ℝ) / (((2 : ℝ) * ((hoffmanTSplitEquiv a b p).1 idx : ℝ) + (1 : ℝ)) ^
          (List.replicate a 2 ++ 3 :: List.replicate b 2)[idx])) =
      (1 / ((2 * (p.1 : ℝ) + 1) ^ 3)) *
        (∏ i : Fin a, 1 / ((2 * (p.2.1.1 i : ℝ) + 1) ^ 2)) *
        (∏ j : Fin b, (1 : ℝ) / ((2 * ((p.2.2.1 j + p.1 + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
  let e1 : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length ≃ Fin ((a + 1) + b) :=
    finCongr (hoffmanTList_length a b)
  rw [← e1.symm.prod_comp, Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have hleft : (∏ i : Fin a,
      (1 : ℝ) / (((2 : ℝ) * ((hoffmanTSplitEquiv a b p).1
        (e1.symm (Fin.castAdd b i.castSucc)) : ℝ) + (1 : ℝ)) ^
          (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm (Fin.castAdd b i.castSucc)])) =
      ∏ i : Fin a, 1 / ((2 * (p.2.1.1 i : ℝ) + 1) ^ 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hexp : (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm
        (Fin.castAdd b i.castSucc)] = 2 := by
      change (List.replicate a 2 ++ 3 :: List.replicate b 2)[i.1] = 2
      rw [List.getElem_append_left (by simp [i.2]), List.getElem_replicate]
    rw [hexp]; simp [hoffmanTSplitEquiv, hoffmanTCoreEquiv, e1]
  have hmid : (1 : ℝ) / (((2 : ℝ) * ((hoffmanTSplitEquiv a b p).1
      (e1.symm (Fin.castAdd b (Fin.last a))) : ℝ) + (1 : ℝ)) ^
        (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm (Fin.castAdd b (Fin.last a))]) =
      1 / ((2 * (p.1 : ℝ) + 1) ^ 3) := by
    have hexp : (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm
        (Fin.castAdd b (Fin.last a))] = 3 := by
      change (List.replicate a 2 ++ 3 :: List.replicate b 2)[a] = 3
      rw [List.getElem_append_right (by simp)]; simp
    rw [hexp]; simp [hoffmanTSplitEquiv, hoffmanTCoreEquiv, e1]
  have hright : (∏ j : Fin b,
      (1 : ℝ) / (((2 : ℝ) * ((hoffmanTSplitEquiv a b p).1
        (e1.symm (Fin.natAdd (a + 1) j)) : ℝ) + (1 : ℝ)) ^
          (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm (Fin.natAdd (a + 1) j)])) =
      ∏ j : Fin b, (1 : ℝ) / ((2 * ((p.2.2.1 j + p.1 + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hexp :
        (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm (Fin.natAdd (a + 1) j)] = 2 := by
      change (List.replicate a 2 ++ 3 :: List.replicate b 2)[a + 1 + j.1] = 2
      rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
      simp [show a + 1 + j.1 - a = j.1 + 1 by omega]
    have hval : (hoffmanTSplitEquiv a b p).1 (e1.symm (Fin.natAdd (a + 1) j)) =
        p.2.2.1 j + p.1 + 1 := by
      change (hoffmanTCoreEquiv a b p).1 (e1 (e1.symm (Fin.natAdd (a + 1) j))) = _
      rw [e1.apply_symm_apply]; dsimp only [hoffmanTCoreEquiv, Equiv.coe_fn_mk]
      rw [Fin.append_right]
    rw [hexp, hval]
  rw [hleft, hmid, hright]; ring

private lemma hasSum_hoffmanT_decomp (a b : ℕ) :
    HasSum (fun n : ℕ ↦
      (1 / ((2 * (n : ℝ) + 1) ^ 3)) * oddArcsinHarmonic a n * oddTailHarmonic b n)
      (hoffmanT a b) := by
  have htot_sum : HasSum (fun p : Σ n : ℕ, {u : Fin a → Fin n // StrictMono u} ×
        {m : Fin b → ℕ // StrictMono m} ↦
      (1 / ((2 * (p.1 : ℝ) + 1) ^ 3)) * (∏ i : Fin a, 1 / ((2 * (p.2.1.1 i : ℝ) + 1) ^ 2)) *
        (∏ j : Fin b, (1 : ℝ) / ((2 * ((p.2.2.1 j + p.1 + 1 : ℕ) : ℝ) + 1) ^ 2)))
      (hoffmanT a b) := by
    have hmt := (summable_multipleTValue
      (fun c hc ↦ le_trans (by decide : 1 ≤ 2) (hoffmanTIndex_two_le a b c hc))
      (fun h ↦ hoffmanTIndex_two_le a b _ (List.getLast_mem h))).hasSum
    rw [← multipleTValue_def, ← hoffmanT_def] at hmt
    refine ((hoffmanTSplitEquiv a b).hasSum_iff.mpr hmt).congr_fun fun p ↦ ?_
    rw [← prod_hoffmanTSplitEquiv a b p]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  refine htot_sum.sigma fun n ↦ ?_
  have hrow : ∀ u : {u : Fin a → Fin n // StrictMono u},
      HasSum (fun m : {m : Fin b → ℕ // StrictMono m} ↦
        ((1 / ((2 * (n : ℝ) + 1) ^ 3)) * ∏ i : Fin a, 1 / ((2 * (u.1 i : ℝ) + 1) ^ 2)) *
          ∏ j : Fin b, (1 : ℝ) / ((2 * ((m.1 j + n + 1 : ℕ) : ℝ) + 1) ^ 2))
        (((1 / ((2 * (n : ℝ) + 1) ^ 3)) * ∏ i : Fin a, 1 / ((2 * (u.1 i : ℝ) + 1) ^ 2)) *
          oddTailHarmonic b n) := fun u ↦ by
    have hs := (summable_oddTailHarmonic b n).hasSum.mul_left
      ((1 / ((2 * (n : ℝ) + 1) ^ 3)) * ∏ i : Fin a, 1 / ((2 * (u.1 i : ℝ) + 1) ^ 2))
    rwa [← oddTailHarmonic_def] at hs
  have hfib : Summable (fun q : {u : Fin a → Fin n // StrictMono u} ×
        {m : Fin b → ℕ // StrictMono m} ↦
      ((1 / ((2 * (n : ℝ) + 1) ^ 3)) * ∏ i : Fin a, 1 / ((2 * (q.1.1 i : ℝ) + 1) ^ 2)) *
        ∏ j : Fin b, (1 : ℝ) / ((2 * ((q.2.1 j + n + 1 : ℕ) : ℝ) + 1) ^ 2)) :=
    (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun u ↦ (hrow u).summable, (hasSum_fintype _).summable⟩
  have hsum_u := hasSum_fintype (fun u : {u : Fin a → Fin n // StrictMono u} ↦
    ((1 / ((2 * (n : ℝ) + 1) ^ 3)) * ∏ i : Fin a, 1 / ((2 * (u.1 i : ℝ) + 1) ^ 2)) *
      oddTailHarmonic b n)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← oddArcsinHarmonic_def] at hsum_u
  exact (HasSum.prod_fiberwise hfib.hasSum hrow).unique hsum_u ▸ hfib.hasSum

/-- Summability of the middle-index series decomposition of `hoffmanT a b`. -/
theorem summable_hoffmanT_decomp (a b : ℕ) :
    Summable (fun n : ℕ ↦
      (1 / ((2 * (n : ℝ) + 1) ^ 3)) * oddArcsinHarmonic a n * oddTailHarmonic b n) :=
  (hasSum_hoffmanT_decomp a b).summable

/-- Middle-index decomposition of `hoffmanT a b` into truncated and tail odd harmonic sums. -/
theorem hoffmanT_eq_tsum_oddArcsinHarmonic_mul_oddTailHarmonic (a b : ℕ) :
    hoffmanT a b =
      ∑' n : ℕ, (1 / ((2 * (n : ℝ) + 1) ^ 3)) * oddArcsinHarmonic a n * oddTailHarmonic b n :=
  (hasSum_hoffmanT_decomp a b).tsum_eq.symm

private lemma oddArcsinHarmonic_le_hoffmanEvenT (a n : ℕ) :
    oddArcsinHarmonic a n ≤ hoffmanEvenT a := by
  rw [oddArcsinHarmonic_def, hoffmanEvenT_def, multipleTValue_def]
  let emb : {u : Fin a → Fin n // StrictMono u} ↪
      {m : Fin (List.replicate a 2).length → ℕ // StrictMono m} :=
    ⟨fun u ↦ ⟨fun j ↦ (u.1 (j.cast List.length_replicate) : ℕ), fun _ _ hij ↦ u.2 hij⟩,
      fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        have h' := congrFun (Subtype.mk.inj h) (i.cast List.length_replicate.symm)
        simpa using h'))⟩
  have hsum_eq : (∑ u : {u : Fin a → Fin n // StrictMono u},
        ∏ i : Fin a, 1 / (2 * (u.1 i : ℝ) + 1) ^ 2) =
      ∑ m ∈ Finset.univ.map emb,
        ∏ j : Fin (List.replicate a 2).length,
          1 / ((2 * (m.1 j : ℝ) + 1) ^ (List.replicate a 2)[j]) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr List.length_replicate).prod_comp
      (fun i : Fin a ↦ 1 / (2 * (u.1 i : ℝ) + 1) ^ 2)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [finCongr_apply, Fin.getElem_fin, List.getElem_replicate]
    rfl
  have hadm1 : ∀ c ∈ List.replicate a 2, 1 ≤ c := fun c hc ↦ by
    rw [List.eq_of_mem_replicate hc]; omega
  have hadm2 : ∀ h : List.replicate a 2 ≠ [], 2 ≤ (List.replicate a 2).getLast h := by
    cases a <;> [exact fun h ↦ (h rfl).elim; exact fun _ ↦ by simp]
  rw [hsum_eq]
  exact (summable_multipleTValue hadm1 hadm2).sum_le_tsum _
    fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Product bound $T(a, b) \le T(a)\,t(3)\,T(b)$ for all $a, b \in \mathbb{N}$. -/
theorem hoffmanT_le_mul (a b : ℕ) :
    hoffmanT a b ≤ hoffmanEvenT a * multipleTValue [3] * hoffmanEvenT b := by
  rw [hoffmanT_eq_tsum_oddArcsinHarmonic_mul_oddTailHarmonic]
  have hs1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 3) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))).congr
      fun n ↦ by simp [one_div]
  have hs3 : Summable (fun n : ℕ ↦ 1 / ((2 * (n : ℝ) + 1) ^ 3)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ one_div_le_one_div_of_le
      (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) 3)) hs1
  have hmaj := (hs3.mul_right (hoffmanEvenT a)).mul_right (hoffmanEvenT b)
  refine ((summable_hoffmanT_decomp a b).tsum_le_tsum (fun n ↦ ?_) hmaj).trans_eq ?_
  · have ha_le := oddArcsinHarmonic_le_hoffmanEvenT a n
    have hb_le : oddTailHarmonic b n ≤ hoffmanEvenT b :=
      hoffmanEvenT_def b ▸ oddTailHarmonic_le_multipleTValue_replicate_two b n
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le (by positivity)) hb_le
      (oddTailHarmonic_nonneg b n) (mul_nonneg (by positivity) (hoffmanEvenT_pos a).le)
  · rw [tsum_mul_right, tsum_mul_right, ← multipleTValue_singleton]; ring

/-- Rational binomial coefficient
$\binom{2k}{2a + 1} + \binom{2k}{2b + 1}(1 - 2^{-2k})$ in the odd-variant formula for $T(a, b)$. -/
noncomputable def hoffmanTCoeff (a b k : ℕ) : ℝ :=
  ((2 * k).choose (2 * a + 1) : ℝ) +
    ((2 * k).choose (2 * b + 1) : ℝ) * (1 - 1 / (2 : ℝ) ^ (2 * k))

/-- Explicit formula for `hoffmanTCoeff`. -/
theorem hoffmanTCoeff_def (a b k : ℕ) :
    hoffmanTCoeff a b k =
      ((2 * k).choose (2 * a + 1) : ℝ) +
        ((2 * k).choose (2 * b + 1) : ℝ) * (1 - 1 / (2 : ℝ) ^ (2 * k)) := by rfl

/-- At index $k = 0$, `hoffmanTCoeff a b 0` vanishes. -/
@[simp, grind =]
theorem hoffmanTCoeff_zero (a b : ℕ) : hoffmanTCoeff a b 0 = 0 := by simp [hoffmanTCoeff_def]

/-- The right-hand side $\hat{T}(a, b)$ of the odd-variant Zagier-type formula for $T(a, b)$. -/
noncomputable def hoffmanTRHS (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (a + b + 1),
    (-1 : ℝ) ^ (k + 1) * hoffmanTCoeff a b k * (1 / (2 : ℝ) ^ (2 * k)) *
      hoffmanEvenT (a + b + 1 - k) * mzv [2 * k + 1]

/-- Explicit finite-sum definition of `hoffmanTRHS`. -/
theorem hoffmanTRHS_def (a b : ℕ) :
    hoffmanTRHS a b =
      ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ (k + 1) * hoffmanTCoeff a b k * (1 / (2 : ℝ) ^ (2 * k)) *
          hoffmanEvenT (a + b + 1 - k) * mzv [2 * k + 1] := by rfl

/-- At $(a, b) = (0, 0)$, `hoffmanTRHS 0 0` evaluates to $t(3) = \frac{7}{8}\zeta(3)$. -/
@[simp, grind =]
theorem hoffmanTRHS_zero_zero : hoffmanTRHS 0 0 = multipleTValue [3] := by
  rw [hoffmanTRHS_def, show (0 + 0 + 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, hoffmanEvenT_zero, multipleTValue_singleton_eq_mzv (by decide : 2 ≤ 3)]
  have hc : hoffmanTCoeff 0 0 1 = 7 / 2 := by norm_num [hoffmanTCoeff_def]
  rw [hc]
  ring

/-- Representation of `hoffmanTRHS` via `(riemannZeta (2 * k + 1)).re` and powers of $\pi$. -/
theorem hoffmanTRHS_eq_sum_riemannZeta_re (a b : ℕ) :
    hoffmanTRHS a b =
      ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ (k + 1) * hoffmanTCoeff a b k * (1 / (2 : ℝ) ^ (2 * k)) *
          (Real.pi ^ (2 * (a + b + 1 - k)) /
            ((2 : ℝ) ^ (2 * (a + b + 1 - k)) * ((2 * (a + b + 1 - k)).factorial : ℝ))) *
          (riemannZeta (2 * k + 1 : ℕ)).re := by
  rw [hoffmanTRHS_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [hoffmanEvenT_eq_pi_pow_div_factorial, mzv_singleton_eq_riemannZeta_re (by omega)]

end HoffmanTFamily

/-! ### 2. Cotangent Integral Representation of $T(a, b)$ -/

section HoffmanTIntegral

private noncomputable def oddArcsinArccosTerm (a b n : ℕ) (x : ℝ) : ℝ :=
  ((((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) * oddArcsinHarmonic a n) *
    (x ^ (2 * n) * (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)))

private lemma oddArcsinArccosTerm_nonneg (a b n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ oddArcsinArccosTerm a b n x := by
  dsimp only [oddArcsinArccosTerm]
  have hc_pos : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have harc : 0 ≤ Real.arccos x := Real.arccos_nonneg x
  have hx0 : 0 ≤ x := hx.1.le
  exact mul_nonneg (mul_nonneg (div_nonneg hc_pos.le (by positivity))
    (oddArcsinHarmonic_nonneg a n)) (by positivity)

private lemma integral_oddArcsinArccosTerm_Ioc (a b n : ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, oddArcsinArccosTerm a b n x) =
      (1 / ((2 * (n : ℝ) + 1) ^ 3)) * oddArcsinHarmonic a n * oddTailHarmonic b n := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  dsimp only [oddArcsinArccosTerm]
  rw [intervalIntegral.integral_const_mul, integral_pow_two_mul_mul_arccos_odd n b]
  have hc_ne : ((2 * n).choose n : ℝ) ≠ 0 := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hc_ne, h2n1_ne, h4_ne]

/-- Interval integrability on $[0, 1]$ of
$x \mapsto \frac{\arcsin^{2a + 1}(x)}{(2a + 1)!\,x} \frac{\arccos^{2b + 1}(x)}{(2b + 1)!}$. -/
theorem intervalIntegrable_odd_arcsin_arccos (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦
        Real.arcsin x ^ (2 * a + 1) / (((2 * a + 1).factorial : ℝ) * x) *
          (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)))
      MeasureTheory.volume 0 1 := by
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ,
    (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
      oddArcsinHarmonic a n * x ^ (2 * n)
  have hS_cont : ContinuousOn S (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (fun _ ↦ by fun_prop) (summable_oddArcsinHarmonic_coeff a)
      fun n x hx ↦ ?_
    have hxpow : |x ^ (2 * n)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    have hc_pos : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.cast_pos.mpr (Nat.centralBinom_pos n)
    have hc_nn : 0 ≤ (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        oddArcsinHarmonic a n :=
      mul_nonneg (div_nonneg hc_pos.le (by positivity)) (oddArcsinHarmonic_nonneg a n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
    exact mul_le_of_le_one_right hc_nn hxpow
  have hsub : Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hint_ext : IntervalIntegrable
      (fun x : ℝ ↦ S x * (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)))
      MeasureTheory.volume 0 1 := ((hS_cont.mono hsub).mul (by fun_prop)).intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_ext ⊢
  refine hint_ext.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  dsimp only [S]
  congr 1
  rw [arcsin_pow_two_mul_add_one_div_factorial_mul_of_mem_Ioc a hx]
  exact tsum_congr fun n ↦ by ring

/-- Integral representation of $T(a, b)$ on $[0, 1]$ via odd powers of $\arcsin x$ and
$\arccos x$. -/
theorem hoffmanT_eq_integral_arcsin_arccos (a b : ℕ) :
    ∫ x in (0 : ℝ)..1,
        Real.arcsin x ^ (2 * a + 1) / (((2 * a + 1).factorial : ℝ) * x) *
          (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)) =
      hoffmanT a b := by
  have hint_term : ∀ n : ℕ,
      Integrable (oddArcsinArccosTerm a b n)
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_pow_two_mul_mul_arccos_odd n b).const_mul _)
  have hsum_norm : Summable (fun n : ℕ ↦
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖oddArcsinArccosTerm a b n x‖) := by
    refine (summable_hoffmanT_decomp a b).congr fun n ↦ ?_
    rw [← integral_oddArcsinArccosTerm_Ioc a b n]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      (Real.norm_of_nonneg (oddArcsinArccosTerm_nonneg a b n hx)).symm
  have htsum_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      Real.arcsin x ^ (2 * a + 1) / (((2 * a + 1).factorial : ℝ) * x) *
          (Real.arccos x ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ)) =
        ∑' n : ℕ, oddArcsinArccosTerm a b n x := fun x hx ↦ by
    rw [arcsin_pow_two_mul_add_one_div_factorial_mul_of_mem_Ioc a hx, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    dsimp only [oddArcsinArccosTerm]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc htsum_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hint_term hsum_norm]
  simp_rw [integral_oddArcsinArccosTerm_Ioc,
    ← hoffmanT_eq_tsum_oddArcsinHarmonic_mul_oddTailHarmonic]

/-- Interval integrability on $[0, \pi / 2]$ of
$x \mapsto x^{2a + 1} (1 - \frac{2}{\pi} x)^{2b + 1} \cot x$. -/
theorem intervalIntegrable_pow_mul_sub_mul_cot_odd (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 1) * (1 - 2 / Real.pi * x) ^ (2 * b + 1) * Real.cot x)
      MeasureTheory.volume 0 (Real.pi / 2) := by
  have hcot := intervalIntegrable_pow_mul_cot (p := 2 * a + 1) (by omega)
    (z := (1 / 2 : ℝ)) (by norm_num)
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring] at hcot
  exact (hcot.continuousOn_mul (by fun_prop : ContinuousOn
    (fun x : ℝ ↦ (1 - 2 / Real.pi * x) ^ (2 * b + 1)) _)).congr fun _ _ ↦ by ring

/-- Cotangent integral representation of `hoffmanT a b` on $[0, \pi / 2]$. -/
theorem hoffmanT_eq_integral_cot (a b : ℕ) :
    hoffmanT a b =
      Real.pi ^ (2 * b + 1) /
        ((2 : ℝ) ^ (2 * b + 1) * ((2 * a + 1).factorial : ℝ) * ((2 * b + 1).factorial : ℝ)) *
          ∫ x in (0 : ℝ)..(Real.pi / 2),
            x ^ (2 * a + 1) * (1 - 2 * x / Real.pi) ^ (2 * b + 1) * Real.cot x := by
  let g : ℝ → ℝ := fun u ↦
    Real.arcsin u ^ (2 * a + 1) / (((2 * a + 1).factorial : ℝ) * u) *
      (Real.arccos u ^ (2 * b + 1) / ((2 * b + 1).factorial : ℝ))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos) (g := g)
    Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t) fun t ht ↦ by
      rw [min_eq_left (by positivity), max_eq_right (by positivity)] at ht
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  rw [Real.sin_zero, Real.sin_pi_div_two] at hsub
  have hg_int : ∫ u in (0 : ℝ)..1, g u = hoffmanT a b :=
    hoffmanT_eq_integral_arcsin_arccos a b
  rw [← hsub] at hg_int
  let C : ℝ := Real.pi ^ (2 * b + 1) /
    ((2 : ℝ) ^ (2 * b + 1) * ((2 * a + 1).factorial : ℝ) * ((2 * b + 1).factorial : ℝ))
  have hfac1 : ((2 * a + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((2 * b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pow : (2 : ℝ) ^ (2 * b + 1) ≠ 0 := by positivity
  have hcongr : (∫ t in (0 : ℝ)..(Real.pi / 2), (g ∘ Real.sin) t * Real.cos t) =
      C * ∫ x in (0 : ℝ)..(Real.pi / 2),
        x ^ (2 * a + 1) * (1 - 2 * x / Real.pi) ^ (2 * b + 1) * Real.cot x := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    dsimp only [Function.comp_apply, g, C]
    have hsin_ne : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
    have harcsin : Real.arcsin (Real.sin x) = x :=
      Real.arcsin_sin (by linarith [hx.1, Real.pi_pos]) hx.2
    have harccos : Real.arccos (Real.sin x) = Real.pi / 2 - x := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin, harcsin]
    have hsub_pi : Real.pi / 2 - x = (Real.pi / 2) * (1 - 2 * x / Real.pi) := by
      field_simp [Real.pi_ne_zero]
    rw [harcsin, harccos, hsub_pi, Real.cot_eq_cos_div_sin, mul_pow, div_pow]
    field_simp [hsin_ne, hfac1, hfac2, h2pow]
  rw [← hg_int, hcongr]

end HoffmanTIntegral

/-! ### 3. Evaluation of the Cotangent Integral and Odd Variant Theorem -/

section OddVariantTheorem

private lemma coeff_one_sub_X_pow (s : ℕ) :
    ∀ j : ℕ, ((1 - Polynomial.X : Polynomial ℂ) ^ s).coeff j = (-1 : ℂ) ^ j * (s.choose j : ℂ) := by
  induction s with
  | zero => intro j; cases j <;> simp [Polynomial.coeff_one]
  | succ s ih =>
    intro j
    have hstep : (1 - Polynomial.X : Polynomial ℂ) ^ (s + 1) =
        (1 - Polynomial.X) ^ s - Polynomial.X * (1 - Polynomial.X) ^ s := by
      rw [pow_succ]; ring
    rw [hstep, Polynomial.coeff_sub]
    cases j with
    | zero => simp [ih 0]
    | succ i =>
      rw [Polynomial.coeff_X_mul, ih (i + 1), ih i, Nat.choose_succ_succ, pow_succ (-1 : ℂ) i]
      push_cast; ring

private lemma eval_zero_iterate_derivative_betaPoly (r s m : ℕ) :
    (Polynomial.derivative^[m]
      (Polynomial.X ^ r * (1 - Polynomial.X) ^ s : Polynomial ℂ)).eval 0 =
      if r ≤ m then (-1 : ℂ) ^ (m - r) * (m.factorial : ℂ) * (s.choose (m - r) : ℂ) else 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, Polynomial.coeff_X_pow_mul', nsmul_eq_mul]
  split_ifs with h
  · rw [coeff_one_sub_X_pow]; ring
  · simp

private lemma nat_choose_factorial_beta_id {r s m : ℕ} (hrm : r ≤ m) (hms : m ≤ r + s) :
    (m.factorial : ℂ) * (s.choose (m - r) : ℂ) =
      (r.factorial : ℂ) * (s.factorial : ℂ) / ((r + s - m).factorial : ℂ) * (m.choose r : ℂ) := by
  have hfac_ne : ((r + s - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub_fac_ne : ((m - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (s.choose (m - r) : ℂ) * ((m - r).factorial : ℂ) * ((r + s - m).factorial : ℂ) =
      (s.factorial : ℂ) := by
    rw [show r + s - m = s - (m - r) by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m - r ≤ s)
  have h2 : (m.choose r : ℂ) * (r.factorial : ℂ) * ((m - r).factorial : ℂ) = (m.factorial : ℂ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
  rw [div_mul_eq_mul_div, eq_div_iff hfac_ne]
  apply mul_right_cancel₀ hsub_fac_ne
  linear_combination (m.factorial : ℂ) * h1 - (s.factorial : ℂ) * h2

private lemma oddBetaPoly_deriv_even_zero (a b k : ℕ) (hk : k ≤ a + b + 1) :
    (Polynomial.derivative^[2 * k]
      (Polynomial.X ^ (2 * a + 1) * (1 - Polynomial.X) ^ (2 * b + 1) : Polynomial ℂ)).eval 0 =
      -(((2 * a + 1).factorial : ℂ) * ((2 * b + 1).factorial : ℂ) /
        ((2 * (a + b + 1 - k)).factorial : ℂ) * ((2 * k).choose (2 * a + 1) : ℂ)) := by
  rw [eval_zero_iterate_derivative_betaPoly]
  split_ifs with hle
  · have hod : (-1 : ℂ) ^ (2 * k - (2 * a + 1)) = -1 :=
      (show Odd (2 * k - (2 * a + 1)) from ⟨k - a - 1, by omega⟩).neg_one_pow
    have hid := nat_choose_factorial_beta_id hle (s := 2 * b + 1) (by omega)
    rw [hod, mul_assoc, hid,
      show 2 * a + 1 + (2 * b + 1) - 2 * k = 2 * (a + b + 1 - k) by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k < 2 * a + 1), Nat.cast_zero, mul_zero, neg_zero]

private lemma oddBetaPoly_deriv_even_one (a b k : ℕ) (hk : k ≤ a + b + 1) :
    (Polynomial.derivative^[2 * k]
      (Polynomial.X ^ (2 * a + 1) * (1 - Polynomial.X) ^ (2 * b + 1) : Polynomial ℂ)).eval 1 =
      -(((2 * a + 1).factorial : ℂ) * ((2 * b + 1).factorial : ℂ) /
        ((2 * (a + b + 1 - k)).factorial : ℂ) * ((2 * k).choose (2 * b + 1) : ℂ)) := by
  let Q : Polynomial ℂ := Polynomial.X ^ (2 * b + 1) * (1 - Polynomial.X) ^ (2 * a + 1)
  have hcomp : (Polynomial.X ^ (2 * a + 1) * (1 - Polynomial.X) ^ (2 * b + 1) : Polynomial ℂ) =
      Q.comp (1 - Polynomial.X) := by
    dsimp only [Q]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sub_comp,
      Polynomial.one_comp]
    ring
  rw [hcomp, Polynomial.iterate_derivative_comp_one_sub_X, (even_two_mul k).neg_one_pow, one_mul,
    Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self]
  dsimp only [Q]
  rw [oddBetaPoly_deriv_even_zero b a k (by omega), show b + a + 1 - k = a + b + 1 - k by omega]
  ring

/-- Interval integrability on $[0, 1]$ of
$x \mapsto x^{2a + 1} (1 - x)^{2b + 1} \cot(\pi x / 2)$. -/
theorem intervalIntegrable_unit_cot_odd (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 1) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2))
      MeasureTheory.volume 0 1 := by
  have hcomp := ((intervalIntegrable_pow_mul_sub_mul_cot_odd a b).comp_mul_left
    (c := Real.pi / 2) eNorm_ne_top eNorm_ne_top).const_mul ((2 / Real.pi) ^ (2 * a + 1))
  rw [zero_div, div_self (by positivity : (Real.pi / 2 : ℝ) ≠ 0)] at hcomp
  refine hcomp.congr fun x _ ↦ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxp : (2 / Real.pi) ^ (2 * a + 1) * (Real.pi / 2 * x) ^ (2 * a + 1) = x ^ (2 * a + 1) := by
    rw [mul_pow, ← mul_assoc, ← mul_pow,
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [hpi], one_pow, one_mul]
  have h1 : 2 / Real.pi * (Real.pi / 2 * x) = x := by field_simp [hpi]
  rw [← mul_assoc, ← mul_assoc, hxp, h1, show Real.pi / 2 * x = Real.pi * x / 2 by ring]

/-- Evaluation of $\int_0^1 x^{2a + 1} (1 - x)^{2b + 1} \cot(\pi x / 2)\,dx$ in terms of
`hoffmanTRHS`. -/
theorem integral_unit_cot_eq_hoffmanTRHS (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * a + 1) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) =
      ((2 * a + 1).factorial : ℝ) * ((2 * b + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * a + 2 * b + 3) /
        Real.pi ^ (2 * a + 2 * b + 3) * hoffmanTRHS a b := by
  let P : Polynomial ℂ := Polynomial.X ^ (2 * a + 1) * (1 - Polynomial.X) ^ (2 * b + 1)
  have hP0 : P.eval 0 = 0 := by simp [P, zero_pow (by omega : 2 * a + 1 ≠ 0)]
  have hP1 : P.eval 1 = 0 := by simp [P, zero_pow (by omega : 2 * b + 1 ≠ 0)]
  have h1sub : (1 - Polynomial.X : Polynomial ℂ) = -(Polynomial.X - Polynomial.C 1) := by
    rw [Polynomial.C_1]; ring
  have h1sub_ne : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
    rw [h1sub]; exact neg_ne_zero.mpr (Polynomial.monic_X_sub_C (1 : ℂ)).ne_zero
  have hdeg : P.natDegree = 2 * a + 2 * b + 2 := by
    dsimp only [P]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h1sub_ne),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, h1sub, Polynomial.natDegree_neg,
      Polynomial.natDegree_X_sub_C]
    omega
  have horr := integral_eval_mul_cot_pi_div_two hP0
  rw [hP1, hdeg, show (2 * a + 2 * b + 2) / 2 = a + b + 1 by omega] at horr
  have hlhs : (∫ x in (0 : ℝ)..1, P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ)) =
      ((∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 1) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [P]
  rw [hlhs, mul_zero, zero_mul, zero_div, zero_add, ← mul_add, ← Finset.sum_add_distrib] at horr
  have hrhs : 2 * (∑ k ∈ Finset.Icc 1 (a + b + 1),
        ((-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] P).eval 1 *
            (1 - 1 / (2 : ℂ) ^ (2 * k)) * riemannZeta (2 * k + 1 : ℕ) /
              (Real.pi : ℂ) ^ (2 * k + 1) +
          (-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] P).eval 0 *
            riemannZeta (2 * k + 1 : ℕ) / (Real.pi : ℂ) ^ (2 * k + 1))) =
      ((((2 * a + 1).factorial : ℝ) * ((2 * b + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * a + 2 * b + 3) /
          Real.pi ^ (2 * a + 2 * b + 3) * hoffmanTRHS a b : ℝ) : ℂ) := by
    rw [hoffmanTRHS_def, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkub⟩ := Finset.mem_Icc.mp hk
    dsimp only [P]
    rw [oddBetaPoly_deriv_even_one a b k hkub, oddBetaPoly_deriv_even_zero a b k hkub,
      hoffmanEvenT_eq_pi_pow_div_factorial, hoffmanTCoeff_def]
    have hmzvC : ((mzv [2 * k + 1] : ℝ) : ℂ) = riemannZeta (2 * k + 1 : ℕ) :=
      mzv_singleton_eq_riemannZeta (by omega)
    push_cast [hmzvC]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfacC : ((2 * (a + b + 1 - k)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2rem : (2 : ℂ) ^ (2 * (a + b + 1 - k)) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [show (Real.pi : ℂ) ^ (2 * a + 2 * b + 3) =
        (Real.pi : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * (a + b + 1 - k)) by
          rw [← pow_add, show 2 * k + 1 + 2 * (a + b + 1 - k) = 2 * a + 2 * b + 3 by omega],
      show (2 : ℂ) ^ (2 * a + 2 * b + 3) =
        2 * ((2 : ℂ) ^ (2 * k) * (2 : ℂ) ^ (2 * (a + b + 1 - k))) by
          rw [← pow_add, ← pow_succ',
            show 2 * k + 2 * (a + b + 1 - k) + 1 = 2 * a + 2 * b + 3 by omega],
      pow_succ (-1 : ℂ) k]
    field_simp [hpiC, hfacC, h2k, h2rem]
    ring
  rw [hrhs] at horr
  exact Complex.ofReal_injective horr

/-- Interval integrability on $[0, \pi / 2]$ of
$x \mapsto x^{2a + 1} (1 - \frac{2x}{\pi})^{2b + 1} \cot x$. -/
theorem intervalIntegrable_pow_mul_sub_div_mul_cot_odd (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 1) * (1 - 2 * x / Real.pi) ^ (2 * b + 1) * Real.cot x)
      MeasureTheory.volume 0 (Real.pi / 2) :=
  (intervalIntegrable_pow_mul_sub_mul_cot_odd a b).congr fun _ _ ↦ by ring

/-- Closed-form evaluation of
$\int_0^{\pi / 2} x^{2a + 1} (1 - \frac{2x}{\pi})^{2b + 1} \cot x\,dx$ in terms of
`hoffmanTRHS`. -/
theorem integral_cot_eq_hoffmanTRHS (a b : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2),
        x ^ (2 * a + 1) * (1 - 2 * x / Real.pi) ^ (2 * b + 1) * Real.cot x =
      (2 : ℝ) ^ (2 * b + 1) * ((2 * a + 1).factorial : ℝ) * ((2 * b + 1).factorial : ℝ) /
        Real.pi ^ (2 * b + 1) * hoffmanTRHS a b := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ u ^ (2 * a + 1) * (1 - 2 * u / Real.pi) ^ (2 * b + 1) * Real.cot u)
    (by positivity : (Real.pi / 2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul, inv_div] at hcomp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hscale : (∫ x in (0 : ℝ)..1, (Real.pi / 2 * x) ^ (2 * a + 1) *
      (1 - 2 * (Real.pi / 2 * x) / Real.pi) ^ (2 * b + 1) * Real.cot (Real.pi / 2 * x)) =
      (Real.pi / 2) ^ (2 * a + 1) * ∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 1) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show 2 * (Real.pi / 2 * x) / Real.pi = x by field_simp [hpi], mul_pow,
      show Real.pi / 2 * x = Real.pi * x / 2 by ring]
    ring
  rw [hscale] at hcomp
  have heq : (∫ u in (0 : ℝ)..(Real.pi / 2),
      u ^ (2 * a + 1) * (1 - 2 * u / Real.pi) ^ (2 * b + 1) * Real.cot u) =
      (Real.pi / 2) ^ (2 * a + 2) * ∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 1) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) := by
    rw [show 2 * a + 2 = (2 * a + 1) + 1 by omega, pow_succ', mul_assoc, hcomp]
    field_simp [hpi]
  rw [heq, integral_unit_cot_eq_hoffmanTRHS, div_pow,
    show 2 * a + 2 * b + 3 = (2 * a + 2) + (2 * b + 1) by omega,
    pow_add Real.pi (2 * a + 2) (2 * b + 1), pow_add (2 : ℝ) (2 * a + 2) (2 * b + 1)]
  have h2a : (2 : ℝ) ^ (2 * a + 2) ≠ 0 := by positivity
  have hpi1 : Real.pi ^ (2 * a + 2) ≠ 0 := pow_ne_zero _ hpi
  have hpi2 : Real.pi ^ (2 * b + 1) ≠ 0 := pow_ne_zero _ hpi
  field_simp [h2a, hpi1, hpi2]

/-- Odd variant of Zagier's formula in compact form: $T(a, b) = \hat{T}(a, b)$ for all
$a, b \in \mathbb{N}$. -/
theorem hoffmanT_eq_hoffmanTRHS (a b : ℕ) : hoffmanT a b = hoffmanTRHS a b := by
  rw [hoffmanT_eq_integral_cot, integral_cot_eq_hoffmanTRHS]
  have h2 : (2 : ℝ) ^ (2 * b + 1) ≠ 0 := by positivity
  have hpi : Real.pi ^ (2 * b + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac1 : ((2 * a + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((2 * b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h2, hpi, hfac1, hfac2]

/-- Murakami's odd-variant Zagier-type formula for Hoffman multiple $t$-values
$t(\{2\}^a, 3, \{2\}^b)$. -/
theorem murakami_hoffman_t_formula (a b : ℕ) :
    multipleTValue (List.replicate a 2 ++ 3 :: List.replicate b 2) =
      ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ (k + 1) *
          (((2 * k).choose (2 * a + 1) : ℝ) +
            ((2 * k).choose (2 * b + 1) : ℝ) * (1 - 1 / (2 : ℝ) ^ (2 * k))) *
          (1 / (2 : ℝ) ^ (2 * k)) *
          multipleTValue (List.replicate (a + b + 1 - k) 2) *
          mzv [2 * k + 1] := by
  rw [← hoffmanT_def, hoffmanT_eq_hoffmanTRHS, hoffmanTRHS_def]
  simp_rw [hoffmanTCoeff_def, hoffmanEvenT_def]

/-- Real `riemannZeta` and $\pi$-power form of the odd-variant Zagier-type formula for all
$a, b \in \mathbb{N}$. -/
theorem murakami_hoffman_t_formula_riemannZeta_re (a b : ℕ) :
    multipleTValue (List.replicate a 2 ++ 3 :: List.replicate b 2) =
      ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ (k + 1) *
          (((2 * k).choose (2 * a + 1) : ℝ) +
            ((2 * k).choose (2 * b + 1) : ℝ) * (1 - 1 / (2 : ℝ) ^ (2 * k))) *
          (1 / (2 : ℝ) ^ (2 * k)) *
          (Real.pi ^ (2 * (a + b + 1 - k)) /
            ((2 : ℝ) ^ (2 * (a + b + 1 - k)) * ((2 * (a + b + 1 - k)).factorial : ℝ))) *
          (riemannZeta (2 * k + 1 : ℕ)).re := by
  rw [← hoffmanT_def, hoffmanT_eq_hoffmanTRHS, hoffmanTRHS_eq_sum_riemannZeta_re]
  simp_rw [hoffmanTCoeff_def]

/-- Complex `riemannZeta` form of the odd-variant Zagier-type formula for all
$a, b \in \mathbb{N}$. -/
theorem murakami_hoffman_t_formula_riemannZeta (a b : ℕ) :
    (multipleTValue (List.replicate a 2 ++ 3 :: List.replicate b 2) : ℂ) =
      ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℂ) ^ (k + 1) *
          (((2 * k).choose (2 * a + 1) : ℂ) +
            ((2 * k).choose (2 * b + 1) : ℂ) * (1 - 1 / (2 : ℂ) ^ (2 * k))) *
          (1 / (2 : ℂ) ^ (2 * k)) *
          ((Real.pi : ℂ) ^ (2 * (a + b + 1 - k)) /
            ((2 : ℂ) ^ (2 * (a + b + 1 - k)) * ((2 * (a + b + 1 - k)).factorial : ℂ))) *
          riemannZeta (2 * k + 1 : ℕ) := by
  rw [murakami_hoffman_t_formula, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmzvC : ((mzv [2 * k + 1] : ℝ) : ℂ) = riemannZeta (2 * k + 1 : ℕ) :=
    mzv_singleton_eq_riemannZeta (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [multipleTValue_replicate_two]; push_cast [hmzvC]; rfl

end OddVariantTheorem

/-! ### 4. Murakami's Rescaled $K(a, b)$ Formula and Generating Functions -/

section MurakamiFormulaAndGenFun

/-- Murakami's weight-rescaled multiple $t$-value $\tilde{t}(k) := 2^{|k|} t(k)$. -/
noncomputable def murakamiTildeT (k : List ℕ) : ℝ := (2 : ℝ) ^ k.sum * multipleTValue k

/-- Explicit definition of `murakamiTildeT`. -/
theorem murakamiTildeT_def (k : List ℕ) :
    murakamiTildeT k = (2 : ℝ) ^ k.sum * multipleTValue k := by rfl

/-- On the empty index list, `murakamiTildeT []` equals $1$. -/
@[simp, grind =]
theorem murakamiTildeT_nil : murakamiTildeT [] = 1 := by
  rw [murakamiTildeT_def, List.sum_nil, pow_zero, multipleTValue_nil, mul_one]

/-- Murakami's pure-twos rescaled value $K(n) := \tilde{t}(\{2\}^n)$. -/
noncomputable def murakamiEvenK (n : ℕ) : ℝ := murakamiTildeT (List.replicate n 2)

/-- Explicit definition of `murakamiEvenK`. -/
theorem murakamiEvenK_def (n : ℕ) :
    murakamiEvenK n = murakamiTildeT (List.replicate n 2) := by rfl

/-- At depth zero, `murakamiEvenK 0` equals $1$. -/
@[simp, grind =]
theorem murakamiEvenK_zero : murakamiEvenK 0 = 1 := by
  rw [murakamiEvenK_def, List.replicate_zero, murakamiTildeT_nil]

/-- Closed-form evaluation $K(n) = \pi^{2n} / (2n)!$ for all $n \in \mathbb{N}$. -/
theorem murakamiEvenK_eq_pi_pow_div_factorial (n : ℕ) :
    murakamiEvenK n = Real.pi ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  rw [murakamiEvenK_def, murakamiTildeT_def, List.sum_replicate, smul_eq_mul, mul_comm n 2,
    multipleTValue_replicate_two]
  have h2 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  field_simp [h2]

/-- Every pure-twos rescaled value $K(n)$ is strictly positive. -/
theorem murakamiEvenK_pos (n : ℕ) : 0 < murakamiEvenK n := by
  rw [murakamiEvenK_eq_pi_pow_div_factorial]; positivity

/-- Murakami's rescaled Hoffman element $K(a, b) := \tilde{t}(\{2\}^a, 3, \{2\}^b)$. -/
noncomputable def murakamiK (a b : ℕ) : ℝ :=
  murakamiTildeT (List.replicate a 2 ++ 3 :: List.replicate b 2)

/-- Explicit definition of `murakamiK`. -/
theorem murakamiK_def (a b : ℕ) :
    murakamiK a b = murakamiTildeT (List.replicate a 2 ++ 3 :: List.replicate b 2) := by rfl

/-- Weight-rescaling relation $K(a, b) = 2^{2a + 2b + 3} T(a, b)$. -/
theorem murakamiK_eq_two_pow_mul_hoffmanT (a b : ℕ) :
    murakamiK a b = (2 : ℝ) ^ (2 * a + 2 * b + 3) * hoffmanT a b := by
  rw [murakamiK_def, murakamiTildeT_def, hoffmanT_def]
  have hsum : (List.replicate a 2 ++ 3 :: List.replicate b 2).sum = 2 * a + 2 * b + 3 := by
    simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
  rw [hsum]

/-- Every Murakami element $K(a, b)$ is strictly positive. -/
theorem murakamiK_pos (a b : ℕ) : 0 < murakamiK a b := by
  rw [murakamiK_eq_two_pow_mul_hoffmanT]
  exact mul_pos (by positivity) (hoffmanT_pos a b)

/-- Product bound $K(a, b) \le K(a)\,\tilde{t}(3)\,K(b)$ for all $a, b \in \mathbb{N}$. -/
theorem murakamiK_le_mul (a b : ℕ) :
    murakamiK a b ≤ murakamiEvenK a * murakamiTildeT [3] * murakamiEvenK b := by
  rw [murakamiK_eq_two_pow_mul_hoffmanT]
  have hle := mul_le_mul_of_nonneg_left (hoffmanT_le_mul a b)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * a + 2 * b + 3))
  refine hle.trans_eq ?_
  rw [murakamiEvenK_def, murakamiEvenK_def, murakamiTildeT_def, murakamiTildeT_def,
    murakamiTildeT_def, List.sum_replicate, List.sum_replicate, List.sum_singleton, smul_eq_mul,
    smul_eq_mul, mul_comm a 2, mul_comm b 2, ← hoffmanEvenT_def, ← hoffmanEvenT_def,
    show 2 * a + 2 * b + 3 = 2 * a + 3 + 2 * b by omega, pow_add, pow_add]
  ring

/-- The right-hand side $\hat{K}(a, b)$ of Murakami's rescaled formula for $K(a, b)$. -/
noncomputable def murakamiKRHS (a b : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
    (-1 : ℝ) ^ (k - 1) *
      (((2 * k).choose (2 * a + 1) : ℝ) +
        (1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℝ)) *
      murakamiEvenK (a + b + 1 - k) * mzv [2 * k + 1]

/-- Explicit finite-sum definition of `murakamiKRHS`. -/
theorem murakamiKRHS_def (a b : ℕ) :
    murakamiKRHS a b =
      2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ (k - 1) *
          (((2 * k).choose (2 * a + 1) : ℝ) +
            (1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℝ)) *
          murakamiEvenK (a + b + 1 - k) * mzv [2 * k + 1] := by rfl

/-- Compact equality $K(a, b) = \hat{K}(a, b)$ for all $a, b \in \mathbb{N}$. -/
theorem murakamiK_eq_murakamiKRHS (a b : ℕ) : murakamiK a b = murakamiKRHS a b := by
  rw [murakamiK_eq_two_pow_mul_hoffmanT, hoffmanT_eq_hoffmanTRHS, hoffmanTRHS_def,
    murakamiKRHS_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkub⟩ := Finset.mem_Icc.mp hk
  have hsign : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num
  have hK : murakamiEvenK (a + b + 1 - k) =
      (2 : ℝ) ^ (2 * (a + b + 1 - k)) * hoffmanEvenT (a + b + 1 - k) := by
    rw [murakamiEvenK_def, murakamiTildeT_def, hoffmanEvenT_def, List.sum_replicate, smul_eq_mul,
      mul_comm (a + b + 1 - k) 2]
  have h2pow : (2 : ℝ) ^ (2 * a + 2 * b + 3) =
      2 * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (a + b + 1 - k)) := by
    rw [← pow_succ', ← pow_add, show 2 * k + 1 + 2 * (a + b + 1 - k) = 2 * a + 2 * b + 3 by omega]
  have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  rw [hoffmanTCoeff_def, hsign, hK, h2pow]
  field_simp [h2k_ne]

/-- Murakami's explicit rescaled evaluation formula for $K(a, b)$. -/
theorem murakami_K_formula (a b : ℕ) :
    murakamiK a b =
      2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ (k - 1) *
          (((2 * k).choose (2 * a + 1) : ℝ) +
            (1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℝ)) *
          murakamiEvenK (a + b + 1 - k) * mzv [2 * k + 1] := by
  rw [murakamiK_eq_murakamiKRHS, murakamiKRHS_def]

/-- Murakami's bivariate generating function
$G(x, y) := \sum_{a, b \ge 0} (-1)^{a + b} K(a, b) x^{2a + 1} y^{2b + 1}$. -/
noncomputable def murakamiGenFun (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    (-1 : ℝ) ^ (p.1 + p.2) * murakamiK p.1 p.2 * x ^ (2 * p.1 + 1) * y ^ (2 * p.2 + 1)

/-- Explicit bivariate `tsum` definition of `murakamiGenFun`. -/
theorem murakamiGenFun_def (x y : ℝ) :
    murakamiGenFun x y =
      ∑' p : ℕ × ℕ,
        (-1 : ℝ) ^ (p.1 + p.2) * murakamiK p.1 p.2 *
          x ^ (2 * p.1 + 1) * y ^ (2 * p.2 + 1) := by rfl

/-- Vanishing of `murakamiGenFun` on the vertical axis $x = 0$. -/
@[simp, grind =]
theorem murakamiGenFun_zero_left (y : ℝ) : murakamiGenFun 0 y = 0 := by
  rw [murakamiGenFun_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.1 + 1 ≠ 0)]).trans tsum_zero

/-- Vanishing of `murakamiGenFun` on the horizontal axis $y = 0$. -/
@[simp, grind =]
theorem murakamiGenFun_zero_right (x : ℝ) : murakamiGenFun x 0 = 0 := by
  rw [murakamiGenFun_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.2 + 1 ≠ 0)]).trans tsum_zero

/-- Murakami's right-hand generating function
$\hat{G}(x, y) := \sum_{a, b \ge 0} (-1)^{a + b} \hat{K}(a, b) x^{2a + 1} y^{2b + 1}$. -/
noncomputable def murakamiGenFunRHS (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    (-1 : ℝ) ^ (p.1 + p.2) * murakamiKRHS p.1 p.2 * x ^ (2 * p.1 + 1) * y ^ (2 * p.2 + 1)

/-- Explicit bivariate `tsum` definition of `murakamiGenFunRHS`. -/
theorem murakamiGenFunRHS_def (x y : ℝ) :
    murakamiGenFunRHS x y =
      ∑' p : ℕ × ℕ,
        (-1 : ℝ) ^ (p.1 + p.2) * murakamiKRHS p.1 p.2 *
          x ^ (2 * p.1 + 1) * y ^ (2 * p.2 + 1) := by rfl

/-- Vanishing of `murakamiGenFunRHS` on the vertical axis $x = 0$. -/
@[simp, grind =]
theorem murakamiGenFunRHS_zero_left (y : ℝ) : murakamiGenFunRHS 0 y = 0 := by
  rw [murakamiGenFunRHS_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.1 + 1 ≠ 0)]).trans tsum_zero

/-- Vanishing of `murakamiGenFunRHS` on the horizontal axis $y = 0$. -/
@[simp, grind =]
theorem murakamiGenFunRHS_zero_right (x : ℝ) : murakamiGenFunRHS x 0 = 0 := by
  rw [murakamiGenFunRHS_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.2 + 1 ≠ 0)]).trans tsum_zero

private lemma summable_murakamiEvenK_mul_pow (z : ℝ) :
    Summable (fun n : ℕ ↦ murakamiEvenK n * |z| ^ (2 * n)) := by
  refine (Real.hasSum_cosh (Real.pi * |z|)).summable.congr fun n ↦ ?_
  rw [murakamiEvenK_eq_pi_pow_div_factorial, mul_pow, div_mul_eq_mul_div]

/-- Absolute summability of Murakami's generating function $G(x, y)$ for all
$x, y \in \mathbb{R}$. -/
theorem summable_murakamiGenFun (x y : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      (-1 : ℝ) ^ (p.1 + p.2) * murakamiK p.1 p.2 * x ^ (2 * p.1 + 1) * y ^ (2 * p.2 + 1)) := by
  let fx : ℕ → ℝ := fun a ↦ murakamiEvenK a * |x| ^ (2 * a)
  let fy : ℕ → ℝ := fun b ↦ murakamiEvenK b * |y| ^ (2 * b)
  have hfx := summable_murakamiEvenK_mul_pow x
  have hfy := summable_murakamiEvenK_mul_pow y
  have hprod : Summable (fun p : ℕ × ℕ ↦ fx p.1 * fy p.2) := by
    refine (summable_prod_of_nonneg fun p ↦
      mul_nonneg (mul_nonneg (murakamiEvenK_pos p.1).le (by positivity))
        (mul_nonneg (murakamiEvenK_pos p.2).le (by positivity))).mpr
      ⟨fun a ↦ hfy.mul_left (fx a), ?_⟩
    simp_rw [tsum_mul_left]
    exact hfx.mul_right (∑' b, fy b)
  refine Summable.of_norm_bounded (hprod.mul_left (murakamiTildeT [3] * |x| * |y|)) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (murakamiK_pos p.1 p.2), abs_pow, abs_pow]
  calc
    murakamiK p.1 p.2 * |x| ^ (2 * p.1 + 1) * |y| ^ (2 * p.2 + 1)
      ≤ (murakamiEvenK p.1 * murakamiTildeT [3] * murakamiEvenK p.2) *
          |x| ^ (2 * p.1 + 1) * |y| ^ (2 * p.2 + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (murakamiK_le_mul p.1 p.2)
          (by positivity)) (by positivity)
    _ = (murakamiTildeT [3] * |x| * |y|) * (fx p.1 * fy p.2) := by
        dsimp only [fx, fy]
        rw [pow_succ |x| (2 * p.1), pow_succ |y| (2 * p.2)]
        ring

/-- Absolute summability of Murakami's right-hand generating function $\hat{G}(x, y)$ for all
$x, y \in \mathbb{R}$. -/
theorem summable_murakamiGenFunRHS (x y : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      (-1 : ℝ) ^ (p.1 + p.2) * murakamiKRHS p.1 p.2 * x ^ (2 * p.1 + 1) * y ^ (2 * p.2 + 1)) :=
  (summable_murakamiGenFun x y).congr fun _ ↦ by rw [murakamiK_eq_murakamiKRHS]

/-- Equality of Murakami's bivariate generating functions $G(x, y) = \hat{G}(x, y)$ for all
$x, y \in \mathbb{R}$. -/
theorem murakamiGenFun_eq_murakamiGenFunRHS (x y : ℝ) :
    murakamiGenFun x y = murakamiGenFunRHS x y := by
  rw [murakamiGenFun_def, murakamiGenFunRHS_def]
  exact tsum_congr fun _ ↦ by rw [murakamiK_eq_murakamiKRHS]

end MurakamiFormulaAndGenFun

end Papers.arxiv_2201_09262

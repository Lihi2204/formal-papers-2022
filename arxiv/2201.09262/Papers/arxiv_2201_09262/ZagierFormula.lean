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
public import Papers.arxiv_2201_09262.ArccosOddMoments
public import Papers.arxiv_2201_09262.ArcsinSeries
public import Papers.arxiv_2201_09262.CotangentIntegrals

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Zagier's Formula for Hoffman Multiple Zeta Values

Formalization of Section 3 (`\label{Section_Zagier_formula}`,
`main.tex` lines 265–423) and the statement and proof of Zagier's
formula (`\label{Theorem_Zagier}`, lines 172–178) from Li Lai, Cezar Lupu, and Derek Orr,
*Elementary proofs of Zagier's formula for multiple zeta values and its odd variant*
(`arXiv:2201.09262`), proved under standard Lean axioms. All declarations reside inside
`namespace Papers.arxiv_2201_09262`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_09262` under standard Lean axioms:

- **Hoffman family and Zagier's right-hand side**: `hoffmanEvenZeta`, `hoffmanEvenZeta_def`,
  `hoffmanEvenZeta_zero`, `hoffmanEvenZeta_eq_pi_pow_div_factorial`, `hoffmanEvenZeta_pos`,
  `hoffmanZeta`, `hoffmanZeta_def`, `hoffmanZeta_zero_zero`, `summable_hoffmanZeta`,
  `hoffmanZeta_pos`, `summable_hoffmanZeta_decomp`,
  `hoffmanZeta_eq_tsum_evenArcsinHarmonic_mul_evenTailHarmonic`, `hoffmanZeta_le_mul`,
  `hoffmanZetaCoeff`, `hoffmanZetaCoeff_def`, `hoffmanZetaCoeff_zero`, `hoffmanZetaRHS`,
  `hoffmanZetaRHS_def`, `hoffmanZetaRHS_zero_zero`, `hoffmanZetaRHS_eq_sum_riemannZeta_re`.
- **Arcsine–arccosine and cotangent integral representations**: `intervalIntegrable_arcsin_arccos`,
  `hoffmanZeta_eq_integral_arcsin_arccos`, `intervalIntegrable_pow_mul_sub_mul_cot_even`,
  `hoffmanZeta_eq_integral_cot`.
- **Cotangent integral evaluation and Zagier's formula**: `intervalIntegrable_unit_cot_even`,
  `integral_unit_cot_eq_hoffmanZetaRHS`, `intervalIntegrable_pow_mul_sub_div_mul_cot_even`,
  `integral_cot_eq_hoffmanZetaRHS`, `hoffmanZeta_eq_hoffmanZetaRHS`, `zagier_hoffman_formula`,
  `zagier_hoffman_formula_riemannZeta_re`, `zagier_hoffman_formula_riemannZeta`.
- **Bivariate generating functions**: `zagierGenFun`, `zagierGenFun_def`,
  `zagierGenFun_zero_left`, `zagierGenFun_zero_right`, `zagierGenFunRHS`, `zagierGenFunRHS_def`,
  `zagierGenFunRHS_zero_left`, `zagierGenFunRHS_zero_right`, `summable_zagierGenFun`,
  `summable_zagierGenFunRHS`, `zagierGenFun_eq_zagierGenFunRHS`,
  `pi_div_sin_mul_zagierGenFun_eq`, `zagierGenFun_eq_iff_pi_div_sin_mul_eq`.

## Source correspondence

`main.tex` (lines 172–178 and Section 3
`\label{Section_Zagier_formula}`, lines 265–423; line 280 lives in `HypergeometricArcsin.lean`,
equations `(1)`/`(5)` (`\label{Equation_Taylor_arcsin_even_powers}` /
`\label{Equation_Taylor_arcsin_even_powers_a}`) live in `ArcsinSeries.lean`, and
`\label{Lemma_arccos_odd_moments}` lives in `ArccosOddMoments.lean`):
- `\label{Theorem_Zagier}` (lines 172–178, 422): `hoffmanEvenZeta`, `hoffmanZeta`,
  `hoffmanZetaCoeff`, `hoffmanZetaRHS`, `hoffmanZeta_eq_hoffmanZetaRHS`, `zagier_hoffman_formula`,
  `zagier_hoffman_formula_riemannZeta_re`, `zagier_hoffman_formula_riemannZeta`.
- Generating functions $F(x, y)$ and $\hat{F}(x, y)$ (lines 269–272): `zagierGenFun`,
  `zagierGenFunRHS`, `summable_zagierGenFun`, `summable_zagierGenFunRHS`,
  `zagierGenFun_eq_zagierGenFunRHS`, `pi_div_sin_mul_zagierGenFun_eq`,
  `zagierGenFun_eq_iff_pi_div_sin_mul_eq`.
- `\label{Theorem_H(a,b)}` and `\label{Equation_H(a,b)}` (lines 348–385):
  `hoffmanZeta_eq_tsum_evenArcsinHarmonic_mul_evenTailHarmonic`,
  `hoffmanZeta_eq_integral_arcsin_arccos`, `hoffmanZeta_eq_integral_cot`.
- `\label{Theorem_hat_H(a,b)}` / `\label{eq:Habint}` (lines 390–419):
  `integral_unit_cot_eq_hoffmanZetaRHS`, `integral_cot_eq_hoffmanZetaRHS`.

-/

public section

namespace Papers.arxiv_2201_09262

open Filter Finset MeasureTheory MultipleZeta Set

/-! ### 1. Hoffman Family Definitions and Middle-Index Decomposition -/

section HoffmanFamily

/-- The pure-twos Hoffman multiple zeta value $H(n) := \zeta(\{2\}^n)$. -/
noncomputable def hoffmanEvenZeta (n : ℕ) : ℝ := mzv (List.replicate n 2)

/-- Explicit definition of `hoffmanEvenZeta`. -/
theorem hoffmanEvenZeta_def (n : ℕ) : hoffmanEvenZeta n = mzv (List.replicate n 2) := by
  rfl

/-- At depth $n = 0$, `hoffmanEvenZeta 0` equals $1$. -/
@[simp, grind =]
theorem hoffmanEvenZeta_zero : hoffmanEvenZeta 0 = 1 := by
  rw [hoffmanEvenZeta_def, List.replicate_zero, mzv_nil]

/-- Closed-form evaluation $H(n) = \pi^{2n} / (2n + 1)!$ for all $n \in \mathbb{N}$. -/
theorem hoffmanEvenZeta_eq_pi_pow_div_factorial (n : ℕ) :
    hoffmanEvenZeta n = Real.pi ^ (2 * n) / (2 * n + 1).factorial := by
  rw [hoffmanEvenZeta_def, mzv_replicate_two]

/-- Every pure-twos Hoffman value $H(n)$ is strictly positive. -/
theorem hoffmanEvenZeta_pos (n : ℕ) : 0 < hoffmanEvenZeta n := by
  rw [hoffmanEvenZeta_eq_pi_pow_div_factorial]; positivity

/-- Hoffman's weight-$(2a + 2b + 3)$ multiple zeta value $H(a, b) := \zeta(\{2\}^a, 3, \{2\}^b)$. -/
noncomputable def hoffmanZeta (a b : ℕ) : ℝ :=
  mzv (List.replicate a 2 ++ 3 :: List.replicate b 2)

/-- Explicit definition of `hoffmanZeta`. -/
theorem hoffmanZeta_def (a b : ℕ) :
    hoffmanZeta a b = mzv (List.replicate a 2 ++ 3 :: List.replicate b 2) := by
  rfl

/-- Base evaluation $H(0, 0) = \zeta(3)$. -/
@[simp, grind =]
theorem hoffmanZeta_zero_zero : hoffmanZeta 0 0 = mzv [3] := by
  rw [hoffmanZeta_def]; rfl

private lemma hoffmanIndex_two_le (a b : ℕ) :
    ∀ c ∈ List.replicate a 2 ++ 3 :: List.replicate b 2, 2 ≤ c := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rw [List.eq_of_mem_replicate h1]
  · rcases List.mem_cons.mp h2 with rfl | h3 <;> [omega; rw [List.eq_of_mem_replicate h3]]

/-- Unconditional summability of the ascending multiple zeta series defining `hoffmanZeta a b`. -/
theorem summable_hoffmanZeta (a b : ℕ) :
    Summable (fun u : {u : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length → ℕ //
        StrictMono u} ↦
      ∏ i : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length,
        (1 : ℝ) / (((u.1 i : ℝ) + 1) ^ (List.replicate a 2 ++ 3 :: List.replicate b 2)[i])) :=
  (summable_mzv (fun c hc ↦ le_trans (by decide : 1 ≤ 2) (hoffmanIndex_two_le a b c hc))
    (fun h ↦ hoffmanIndex_two_le a b _ (List.getLast_mem h))).congr
      fun _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Every Hoffman multiple zeta value `hoffmanZeta a b` is strictly positive. -/
theorem hoffmanZeta_pos (a b : ℕ) : 0 < hoffmanZeta a b := by
  rw [hoffmanZeta_def]
  exact mzv_pos (fun c hc ↦ le_trans (by decide : 1 ≤ 2) (hoffmanIndex_two_le a b c hc))
    (fun h ↦ hoffmanIndex_two_le a b _ (List.getLast_mem h))

private lemma hoffmanList_length (a b : ℕ) :
    (List.replicate a 2 ++ 3 :: List.replicate b 2).length = (a + 1) + b := by
  rw [List.length_append, List.length_cons, List.length_replicate, List.length_replicate]; omega

private def hoffmanCoreEquiv (a b : ℕ) :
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

private def hoffmanSplitEquiv (a b : ℕ) :
    (Σ n : ℕ, {u : Fin a → Fin n // StrictMono u} × {m : Fin b → ℕ // StrictMono m}) ≃
      {w : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length → ℕ // StrictMono w} :=
  (hoffmanCoreEquiv a b).trans
    { toFun := fun w ↦ ⟨fun i ↦ w.1 (finCongr (hoffmanList_length a b) i), fun _ _ h ↦ w.2 h⟩
      invFun := fun w ↦ ⟨fun i ↦ w.1 ((finCongr (hoffmanList_length a b)).symm i),
        fun _ _ h ↦ w.2 h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma prod_hoffmanSplitEquiv (a b : ℕ)
    (p : Σ n : ℕ, {u : Fin a → Fin n // StrictMono u} × {m : Fin b → ℕ // StrictMono m}) :
    (∏ idx : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length,
        (1 : ℝ) / ((((hoffmanSplitEquiv a b p).1 idx : ℝ) + (1 : ℝ)) ^
          (List.replicate a 2 ++ 3 :: List.replicate b 2)[idx])) =
      (1 / ((p.1 + 1 : ℝ) ^ 3)) *
        (∏ i : Fin a, 1 / (((p.2.1.1 i : ℕ) + 1 : ℝ) ^ 2)) *
        (∏ j : Fin b, 1 / (((p.2.2.1 j : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
  let e1 : Fin (List.replicate a 2 ++ 3 :: List.replicate b 2).length ≃ Fin ((a + 1) + b) :=
    finCongr (hoffmanList_length a b)
  rw [← e1.symm.prod_comp, Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have hleft : (∏ i : Fin a,
      (1 : ℝ) / ((((hoffmanSplitEquiv a b p).1
        (e1.symm (Fin.castAdd b i.castSucc)) : ℝ) + (1 : ℝ)) ^
          (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm
            (Fin.castAdd b i.castSucc)])) =
      ∏ i : Fin a, 1 / (((p.2.1.1 i : ℕ) + 1 : ℝ) ^ 2) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hexp : (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm
        (Fin.castAdd b i.castSucc)] = 2 := by
      change (List.replicate a 2 ++ 3 :: List.replicate b 2)[i.1] = 2
      rw [List.getElem_append_left (by simp [i.2]), List.getElem_replicate]
    rw [hexp]; simp [hoffmanSplitEquiv, hoffmanCoreEquiv, e1]
  have hmid : (1 : ℝ) / ((((hoffmanSplitEquiv a b p).1
      (e1.symm (Fin.castAdd b (Fin.last a))) : ℝ) + (1 : ℝ)) ^
        (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm
          (Fin.castAdd b (Fin.last a))]) =
      1 / ((p.1 + 1 : ℝ) ^ 3) := by
    have hexp : (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm
        (Fin.castAdd b (Fin.last a))] = 3 := by
      change (List.replicate a 2 ++ 3 :: List.replicate b 2)[a] = 3
      rw [List.getElem_append_right (by simp)]; simp
    rw [hexp]; simp [hoffmanSplitEquiv, hoffmanCoreEquiv, e1]
  have hright : (∏ j : Fin b,
      (1 : ℝ) / ((((hoffmanSplitEquiv a b p).1
        (e1.symm (Fin.natAdd (a + 1) j)) : ℝ) + (1 : ℝ)) ^
          (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm
            (Fin.natAdd (a + 1) j)])) =
      ∏ j : Fin b, 1 / (((p.2.2.1 j : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hexp :
        (List.replicate a 2 ++ 3 :: List.replicate b 2)[e1.symm (Fin.natAdd (a + 1) j)] = 2 := by
      change (List.replicate a 2 ++ 3 :: List.replicate b 2)[a + 1 + j.1] = 2
      rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
      have hsub : a + 1 + j.1 - a = j.1 + 1 := by omega
      simp [hsub]
    rw [hexp]
    have hval : (hoffmanSplitEquiv a b p).1 (e1.symm (Fin.natAdd (a + 1) j)) =
        p.2.2.1 j + p.1 + 1 := by
      change (hoffmanCoreEquiv a b p).1 (e1 (e1.symm (Fin.natAdd (a + 1) j))) = _
      rw [e1.apply_symm_apply]; dsimp only [hoffmanCoreEquiv, Equiv.coe_fn_mk]
      rw [Fin.append_right]
    rw [hval]; push_cast; ring
  rw [hleft, hmid, hright]; ring

private lemma hasSum_hoffmanZeta_decomp (a b : ℕ) :
    HasSum (fun n : ℕ ↦
      (1 / ((n + 1 : ℝ) ^ 3)) * evenArcsinHarmonic a (n + 1) *
        evenTailHarmonic b (n + 1)) (hoffmanZeta a b) := by
  have htot_sum : HasSum (fun p : Σ n : ℕ, {u : Fin a → Fin n // StrictMono u} ×
        {m : Fin b → ℕ // StrictMono m} ↦
      (1 / ((p.1 + 1 : ℝ) ^ 3)) * (∏ i : Fin a, 1 / (((p.2.1.1 i : ℕ) + 1 : ℝ) ^ 2)) *
        (∏ j : Fin b, 1 / (((p.2.2.1 j : ℝ) + ((p.1 + 1 : ℕ) : ℝ) + 1) ^ 2)))
      (hoffmanZeta a b) := by
    have hmzv := (summable_mzv
      (fun c hc ↦ le_trans (by decide : 1 ≤ 2) (hoffmanIndex_two_le a b c hc))
      (fun h ↦ hoffmanIndex_two_le a b _ (List.getLast_mem h))).hasSum
    rw [← mzv_eq_tsum, ← hoffmanZeta_def] at hmzv
    refine ((hoffmanSplitEquiv a b).hasSum_iff.mpr hmzv).congr_fun fun p ↦ ?_
    rw [← prod_hoffmanSplitEquiv a b p]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  refine htot_sum.sigma fun n ↦ ?_
  have hrow : ∀ u : {u : Fin a → Fin n // StrictMono u},
      HasSum (fun m : {m : Fin b → ℕ // StrictMono m} ↦
        ((1 / ((n + 1 : ℝ) ^ 3)) * ∏ i : Fin a, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ 2)) *
          ∏ j : Fin b, 1 / (((m.1 j : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ 2))
        (((1 / ((n + 1 : ℝ) ^ 3)) * ∏ i : Fin a, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ 2)) *
          evenTailHarmonic b (n + 1)) :=
    fun u ↦ (hasSum_evenTailHarmonic b (n + 1)).mul_left _
  have hfib : Summable (fun q : {u : Fin a → Fin n // StrictMono u} ×
        {m : Fin b → ℕ // StrictMono m} ↦
      ((1 / ((n + 1 : ℝ) ^ 3)) * ∏ i : Fin a, 1 / (((q.1.1 i : ℕ) + 1 : ℝ) ^ 2)) *
        ∏ j : Fin b, 1 / (((q.2.1 j : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ 2)) :=
    (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun u ↦ (hrow u).summable, (hasSum_fintype _).summable⟩
  have hsum_u := hasSum_fintype (fun u : {u : Fin a → Fin n // StrictMono u} ↦
    ((1 / ((n + 1 : ℝ) ^ 3)) * ∏ i : Fin a, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ 2)) *
      evenTailHarmonic b (n + 1))
  have harc : evenArcsinHarmonic a (n + 1) =
      ∑ u : {u : Fin a → Fin n // StrictMono u},
        ∏ i : Fin a, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ 2) :=
    evenArcsinHarmonic_eq_sum_fin a (n + 1)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← harc] at hsum_u
  exact (HasSum.prod_fiberwise hfib.hasSum hrow).unique hsum_u ▸ hfib.hasSum

/-- Summability of the middle-index series decomposition of `hoffmanZeta a b`. -/
theorem summable_hoffmanZeta_decomp (a b : ℕ) :
    Summable (fun n : ℕ ↦
      (1 / ((n + 1 : ℝ) ^ 3)) * evenArcsinHarmonic a (n + 1) *
        evenTailHarmonic b (n + 1)) :=
  (hasSum_hoffmanZeta_decomp a b).summable

/-- Middle-index decomposition of `hoffmanZeta a b` into truncated and tail even harmonic sums. -/
theorem hoffmanZeta_eq_tsum_evenArcsinHarmonic_mul_evenTailHarmonic (a b : ℕ) :
    hoffmanZeta a b =
      ∑' n : ℕ, (1 / ((n + 1 : ℝ) ^ 3)) * evenArcsinHarmonic a (n + 1) *
        evenTailHarmonic b (n + 1) :=
  (hasSum_hoffmanZeta_decomp a b).tsum_eq.symm

private lemma evenArcsinHarmonic_le_hoffmanEvenZeta (a n : ℕ) :
    evenArcsinHarmonic a n ≤ hoffmanEvenZeta a := by
  rw [evenArcsinHarmonic_eq_sum_fin, hoffmanEvenZeta_def, ← evenTailHarmonic_zero_right,
    evenTailHarmonic_def]
  let emb : {u : Fin a → Fin (n - 1) // StrictMono u} ↪ {m : Fin a → ℕ // StrictMono m} :=
    ⟨fun u ↦ ⟨fun i ↦ (u.1 i : ℕ), fun _ _ hij ↦ u.2 hij⟩,
      fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have hsum_eq : (∑ u : {u : Fin a → Fin (n - 1) // StrictMono u},
        ∏ i : Fin a, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ 2)) =
      ∑ m ∈ Finset.univ.map emb, ∏ i : Fin a, 1 / (((m.1 i : ℝ) + (0 : ℕ) + 1) ^ 2) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.prod_congr rfl fun i _ ↦ by simp [emb]; rfl
  rw [hsum_eq]
  exact (summable_evenTailHarmonic a 0).sum_le_tsum _
    fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Product bound $H(a, b) \le H(a)\,\zeta(3)\,H(b)$ for all $a, b \in \mathbb{N}$. -/
theorem hoffmanZeta_le_mul (a b : ℕ) :
    hoffmanZeta a b ≤ hoffmanEvenZeta a * mzv [3] * hoffmanEvenZeta b := by
  rw [hoffmanZeta_eq_tsum_evenArcsinHarmonic_mul_evenTailHarmonic]
  have hs3 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 3)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))).congr
      fun n ↦ by simp [one_div]
  have hmaj := (hs3.mul_right (hoffmanEvenZeta a)).mul_right (hoffmanEvenZeta b)
  refine ((summable_hoffmanZeta_decomp a b).tsum_le_tsum (fun n ↦ ?_) hmaj).trans_eq ?_
  · have ha_le := evenArcsinHarmonic_le_hoffmanEvenZeta a (n + 1)
    have hb_le : evenTailHarmonic b (n + 1) ≤ hoffmanEvenZeta b :=
      hoffmanEvenZeta_def b ▸ evenTailHarmonic_le_mzv_replicate_two b (n + 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le (by positivity)) hb_le
      (evenTailHarmonic_nonneg b (n + 1))
      (mul_nonneg (by positivity) (hoffmanEvenZeta_pos a).le)
  · rw [tsum_mul_right, tsum_mul_right, ← mzv_singleton]; ring

/-- Zagier's rational binomial coefficient
$c_{a, b}^k := \binom{2k}{2a + 2} - (1 - 2^{-2k}) \binom{2k}{2b + 1}$. -/
noncomputable def hoffmanZetaCoeff (a b k : ℕ) : ℝ :=
  ((2 * k).choose (2 * a + 2) : ℝ) -
    (1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℝ)

/-- Explicit formula for `hoffmanZetaCoeff`. -/
theorem hoffmanZetaCoeff_def (a b k : ℕ) :
    hoffmanZetaCoeff a b k = ((2 * k).choose (2 * a + 2) : ℝ) -
      (1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℝ) := by
  rfl

/-- Vanishing of `hoffmanZetaCoeff` at $k = 0$. -/
@[simp, grind =]
theorem hoffmanZetaCoeff_zero (a b : ℕ) : hoffmanZetaCoeff a b 0 = 0 := by
  simp [hoffmanZetaCoeff_def]

/-- The right-hand side $\hat{H}(a, b)$ of Zagier's formula for $H(a, b)$. -/
noncomputable def hoffmanZetaRHS (a b : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
    (-1 : ℝ) ^ k * hoffmanZetaCoeff a b k * mzv [2 * k + 1] * hoffmanEvenZeta (a + b + 1 - k)

/-- Explicit finite-sum definition of `hoffmanZetaRHS`. -/
theorem hoffmanZetaRHS_def (a b : ℕ) :
    hoffmanZetaRHS a b = 2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
      (-1 : ℝ) ^ k * hoffmanZetaCoeff a b k * mzv [2 * k + 1] *
        hoffmanEvenZeta (a + b + 1 - k) := by
  rfl

/-- Base evaluation $\hat{H}(0, 0) = \zeta(3)$. -/
@[simp, grind =]
theorem hoffmanZetaRHS_zero_zero : hoffmanZetaRHS 0 0 = mzv [3] := by
  rw [hoffmanZetaRHS_def, show (0 + 0 + 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, hoffmanEvenZeta_zero]
  have hc : hoffmanZetaCoeff 0 0 1 = -(1 / 2 : ℝ) := by norm_num [hoffmanZetaCoeff_def]
  rw [hc]; ring

/-- Representation of `hoffmanZetaRHS` via `(riemannZeta (2 * k + 1)).re` and powers of $\pi$. -/
theorem hoffmanZetaRHS_eq_sum_riemannZeta_re (a b : ℕ) :
    hoffmanZetaRHS a b = 2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
      (-1 : ℝ) ^ k * hoffmanZetaCoeff a b k * (riemannZeta (2 * k + 1 : ℕ)).re *
        (Real.pi ^ (2 * (a + b + 1 - k)) / (2 * (a + b + 1 - k) + 1).factorial) := by
  rw [hoffmanZetaRHS_def]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [mzv_singleton_eq_riemannZeta_re (by omega), hoffmanEvenZeta_eq_pi_pow_div_factorial]

end HoffmanFamily

/-! ### 2. Cotangent Integral Representation of $H(a, b)$ -/

section HoffmanIntegral

private noncomputable def arcsinArccosTerm (a b n : ℕ) (x : ℝ) : ℝ :=
  ((4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
      evenArcsinHarmonic a (n + 1)) *
    (x ^ (2 * (n + 1) - 1) * ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial))

private lemma arcsinArccosTerm_nonneg (a b n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ arcsinArccosTerm a b n x := by
  dsimp only [arcsinArccosTerm]
  have hc_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.cast_pos.mpr (Nat.centralBinom_pos (n + 1))
  have harc : 0 ≤ Real.arccos x := Real.arccos_nonneg x
  have hx0 : 0 ≤ x := hx.1.le
  exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity))
    (evenArcsinHarmonic_nonneg a (n + 1))) (by positivity)

private lemma integral_arcsinArccosTerm_Ioc (a b n : ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, arcsinArccosTerm a b n x) =
      (Real.pi / 2) * ((1 / ((n + 1 : ℝ) ^ 3)) * evenArcsinHarmonic a (n + 1) *
        evenTailHarmonic b (n + 1)) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]; dsimp only [arcsinArccosTerm]
  rw [intervalIntegral.integral_const_mul,
    integral_pow_two_mul_sub_one_mul_two_arccos_odd (Nat.succ_pos n) b]
  have hc_ne : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (n + 1)).ne'
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  push_cast; field_simp [hc_ne, hn_ne, h4_ne]

/-- Interval integrability on $[0, 1]$ of
$x \mapsto \frac{(2 \arcsin x)^{2a + 2}}{(2a + 2)!\,x} \frac{(2 \arccos x)^{2b + 1}}{(2b + 1)!}$. -/
theorem intervalIntegrable_arcsin_arccos (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ ((2 * Real.arcsin x) ^ (2 * a + 2) / ((2 * a + 2).factorial * x)) *
        ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial))
      MeasureTheory.volume 0 1 := by
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ,
    (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
      evenArcsinHarmonic a (n + 1) * x ^ (2 * n + 1)
  have hS_cont : ContinuousOn S (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (fun _ ↦ by fun_prop) (summable_evenArcsinHarmonic_coeff a)
      fun n x hx ↦ ?_
    have hxpow : |x ^ (2 * n + 1)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    have hc_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.cast_pos.mpr (Nat.centralBinom_pos (n + 1))
    have hc_nn : 0 ≤ (4 : ℝ) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
          evenArcsinHarmonic a (n + 1) :=
      mul_nonneg (div_nonneg (by positivity) (by positivity))
        (evenArcsinHarmonic_nonneg a (n + 1))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
    exact mul_le_of_le_one_right hc_nn hxpow
  have hsub : Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hint_ext : IntervalIntegrable
      (fun x : ℝ ↦ S x * ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial))
      MeasureTheory.volume 0 1 := ((hS_cont.mono hsub).mul (by fun_prop)).intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_ext ⊢
  refine hint_ext.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  dsimp only [S]; congr 1
  rw [two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul_of_mem_Ioc a hx]
  exact tsum_congr fun n ↦ by ring

/-- Integral representation of $H(a, b)$ on $[0, 1]$ via powers of $\arcsin x$ and $\arccos x$. -/
theorem hoffmanZeta_eq_integral_arcsin_arccos (a b : ℕ) :
    (∫ x in (0 : ℝ)..1,
        ((2 * Real.arcsin x) ^ (2 * a + 2) / ((2 * a + 2).factorial * x)) *
          ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial)) =
      (Real.pi / 2) * hoffmanZeta a b := by
  have hint_term : ∀ n : ℕ,
      Integrable (arcsinArccosTerm a b n) (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_pow_two_mul_sub_one_mul_two_arccos_odd (n + 1) b).const_mul _)
  have hsum_norm : Summable (fun n : ℕ ↦
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖arcsinArccosTerm a b n x‖) := by
    refine ((summable_hoffmanZeta_decomp a b).mul_left (Real.pi / 2)).congr fun n ↦ ?_
    rw [← integral_arcsinArccosTerm_Ioc a b n]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      (Real.norm_of_nonneg (arcsinArccosTerm_nonneg a b n hx)).symm
  have htsum_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ((2 * Real.arcsin x) ^ (2 * a + 2) / ((2 * a + 2).factorial * x)) *
          ((2 * Real.arccos x) ^ (2 * b + 1) / (2 * b + 1).factorial) =
        ∑' n : ℕ, arcsinArccosTerm a b n x := fun x hx ↦ by
    rw [two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul_of_mem_Ioc a hx, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    dsimp only [arcsinArccosTerm]; rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc htsum_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hint_term hsum_norm]
  simp_rw [integral_arcsinArccosTerm_Ioc, tsum_mul_left,
    ← hoffmanZeta_eq_tsum_evenArcsinHarmonic_mul_evenTailHarmonic]

/-- Interval integrability on $[0, \pi / 2]$ of
$x \mapsto x^{2a + 2} (1 - \frac{2}{\pi} x)^{2b + 1} \cot x$. -/
theorem intervalIntegrable_pow_mul_sub_mul_cot_even (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 2) * (1 - 2 / Real.pi * x) ^ (2 * b + 1) * Real.cot x)
      MeasureTheory.volume 0 (Real.pi / 2) := by
  have hcot := intervalIntegrable_pow_mul_cot (p := 2 * a + 2) (by omega)
    (z := (1 / 2 : ℝ)) (by norm_num)
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring] at hcot
  exact (hcot.continuousOn_mul (by fun_prop : ContinuousOn
    (fun x : ℝ ↦ (1 - 2 / Real.pi * x) ^ (2 * b + 1)) _)).congr fun _ _ ↦ by ring

/-- Cotangent integral representation of `hoffmanZeta` on $[0, \pi / 2]$. -/
theorem hoffmanZeta_eq_integral_cot (a b : ℕ) :
    hoffmanZeta a b =
      Real.pi ^ (2 * b) * (2 : ℝ) ^ (2 * a + 3) /
        (((2 * a + 2).factorial : ℝ) * (2 * b + 1).factorial) *
          ∫ x in (0 : ℝ)..(Real.pi / 2),
            x ^ (2 * a + 2) * (1 - 2 / Real.pi * x) ^ (2 * b + 1) * Real.cot x := by
  let g : ℝ → ℝ := fun u ↦
    ((2 * Real.arcsin u) ^ (2 * a + 2) / ((2 * a + 2).factorial * u)) *
      ((2 * Real.arccos u) ^ (2 * b + 1) / (2 * b + 1).factorial)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos) (g := g)
    Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t) fun t ht ↦ by
      rw [min_eq_left (by positivity), max_eq_right (by positivity)] at ht
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  rw [Real.sin_zero, Real.sin_pi_div_two] at hsub
  have hg_int : ∫ u in (0 : ℝ)..1, g u = (Real.pi / 2) * hoffmanZeta a b :=
    hoffmanZeta_eq_integral_arcsin_arccos a b
  rw [← hsub] at hg_int
  let C : ℝ := ((2 : ℝ) ^ (2 * a + 2) * Real.pi ^ (2 * b + 1)) /
    (((2 * a + 2).factorial : ℝ) * (2 * b + 1).factorial)
  have hfac1 : ((2 * a + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((2 * b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcongr : (∫ t in (0 : ℝ)..(Real.pi / 2), (g ∘ Real.sin) t * Real.cos t) =
      C * ∫ x in (0 : ℝ)..(Real.pi / 2),
        x ^ (2 * a + 2) * (1 - 2 / Real.pi * x) ^ (2 * b + 1) * Real.cot x := by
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
    have h2arccos : 2 * (Real.pi / 2 - x) = Real.pi * (1 - 2 / Real.pi * x) := by
      field_simp [Real.pi_ne_zero]
    rw [harcsin, harccos, h2arccos, Real.cot_eq_cos_div_sin, mul_pow, mul_pow]
    field_simp [hsin_ne, hfac1, hfac2]
  rw [hcongr] at hg_int; dsimp only [C] at hg_int
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [pow_succ Real.pi (2 * b)] at hg_int
  rw [show 2 * a + 3 = (2 * a + 2) + 1 by omega, pow_succ (2 : ℝ) (2 * a + 2)]
  field_simp [hpi, hfac1, hfac2] at hg_int ⊢; linarith

end HoffmanIntegral

/-! ### 3. Evaluation of the Cotangent Integral, Zagier's Formula, and Generating Functions -/

section ZagierTheoremAndGeneratingFunctions

private lemma coeff_one_sub_X_pow (s : ℕ) :
    ∀ j : ℕ, ((1 - Polynomial.X : Polynomial ℂ) ^ s).coeff j = (-1 : ℂ) ^ j * (s.choose j : ℂ) := by
  induction s with
  | zero => intro j; cases j <;> simp [Polynomial.coeff_one]
  | succ s ih =>
    intro j
    have hstep : (1 - Polynomial.X : Polynomial ℂ) ^ (s + 1) =
        (1 - Polynomial.X) ^ s - Polynomial.X * (1 - Polynomial.X) ^ s := by rw [pow_succ]; ring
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

private lemma betaPoly_deriv_even_zero (a b k : ℕ) (hk : k ≤ a + b + 1) :
    (Polynomial.derivative^[2 * k]
      (Polynomial.X ^ (2 * a + 2) * (1 - Polynomial.X) ^ (2 * b + 1) : Polynomial ℂ)).eval 0 =
      ((2 * a + 2).factorial : ℂ) * ((2 * b + 1).factorial : ℂ) /
        ((2 * (a + b + 1 - k) + 1).factorial : ℂ) * ((2 * k).choose (2 * a + 2) : ℂ) := by
  rw [eval_zero_iterate_derivative_betaPoly]; split_ifs with hle
  · rw [(show Even (2 * k - (2 * a + 2)) from ⟨k - (a + 1), by omega⟩).neg_one_pow, one_mul,
      nat_choose_factorial_beta_id hle (s := 2 * b + 1) (by omega),
      show 2 * a + 2 + (2 * b + 1) - 2 * k = 2 * (a + b + 1 - k) + 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k < 2 * a + 2), Nat.cast_zero, mul_zero]

private lemma betaPoly_deriv_even_one (a b k : ℕ) (hk : k ≤ a + b + 1) :
    (Polynomial.derivative^[2 * k]
      (Polynomial.X ^ (2 * a + 2) * (1 - Polynomial.X) ^ (2 * b + 1) : Polynomial ℂ)).eval 1 =
      -(((2 * a + 2).factorial : ℂ) * ((2 * b + 1).factorial : ℂ) /
        ((2 * (a + b + 1 - k) + 1).factorial : ℂ) * ((2 * k).choose (2 * b + 1) : ℂ)) := by
  let Q : Polynomial ℂ := Polynomial.X ^ (2 * b + 1) * (1 - Polynomial.X) ^ (2 * a + 2)
  have hcomp : (Polynomial.X ^ (2 * a + 2) * (1 - Polynomial.X) ^ (2 * b + 1) : Polynomial ℂ) =
      Q.comp (1 - Polynomial.X) := by
    dsimp only [Q]; simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]; ring
  rw [hcomp, Polynomial.iterate_derivative_comp_one_sub_X, (even_two_mul k).neg_one_pow, one_mul,
    Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self]; dsimp only [Q]
  rw [eval_zero_iterate_derivative_betaPoly]; split_ifs with hle
  · have hod : (-1 : ℂ) ^ (2 * k - (2 * b + 1)) = -1 :=
      (show Odd (2 * k - (2 * b + 1)) from ⟨k - b - 1, by omega⟩).neg_one_pow
    have hid := nat_choose_factorial_beta_id hle (s := 2 * a + 2) (by omega)
    rw [hod, mul_assoc, hid,
      show 2 * b + 1 + (2 * a + 2) - 2 * k = 2 * (a + b + 1 - k) + 1 by omega]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k < 2 * b + 1), Nat.cast_zero, mul_zero, neg_zero]

/-- Interval integrability on $[0, 1]$ of
$x \mapsto x^{2a + 2} (1 - x)^{2b + 1} \cot(\pi x / 2)$. -/
theorem intervalIntegrable_unit_cot_even (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 2) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2))
      MeasureTheory.volume 0 1 := by
  have hcomp := ((intervalIntegrable_pow_mul_sub_mul_cot_even a b).comp_mul_left
    (c := Real.pi / 2) eNorm_ne_top eNorm_ne_top).const_mul ((2 / Real.pi) ^ (2 * a + 2))
  rw [zero_div, div_self (by positivity : (Real.pi / 2 : ℝ) ≠ 0)] at hcomp
  refine hcomp.congr fun x _ ↦ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxp : (2 / Real.pi) ^ (2 * a + 2) * (Real.pi / 2 * x) ^ (2 * a + 2) = x ^ (2 * a + 2) := by
    rw [mul_pow, ← mul_assoc, ← mul_pow,
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [hpi], one_pow, one_mul]
  have h1 : 2 / Real.pi * (Real.pi / 2 * x) = x := by field_simp [hpi]
  rw [← mul_assoc, ← mul_assoc, hxp, h1, show Real.pi / 2 * x = Real.pi * x / 2 by ring]

/-- Evaluation of $\int_0^1 x^{2a + 2} (1 - x)^{2b + 1} \cot(\pi x / 2)\,dx$ in terms of
`hoffmanZetaRHS`. -/
theorem integral_unit_cot_eq_hoffmanZetaRHS (a b : ℕ) :
    (∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 2) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2)) =
      (((2 * a + 2).factorial : ℝ) * (2 * b + 1).factorial) /
        Real.pi ^ (2 * a + 2 * b + 3) * hoffmanZetaRHS a b := by
  let P : Polynomial ℂ := Polynomial.X ^ (2 * a + 2) * (1 - Polynomial.X) ^ (2 * b + 1)
  have hP0 : P.eval 0 = 0 := by simp [P, zero_pow (by omega : 2 * a + 2 ≠ 0)]
  have hP1 : P.eval 1 = 0 := by simp [P, zero_pow (by omega : 2 * b + 1 ≠ 0)]
  have h1sub : (1 - Polynomial.X : Polynomial ℂ) = -(Polynomial.X - Polynomial.C 1) := by
    rw [Polynomial.C_1]; ring
  have h1sub_ne : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
    rw [h1sub]; exact neg_ne_zero.mpr (Polynomial.monic_X_sub_C (1 : ℂ)).ne_zero
  have hdeg : P.natDegree = 2 * a + 2 * b + 3 := by
    dsimp only [P]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ h1sub_ne),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, h1sub, Polynomial.natDegree_neg,
      Polynomial.natDegree_X_sub_C]; omega
  have horr := integral_eval_mul_cot_pi_div_two hP0
  rw [hP1, hdeg, show (2 * a + 2 * b + 3) / 2 = a + b + 1 by omega] at horr
  have hlhs : (∫ x in (0 : ℝ)..1, P.eval (x : ℂ) * (Real.cot (Real.pi * x / 2) : ℂ)) =
      ((∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 2) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [P]
  rw [hlhs, mul_zero, zero_mul, zero_div, zero_add, ← mul_add, ← Finset.sum_add_distrib] at horr
  have hrhs : 2 * (∑ k ∈ Finset.Icc 1 (a + b + 1),
        ((-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] P).eval 1 *
            (1 - 1 / (2 : ℂ) ^ (2 * k)) * riemannZeta (2 * k + 1 : ℕ) /
              (Real.pi : ℂ) ^ (2 * k + 1) +
          (-1 : ℂ) ^ k * (Polynomial.derivative^[2 * k] P).eval 0 *
            riemannZeta (2 * k + 1 : ℕ) / (Real.pi : ℂ) ^ (2 * k + 1))) =
      ((((2 * a + 2).factorial : ℝ) * (2 * b + 1).factorial /
          Real.pi ^ (2 * a + 2 * b + 3) * hoffmanZetaRHS a b : ℝ) : ℂ) := by
    rw [hoffmanZetaRHS_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkub⟩ := Finset.mem_Icc.mp hk
    dsimp only [P]
    rw [betaPoly_deriv_even_one a b k hkub, betaPoly_deriv_even_zero a b k hkub,
      hoffmanEvenZeta_eq_pi_pow_div_factorial, hoffmanZetaCoeff_def]
    have hmzvC : ((mzv [2 * k + 1] : ℝ) : ℂ) = riemannZeta (2 * k + 1 : ℕ) :=
      mzv_singleton_eq_riemannZeta (by omega)
    push_cast [hmzvC]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfacC : ((2 * (a + b + 1 - k) + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show (Real.pi : ℂ) ^ (2 * a + 2 * b + 3) =
      (Real.pi : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * (a + b + 1 - k)) by
        rw [← pow_add, show 2 * k + 1 + 2 * (a + b + 1 - k) = 2 * a + 2 * b + 3 by omega]]
    field_simp [hpiC, hfacC]; ring
  rw [hrhs] at horr; exact Complex.ofReal_injective horr

/-- Interval integrability on $[0, \pi / 2]$ of
$x \mapsto x^{2a + 2} (1 - \frac{2x}{\pi})^{2b + 1} \cot x$. -/
theorem intervalIntegrable_pow_mul_sub_div_mul_cot_even (a b : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 2) * (1 - 2 * x / Real.pi) ^ (2 * b + 1) * Real.cot x)
      MeasureTheory.volume 0 (Real.pi / 2) :=
  (intervalIntegrable_pow_mul_sub_mul_cot_even a b).congr fun _ _ ↦ by ring

/-- Closed-form evaluation of $\int_0^{\pi / 2} x^{2a + 2} (1 - \frac{2x}{\pi})^{2b + 1} \cot x\,dx$
in terms of `hoffmanZetaRHS`. -/
theorem integral_cot_eq_hoffmanZetaRHS (a b : ℕ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2),
        x ^ (2 * a + 2) * (1 - 2 * x / Real.pi) ^ (2 * b + 1) * Real.cot x) =
      (((2 * a + 2).factorial : ℝ) * (2 * b + 1).factorial) /
        ((2 : ℝ) ^ (2 * a + 3) * Real.pi ^ (2 * b)) * hoffmanZetaRHS a b := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ u ^ (2 * a + 2) * (1 - 2 * u / Real.pi) ^ (2 * b + 1) * Real.cot u)
    (by positivity : (Real.pi / 2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul, inv_div] at hcomp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hscale : (∫ x in (0 : ℝ)..1, (Real.pi / 2 * x) ^ (2 * a + 2) *
      (1 - 2 * (Real.pi / 2 * x) / Real.pi) ^ (2 * b + 1) * Real.cot (Real.pi / 2 * x)) =
      (Real.pi / 2) ^ (2 * a + 2) * ∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 2) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show 2 * (Real.pi / 2 * x) / Real.pi = x by field_simp [hpi], mul_pow,
      show Real.pi / 2 * x = Real.pi * x / 2 by ring]; ring
  rw [hscale] at hcomp
  have heq : (∫ u in (0 : ℝ)..(Real.pi / 2),
      u ^ (2 * a + 2) * (1 - 2 * u / Real.pi) ^ (2 * b + 1) * Real.cot u) =
      (Real.pi / 2) ^ (2 * a + 3) * ∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 2) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) := by
    calc
      (∫ u in (0 : ℝ)..(Real.pi / 2),
          u ^ (2 * a + 2) * (1 - 2 * u / Real.pi) ^ (2 * b + 1) * Real.cot u)
        = (Real.pi / 2) * ((2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2),
            u ^ (2 * a + 2) * (1 - 2 * u / Real.pi) ^ (2 * b + 1) * Real.cot u) := by
            field_simp [hpi]
      _ = (Real.pi / 2) * ((Real.pi / 2) ^ (2 * a + 2) * ∫ x in (0 : ℝ)..1,
            x ^ (2 * a + 2) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2)) := by
            rw [← hcomp]
      _ = (Real.pi / 2) ^ (2 * a + 3) * ∫ x in (0 : ℝ)..1,
            x ^ (2 * a + 2) * (1 - x) ^ (2 * b + 1) * Real.cot (Real.pi * x / 2) := by
            rw [show 2 * a + 3 = (2 * a + 2) + 1 by omega]; ring
  rw [heq, integral_unit_cot_eq_hoffmanZetaRHS, div_pow,
    show 2 * a + 2 * b + 3 = (2 * a + 3) + 2 * b by omega,
    pow_add Real.pi (2 * a + 3) (2 * b)]
  have h2pow : (2 : ℝ) ^ (2 * a + 3) ≠ 0 := by positivity
  have hpi1 : Real.pi ^ (2 * a + 3) ≠ 0 := pow_ne_zero _ hpi
  have hpi2 : Real.pi ^ (2 * b) ≠ 0 := pow_ne_zero _ hpi
  field_simp [h2pow, hpi1, hpi2]

/-- Zagier's formula in compact form: $H(a, b) = \hat{H}(a, b)$ for all $a, b \in \mathbb{N}$. -/
theorem hoffmanZeta_eq_hoffmanZetaRHS (a b : ℕ) :
    hoffmanZeta a b = hoffmanZetaRHS a b := by
  have hcongr : (∫ x in (0 : ℝ)..(Real.pi / 2),
      x ^ (2 * a + 2) * (1 - 2 / Real.pi * x) ^ (2 * b + 1) * Real.cot x) =
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        x ^ (2 * a + 2) * (1 - 2 * x / Real.pi) ^ (2 * b + 1) * Real.cot x :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hoffmanZeta_eq_integral_cot, hcongr, integral_cot_eq_hoffmanZetaRHS]
  have h2 : (2 : ℝ) ^ (2 * a + 3) ≠ 0 := by positivity
  have hpi : Real.pi ^ (2 * b) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac1 : ((2 * a + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((2 * b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h2, hpi, hfac1, hfac2]

/-- Zagier's formula for Hoffman multiple zeta values $\zeta(\{2\}^a, 3, \{2\}^b)$. -/
theorem zagier_hoffman_formula (a b : ℕ) :
    mzv (List.replicate a 2 ++ 3 :: List.replicate b 2) =
      2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ k *
          (((2 * k).choose (2 * a + 2) : ℝ) -
            (1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℝ)) *
          mzv [2 * k + 1] * mzv (List.replicate (a + b + 1 - k) 2) := by
  rw [← hoffmanZeta_def, hoffmanZeta_eq_hoffmanZetaRHS, hoffmanZetaRHS_def]
  simp_rw [hoffmanZetaCoeff_def, hoffmanEvenZeta_def]

/-- Real `riemannZeta` and $\pi$-power form of Zagier's formula for all $a, b \in \mathbb{N}$. -/
theorem zagier_hoffman_formula_riemannZeta_re (a b : ℕ) :
    mzv (List.replicate a 2 ++ 3 :: List.replicate b 2) =
      2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℝ) ^ k *
          (((2 * k).choose (2 * a + 2) : ℝ) -
            (1 - 1 / (2 : ℝ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℝ)) *
          (riemannZeta (2 * k + 1 : ℕ)).re *
          (Real.pi ^ (2 * (a + b + 1 - k)) / (2 * (a + b + 1 - k) + 1).factorial) := by
  rw [← hoffmanZeta_def, hoffmanZeta_eq_hoffmanZetaRHS, hoffmanZetaRHS_eq_sum_riemannZeta_re]
  simp_rw [hoffmanZetaCoeff_def]

/-- Complex `riemannZeta` form of Zagier's formula for all $a, b \in \mathbb{N}$. -/
theorem zagier_hoffman_formula_riemannZeta (a b : ℕ) :
    (mzv (List.replicate a 2 ++ 3 :: List.replicate b 2) : ℂ) =
      2 * ∑ k ∈ Finset.Icc 1 (a + b + 1),
        (-1 : ℂ) ^ k *
          (((2 * k).choose (2 * a + 2) : ℂ) -
            (1 - 1 / (2 : ℂ) ^ (2 * k)) * ((2 * k).choose (2 * b + 1) : ℂ)) *
          riemannZeta (2 * k + 1 : ℕ) *
          ((Real.pi : ℂ) ^ (2 * (a + b + 1 - k)) / (2 * (a + b + 1 - k) + 1).factorial) := by
  rw [zagier_hoffman_formula, Complex.ofReal_mul, Complex.ofReal_sum]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmzvC : ((mzv [2 * k + 1] : ℝ) : ℂ) = riemannZeta (2 * k + 1 : ℕ) :=
    mzv_singleton_eq_riemannZeta (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [mzv_replicate_two]; push_cast [hmzvC]; rfl

/-- Zagier's bivariate generating function
$F(x, y) := \sum_{a, b \ge 0} (-1)^{a + b + 1} H(a, b) x^{2a + 2} y^{2b + 1}$. -/
noncomputable def zagierGenFun (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    (-1 : ℝ) ^ (p.1 + p.2 + 1) * hoffmanZeta p.1 p.2 * x ^ (2 * p.1 + 2) * y ^ (2 * p.2 + 1)

/-- Explicit bivariate `tsum` definition of `zagierGenFun`. -/
theorem zagierGenFun_def (x y : ℝ) :
    zagierGenFun x y = ∑' p : ℕ × ℕ,
      (-1 : ℝ) ^ (p.1 + p.2 + 1) * hoffmanZeta p.1 p.2 *
        x ^ (2 * p.1 + 2) * y ^ (2 * p.2 + 1) := by
  rfl

/-- Vanishing of `zagierGenFun` at $x = 0$. -/
@[simp, grind =]
theorem zagierGenFun_zero_left (y : ℝ) : zagierGenFun 0 y = 0 := by
  rw [zagierGenFun_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.1 + 2 ≠ 0)]).trans tsum_zero

/-- Vanishing of `zagierGenFun` at $y = 0$. -/
@[simp, grind =]
theorem zagierGenFun_zero_right (x : ℝ) : zagierGenFun x 0 = 0 := by
  rw [zagierGenFun_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.2 + 1 ≠ 0)]).trans tsum_zero

/-- Zagier's bivariate generating function
$\hat{F}(x, y) := \sum_{a, b \ge 0} (-1)^{a + b + 1} \hat{H}(a, b) x^{2a + 2} y^{2b + 1}$. -/
noncomputable def zagierGenFunRHS (x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    (-1 : ℝ) ^ (p.1 + p.2 + 1) * hoffmanZetaRHS p.1 p.2 * x ^ (2 * p.1 + 2) * y ^ (2 * p.2 + 1)

/-- Explicit bivariate `tsum` definition of `zagierGenFunRHS`. -/
theorem zagierGenFunRHS_def (x y : ℝ) :
    zagierGenFunRHS x y = ∑' p : ℕ × ℕ,
      (-1 : ℝ) ^ (p.1 + p.2 + 1) * hoffmanZetaRHS p.1 p.2 *
        x ^ (2 * p.1 + 2) * y ^ (2 * p.2 + 1) := by
  rfl

/-- Vanishing of `zagierGenFunRHS` at $x = 0$. -/
@[simp, grind =]
theorem zagierGenFunRHS_zero_left (y : ℝ) : zagierGenFunRHS 0 y = 0 := by
  rw [zagierGenFunRHS_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.1 + 2 ≠ 0)]).trans tsum_zero

/-- Vanishing of `zagierGenFunRHS` at $y = 0$. -/
@[simp, grind =]
theorem zagierGenFunRHS_zero_right (x : ℝ) : zagierGenFunRHS x 0 = 0 := by
  rw [zagierGenFunRHS_def]
  exact (tsum_congr fun p ↦ by simp [zero_pow (by omega : 2 * p.2 + 1 ≠ 0)]).trans tsum_zero

private lemma summable_hoffmanEvenZeta_mul_pow (z : ℝ) :
    Summable (fun n : ℕ ↦ hoffmanEvenZeta n * |z| ^ (2 * n)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hoffmanEvenZeta_pos n).le (by positivity))
    (fun n ↦ ?_) (Real.hasSum_cosh (Real.pi * |z|)).summable
  rw [hoffmanEvenZeta_eq_pi_pow_div_factorial]
  have hle : Real.pi ^ (2 * n) / (2 * n + 1).factorial ≤ Real.pi ^ (2 * n) / (2 * n).factorial :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * n)))
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
    (by rw [mul_pow, div_mul_eq_mul_div])

/-- Absolute summability of Zagier's generating function $F(x, y)$ for all $x, y \in \mathbb{R}$. -/
theorem summable_zagierGenFun (x y : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      (-1 : ℝ) ^ (p.1 + p.2 + 1) * hoffmanZeta p.1 p.2 *
        x ^ (2 * p.1 + 2) * y ^ (2 * p.2 + 1)) := by
  let fx : ℕ → ℝ := fun a ↦ hoffmanEvenZeta a * |x| ^ (2 * a)
  let fy : ℕ → ℝ := fun b ↦ hoffmanEvenZeta b * |y| ^ (2 * b)
  have hfx := summable_hoffmanEvenZeta_mul_pow x
  have hfy := summable_hoffmanEvenZeta_mul_pow y
  have hprod : Summable (fun p : ℕ × ℕ ↦ fx p.1 * fy p.2) := by
    refine (summable_prod_of_nonneg fun p ↦
      mul_nonneg (mul_nonneg (hoffmanEvenZeta_pos p.1).le (by positivity))
        (mul_nonneg (hoffmanEvenZeta_pos p.2).le (by positivity))).mpr
      ⟨fun a ↦ hfy.mul_left (fx a), ?_⟩
    simp_rw [tsum_mul_left]; exact hfx.mul_right (∑' b, fy b)
  refine Summable.of_norm_bounded (hprod.mul_left (mzv [3] * |x| ^ 2 * |y|)) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (hoffmanZeta_pos p.1 p.2), abs_pow, abs_pow]
  calc
    hoffmanZeta p.1 p.2 * |x| ^ (2 * p.1 + 2) * |y| ^ (2 * p.2 + 1)
      ≤ (hoffmanEvenZeta p.1 * mzv [3] * hoffmanEvenZeta p.2) *
          |x| ^ (2 * p.1 + 2) * |y| ^ (2 * p.2 + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hoffmanZeta_le_mul p.1 p.2)
          (by positivity)) (by positivity)
    _ = (mzv [3] * |x| ^ 2 * |y|) * (fx p.1 * fy p.2) := by
        dsimp only [fx, fy]; rw [pow_add |x| (2 * p.1) 2, pow_succ |y| (2 * p.2)]; ring

/-- Absolute summability of $\hat{F}(x, y)$ for all $x, y \in \mathbb{R}$. -/
theorem summable_zagierGenFunRHS (x y : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      (-1 : ℝ) ^ (p.1 + p.2 + 1) * hoffmanZetaRHS p.1 p.2 *
        x ^ (2 * p.1 + 2) * y ^ (2 * p.2 + 1)) :=
  (summable_zagierGenFun x y).congr fun _ ↦ by rw [hoffmanZeta_eq_hoffmanZetaRHS]

/-- Equality of Zagier's generating functions $F(x, y) = \hat{F}(x, y)$ for all
$x, y \in \mathbb{R}$. -/
theorem zagierGenFun_eq_zagierGenFunRHS (x y : ℝ) :
    zagierGenFun x y = zagierGenFunRHS x y := by
  rw [zagierGenFun_def, zagierGenFunRHS_def]
  exact tsum_congr fun _ ↦ by rw [hoffmanZeta_eq_hoffmanZetaRHS]

/-- Zagier's rescaled generating function identity
$\frac{\pi}{\sin(\pi y)} F(x, y) = \frac{\pi}{\sin(\pi y)} \hat{F}(x, y)$. -/
theorem pi_div_sin_mul_zagierGenFun_eq (x y : ℝ) :
    Real.pi / Real.sin (Real.pi * y) * zagierGenFun x y =
      Real.pi / Real.sin (Real.pi * y) * zagierGenFunRHS x y := by
  rw [zagierGenFun_eq_zagierGenFunRHS]

/-- Equivalence between $F(x, y) = \hat{F}(x, y)$ and Zagier's rescaled identity
$\frac{\pi}{\sin(\pi y)} F(x, y) = \frac{\pi}{\sin(\pi y)} \hat{F}(x, y)$ whenever
$\sin(\pi y) \ne 0$. -/
theorem zagierGenFun_eq_iff_pi_div_sin_mul_eq (x : ℝ) {y : ℝ} (hy : Real.sin (Real.pi * y) ≠ 0) :
    zagierGenFun x y = zagierGenFunRHS x y ↔
      Real.pi / Real.sin (Real.pi * y) * zagierGenFun x y =
        Real.pi / Real.sin (Real.pi * y) * zagierGenFunRHS x y :=
  (mul_right_inj' (div_ne_zero Real.pi_ne_zero hy)).symm

end ZagierTheoremAndGeneratingFunctions

end Papers.arxiv_2201_09262

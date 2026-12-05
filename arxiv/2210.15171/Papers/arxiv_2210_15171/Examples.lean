module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, "Computing the extremal
   nonnegative solutions of the M-tensor equation with a nonnegative right side vector",
   arXiv:2210.15171, https://arxiv.org/abs/2210.15171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15171.Existence
public import Papers.arxiv_2210_15171.Ostrowski
public import Papers.arxiv_2210_15171.SplittingConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Counterexample for `arXiv:2210.15171`

Formalization of the worked examples and verified Case-1 counterexample in `arXiv:2210.15171v1`:

1. **Exponentially many nonnegative solutions (`ex1Tensor`, `ex1Rhs`)**: order-`4`, dimension-`2k`
   nonsingular `M`-tensor equation with `2 ^ k` nonnegative solutions and explicit extremal
   solutions.
2. **`Z`-tensor without maximal nonnegative solution (`zTensorNoMax`)**: `Z`-tensor equation on
   `Fin 3` with an unbounded family of nonnegative solutions and a minimal solution `[0, 0, 1]`
   but no maximal nonnegative solution.
3. **`3 × 3` `Z`-matrix level-2 splitting**: explicit splitting `M = P - Q` with `P` a nonsingular
   `M`-matrix and `Q ≥ 0`.
4. **Slow R-linear convergence (`ex3Tensor`, `ex3Rhs`)**: general `m ≥ 3` example and its `m = 4`
   specialization, reducible wrt `{0}`, with Jacobi iteration from `[3, 1]` converging linearly at
   exact asymptotic rate `(m - 2) / (m - 1)`.
5. **Counterexample to linear convergence without `b ≥ 0` (`counterTensor`, `counterRhs`)**:
   nonsingular `M`-tensor equation with `b = ![-1/2, 1/2]` (and `Fin 3` extension
   `b = ![-1/2, 1/2, 0]` having nonempty `zeroSet b`) satisfying all hypotheses of `rateMaxP` and
   conditions (b) and (d), yet failing R-linear convergence.
-/

public section

open Filter Hypermatrix
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2210_15171

/-! ### Section 1: Block-coupled equation with `2 ^ k` nonnegative solutions -/

section ExampleOne

/-- Order-`4`, dimension-`2k` hypermatrix with diagonal `1`, entries `-2` at `(2i, 2i, 2i, 2i + 1)`
for `i : Fin k`, and `0` elsewhere. -/
def ex1Tensor (k : ℕ) : Hypermatrix 4 (Fin (2 * k)) ℝ :=
  fun idx ↦
    if ∀ j l : Fin 4, idx j = idx l then 1
    else if (idx 0).1 % 2 = 0 ∧ idx 1 = idx 0 ∧ idx 2 = idx 0 ∧
        (idx 3).1 = (idx 0).1 + 1 then -2
    else 0

theorem ex1Tensor_def (k : ℕ) :
    ex1Tensor k = fun idx ↦
      if ∀ j l : Fin 4, idx j = idx l then 1
      else if (idx 0).1 % 2 = 0 ∧ idx 1 = idx 0 ∧ idx 2 = idx 0 ∧
          (idx 3).1 = (idx 0).1 + 1 then -2
      else 0 := by rfl

@[simp, grind =]
theorem ex1Tensor_apply (k : ℕ) (idx : Fin 4 → Fin (2 * k)) :
    ex1Tensor k idx =
      if ∀ j l : Fin 4, idx j = idx l then 1
      else if (idx 0).1 % 2 = 0 ∧ idx 1 = idx 0 ∧ idx 2 = idx 0 ∧
          (idx 3).1 = (idx 0).1 + 1 then -2
      else 0 := by rfl

/-- Right-hand side `[0, 1, ..., 0, 1]^T` on `Fin (2 * k)`. -/
def ex1Rhs (k : ℕ) : Fin (2 * k) → ℝ := fun idx ↦ if idx.1 % 2 = 0 then 0 else 1

theorem ex1Rhs_def (k : ℕ) : ex1Rhs k = fun idx ↦ if idx.1 % 2 = 0 then 0 else 1 := by rfl

@[simp, grind =]
theorem ex1Rhs_apply (k : ℕ) (idx : Fin (2 * k)) :
    ex1Rhs k idx = if idx.1 % 2 = 0 then 0 else 1 := by rfl

theorem ex1Tensor_isZTensor (k : ℕ) : (ex1Tensor k).IsZTensor := by
  intro idx hall; rw [ex1Tensor_apply]
  by_cases hd : ∀ j l : Fin 4, idx j = idx l
  · exact absurd hd hall
  · simp only [hd, ↓reduceIte]
    split_ifs <;> norm_num

private lemma contract_ex1Tensor_even {k : ℕ} (x : Fin (2 * k) → ℝ) (i : Fin (2 * k))
    (hi : i.1 % 2 = 0) :
    let j : Fin (2 * k) := ⟨i.1 + 1, by have := i.isLt; omega⟩
    contract (ex1Tensor k) x i = x i ^ 3 - 2 * x i ^ 2 * x j := by
  intro j; rw [contract_apply_succ]
  let t0 : Fin 3 → Fin (2 * k) := fun _ ↦ i; let t1 : Fin 3 → Fin (2 * k) := ![i, i, j]
  have ht_ne : t0 ≠ t1 := fun h ↦ by
    have hv := congrArg Fin.val (congrFun h 2); change i.1 = j.1 at hv; dsimp [j] at hv; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht_ne.symm, Finset.mem_univ t1⟩)]
  have hrest : ∑ t ∈ (Finset.univ.erase t0).erase t1,
      ex1Tensor k (Fin.cons i t) * ∏ l : Fin 3, x (t l) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at ht
    rw [ex1Tensor_apply]; split_ifs with hd ho
    · exact absurd (funext fun l : Fin 3 ↦ hd l.succ 0) ht.2.1
    · exact absurd (by ext l; fin_cases l <;>
        [exact congrArg Fin.val ho.2.1; exact congrArg Fin.val ho.2.2.1; exact ho.2.2.2]) ht.1
    · rw [zero_mul]
  have ht0 : ex1Tensor k (Fin.cons i t0) * ∏ l : Fin 3, x (t0 l) = x i ^ 3 := by
    rw [show Fin.cons i t0 = fun _ ↦ i from by ext l; cases l using Fin.cases <;> rfl,
      ex1Tensor_apply, ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h, one_mul]
    simp [t0, Finset.prod_const]
  have ht1 : ex1Tensor k (Fin.cons i t1) * ∏ l : Fin 3, x (t1 l) = -(2 * x i ^ 2 * x j) := by
    let c : Fin 4 → Fin (2 * k) := Fin.cons i t1
    have hnot : ¬ ∀ a b : Fin 4, c a = c b := fun h ↦ by
      have hv := congrArg Fin.val (h 3 0); change j.1 = i.1 at hv; dsimp [j] at hv; omega
    have hoff : (c 0).1 % 2 = 0 ∧ c 1 = c 0 ∧ c 2 = c 0 ∧ (c 3).1 = (c 0).1 + 1 :=
      ⟨hi, rfl, rfl, rfl⟩
    change ex1Tensor k c * ∏ l : Fin 3, x (t1 l) = -(2 * x i ^ 2 * x j)
    rw [ex1Tensor_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd hoff h, Fin.prod_univ_three]
    change -2 * (x i * x i * x j) = -(2 * x i ^ 2 * x j); ring
  rw [hrest, add_zero, ht0, ht1]; ring

private lemma contract_ex1Tensor_odd {k : ℕ} (x : Fin (2 * k) → ℝ) (i : Fin (2 * k))
    (hi : i.1 % 2 ≠ 0) : contract (ex1Tensor k) x i = x i ^ 3 := by
  rw [contract_apply_succ]; let t0 : Fin 3 → Fin (2 * k) := fun _ ↦ i
  rw [Finset.sum_eq_single t0]
  · rw [show Fin.cons i t0 = fun _ ↦ i from by ext l; cases l using Fin.cases <;> rfl,
      ex1Tensor_apply, ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h, one_mul]
    simp [t0, Finset.prod_const]
  · intro t _ hne; rw [ex1Tensor_apply]; split_ifs with hd ho
    · exact absurd (funext fun l : Fin 3 ↦ hd l.succ 0) hne
    · exact absurd ho.1 hi
    · rw [zero_mul]
  · simp

theorem ex1Tensor_isNonsingularMTensor (k : ℕ) : (ex1Tensor k).IsNonsingularMTensor := by
  refine (isNonsingularMTensor_iff_exists_pos_contract_pos (by decide)
    (ex1Tensor_isZTensor k)).mpr ?_
  let w : Fin (2 * k) → ℝ := fun idx ↦ if idx.1 % 2 = 0 then 3 else 1
  refine ⟨w, fun idx ↦ by dsimp [w]; split_ifs <;> norm_num, fun idx ↦ ?_⟩
  by_cases hi : idx.1 % 2 = 0
  · rw [contract_ex1Tensor_even w idx hi]
    simp only [w, hi, ↓reduceIte, show (idx.1 + 1) % 2 ≠ 0 by omega]; norm_num
  · rw [contract_ex1Tensor_odd w idx hi]; simp only [w, hi, ↓reduceIte]; norm_num

private lemma eq_one_of_cube_eq_one_nonneg {a : ℝ} (ha : 0 ≤ a) (hcube : a ^ 3 = 1) : a = 1 :=
  sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hcube :
    (a - 1) * (a ^ 2 + a + 1) = 0)).resolve_right (by nlinarith [sq_nonneg a]))

private lemma ex1_sol_iff (k : ℕ) (x : Fin (2 * k) → ℝ) :
    (x ∈ nonnegOrthant (Fin (2 * k)) ∧ contract (ex1Tensor k) x = ex1Rhs k) ↔
      (∀ i : Fin k,
        (x ⟨2 * i.1, by have := i.isLt; omega⟩ = 0 ∨
          x ⟨2 * i.1, by have := i.isLt; omega⟩ = 2) ∧
          x ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ = 1) := by
  constructor
  · rintro ⟨hx_nn, hx_sol⟩ i; have hlt := i.isLt
    let e0 : Fin (2 * k) := ⟨2 * i.1, by omega⟩; let e1 : Fin (2 * k) := ⟨2 * i.1 + 1, by omega⟩
    have hrem1 : e1.1 % 2 ≠ 0 := by dsimp [e1]; omega
    have hrem0 : e0.1 % 2 = 0 := by dsimp [e0]; omega
    have hodd := congrFun hx_sol e1
    rw [contract_ex1Tensor_odd x e1 hrem1, ex1Rhs_apply,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hrem1] at hodd
    have hx_odd : x e1 = 1 := eq_one_of_cube_eq_one_nonneg (hx_nn _) hodd
    have hev := congrFun hx_sol e0
    rw [contract_ex1Tensor_even x e0 hrem0, ex1Rhs_apply,
      ite_eq_left_iff.mpr fun h0 ↦ absurd hrem0 h0] at hev
    change x e0 ^ 3 - 2 * x e0 ^ 2 * x e1 = 0 at hev; rw [hx_odd] at hev
    rcases mul_eq_zero.mp (by linarith : x e0 ^ 2 * (x e0 - 2) = 0) with h0 | h2
    · exact ⟨Or.inl (eq_zero_of_pow_eq_zero h0), hx_odd⟩
    · exact ⟨Or.inr (sub_eq_zero.mp h2), hx_odd⟩
  · intro hpair; refine ⟨fun idx ↦ ?_, funext fun idx ↦ ?_⟩
    all_goals have hlt := idx.isLt; have hi := hpair ⟨idx.1 / 2, by omega⟩
    all_goals by_cases hrem : idx.1 % 2 = 0
    · rw [show idx = ⟨2 * (idx.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
      rcases hi.1 with h0 | h2 <;> linarith
    · rw [show idx = ⟨2 * (idx.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega), hi.2]
      norm_num
    · rw [contract_ex1Tensor_even x idx hrem, ex1Rhs_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hrem h,
        congrArg x (Fin.ext (by dsimp; omega) : idx = ⟨2 * (idx.1 / 2), by omega⟩),
        congrArg x (Fin.ext (by dsimp; omega) :
          (⟨idx.1 + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * (idx.1 / 2) + 1, by omega⟩), hi.2]
      rcases hi.1 with ha | ha <;> rw [ha] <;> ring
    · rw [contract_ex1Tensor_odd x idx hrem, ex1Rhs_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrem,
        congrArg x (Fin.ext (by dsimp; omega) : idx = ⟨2 * (idx.1 / 2) + 1, by omega⟩), hi.2]
      norm_num

/-- Block-coupled nonsingular `M`-tensor equation on `Fin (2 * k)` having `2 ^ k` nonnegative
solutions, explicit characterization, and explicit minimal and maximal nonnegative solutions. -/
theorem ex1_nonneg_solutions (k : ℕ) (_hk : 1 ≤ k) :
    (ex1Tensor k).IsZTensor ∧
      (ex1Tensor k).IsNonsingularMTensor ∧
      (∀ x, (x ∈ nonnegOrthant (Fin (2 * k)) ∧ contract (ex1Tensor k) x = ex1Rhs k) ↔
        ∀ i : Fin k,
          (x ⟨2 * i.1, by have := i.isLt; omega⟩ = 0 ∨
            x ⟨2 * i.1, by have := i.isLt; omega⟩ = 2) ∧
            x ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ = 1) ∧
      Nat.card {x | x ∈ nonnegOrthant (Fin (2 * k)) ∧ contract (ex1Tensor k) x = ex1Rhs k} =
        2 ^ k ∧
      IsMinNonnegSol (ex1Tensor k) (ex1Rhs k) (ex1Rhs k) ∧
      IsMaxNonnegSol (ex1Tensor k) (ex1Rhs k)
        (fun idx ↦ if idx.1 % 2 = 0 then 2 else 1) := by
  have hchar := ex1_sol_iff k
  let e : {x | x ∈ nonnegOrthant (Fin (2 * k)) ∧ contract (ex1Tensor k) x = ex1Rhs k} ≃
      (Fin k → Bool) := by
    classical
    refine
      { toFun := fun x i ↦ decide (x.1 ⟨2 * i.1, by have := i.isLt; omega⟩ = 2)
        invFun := fun f ↦
          ⟨fun idx ↦ if idx.1 % 2 = 0 then
              (if f ⟨idx.1 / 2, by have := idx.isLt; omega⟩ then 2 else 0) else 1,
            (hchar _).mpr fun i ↦ by
              have hlt := i.isLt
              simp only [show (2 * i.1) % 2 = 0 by omega, ↓reduceIte,
                show (2 * i.1 + 1) % 2 ≠ 0 by omega,
                show (⟨(2 * i.1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
              exact ⟨by cases f i <;> simp, trivial⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun idx ↦ by
          have hlt := idx.isLt; have hp := (hchar x).mp hx ⟨idx.1 / 2, by omega⟩; dsimp only
          by_cases hrem : idx.1 % 2 = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrem h,
              show idx = ⟨2 * (idx.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
            rcases hp.1 with h0 | h2 <;> [simp [h0]; simp [h2]]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrem,
              show idx = ⟨2 * (idx.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega), hp.2]
        right_inv := fun f ↦ funext fun i ↦ by
          have hlt := i.isLt
          simp only [show (2 * i.1) % 2 = 0 by omega, ↓reduceIte,
            show (⟨(2 * i.1) / 2, by omega⟩ : Fin k) = i from Fin.ext (by dsimp; omega)]
          cases f i <;> simp }
  have hcard : Nat.card {x | x ∈ nonnegOrthant (Fin (2 * k)) ∧
      contract (ex1Tensor k) x = ex1Rhs k} = 2 ^ k := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hmin_mem := (hchar (ex1Rhs k)).mpr fun i ↦ by
    simp [ex1Rhs_apply, show (2 * i.1) % 2 = 0 by omega]
  let xMax : Fin (2 * k) → ℝ := fun idx ↦ if idx.1 % 2 = 0 then 2 else 1
  have hmax_mem := (hchar xMax).mpr fun i ↦ by simp [xMax, show (2 * i.1) % 2 = 0 by omega]
  refine ⟨ex1Tensor_isZTensor k, ex1Tensor_isNonsingularMTensor k, hchar, hcard, ?_, ?_⟩
  · rw [isMinNonnegSol_iff]; refine ⟨hmin_mem.1, hmin_mem.2, fun y hy_nn hy_eq idx ↦ ?_⟩
    have hlt := idx.isLt; have hp := (hchar y).mp ⟨hy_nn, hy_eq⟩ ⟨idx.1 / 2, by omega⟩
    by_cases hrem : idx.1 % 2 = 0
    · rw [ex1Rhs_apply, ite_eq_left_iff.mpr fun h ↦ absurd hrem h]; exact hy_nn idx
    · rw [ex1Rhs_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hrem,
        show idx = ⟨2 * (idx.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega), hp.2]
  · rw [isMaxNonnegSol_iff]; refine ⟨hmax_mem.1, hmax_mem.2, fun y hy_nn hy_eq idx ↦ ?_⟩
    have hlt := idx.isLt; have hp := (hchar y).mp ⟨hy_nn, hy_eq⟩ ⟨idx.1 / 2, by omega⟩
    by_cases hrem : idx.1 % 2 = 0
    · simp only [hrem, ↓reduceIte]
      rw [show idx = ⟨2 * (idx.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
      rcases hp.1 with h0 | h2 <;> linarith
    · simp only [hrem, ↓reduceIte]
      rw [show idx = ⟨2 * (idx.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega), hp.2]

end ExampleOne

/-! ### Section 2: `Z`-tensor without a maximal nonnegative solution -/

section ZTensorNoMax

/-- Order-`4` `Z`-tensor on `Fin 3` (`a_{0000} = 0`, `a_{1111} = a_{2222} = 1`,
`a_{0001} = a_{2000} = -1`, and `0` elsewhere) having no maximal nonnegative solution for
`b = ![0, 0, 1]`. -/
def zTensorNoMax : Hypermatrix 4 (Fin 3) ℝ :=
  fun idx ↦
    if idx = ![1, 1, 1, 1] ∨ idx = ![2, 2, 2, 2] then 1
    else if idx = ![0, 0, 0, 1] ∨ idx = ![2, 0, 0, 0] then -1
    else 0

theorem zTensorNoMax_def :
    zTensorNoMax = fun idx : Fin 4 → Fin 3 ↦
      if idx = ![1, 1, 1, 1] ∨ idx = ![2, 2, 2, 2] then (1 : ℝ)
      else if idx = ![0, 0, 0, 1] ∨ idx = ![2, 0, 0, 0] then -1
      else 0 := by rfl

@[simp, grind =]
theorem zTensorNoMax_apply (idx : Fin 4 → Fin 3) :
    zTensorNoMax idx =
      if idx = ![1, 1, 1, 1] ∨ idx = ![2, 2, 2, 2] then 1
      else if idx = ![0, 0, 0, 1] ∨ idx = ![2, 0, 0, 0] then -1
      else 0 := by rfl

theorem zTensorNoMax_isZTensor : zTensorNoMax.IsZTensor := by
  intro idx hall; rw [zTensorNoMax_apply]; split_ifs with hd
  · rcases hd with rfl | rfl <;>
      exact absurd (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl) hall
  all_goals norm_num

theorem zTensorNoMax_not_isNonsingularMTensor : ¬ zTensorNoMax.IsNonsingularMTensor := by
  intro hM; have hpos := hM.diag_pos (by decide) 0
  have h0 : (fun _ : Fin 4 ↦ (0 : Fin 3)) = ![0, 0, 0, 0] := by ext j; fin_cases j <;> rfl
  rw [h0, zTensorNoMax_apply] at hpos; split_ifs at hpos with h1 h2
  · rcases h1 with h1 | h1 <;> exact absurd (congrFun h1 0) (by decide)
  · rcases h2 with h2 | h2 <;>
      [exact absurd (congrFun h2 3) (by decide); exact absurd (congrFun h2 0) (by decide)]
  · exact lt_irrefl 0 hpos

private lemma fin_cons_eq_vec4_iff {α : Type*} (i : α) (t : Fin 3 → α) (a b c d : α) :
    Fin.cons i t = ![a, b, c, d] ↔ i = a ∧ t = ![b, c, d] :=
  ⟨fun h ↦ ⟨congrFun h 0, by
      ext j; fin_cases j <;> [exact congrFun h 1; exact congrFun h 2; exact congrFun h 3]⟩,
    by rintro ⟨rfl, rfl⟩; ext j; cases j using Fin.cases with
      | zero => rfl
      | succ j => fin_cases j <;> rfl⟩

private lemma contract_zTensorNoMax (x : Fin 3 → ℝ) :
    contract zTensorNoMax x = ![-(x 0 ^ 2 * x 1), x 1 ^ 3, x 2 ^ 3 - x 0 ^ 3] := by
  have hcons (i : Fin 3) (t : Fin 3 → Fin 3) : zTensorNoMax (Fin.cons i t) =
      if (i = 1 ∧ t = ![1, 1, 1]) ∨ (i = 2 ∧ t = ![2, 2, 2]) then 1
      else if (i = 0 ∧ t = ![0, 0, 1]) ∨ (i = 2 ∧ t = ![0, 0, 0]) then -1 else 0 := by
    simp only [zTensorNoMax_apply, fin_cons_eq_vec4_iff]
  ext i; fin_cases i
  · change contract zTensorNoMax x 0 = -(x 0 ^ 2 * x 1)
    rw [contract_apply_succ, Finset.sum_eq_single ![0, 0, 1]]
    · rw [hcons, ite_eq_right_iff.mpr (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)),
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h, Fin.prod_univ_three]
      dsimp; ring
    · intro t _ hne; rw [hcons]; split_ifs with h1 h2
      · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h hne; exact absurd h (by decide)]
      · rw [zero_mul]
    · simp
  · change contract zTensorNoMax x 1 = x 1 ^ 3
    rw [contract_apply_succ, Finset.sum_eq_single ![1, 1, 1]]
    · rw [hcons, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h, one_mul,
        Fin.prod_univ_three]; dsimp; ring
    · intro t _ hne; rw [hcons]; split_ifs with h1 h2
      · rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h hne; exact absurd h (by decide)]
      · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rw [zero_mul]
    · simp
  · change contract zTensorNoMax x 2 = x 2 ^ 3 - x 0 ^ 3; rw [contract_apply_succ]
    let t1 : Fin 3 → Fin 3 := ![2, 2, 2]; let t2 : Fin 3 → Fin 3 := ![0, 0, 0]
    have ht_ne : t1 ≠ t2 := fun h ↦ absurd (congrFun h 0) (by decide)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht_ne.symm, Finset.mem_univ t2⟩)]
    have hrest : ∑ t ∈ (Finset.univ.erase t1).erase t2,
        zTensorNoMax (Fin.cons 2 t) * ∏ l : Fin 3, x (t l) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at ht
      rw [hcons]; split_ifs with h1 h2
      · rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact absurd h (by decide); exact absurd h ht.2.1]
      · rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact absurd h (by decide); exact absurd h ht.1]
      · rw [zero_mul]
    have hA1 : zTensorNoMax (Fin.cons 2 t1) = 1 := by
      rw [hcons, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h]
    have hA2 : zTensorNoMax (Fin.cons 2 t2) = -1 := by
      rw [hcons, ite_eq_right_iff.mpr (by
          rintro (⟨h, _⟩ | ⟨_, h⟩) <;>
            [exact absurd h (by decide); exact absurd (congrFun h 0) (by decide)]),
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h]
    rw [hrest, add_zero, hA1, hA2, one_mul, Fin.prod_univ_three, Fin.prod_univ_three]
    change x 2 * x 2 * x 2 + -1 * (x 0 * x 0 * x 0) = x 2 ^ 3 - x 0 ^ 3; ring

/-- The `Z`-tensor equation `contract zTensorNoMax x = ![0, 0, 1]` admits an unbounded family of
nonnegative solutions `![c, 0, (1 + c ^ 3) ^ (1 / 3)]` (`c ≥ 0`) and minimal nonnegative solution
`![0, 0, 1]`, but no maximal nonnegative solution. -/
theorem zTensorNoMax_eq_has_min_no_max :
    zTensorNoMax.IsZTensor ∧
      ¬ zTensorNoMax.IsNonsingularMTensor ∧
      (∀ c : ℝ, 0 ≤ c →
        ![c, 0, (1 + c ^ 3) ^ ((1 : ℝ) / 3)] ∈ nonnegOrthant (Fin 3) ∧
        contract zTensorNoMax ![c, 0, (1 + c ^ 3) ^ ((1 : ℝ) / 3)] = ![0, 0, 1]) ∧
      IsMinNonnegSol zTensorNoMax ![0, 0, 1] ![0, 0, 1] ∧
      ¬ ∃ x, IsMaxNonnegSol zTensorNoMax ![0, 0, 1] x := by
  have hfam : ∀ c : ℝ, 0 ≤ c →
      ![c, 0, (1 + c ^ 3) ^ ((1 : ℝ) / 3)] ∈ nonnegOrthant (Fin 3) ∧
      contract zTensorNoMax ![c, 0, (1 + c ^ 3) ^ ((1 : ℝ) / 3)] = ![0, 0, 1] := by
    intro c hc; have hc3 : 0 ≤ 1 + c ^ 3 := by positivity
    refine ⟨fun i ↦ by fin_cases i <;> [exact hc; norm_num; exact Real.rpow_nonneg hc3 _], ?_⟩
    have hcube : ((1 + c ^ 3) ^ ((1 : ℝ) / 3)) ^ 3 = 1 + c ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc3]; norm_num
    rw [contract_zTensorNoMax]; ext i
    fin_cases i <;> dsimp
    · ring
    · norm_num
    · rw [hcube]; ring
  have hmin : IsMinNonnegSol zTensorNoMax ![0, 0, 1] ![0, 0, 1] := by
    rw [isMinNonnegSol_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_, fun y hy_nn hy_eq i ↦ ?_⟩
    · rw [contract_zTensorNoMax]; ext j; fin_cases j <;> dsimp <;> norm_num
    · rw [contract_zTensorNoMax] at hy_eq
      have hy1 : y 1 = 0 := eq_zero_of_pow_eq_zero (congrFun hy_eq 1)
      have hy2 : y 2 ^ 3 - y 0 ^ 3 = 1 := congrFun hy_eq 2
      have hy2_ge : 1 ≤ y 2 := by
        by_contra hlt; push Not at hlt
        have hlt3 : y 2 ^ 3 < 1 := by simpa using pow_lt_pow_left₀ hlt (hy_nn 2) (by decide : 3 ≠ 0)
        linarith [pow_nonneg (hy_nn 0) 3]
      fin_cases i <;> [exact hy_nn 0; simp [hy1]; simpa using hy2_ge]
  have hno_max : ¬ ∃ x, IsMaxNonnegSol zTensorNoMax ![0, 0, 1] x := by
    rintro ⟨x, hx⟩; rw [isMaxNonnegSol_iff] at hx
    have hsol := hfam (x 0 + 1) (by linarith [hx.1 0])
    linarith [show x 0 + 1 ≤ x 0 from hx.2.2 _ hsol.1 hsol.2 0]
  exact ⟨zTensorNoMax_isZTensor, zTensorNoMax_not_isNonsingularMTensor, hfam, hmin, hno_max⟩

end ZTensorNoMax

/-! ### Section 3: Explicit `3 × 3` `Z`-matrix level-2 splitting -/

section MatrixSplittingExample

/-- Explicit `3 × 3` `Z`-matrix splitting `M = P - Q` where `M` is a `Z`-matrix, `P` is a
nonsingular `M`-matrix, and `Q` is entrywise nonnegative. -/
theorem zMatrix_levelTwoSplitting_finThree :
    let M : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 0], ![-3, 2, -2], ![0, -3, 4]]
    let P : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 0, 0], ![-1, 3, -1], ![0, -2, 5]]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := ![![3, 0, 0], ![2, 1, 1], ![0, 1, 1]]
    M.IsZMatrix ∧ M = P - Q ∧ P.IsNonsingularMMatrix ∧ Q.IsEntrywiseNonneg := by
  intro M P Q
  have hM_Z : M.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [M] <;> simp_all
  have hP_Z : P.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [P] <;> simp_all
  have hP_diag : ∀ i, 0 ≤ P i i := fun i ↦ by fin_cases i <;> dsimp [P] <;> norm_num
  have hP_H : P.IsHMatrix := by
    rw [Matrix.isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos]
    refine ⟨![1, 1, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    rw [Matrix.comparisonMatrix_eq_self_of_isZMatrix hP_Z hP_diag]
    fin_cases i <;> dsimp [P] <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  exact ⟨hM_Z, by ext i j; rw [Matrix.sub_apply]; fin_cases i <;> fin_cases j <;>
      dsimp [M, P, Q] <;> norm_num,
    (Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hP_Z hP_diag).mp hP_H,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [Q] <;> norm_num⟩

end MatrixSplittingExample

/-! ### Section 4: Slow R-linear convergence for `m ≥ 3` and `m = 4` -/

section SlowConvergenceExamples

/-- Order-`m` (`3 ≤ m`) hypermatrix on `Fin 2` with diagonal `1`, off-diagonal entry `-2` at
`(0, ..., 0, 1)`, and `0` elsewhere. -/
def ex3Tensor (m : ℕ) : Hypermatrix m (Fin 2) ℝ :=
  fun idx ↦
    if (∀ j : Fin m, idx j = 0) ∨ (∀ j : Fin m, idx j = 1) then 1
    else if ∀ j : Fin m, idx j = (if (j : ℕ) = m - 1 then 1 else 0) then -2
    else 0

theorem ex3Tensor_def (m : ℕ) :
    ex3Tensor m = fun idx : Fin m → Fin 2 ↦
      if (∀ j : Fin m, idx j = 0) ∨ (∀ j : Fin m, idx j = 1) then (1 : ℝ)
      else if ∀ j : Fin m, idx j = (if (j : ℕ) = m - 1 then 1 else 0) then -2
      else 0 := by rfl

@[simp, grind =]
theorem ex3Tensor_apply (m : ℕ) (idx : Fin m → Fin 2) :
    ex3Tensor m idx =
      if (∀ j : Fin m, idx j = 0) ∨ (∀ j : Fin m, idx j = 1) then 1
      else if ∀ j : Fin m, idx j = (if (j : ℕ) = m - 1 then 1 else 0) then -2
      else 0 := by rfl

/-- Right-hand side `![0, 1]` on `Fin 2`. -/
def ex3Rhs : Fin 2 → ℝ := ![0, 1]

theorem ex3Rhs_def : ex3Rhs = ![0, 1] := by rfl

@[simp, grind =]
theorem ex3Rhs_apply (i : Fin 2) : ex3Rhs i = ![0, 1] i := by rfl

/-- Scalar sequence `t₀ = 3`, `t_{k+1} = (2 * t_k ^ (m - 2)) ^ (1 / (m - 1))`. -/
noncomputable def ex3MaxScalar (m : ℕ) : ℕ → ℝ
  | 0 => 3
  | k + 1 => (2 * ex3MaxScalar m k ^ (m - 2)) ^ (((m - 1 : ℕ) : ℝ)⁻¹)

theorem ex3MaxScalar_zero (m : ℕ) : ex3MaxScalar m 0 = 3 := by rfl

theorem ex3MaxScalar_succ (m k : ℕ) :
    ex3MaxScalar m (k + 1) = (2 * ex3MaxScalar m k ^ (m - 2)) ^ (((m - 1 : ℕ) : ℝ)⁻¹) := by
  rfl

theorem ex3Tensor_isZTensor (m : ℕ) : (ex3Tensor m).IsZTensor := by
  intro idx hall; rw [ex3Tensor_apply]; split_ifs with hd
  · rcases hd with h | h <;> exact absurd (fun j k ↦ (h j).trans (h k).symm) hall
  all_goals norm_num

private lemma contract_ex3Tensor {m : ℕ} (hm : 3 ≤ m) (x : Fin 2 → ℝ) :
    contract (ex3Tensor m) x = ![x 0 ^ (m - 1) - 2 * x 0 ^ (m - 2) * x 1, x 1 ^ (m - 1)] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; ext i; fin_cases i
  · change contract (ex3Tensor (r + 3)) x 0 = x 0 ^ (r + 3 - 1) - 2 * x 0 ^ (r + 3 - 2) * x 1
    rw [contract_apply_succ]
    let t0 : Fin (r + 2) → Fin 2 := fun _ ↦ 0
    let t1 : Fin (r + 2) → Fin 2 := fun l ↦ if (l : ℕ) = r + 1 then 1 else 0
    have ht_ne : t0 ≠ t1 := fun h ↦ by
      have hv := congrFun h ⟨r + 1, by omega⟩; simp [t0, t1] at hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht_ne.symm, Finset.mem_univ t1⟩)]
    have hrest : ∑ t ∈ (Finset.univ.erase t0).erase t1,
        ex3Tensor (r + 3) (Fin.cons 0 t) * ∏ l : Fin (r + 2), x (t l) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at ht
      rw [ex3Tensor_apply]; split_ifs with hd ho
      · rcases hd with h0 | h1 <;>
          [exact absurd (funext fun l : Fin (r + 2) ↦ h0 l.succ) ht.2.1;
            exact absurd (h1 0) (by simp)]
      · exact absurd (funext fun l : Fin (r + 2) ↦ by simpa [t1] using ho l.succ) ht.1
      · rw [zero_mul]
    have ht0 : ex3Tensor (r + 3) (Fin.cons 0 t0) * ∏ l : Fin (r + 2), x (t0 l) =
        x 0 ^ (r + 2) := by
      let c : Fin (r + 3) → Fin 2 := Fin.cons 0 t0
      have hd : (∀ j : Fin (r + 3), c j = 0) ∨ (∀ j : Fin (r + 3), c j = 1) :=
        Or.inl fun j ↦ by cases j using Fin.cases <;> rfl
      change ex3Tensor (r + 3) c * ∏ l : Fin (r + 2), x (t0 l) = x 0 ^ (r + 2)
      rw [ex3Tensor_apply, ite_eq_left_iff.mpr fun h ↦ absurd hd h, one_mul]
      simp [t0, Finset.prod_const]
    have ht1 : ex3Tensor (r + 3) (Fin.cons 0 t1) * ∏ l : Fin (r + 2), x (t1 l) =
        -(2 * x 0 ^ (r + 1) * x 1) := by
      let c : Fin (r + 3) → Fin 2 := Fin.cons 0 t1
      have hoff : ∀ j : Fin (r + 3), c j = (if (j : ℕ) = r + 3 - 1 then 1 else 0) :=
        Fin.cases (by simp [c]) fun l ↦ by
          change t1 l = if (l.1 + 1 : ℕ) = r + 3 - 1 then 1 else 0
          dsimp [t1]; split_ifs <;> first | rfl | omega
      have hnot : ¬ ((∀ j : Fin (r + 3), c j = 0) ∨ (∀ j : Fin (r + 3), c j = 1)) := by
        rintro (h0 | h1)
        · have hv := h0 ⟨r + 2, by omega⟩; change t1 ⟨r + 1, by omega⟩ = 0 at hv; simp [t1] at hv
        · exact absurd (h1 0) (by simp [c])
      have hcast : ∀ l : Fin (r + 1), t1 l.castSucc = 0 := fun l ↦ by
        have hl := l.isLt; simp [t1, show l.1 ≠ r + 1 by omega]
      change ex3Tensor (r + 3) c * ∏ l : Fin (r + 2), x (t1 l) = -(2 * x 0 ^ (r + 1) * x 1)
      rw [ex3Tensor_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_left_iff.mpr fun h ↦ absurd hoff h, Fin.prod_univ_castSucc]
      simp [show t1 (Fin.last (r + 1)) = 1 by simp [t1], hcast, Finset.prod_const]; ring
    rw [hrest, add_zero, ht0, ht1, show r + 3 - 1 = r + 2 from rfl,
      show r + 3 - 2 = r + 1 from rfl]; ring
  · change contract (ex3Tensor (r + 3)) x 1 = x 1 ^ (r + 3 - 1); rw [contract_apply_succ]
    let t0 : Fin (r + 2) → Fin 2 := fun _ ↦ 1; rw [Finset.sum_eq_single t0]
    · let c : Fin (r + 3) → Fin 2 := Fin.cons 1 t0
      have hd : (∀ j : Fin (r + 3), c j = 0) ∨ (∀ j : Fin (r + 3), c j = 1) :=
        Or.inr fun j ↦ by cases j using Fin.cases <;> rfl
      change ex3Tensor (r + 3) c * ∏ l : Fin (r + 2), x (t0 l) = x 1 ^ (r + 3 - 1)
      rw [ex3Tensor_apply, ite_eq_left_iff.mpr fun h ↦ absurd hd h, one_mul]
      simp [t0, Finset.prod_const, show r + 3 - 1 = r + 2 from rfl]
    · intro t _ hne; rw [ex3Tensor_apply]; split_ifs with hd ho
      · rcases hd with h0 | h1 <;>
          [exact absurd (h0 0) (by simp); exact absurd (funext fun l : Fin (r + 2) ↦ h1 l.succ) hne]
      · exact absurd (ho 0) (by simp)
      · rw [zero_mul]
    · simp

private lemma eq_one_of_pow_eq_one_nonneg {n : ℕ} (hn : n ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (hpow : a ^ n = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with hlt | heq | hgt
  · have := pow_lt_pow_left₀ hlt ha hn; simp [hpow] at this
  · exact heq
  · have := pow_lt_pow_left₀ hgt zero_le_one hn; simp [hpow] at this

theorem ex3Tensor_isNonsingularMTensor {m : ℕ} (hm : 3 ≤ m) :
    (ex3Tensor m).IsNonsingularMTensor := by
  refine (isNonsingularMTensor_iff_exists_pos_contract_pos (by omega)
    (ex3Tensor_isZTensor m)).mpr ⟨![3, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
  rw [contract_ex3Tensor hm]; fin_cases i
  · dsimp; rw [show (3 : ℝ) ^ (m - 1) = 3 * (3 : ℝ) ^ (m - 2) by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]]
    linarith [show (0 : ℝ) < (3 : ℝ) ^ (m - 2) by positivity]
  · change 0 < (1 : ℝ) ^ (m - 1); norm_num

private lemma ex3_sol_iff {m : ℕ} (hm : 3 ≤ m) (x : Fin 2 → ℝ) :
    (x ∈ nonnegOrthant (Fin 2) ∧ contract (ex3Tensor m) x = ex3Rhs) ↔
      x = ![0, 1] ∨ x = ![2, 1] := by
  constructor
  · rintro ⟨hx_nn, hx_sol⟩; rw [contract_ex3Tensor hm] at hx_sol
    have hx1 : x 1 = 1 := eq_one_of_pow_eq_one_nonneg (by omega) (hx_nn 1) (congrFun hx_sol 1)
    have hx0 : x 0 ^ (m - 2) * (x 0 - 2) = 0 := by
      have h0 := congrFun hx_sol 0; dsimp [ex3Rhs] at h0
      rw [hx1, mul_one, show x 0 ^ (m - 1) = x 0 ^ (m - 2) * x 0 by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]] at h0; linarith
    rcases mul_eq_zero.mp hx0 with h0 | h2
    · left; ext i; fin_cases i <;> [exact eq_zero_of_pow_eq_zero h0; exact hx1]
    · right; ext i; fin_cases i <;> [exact sub_eq_zero.mp h2; exact hx1]
  · rintro (rfl | rfl) <;> refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩ <;>
      rw [contract_ex3Tensor hm] <;> ext i <;> fin_cases i <;> dsimp [ex3Rhs]
    · rw [zero_pow (by omega), zero_pow (by omega)]; ring
    · norm_num
    · rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']; ring
    · norm_num

private lemma ex3Tensor_majorizationMatrix {m : ℕ} (hm : 3 ≤ m) :
    (ex3Tensor m).majorizationMatrix = 1 := by
  ext i j; rw [majorizationMatrix_apply, ex3Tensor_apply]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq]; fin_cases i <;> simp [majorizationIdx_apply]
  · rw [Matrix.one_apply_ne hij]
    have h0 : majorizationIdx m i j ⟨0, by omega⟩ = i := by simp [majorizationIdx_apply]
    have h1 : majorizationIdx m i j ⟨1, by omega⟩ = j := by
      simp [majorizationIdx_apply, show (1 : ℕ) ≠ 0 by omega]
    split_ifs with ha hb
    · rcases ha with ha | ha <;>
        exact absurd ((h0.symm.trans (ha ⟨0, by omega⟩)).trans
          ((ha ⟨1, by omega⟩).symm.trans h1)) hij
    · have s0 := hb ⟨0, by omega⟩; have s1 := hb ⟨1, by omega⟩
      simp only [h0, h1, show (0 : ℕ) ≠ m - 1 by omega, show (1 : ℕ) ≠ m - 1 by omega,
        ↓reduceIte] at s0 s1
      exact absurd (s0.trans s1.symm) hij
    · rfl

private lemma splitStep_ex3Tensor {m : ℕ} (hm : 3 ≤ m) (x : Fin 2 → ℝ) :
    splitStep m (ex3Tensor m) 1 0 ex3Rhs x =
      ![(2 * x 0 ^ (m - 2) * x 1) ^ (((m - 1 : ℕ) : ℝ)⁻¹), 1] := by
  have hadd := contract_add_splitTensor (by omega : 2 ≤ m)
    (by rw [ex3Tensor_majorizationMatrix hm, sub_zero]) x
  have hL : contract (splitTensor m (ex3Tensor m) 0) x = ![2 * x 0 ^ (m - 2) * x 1, 0] := by
    ext i; have hi := congrFun hadd i
    rw [Pi.add_apply, Matrix.one_mulVec, powVec_apply, contract_ex3Tensor hm] at hi
    fin_cases i <;> (dsimp at hi ⊢; linarith)
  ext i; rw [splitStep_apply, inv_one, Matrix.one_mulVec, Pi.add_apply, hL, ex3Rhs_apply]
  fin_cases i <;> (dsimp; simp)

private lemma splitIter_ex3Tensor {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    splitIter m (ex3Tensor m) 1 0 ex3Rhs ![3, 1] k = ![ex3MaxScalar m k, 1] := by
  induction k with
  | zero => rw [splitIter_zero, ex3MaxScalar_zero]
  | succ k ih =>
    rw [splitIter_succ, ih, splitStep_ex3Tensor hm, ex3MaxScalar_succ]
    ext i; fin_cases i <;> simp

private lemma two_rpow_inv {m : ℕ} (hm : 3 ≤ m) :
    ((2 : ℝ) ^ (m - 1)) ^ (((m - 1 : ℕ) : ℝ)⁻¹) = 2 := by
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hm1.ne', Real.rpow_one]

private lemma ex3MaxScalar_gt_two {m : ℕ} (hm : 3 ≤ m) (k : ℕ) : 2 < ex3MaxScalar m k := by
  induction k with
  | zero => rw [ex3MaxScalar_zero]; norm_num
  | succ k ih =>
    rw [ex3MaxScalar_succ]
    have hlt : (2 : ℝ) ^ (m - 1) < 2 * ex3MaxScalar m k ^ (m - 2) := by
      rw [show (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]]
      linarith [pow_lt_pow_left₀ ih (by norm_num) (by omega : m - 2 ≠ 0)]
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    calc (2 : ℝ) = ((2 : ℝ) ^ (m - 1)) ^ (((m - 1 : ℕ) : ℝ)⁻¹) := (two_rpow_inv hm).symm
      _ < (2 * ex3MaxScalar m k ^ (m - 2)) ^ (((m - 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (by positivity) hlt (inv_pos.mpr hm1)

private lemma ex3MaxScalar_sub_two_le {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    ex3MaxScalar m (k + 1) - 2 ≤
      (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) * (ex3MaxScalar m k - 2) := by
  let δ : ℝ := ex3MaxScalar m k / 2 - 1; have hgt := ex3MaxScalar_gt_two hm k
  let w₁ : ℝ := ((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ); let w₂ : ℝ := 1 / ((m - 1 : ℕ) : ℝ)
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hw : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; rw [← add_div, show ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) by
      norm_cast; omega, div_self hm1.ne']
  have h1δ : 0 ≤ 1 + δ := by dsimp [δ]; linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
    (by positivity : 0 ≤ w₂) h1δ zero_le_one hw
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hpow : ex3MaxScalar m (k + 1) = 2 * (1 + δ) ^ w₁ := by
    rw [ex3MaxScalar_succ, show ex3MaxScalar m k = 2 * (1 + δ) by dsimp [δ]; ring, mul_pow,
      ← mul_assoc, show 2 * (2 : ℝ) ^ (m - 2) = (2 : ℝ) ^ (m - 1) by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega],
      Real.mul_rpow (by positivity) (by positivity), two_rpow_inv hm,
      ← Real.rpow_natCast, ← Real.rpow_mul h1δ]; rfl
  have hle : (1 + δ) ^ w₁ ≤ 1 + w₁ * δ := hgm.trans_eq (by linear_combination hw)
  rw [hpow]; linarith [show w₁ * (ex3MaxScalar m k - 2) = 2 * (w₁ * δ) by dsimp [δ]; ring]

private lemma ex3MaxScalar_sub_two_le_pow {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    ex3MaxScalar m k - 2 ≤ (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ k := by
  induction k with
  | zero => rw [ex3MaxScalar_zero, pow_zero]; norm_num
  | succ k ih =>
    exact (ex3MaxScalar_sub_two_le hm k).trans (by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (by positivity))

private lemma ex3MaxScalar_tendsto_ratio {m : ℕ} (hm : 3 ≤ m) :
    Tendsto (fun k ↦ (ex3MaxScalar m (k + 1) - 2) / (ex3MaxScalar m k - 2))
      atTop (𝓝 (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))) := by
  let q : ℝ := ((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hq_lt : q < 1 := by rw [div_lt_one hm1]; exact_mod_cast (by omega : m - 2 < m - 1)
  have hlim_sub : Tendsto (fun k ↦ ex3MaxScalar m k - 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sub_nonneg.mpr (ex3MaxScalar_gt_two hm k).le)
      (ex3MaxScalar_sub_two_le_pow hm) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt)
  have hwithin : Tendsto (ex3MaxScalar m) atTop (𝓝[≠] 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hlim_sub.add_const 2)
      (Eventually.of_forall fun k ↦ (ex3MaxScalar_gt_two hm k).ne')
  let φ : ℝ → ℝ := fun u ↦ (2 * u ^ (m - 2)) ^ (((m - 1 : ℕ) : ℝ)⁻¹)
  have hcomp := (Real.hasDerivAt_rpow_const (p := ((m - 1 : ℕ) : ℝ)⁻¹)
    (Or.inl (by positivity : 2 * (2 : ℝ) ^ (m - 2) ≠ 0))).comp 2
    ((hasDerivAt_pow (m - 2) (2 : ℝ)).const_mul 2)
  have h2eq : 2 * (2 : ℝ) ^ (m - 2) = (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have h2pow : (2 : ℝ) ^ (m - 2) = 2 * (2 : ℝ) ^ (m - 2 - 1) := by
    rw [← pow_succ', show m - 2 - 1 + 1 = m - 2 by omega]
  have hderiv_eq : ((m - 1 : ℕ) : ℝ)⁻¹ * (2 * (2 : ℝ) ^ (m - 2)) ^ (((m - 1 : ℕ) : ℝ)⁻¹ - 1) *
      (2 * (((m - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2 - 1))) = q := by
    rw [h2eq, Real.rpow_sub (by positivity), Real.rpow_one, two_rpow_inv hm,
      show 2 * (((m - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2 - 1)) =
        ((m - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) by rw [h2pow]; ring]
    calc ((m - 1 : ℕ) : ℝ)⁻¹ * (2 / (2 : ℝ) ^ (m - 1)) * (((m - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2))
        = q * ((2 * (2 : ℝ) ^ (m - 2)) / (2 : ℝ) ^ (m - 1)) := by dsimp [q]; ring
      _ = q := by rw [h2eq, div_self (by positivity), mul_one]
  have hφ2 : φ 2 = 2 := by dsimp only [φ]; rw [h2eq, two_rpow_inv hm]
  exact ((hasDerivAt_iff_tendsto_slope.mp (hderiv_eq ▸ hcomp : HasDerivAt φ q 2)).comp
    hwithin).congr fun k ↦ by
      simp only [Function.comp_apply, slope_def_field, φ, ex3MaxScalar_succ, hφ2]

/-- For every `m ≥ 3`, `ex3Tensor m` is a nonsingular `M`-tensor reducible wrt `{0}` with exact
nonnegative solutions `![0, 1]` and `![2, 1]`; starting the Jacobi iteration at `![3, 1]` preserves
the empty zero set (`zeroSet (x 0) = ∅`), converges R-linearly to `![2, 1]`, and satisfies the
exact asymptotic linear rate `(m - 2) / (m - 1)`. -/
theorem ex3_slow_rLinear {m : ℕ} (hm : 3 ≤ m) :
    (ex3Tensor m).IsNonsingularMTensor ∧
      (∀ x, (x ∈ nonnegOrthant (Fin 2) ∧ contract (ex3Tensor m) x = ex3Rhs) ↔
        x = ![0, 1] ∨ x = ![2, 1]) ∧
      IsReducibleWrt (by omega : 0 < m) (ex3Tensor m) ({0} : Set (Fin 2)) ∧
      let x := splitIter m (ex3Tensor m) 1 0 ex3Rhs ![3, 1]
      x 1 0 = (2 * (3 : ℝ) ^ (m - 2)) ^ (((m - 1 : ℕ) : ℝ)⁻¹) ∧
        x 1 1 = 1 ∧
        SameZeroPattern (x 0) (x 1) ∧
        zeroSet (x 0) = ∅ ∧
        (zeroSet (x 0))ᶜ = Set.univ ∧
        (∀ k, x k = ![ex3MaxScalar m k, 1]) ∧
        ConvergesRLinearly x ![2, 1] ∧
        Tendsto (fun k ↦ (ex3MaxScalar m (k + 1) - 2) / (ex3MaxScalar m k - 2))
          atTop (𝓝 (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))) := by
  have hred : IsReducibleWrt (by omega : 0 < m) (ex3Tensor m) ({0} : Set (Fin 2)) := by
    rw [isReducibleWrt_iff]; intro idx h0 htail
    have h1_eq := Fin.eq_one_of_ne_zero _ (htail ⟨1, by omega⟩ (by simp [Fin.ext_iff]))
    rw [ex3Tensor_apply]; split_ifs with hd ho
    · rcases hd with ha | hb <;>
        [exact absurd (ha ⟨1, by omega⟩) (by rw [h1_eq]; decide);
          exact absurd (hb ⟨0, by omega⟩) (by rw [h0]; decide)]
    · have h1 := ho ⟨1, by omega⟩
      rw [h1_eq, Fin.val_mk, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at h1
      exact absurd h1 (by decide)
    · rfl
  refine ⟨ex3Tensor_isNonsingularMTensor hm, ex3_sol_iff hm, hred, ?_⟩
  intro x; have hiter : ∀ k, x k = ![ex3MaxScalar m k, 1] := splitIter_ex3Tensor hm
  have hsame : SameZeroPattern (x 0) (x 1) := by
    rw [sameZeroPattern_iff]; intro i; have hgt1 := ex3MaxScalar_gt_two hm 1
    rw [show x 0 = ![3, 1] from splitIter_zero m (ex3Tensor m) 1 0 ex3Rhs ![3, 1], hiter 1]
    fin_cases i <;> [exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h; linarith⟩; exact Iff.rfl]
  have hz0 : zeroSet (x 0) = ∅ := by
    ext i; rw [mem_zeroSet_iff, show x 0 = ![3, 1] from splitIter_zero _ _ _ _ _ _]
    fin_cases i <;> simp
  have hrlin : ConvergesRLinearly x ![2, 1] := by
    rw [convergesRLinearly_iff]
    let q : ℝ := ((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)
    have hq_lt : q < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < m - 1) : (0 : ℝ) < ((m - 1 : ℕ) : ℝ))]
      exact_mod_cast (by omega : m - 2 < m - 1)
    refine ⟨1, zero_le_one, q, ⟨by positivity, hq_lt⟩, fun k ↦ ?_⟩
    rw [one_mul, pi_norm_le_iff_of_nonneg (pow_nonneg (by positivity) k)]
    intro i; rw [hiter k, Pi.sub_apply]; fin_cases i
    · change |ex3MaxScalar m k - 2| ≤ q ^ k
      rw [abs_of_pos (by linarith [ex3MaxScalar_gt_two hm k])]
      exact ex3MaxScalar_sub_two_le_pow hm k
    · change |(1 : ℝ) - 1| ≤ q ^ k; simp [pow_nonneg (by positivity : 0 ≤ q) k]
  exact ⟨by rw [hiter 1, ex3MaxScalar_succ, ex3MaxScalar_zero]; rfl, by rw [hiter 1]; rfl,
    hsame, hz0, by rw [hz0, Set.compl_empty], hiter, hrlin, ex3MaxScalar_tendsto_ratio hm⟩

/-- Order-`4` specialization: `ex3Tensor 4` matches `ex1Tensor 1`, the minimal iteration from `0`
stabilizes at `k₀ = 1` with `zeroSet (xMinIter 1) = {0}`, and the maximal Jacobi iteration from
`![3, 1]` has `x₁ 0 = 18 ^ (1 / 3)` and converges R-linearly to `![2, 1]` at exact asymptotic
ratio `2 / 3`. -/
theorem ex2_slow_rLinear_and_min_reduction :
    ex3Tensor 4 = ex1Tensor 1 ∧
      (let xMin := splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs 0
      xMin 0 = ![0, 0] ∧ xMin 1 = ![0, 1] ∧ xMin 2 = ![0, 1] ∧
        ¬ SameZeroPattern (xMin 0) (xMin 1) ∧
        SameZeroPattern (xMin 1) (xMin 2) ∧
        zeroSet (xMin 1) = ({0} : Set (Fin 2))) ∧
      (let x := splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs ![3, 1]
      x 1 0 = (18 : ℝ) ^ ((1 : ℝ) / 3) ∧ x 1 1 = 1 ∧
        ConvergesRLinearly x ![2, 1] ∧
        Tendsto (fun k ↦ (ex3MaxScalar 4 (k + 1) - 2) / (ex3MaxScalar 4 k - 2))
          atTop (𝓝 ((2 : ℝ) / 3))) := by
  have heq : ex3Tensor 4 = ex1Tensor 1 := by
    ext idx
    have hdiag_iff : ((∀ j : Fin 4, idx j = 0) ∨ (∀ j : Fin 4, idx j = 1)) ↔
        (∀ j l : Fin 4, idx j = idx l) := by
      refine ⟨fun h j l ↦ by rcases h with h0 | h1 <;> [rw [h0 j, h0 l]; rw [h1 j, h1 l]],
        fun h ↦ ?_⟩
      by_cases h0 : idx 0 = 0
      · exact Or.inl fun j ↦ (h j 0).trans h0
      · exact Or.inr fun j ↦ (h j 0).trans (Fin.eq_one_of_ne_zero (idx 0) h0)
    have hoff_iff : (∀ j : Fin 4, idx j = (if (j : ℕ) = 4 - 1 then 1 else 0)) ↔
        ((idx 0).1 % 2 = 0 ∧ idx 1 = idx 0 ∧ idx 2 = idx 0 ∧ (idx 3).1 = (idx 0).1 + 1) := by
      constructor
      · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
        rw [h0, h1, h2, show idx 3 = 1 by simpa using h3]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨hrem, h1, h2, h3⟩ j
        have h0 : idx 0 = 0 := by
          by_contra hne; have h01 := Fin.eq_one_of_ne_zero (idx 0) hne; simp [h01] at hrem
        have h3' : idx 3 = 1 := Fin.ext (by rw [h3, h0]; rfl)
        fin_cases j <;> [exact h0; exact h1.trans h0; exact h2.trans h0; exact h3']
    simp only [ex3Tensor_apply, ex1Tensor_apply, hdiag_iff, hoff_iff]
  have hxMin0 : splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs 0 0 = ![0, 0] := by
    rw [splitIter_zero]; ext i; fin_cases i <;> rfl
  have hxMin1 : splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs 0 1 = ![0, 1] := by
    rw [splitIter_succ, splitIter_zero, splitStep_ex3Tensor (by decide)]
    ext i; fin_cases i <;> simp
  have hxMin2 : splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs 0 2 = ![0, 1] := by
    rw [splitIter_succ, hxMin1, splitStep_ex3Tensor (by decide)]; ext i; fin_cases i <;> simp
  have hnot_same : ¬ SameZeroPattern (splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs 0 0)
      (splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs 0 1) := by
    intro h; have h1 := ((sameZeroPattern_iff _ _).mp h 1).mp (by rw [hxMin0]; rfl)
    rw [hxMin1] at h1; norm_num at h1
  have hzero_min : zeroSet (splitIter 4 (ex3Tensor 4) 1 0 ex3Rhs 0 1) = ({0} : Set (Fin 2)) := by
    rw [hxMin1]; ext i; rw [mem_zeroSet_iff, Set.mem_singleton_iff]
    fin_cases i <;> simp [one_ne_zero]
  obtain ⟨_, _, _, hx1_0, hx1_1, _, _, _, _, hrlin, hratio⟩ := ex3_slow_rLinear (m := 4) (by decide)
  exact ⟨heq, ⟨hxMin0, hxMin1, hxMin2, hnot_same,
      by rw [hxMin1, hxMin2]; exact SameZeroPattern.refl _, hzero_min⟩,
    ⟨by rw [hx1_0]; norm_num, hx1_1, hrlin, by
      simpa [show ((4 - 2 : ℕ) : ℝ) / ((4 - 1 : ℕ) : ℝ) = (2 : ℝ) / 3 by norm_num] using hratio⟩⟩

end SlowConvergenceExamples

/-! ### Section 5: Counterexample to `rateMaxP` (b) & (d) without `b ≥ 0` -/

section CounterexampleRateMaxP

private def pairEquivFinTwo (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma contract_order3_eval {n : ℕ} (A : Hypermatrix 3 (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin n) : contract A x i = ∑ a : Fin n, ∑ b : Fin n, A ![i, a, b] * (x a * x b) := by
  rw [contract_apply_succ, Fintype.sum_equiv (pairEquivFinTwo (Fin n)) _
    (fun p ↦ A ![i, p.1, p.2] * (x p.1 * x p.2)) fun t ↦ by
      rw [show Fin.cons i t = ![i, t 0, t 1] by ext j; fin_cases j <;> rfl, Fin.prod_univ_two]
      rfl]
  exact Fintype.sum_prod_type _

private lemma vec3_eq_iff {α : Type*} (a b c d e f : α) :
    (![a, b, c] : Fin 3 → α) = ![d, e, f] ↔ a = d ∧ b = e ∧ c = f :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

private lemma isLevelTwoSplitting_one_zero {n : ℕ} {A : Hypermatrix 3 (Fin n) ℝ}
    (hmaj : A.majorizationMatrix = 1) : IsLevelTwoSplitting A 1 0 := by
  rw [isLevelTwoSplitting_iff]
  exact ⟨by rw [hmaj, sub_zero],
    by simpa [Matrix.diagonal_one] using
      isNonsingularMMatrix_diagonal (fun _ : Fin n ↦ zero_lt_one),
    fun _ _ ↦ le_rfl⟩

private lemma not_convergesRLinearly_of_inv_linear {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {xStar : E}
    (hlb : ∀ k : ℕ, 3 / ((2 * (k : ℝ)) + 4) ≤ ‖x k - xStar‖) :
    ¬ ConvergesRLinearly x xStar := by
  rw [convergesRLinearly_iff]; rintro ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩
  have hprod : Tendsto (fun k : ℕ ↦ (2 * C) * ((k : ℝ) * r ^ k) + (4 * C) * r ^ k)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
    simpa using (h1.const_mul (2 * C)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (4 * C))
  have hle : ∀ k : ℕ, (3 : ℝ) ≤ (2 * C) * ((k : ℝ) * r ^ k) + (4 * C) * r ^ k := fun k ↦ by
    have h3 := (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 4)).mp
      ((hlb k).trans (hbound k))
    linarith
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hprod hle]

private lemma inv_linear_le_norm {n : ℕ} {v : Fin n → ℝ} {i : Fin n} {c : ℝ} (hv : c ≤ v i) :
    c ≤ ‖v‖ :=
  ((le_abs_self _).trans' hv).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v i))

/-- Order-`3` `M`-tensor on `Fin 2` (`(𝒜 x²)_0 = x₀² - (3/2) x₀ x₁`, `(𝒜 x²)_1 = x₁² - (1/2) x₀ x₁`)
refuting `rateMaxP` when `b` has a negative entry. -/
noncomputable def counterTensor : Hypermatrix 3 (Fin 2) ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] then 1
    else if idx = ![0, 0, 1] then -3 / 2
    else if idx = ![1, 1, 0] then -1 / 2
    else 0

theorem counterTensor_def :
    counterTensor = fun idx : Fin 3 → Fin 2 ↦
      if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] then (1 : ℝ)
      else if idx = ![0, 0, 1] then -3 / 2
      else if idx = ![1, 1, 0] then -1 / 2
      else 0 := by rfl

@[simp, grind =]
theorem counterTensor_apply (idx : Fin 3 → Fin 2) :
    counterTensor idx =
      if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] then 1
      else if idx = ![0, 0, 1] then -3 / 2
      else if idx = ![1, 1, 0] then -1 / 2
      else 0 := by rfl

/-- Right-hand side `![-1 / 2, 1 / 2]` for the `Fin 2` counterexample. -/
noncomputable def counterRhs : Fin 2 → ℝ := ![-1 / 2, 1 / 2]

theorem counterRhs_def : counterRhs = ![-1 / 2, 1 / 2] := by rfl

@[simp, grind =]
theorem counterRhs_apply (i : Fin 2) : counterRhs i = ![-1 / 2, 1 / 2] i := by rfl

/-- Initial positive vector `![7, 4]` for the `Fin 2` counterexample. -/
noncomputable def counterInit : Fin 2 → ℝ := ![7, 4]

theorem counterInit_def : counterInit = ![7, 4] := by rfl

@[simp, grind =]
theorem counterInit_apply (i : Fin 2) : counterInit i = ![7, 4] i := by rfl

private lemma counterTensor_val (a b c : Fin 2) :
    counterTensor ![a, b, c] =
      if (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1) then 1
      else if a = 0 ∧ b = 0 ∧ c = 1 then -3 / 2
      else if a = 1 ∧ b = 1 ∧ c = 0 then -1 / 2
      else 0 := by
  simp only [counterTensor_apply, vec3_eq_iff]

private lemma counterTensor_isZTensor : counterTensor.IsZTensor := by
  intro idx hall; rw [counterTensor_apply]; split_ifs with hd
  · rcases hd with rfl | rfl <;>
      exact absurd (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl) hall
  all_goals norm_num

private lemma contract_counterTensor (x : Fin 2 → ℝ) :
    contract counterTensor x =
      ![x 0 ^ 2 - (3 / 2) * (x 0 * x 1), x 1 ^ 2 - (1 / 2) * (x 0 * x 1)] := by
  ext i; rw [contract_order3_eval]; fin_cases i <;> simp [Fin.sum_univ_two] <;> ring

private lemma counterTensor_majorizationMatrix : counterTensor.majorizationMatrix = 1 := by
  ext i j
  rw [majorizationMatrix_apply,
    show majorizationIdx 3 i j = ![i, j, j] by ext s; fin_cases s <;> simp [majorizationIdx_apply],
    counterTensor_val]
  fin_cases i <;> fin_cases j <;> simp

private lemma splitStep_counterTensor (y : Fin 2 → ℝ) :
    splitStep 3 counterTensor 1 0 counterRhs y =
      ![((3 / 2) * (y 0 * y 1) - 1 / 2) ^ ((2 : ℝ)⁻¹),
        ((1 / 2) * (y 0 * y 1) + 1 / 2) ^ ((2 : ℝ)⁻¹)] := by
  have hadd := contract_add_splitTensor (by decide : 2 ≤ 3)
    (by rw [counterTensor_majorizationMatrix, sub_zero]) y
  have hL : contract (splitTensor 3 counterTensor 0) y =
      ![(3 / 2) * (y 0 * y 1), (1 / 2) * (y 0 * y 1)] := by
    ext i; have hi := congrFun hadd i
    rw [Pi.add_apply, Matrix.one_mulVec, powVec_apply, contract_counterTensor] at hi
    fin_cases i <;> (dsimp at hi ⊢; linarith)
  ext i; rw [splitStep_apply, inv_one, Matrix.one_mulVec, Pi.add_apply, hL, counterRhs_apply]
  fin_cases i <;> dsimp; ring_nf

private lemma splitIter_counterTensor_lb (k : ℕ) :
    let δ : ℝ := 1 / (2 * (k : ℝ) + 4)
    1 + 3 * δ ≤ splitIter 3 counterTensor 1 0 counterRhs counterInit k 0 ∧
      1 + δ ≤ splitIter 3 counterTensor 1 0 counterRhs counterInit k 1 := by
  induction k with
  | zero => rw [splitIter_zero, counterInit_apply]; constructor <;> norm_num
  | succ k ih =>
    rcases ih with ⟨hu, hv⟩; rw [splitIter_succ, splitStep_counterTensor]
    let d : ℝ := 1 / (2 * (k : ℝ) + 4); let d' : ℝ := 1 / (2 * ((k + 1 : ℕ) : ℝ) + 4)
    have hlt : d' < d := by
      dsimp only [d, d']; rw [one_div_lt_one_div (by positivity) (by positivity)]
      push_cast; linarith
    have hdiff : 6 * d - 6 * d' = 12 * d * d' := by
      dsimp only [d, d']
      have : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
      have : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 4 := by positivity
      field_simp; push_cast; ring
    have h9 : 9 * d' ^ 2 ≤ 12 * d * d' := by nlinarith [sq_nonneg d', show 0 < d' by positivity]
    have huv : (1 + 3 * d) * (1 + d) ≤
        splitIter 3 counterTensor 1 0 counterRhs counterInit k 0 *
          splitIter 3 counterTensor 1 0 counterRhs counterInit k 1 :=
      mul_le_mul hu hv (by positivity) (by linarith [show 0 ≤ d by positivity])
    have hrpow (a : ℝ) (ha : 0 ≤ a) : (a ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    refine ⟨?_, ?_⟩
    · change 1 + 3 * d' ≤ _; rw [← hrpow (1 + 3 * d') (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg d]) (by norm_num)
    · change 1 + d' ≤ _; rw [← hrpow (1 + d') (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg d', sq_nonneg (d - d')])
        (by norm_num)

private lemma counterTensor_sl_le {y : Fin 2 → ℝ} (hy_nn : ∀ i, 0 ≤ y i)
    (hy0 : y 0 ^ 2 - (3 / 2) * (y 0 * y 1) ≤ -1 / 2)
    (hy1 : y 1 ^ 2 - (1 / 2) * (y 0 * y 1) ≤ 1 / 2) : y 0 = 1 ∧ y 1 = 1 := by
  have heq : y 0 = y 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith : (y 0 - y 1) ^ 2 ≤ 0) (sq_nonneg _)))
  rw [heq] at hy0 hy1
  have hy1_eq := eq_one_of_pow_eq_one_nonneg (by decide) (hy_nn 1)
    (le_antisymm (by linarith) (by linarith) : y 1 ^ 2 = 1)
  exact ⟨heq.trans hy1_eq, hy1_eq⟩

/-- Counterexample to `rateMaxP` when `b ∉ nonnegOrthant (Fin 2)`: `counterTensor` is a
nonsingular `M`-tensor, `(1, 0)` is a diagonal level-2 splitting, `![1, 1] > 0` is the maximal
nonnegative solution, condition (b) holds (irreducible Jacobian) and condition (d) holds
vacuously, yet Jacobi iteration from `counterInit = ![7, 4]` has `3 / (2k + 4) ≤ ‖x_k - [1, 1]‖`
and does not converge R-linearly. -/
theorem counterexample_rateMaxP_without_nonneg_rhs :
    counterTensor.IsNonsingularMTensor ∧
      IsLevelTwoSplitting counterTensor 1 0 ∧
      (∀ i j : Fin 2, i ≠ j → (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0) ∧
      (Sl counterTensor counterRhs).Nonempty ∧
      IsMaxNonnegSol counterTensor counterRhs ![1, 1] ∧
      ![1, 1] ∈ posOrthant (Fin 2) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        contractMatrix (semiSymmetrize (splitTensor 3 counterTensor 0)) 1).IsIrreducible ∧
      (∀ i : Fin 2, counterRhs i = 0 →
        ∃ idx : Fin 3 → Fin 2, idx 0 = i ∧
          (∃ l : Fin 3, l ≠ 0 ∧ counterRhs (idx l) ≠ 0) ∧ counterTensor idx ≠ 0) ∧
      counterInit ∈ posOrthant (Fin 2) ∧
      (∀ i, 0 < contract counterTensor counterInit i) ∧
      (∀ i, counterRhs i ≤ contract counterTensor counterInit i) ∧
      (∀ k : ℕ, 3 / ((2 * (k : ℝ)) + 4) ≤
        ‖splitIter 3 counterTensor 1 0 counterRhs counterInit k - ![1, 1]‖) ∧
      ¬ ConvergesRLinearly (splitIter 3 counterTensor 1 0 counterRhs counterInit) ![1, 1] := by
  have hinit_pos : counterInit ∈ posOrthant (Fin 2) := fun i ↦ by
    rw [counterInit_apply]; fin_cases i <;> norm_num
  have hAx0_pos : ∀ i, 0 < contract counterTensor counterInit i := fun i ↦ by
    rw [contract_counterTensor, counterInit_apply]; fin_cases i <;> norm_num
  have hAx0_ge : ∀ i, counterRhs i ≤ contract counterTensor counterInit i := fun i ↦ by
    rw [contract_counterTensor, counterInit_apply, counterRhs_apply]; fin_cases i <;> norm_num
  have hsol1 : contract counterTensor ![1, 1] = counterRhs := by
    rw [contract_counterTensor]; ext i; fin_cases i <;> simp [counterRhs_apply] <;> norm_num
  have hx1_pos : (![1, 1] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num
  have hmax : IsMaxNonnegSol counterTensor counterRhs ![1, 1] := by
    rw [isMaxNonnegSol_iff]
    refine ⟨posOrthant_subset_nonnegOrthant (Fin 2) hx1_pos, hsol1, fun y hy_nn hy_eq i ↦ ?_⟩
    rw [contract_counterTensor] at hy_eq
    obtain ⟨h0, h1⟩ := counterTensor_sl_le hy_nn
      (by simpa [counterRhs_apply] using (congrFun hy_eq 0).le)
      (by simpa [counterRhs_apply] using (congrFun hy_eq 1).le)
    fin_cases i <;> simp [h0, h1]
  have hirr : ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
      contractMatrix (semiSymmetrize (splitTensor 3 counterTensor 0)) 1).IsIrreducible := by
    let L := splitTensor 3 counterTensor 0
    have hL_nn := splitTensor_nonneg (by decide) counterTensor_isZTensor (fun _ _ ↦ le_rfl)
    have hS_nn := semiSymmetrize_nonneg hL_nn
    have hM_nn : (contractMatrix (semiSymmetrize L) (1 : Fin 2 → ℝ)).IsEntrywiseNonneg :=
      fun i j ↦ contractMatrix_nonneg hS_nn (fun _ ↦ zero_le_one) i j
    change ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * contractMatrix (semiSymmetrize L) 1).IsIrreducible
    rw [inv_one, one_mul, Matrix.isIrreducible_iff_exists_pow_pos hM_nn]
    have hL_eval (idx : Fin 3 → Fin 2) (h12 : idx 1 ≠ idx 2) : L idx = -counterTensor idx := by
      have hnot : ¬ ∀ j k : Fin 3, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k := fun h ↦
        h12 (h 1 2 (by decide) (by decide))
      simp only [L, splitTensor_apply, levelOneOff_apply, levelOneDiag_apply,
        ofMajorizationMatrix_apply, show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
        ↓reduceDIte, hnot, ↓reduceIte, zero_add, zero_sub]
    have hL001 : 0 < L ![0, 0, 1] := by
      rw [hL_eval ![0, 0, 1] (by decide), counterTensor_val]; norm_num
    have hL110 : 0 < L ![1, 1, 0] := by
      rw [hL_eval ![1, 1, 0] (by decide), counterTensor_val]; norm_num
    intro i j; refine ⟨1, zero_lt_one, ?_⟩; rw [pow_one, contractMatrix_apply_add_two]
    have hentry (t0 : Fin 1 → Fin 2) (σ0 : Equiv.Perm (Fin 2))
        (hpos : 0 < L (Fin.cons (consTwoIdx i j t0 0) (Fin.tail (consTwoIdx i j t0) ∘ σ0))) :
        0 < ∑ t : Fin 1 → Fin 2,
          semiSymmetrize L (consTwoIdx i j t) * ∏ l : Fin 1, (1 : Fin 2 → ℝ) (t l) := by
      refine Finset.sum_pos' (fun t _ ↦ mul_nonneg (hS_nn _) (by simp))
        ⟨t0, Finset.mem_univ t0, ?_⟩
      simp only [Pi.one_apply, Finset.prod_const_one, mul_one, semiSymmetrize_apply_succ,
        Algebra.smul_def]
      exact mul_pos (by positivity)
        (Finset.sum_pos' (fun σ _ ↦ hL_nn _) ⟨σ0, Finset.mem_univ _, hpos⟩)
    fin_cases i <;> fin_cases j
    · exact hentry ![1] 1 (by convert hL001 using 2; ext s; fin_cases s <;> rfl)
    · exact hentry ![0] (Equiv.swap 0 1) (by convert hL001 using 2; ext s; fin_cases s <;> rfl)
    · exact hentry ![1] (Equiv.swap 0 1) (by convert hL110 using 2; ext s; fin_cases s <;> rfl)
    · exact hentry ![0] 1 (by convert hL110 using 2; ext s; fin_cases s <;> rfl)
  have hlb : ∀ k : ℕ, 3 / ((2 * (k : ℝ)) + 4) ≤
      ‖splitIter 3 counterTensor 1 0 counterRhs counterInit k - ![1, 1]‖ := fun k ↦
    inv_linear_le_norm (i := 0) (by
      rw [Pi.sub_apply, Matrix.cons_val_zero, div_eq_mul_one_div]
      linarith [(splitIter_counterTensor_lb k).1])
  exact ⟨(isNonsingularMTensor_iff_exists_pos_contract_pos (by decide) counterTensor_isZTensor).mpr
      ⟨counterInit, hinit_pos, hAx0_pos⟩,
    isLevelTwoSplitting_one_zero counterTensor_majorizationMatrix,
    fun i j hij ↦ Matrix.one_apply_ne hij,
    ⟨![1, 1], (mem_Sl_iff counterTensor counterRhs ![1, 1]).mpr
      ⟨posOrthant_subset_nonnegOrthant (Fin 2) hx1_pos, fun i ↦ (congrFun hsol1 i).le⟩⟩,
    hmax, hx1_pos, hirr, fun i hi ↦ by rw [counterRhs_apply] at hi; fin_cases i <;> norm_num at hi,
    hinit_pos, hAx0_pos, hAx0_ge, hlb, not_convergesRLinearly_of_inv_linear hlb⟩

/-- Order-`3` `M`-tensor on `Fin 3` extending `counterTensor` with `(𝒜 x²)_2 = x₂² - x₂ x₀`. -/
noncomputable def counterTensor3 : Hypermatrix 3 (Fin 3) ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] ∨ idx = ![2, 2, 2] then 1
    else if idx = ![0, 0, 1] then -3 / 2
    else if idx = ![1, 1, 0] then -1 / 2
    else if idx = ![2, 2, 0] then -1
    else 0

theorem counterTensor3_def :
    counterTensor3 = fun idx : Fin 3 → Fin 3 ↦
      if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] ∨ idx = ![2, 2, 2] then (1 : ℝ)
      else if idx = ![0, 0, 1] then -3 / 2
      else if idx = ![1, 1, 0] then -1 / 2
      else if idx = ![2, 2, 0] then -1
      else 0 := by rfl

@[simp, grind =]
theorem counterTensor3_apply (idx : Fin 3 → Fin 3) :
    counterTensor3 idx =
      if idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] ∨ idx = ![2, 2, 2] then 1
      else if idx = ![0, 0, 1] then -3 / 2
      else if idx = ![1, 1, 0] then -1 / 2
      else if idx = ![2, 2, 0] then -1
      else 0 := by rfl

/-- Right-hand side `![-1 / 2, 1 / 2, 0]` for the `Fin 3` counterexample. -/
noncomputable def counterRhs3 : Fin 3 → ℝ := ![-1 / 2, 1 / 2, 0]

theorem counterRhs3_def : counterRhs3 = ![-1 / 2, 1 / 2, 0] := by rfl

@[simp, grind =]
theorem counterRhs3_apply (i : Fin 3) : counterRhs3 i = ![-1 / 2, 1 / 2, 0] i := by rfl

/-- Initial positive vector `![7, 4, 8]` for the `Fin 3` counterexample. -/
noncomputable def counterInit3 : Fin 3 → ℝ := ![7, 4, 8]

theorem counterInit3_def : counterInit3 = ![7, 4, 8] := by rfl

@[simp, grind =]
theorem counterInit3_apply (i : Fin 3) : counterInit3 i = ![7, 4, 8] i := by rfl

private lemma counterTensor3_val (a b c : Fin 3) :
    counterTensor3 ![a, b, c] =
      if (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) then 1
      else if a = 0 ∧ b = 0 ∧ c = 1 then -3 / 2
      else if a = 1 ∧ b = 1 ∧ c = 0 then -1 / 2
      else if a = 2 ∧ b = 2 ∧ c = 0 then -1
      else 0 := by
  simp only [counterTensor3_apply, vec3_eq_iff]

private lemma counterTensor3_isZTensor : counterTensor3.IsZTensor := by
  intro idx hall; rw [counterTensor3_apply]; split_ifs with hd
  · rcases hd with rfl | rfl | rfl <;>
      exact absurd (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl) hall
  all_goals norm_num

private lemma contract_counterTensor3 (x : Fin 3 → ℝ) :
    contract counterTensor3 x =
      ![x 0 ^ 2 - (3 / 2) * (x 0 * x 1), x 1 ^ 2 - (1 / 2) * (x 0 * x 1),
        x 2 ^ 2 - x 2 * x 0] := by
  ext i; rw [contract_order3_eval]; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

private lemma counterTensor3_majorizationMatrix : counterTensor3.majorizationMatrix = 1 := by
  ext i j
  rw [majorizationMatrix_apply,
    show majorizationIdx 3 i j = ![i, j, j] by ext s; fin_cases s <;> simp [majorizationIdx_apply],
    counterTensor3_val]
  fin_cases i <;> fin_cases j <;> simp

private lemma splitStep_counterTensor3_proj (y : Fin 3 → ℝ) (x : Fin 2 → ℝ)
    (h0 : y 0 = x 0) (h1 : y 1 = x 1) :
    splitStep 3 counterTensor3 1 0 counterRhs3 y 0 =
      splitStep 3 counterTensor 1 0 counterRhs x 0 ∧
    splitStep 3 counterTensor3 1 0 counterRhs3 y 1 =
      splitStep 3 counterTensor 1 0 counterRhs x 1 := by
  have hadd := contract_add_splitTensor (by decide : 2 ≤ 3)
    (by rw [counterTensor3_majorizationMatrix, sub_zero]) y
  have hL0 : contract (splitTensor 3 counterTensor3 0) y 0 = (3 / 2) * (y 0 * y 1) := by
    have hi := congrFun hadd 0
    rw [Pi.add_apply, Matrix.one_mulVec, powVec_apply, contract_counterTensor3] at hi
    dsimp at hi ⊢; linarith
  have hL1 : contract (splitTensor 3 counterTensor3 0) y 1 = (1 / 2) * (y 0 * y 1) := by
    have hi := congrFun hadd 1
    rw [Pi.add_apply, Matrix.one_mulVec, powVec_apply, contract_counterTensor3] at hi
    dsimp at hi ⊢; linarith
  rw [splitStep_counterTensor]
  simp only [splitStep_apply, inv_one, Matrix.one_mulVec, Pi.add_apply, hL0, hL1, counterRhs3_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  refine ⟨?_, ?_⟩ <;> ring_nf

private lemma splitIter_counterTensor3_proj (k : ℕ) :
    splitIter 3 counterTensor3 1 0 counterRhs3 counterInit3 k 0 =
      splitIter 3 counterTensor 1 0 counterRhs counterInit k 0 ∧
    splitIter 3 counterTensor3 1 0 counterRhs3 counterInit3 k 1 =
      splitIter 3 counterTensor 1 0 counterRhs counterInit k 1 := by
  induction k with
  | zero => simp [splitIter_zero, counterInit3_apply, counterInit_apply]
  | succ k ih =>
    rw [splitIter_succ, splitIter_succ]; exact splitStep_counterTensor3_proj _ _ ih.1 ih.2

/-- `Fin 3` counterexample extension where `zeroSet counterRhs3 = {2}` is nonempty and condition
(d) holds non-vacuously (`counterTensor3 ![2, 2, 0] = -1 ≠ 0`), yet Jacobi iteration from
`counterInit3 = ![7, 4, 8]` still fails R-linear convergence. -/
theorem counterexample_rateMaxP_cond_d_nonempty_zeroSet :
    counterTensor3.IsNonsingularMTensor ∧
      IsLevelTwoSplitting counterTensor3 1 0 ∧
      (∀ i j : Fin 3, i ≠ j → (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) ∧
      (Sl counterTensor3 counterRhs3).Nonempty ∧
      IsMaxNonnegSol counterTensor3 counterRhs3 ![1, 1, 1] ∧
      ![1, 1, 1] ∈ posOrthant (Fin 3) ∧
      zeroSet counterRhs3 = ({2} : Set (Fin 3)) ∧
      (zeroSet counterRhs3).Nonempty ∧
      (∀ i : Fin 3, counterRhs3 i = 0 →
        ∃ idx : Fin 3 → Fin 3, idx 0 = i ∧
          (∃ l : Fin 3, l ≠ 0 ∧ counterRhs3 (idx l) ≠ 0) ∧ counterTensor3 idx ≠ 0) ∧
      counterInit3 ∈ posOrthant (Fin 3) ∧
      (∀ i, 0 < contract counterTensor3 counterInit3 i) ∧
      (∀ i, counterRhs3 i ≤ contract counterTensor3 counterInit3 i) ∧
      (∀ k : ℕ, 3 / ((2 * (k : ℝ)) + 4) ≤
        ‖splitIter 3 counterTensor3 1 0 counterRhs3 counterInit3 k - ![1, 1, 1]‖) ∧
      ¬ ConvergesRLinearly
        (splitIter 3 counterTensor3 1 0 counterRhs3 counterInit3) ![1, 1, 1] := by
  have hinit_pos : counterInit3 ∈ posOrthant (Fin 3) := fun i ↦ by
    rw [counterInit3_apply]; fin_cases i <;> norm_num
  have hAx0_pos : ∀ i, 0 < contract counterTensor3 counterInit3 i := fun i ↦ by
    rw [contract_counterTensor3, counterInit3_apply]; fin_cases i <;> norm_num
  have hAx0_ge : ∀ i, counterRhs3 i ≤ contract counterTensor3 counterInit3 i := fun i ↦ by
    rw [contract_counterTensor3, counterInit3_apply, counterRhs3_apply]; fin_cases i <;> norm_num
  have hsol1 : contract counterTensor3 ![1, 1, 1] = counterRhs3 := by
    rw [contract_counterTensor3]; ext i; fin_cases i <;> simp [counterRhs3_apply] <;> norm_num
  have hx1_pos : (![1, 1, 1] : Fin 3 → ℝ) ∈ posOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> norm_num
  have hmax : IsMaxNonnegSol counterTensor3 counterRhs3 ![1, 1, 1] := by
    rw [isMaxNonnegSol_iff]
    refine ⟨posOrthant_subset_nonnegOrthant (Fin 3) hx1_pos, hsol1, fun y hy_nn hy_eq i ↦ ?_⟩
    rw [contract_counterTensor3] at hy_eq
    have hy2 : y 2 ^ 2 - y 2 * y 0 ≤ 0 := by simpa [counterRhs3_apply] using (congrFun hy_eq 2).le
    obtain ⟨h0, h1⟩ := counterTensor_sl_le (y := ![y 0, y 1])
      (fun j ↦ by fin_cases j <;> exact hy_nn _)
      (by simpa [counterRhs3_apply] using (congrFun hy_eq 0).le)
      (by simpa [counterRhs3_apply] using (congrFun hy_eq 1).le)
    change y 0 = 1 at h0; change y 1 = 1 at h1
    have h2 : y 2 ≤ 1 := by rw [h0] at hy2; by_contra hlt; push Not at hlt; nlinarith [hy_nn 2]
    fin_cases i <;> [exact h0.le; exact h1.le; exact h2]
  have hz_eq : zeroSet counterRhs3 = ({2} : Set (Fin 3)) := by
    ext i; rw [mem_zeroSet_iff, Set.mem_singleton_iff, counterRhs3_apply]; fin_cases i <;> norm_num
  have hd : ∀ i : Fin 3, counterRhs3 i = 0 →
      ∃ idx : Fin 3 → Fin 3, idx 0 = i ∧
        (∃ l : Fin 3, l ≠ 0 ∧ counterRhs3 (idx l) ≠ 0) ∧ counterTensor3 idx ≠ 0 := by
    intro i hi
    obtain rfl : i = 2 := by simpa [hz_eq] using (mem_zeroSet_iff counterRhs3 i).mpr hi
    exact ⟨![2, 2, 0], rfl, ⟨2, by decide, by rw [counterRhs3_apply]; norm_num⟩,
      by rw [counterTensor3_val]; norm_num⟩
  have hlb : ∀ k : ℕ, 3 / ((2 * (k : ℝ)) + 4) ≤
      ‖splitIter 3 counterTensor3 1 0 counterRhs3 counterInit3 k - ![1, 1, 1]‖ := fun k ↦
    inv_linear_le_norm (i := 0) (by
      rw [Pi.sub_apply, Matrix.cons_val_zero, (splitIter_counterTensor3_proj k).1,
        div_eq_mul_one_div]
      linarith [(splitIter_counterTensor_lb k).1])
  exact ⟨(isNonsingularMTensor_iff_exists_pos_contract_pos (by decide) counterTensor3_isZTensor).mpr
      ⟨counterInit3, hinit_pos, hAx0_pos⟩,
    isLevelTwoSplitting_one_zero counterTensor3_majorizationMatrix,
    fun i j hij ↦ Matrix.one_apply_ne hij,
    ⟨![1, 1, 1], (mem_Sl_iff counterTensor3 counterRhs3 ![1, 1, 1]).mpr
      ⟨posOrthant_subset_nonnegOrthant (Fin 3) hx1_pos, fun i ↦ (congrFun hsol1 i).le⟩⟩,
    hmax, hx1_pos, hz_eq, ⟨2, by rw [hz_eq]; rfl⟩, hd, hinit_pos, hAx0_pos, hAx0_ge, hlb,
    not_convergesRLinearly_of_inv_linear hlb⟩

end CounterexampleRateMaxP

end Papers.arxiv_2210_15171

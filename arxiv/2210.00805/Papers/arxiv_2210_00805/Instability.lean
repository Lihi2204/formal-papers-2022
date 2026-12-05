module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00805.FloatingPointGrid
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import all Papers.arxiv_2210_00805.FloatingPointGrid
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Instability of Deep ReLU Networks in IEEE-754 Binary64 Arithmetic

Formalization of the unstable ReLU neural network construction `unstableANN`
(`\label{fig:unstableNN}`, `appendix.tex:50–102`) and full relative-error amplification results
from Section 1.2 and Appendix A.1 of Karner, Kazeev, and Petersen (`arXiv:2210.00805v4`):
Proposition A.3 (`\label{prop:unstablenetComplete}`, `appendix.tex:104–110`) and
Proposition 1.1 (`\label{prop:unstablenetsimple}`, `intro.tex:189–197`).

## Main declarations

- Unstable ReLU network: `unstableANN`, `inDim_unstableANN`,
  `outDim_unstableANN`, `length_unstableANN`, `hasPosDims_unstableANN`, `dimAt_unstableANN_le`,
  `unstableANN_weight_bounds`, `unstableANN_realize`.
- Binary64 full relative-error amplification (`\label{prop:unstablenetComplete}`, Proposition
  A.3 and Proposition 1.1):
  `prop_unstablenetComplete_of_pos_exp_or_five_le`, `prop_unstablenetComplete`,
  `prop_unstablenetComplete_of_round`, `prop_unstablenetsimple`,
  `prop_unstablenetsimple_of_round`, `unstableANN_params_satisfiable`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork


/-! ### 4. Unstable Neural Network and Full Relative Error Amplification -/

private def unstableFirstLayer (lam : ℝ) (N : ℕ) : AffineLayer 1 N :=
  ⟨Matrix.of fun i _ ↦ if i.val = 0 then 1 else lam, 0⟩

private def unstableMidLayer (lam : ℝ) (N : ℕ) : AffineLayer N N :=
  ⟨Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1 else if i.val ≠ 0 ∧ j.val ≠ 0 then lam else 0, 0⟩

private def unstablePenult₂Layer (lam : ℝ) (N : ℕ) : AffineLayer N 2 :=
  ⟨Matrix.of fun i j ↦
    if i = (0 : Fin 2) ∧ j.val = 0 then 1 else if i = (1 : Fin 2) ∧ j.val ≠ 0 then lam else 0, 0⟩

private def unstablePenult₁Layer (lam : ℝ) : AffineLayer 2 2 :=
  ⟨Matrix.of fun i j ↦
    if i = (0 : Fin 2) ∧ j = (0 : Fin 2) then 1 else if j = (1 : Fin 2) then lam else 0, 0⟩

private def unstableLastLayer : AffineLayer 2 1 :=
  ⟨Matrix.of fun _ j ↦ if j = (0 : Fin 2) then 1 else -1, 0⟩

private def unstableTailChain (lam : ℝ) (N : ℕ) : ℕ → ANNChain N 1
  | 0 => ANNChain.cons (unstablePenult₂Layer lam N)
      (ANNChain.cons (unstablePenult₁Layer lam) (ANNChain.single unstableLastLayer))
  | k + 1 => ANNChain.cons (unstableMidLayer lam N) (unstableTailChain lam N k)

/-- Unstable ReLU neural network `Φ_{λ, N, L}` of depth `L ≥ 4` and hidden width `N ≥ 2`
(`\label{fig:unstableNN}`, Appendix A.1). Defaults to a zero layer when `L < 4`. -/
def unstableANN (lam : ℝ) (N L : ℕ) : ANN :=
  match L with
  | 0 | 1 | 2 | 3 => ANN.single (m := 1) (n := 1) ⟨0, 0⟩
  | k + 4 => ANN.mk 1 1 (ANNChain.cons (unstableFirstLayer lam N) (unstableTailChain lam N k))

private lemma unstableTailChain_length (lam : ℝ) (N : ℕ) :
    ∀ k : ℕ, (unstableTailChain lam N k).length = k + 3
  | 0 => rfl
  | k + 1 => by simp [unstableTailChain, unstableTailChain_length lam N k]

/-- Input dimension of `unstableANN` is `1`. -/
@[simp] lemma inDim_unstableANN (lam : ℝ) (N L : ℕ) :
    (unstableANN lam N L).inDim = 1 := by rcases L with _ | _ | _ | _ | k <;> rfl

/-- Output dimension of `unstableANN` is `1`. -/
@[simp] lemma outDim_unstableANN (lam : ℝ) (N L : ℕ) :
    (unstableANN lam N L).outDim = 1 := by rcases L with _ | _ | _ | _ | k <;> rfl

/-- Depth of `unstableANN lam N L` equals `L` whenever `4 ≤ L`. -/
lemma length_unstableANN (lam : ℝ) (N : ℕ) {L : ℕ} (hL : 4 ≤ L) :
    (unstableANN lam N L).length = L := by
  obtain ⟨k, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = k + 4 := by omega
  subst hL_eq'; simp [unstableANN, unstableTailChain_length]

private lemma unstableTailChain_dimAt_le (lam : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∀ (k i : ℕ), i ≤ k + 3 → (unstableTailChain lam N k).dimAt i ≤ N
  | 0, i, hi => by interval_cases i <;> simp [unstableTailChain] <;> omega
  | k + 1, 0, _ => by simp [unstableTailChain]
  | k + 1, i + 1, hi => by
    simpa [unstableTailChain] using unstableTailChain_dimAt_le lam N hN k i (by omega)

private lemma unstableTailChain_hasPosDims (lam : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∀ k : ℕ, (unstableTailChain lam N k).HasPosDims
  | 0 => by simp [unstableTailChain]; omega
  | k + 1 => by simp [unstableTailChain, unstableTailChain_hasPosDims lam N hN k]; omega

/-- Every layer width of `unstableANN lam N L` is strictly positive for `4 ≤ L` and `2 ≤ N`. -/
lemma hasPosDims_unstableANN (lam : ℝ) {N L : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N) :
    (unstableANN lam N L).HasPosDims := by
  obtain ⟨k, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = k + 4 := by omega
  subst hL_eq'; simp [unstableANN, unstableTailChain_hasPosDims lam N hN k]

/-- Every layer dimension `Φ.dimAt i` of `unstableANN lam N L` is at most `N` for `4 ≤ L`,
`2 ≤ N`, and `i ≤ L`. -/
lemma dimAt_unstableANN_le (lam : ℝ) {N L : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    {i : ℕ} (hi : i ≤ L) : (unstableANN lam N L).dimAt i ≤ N := by
  obtain ⟨k, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = k + 4 := by omega
  subst hL_eq'; cases i with
  | zero => simp [unstableANN]; omega
  | succ i' => simpa [unstableANN] using unstableTailChain_dimAt_le lam N hN k i' (by omega)

private lemma matrix_of_apply {m n : ℕ} (f : Fin m → Fin n → ℝ) (r : Fin m) (c : Fin n) :
    Matrix.of f r c = f r c := rfl

private lemma layerAt_weight_cases {m n m' n' : ℕ} (L : AffineLayer m n)
    (hm : m' = m) (hn : n' = n) (L' : AffineLayer m' n')
    (hL : L' = hm ▸ hn ▸ L) (r : Fin n') (c : Fin m') (lam : ℝ)
    (h : ∀ (r₀ : Fin n) (c₀ : Fin m), L.weight r₀ c₀ = 0 ∨ L.weight r₀ c₀ = 1 ∨
      L.weight r₀ c₀ = -1 ∨ L.weight r₀ c₀ = lam) :
    L'.weight r c = 0 ∨ L'.weight r c = 1 ∨ L'.weight r c = -1 ∨ L'.weight r c = lam := by
  subst hm hn hL; exact h r c

private lemma weight_bound_cases {lam w : ℝ} (hlam : 1 ≤ lam)
    (hw_cases : w = 0 ∨ w = 1 ∨ w = -1 ∨ w = lam) (hw0 : w ≠ 0) : 1 ≤ |w| ∧ |w| ≤ lam := by
  rcases hw_cases with rfl | rfl | rfl | rfl
  · exact absurd rfl hw0
  · norm_num; linarith
  · norm_num; linarith
  · rw [abs_of_nonneg (by linarith)]; exact ⟨hlam, le_rfl⟩

private lemma unstableTailChain_weight_bounds {lam : ℝ} (hlam : 1 ≤ lam) (N : ℕ) :
    ∀ (k j : ℕ) (r : Fin ((unstableTailChain lam N k).dimAt (j + 1)))
      (c : Fin ((unstableTailChain lam N k).dimAt j)),
      ((unstableTailChain lam N k).layerAt j).weight r c ≠ 0 →
      1 ≤ |((unstableTailChain lam N k).layerAt j).weight r c| ∧
        |((unstableTailChain lam N k).layerAt j).weight r c| ≤ lam
  | 0, 0, r, c, hw => weight_bound_cases hlam
      (layerAt_weight_cases (unstablePenult₂Layer lam N) rfl rfl _ rfl r c lam fun r₀ c₀ ↦ by
        simp only [unstablePenult₂Layer, Matrix.of_apply]; split_ifs <;> simp) hw
  | 0, 1, r, c, hw => weight_bound_cases hlam
      (layerAt_weight_cases (unstablePenult₁Layer lam) rfl rfl _ rfl r c lam fun r₀ c₀ ↦ by
        simp only [unstablePenult₁Layer, Matrix.of_apply]; split_ifs <;> simp) hw
  | 0, 2, r, c, hw => weight_bound_cases hlam
      (layerAt_weight_cases unstableLastLayer rfl rfl _ rfl r c lam fun r₀ c₀ ↦ by
        simp only [unstableLastLayer, Matrix.of_apply]; split_ifs <;> simp) hw
  | 0, j + 3, _, _, hw => by
      simp only [unstableTailChain, ANNChain.layerAt] at hw; exact absurd rfl hw
  | k + 1, 0, r, c, hw => weight_bound_cases hlam
      (layerAt_weight_cases (unstableMidLayer lam N) rfl rfl _ rfl r c lam fun r₀ c₀ ↦ by
        simp only [unstableMidLayer, Matrix.of_apply]; split_ifs <;> simp) hw
  | k + 1, j + 1, r, c, hw => unstableTailChain_weight_bounds hlam N k j r c hw

/-- Every nonzero weight `w` of `unstableANN lam N L` satisfies `1 ≤ |w| ≤ lam` when `1 ≤ lam`
and `4 ≤ L`. -/
theorem unstableANN_weight_bounds {lam : ℝ} (hlam : 1 ≤ lam) {N L : ℕ} (hL : 4 ≤ L)
    (j : ℕ) (r : Fin ((unstableANN lam N L).dimAt (j + 1)))
    (c : Fin ((unstableANN lam N L).dimAt j))
    (hw : ((unstableANN lam N L).layerAt j).weight r c ≠ 0) :
    1 ≤ |((unstableANN lam N L).layerAt j).weight r c| ∧
      |((unstableANN lam N L).layerAt j).weight r c| ≤ lam := by
  obtain ⟨k, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = k + 4 := by omega
  subst hL_eq'; cases j with
  | zero =>
    exact weight_bound_cases hlam
      (layerAt_weight_cases (unstableFirstLayer lam N) rfl rfl _ rfl r c lam fun r₀ c₀ ↦ by
        simp only [unstableFirstLayer, Matrix.of_apply]; split_ifs <;> simp) hw
  | succ j' => exact unstableTailChain_weight_bounds hlam N k j' r c hw

private lemma sum_tail_const {N : ℕ} (hN : 2 ≤ N) (a : ℝ) :
    ∑ j : Fin N, (if j.val ≠ 0 then a else 0) = ((N - 1 : ℕ) : ℝ) * a := by
  cases N with | zero => omega | succ M => rw [Fin.sum_univ_succ]; simp

private lemma unstableTailChain_realize {lam : ℝ} (hlam : 1 ≤ lam) {N : ℕ} (hN : 2 ≤ N) :
    ∀ (k : ℕ) (x₀ c : ℝ), 0 ≤ x₀ → 0 ≤ c → (unstableTailChain lam N k).realize relu
        (fun i : Fin N ↦ if i.val = 0 then x₀ else c) 0 = x₀
  | 0, x₀, c, hx₀, hc => by
    set c₂ : ℝ := ((N - 1 : ℕ) : ℝ) * (lam * c); have hc₂ : 0 ≤ c₂ := by positivity
    have hact2 : multidimAct relu ((unstablePenult₂Layer lam N).eval
        (fun i : Fin N ↦ if i.val = 0 then x₀ else c)) =
        fun r : Fin 2 ↦ if r = 0 then x₀ else c₂ := by
      ext r; fin_cases r
      · change relu ((unstablePenult₂Layer lam N).eval
            (fun i : Fin N ↦ if i.val = 0 then x₀ else c) 0) = x₀
        cases N with | zero => omega | succ M =>
          simp [unstablePenult₂Layer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_succ, relu_eq_self_of_nonneg hx₀]
      · change relu ((unstablePenult₂Layer lam N).eval
            (fun i : Fin N ↦ if i.val = 0 then x₀ else c) 1) = c₂
        have h1 : (unstablePenult₂Layer lam N).eval
            (fun i : Fin N ↦ if i.val = 0 then x₀ else c) 1 = c₂ := by
          simp only [unstablePenult₂Layer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
            Matrix.of_apply, Pi.zero_apply, add_zero, Fin.isValue, Fin.one_eq_zero_iff,
            Nat.reduceEqDiff, false_and, ↓reduceIte, true_and]
          convert sum_tail_const hN (lam * c) using 2 with j
          by_cases hj : j.val = 0 <;> simp [hj]
        rw [h1, relu_eq_self_of_nonneg hc₂]
    have hact1 : multidimAct relu ((unstablePenult₁Layer lam).eval
        (fun r : Fin 2 ↦ if r = 0 then x₀ else c₂)) =
        fun r : Fin 2 ↦ if r = 0 then x₀ + lam * c₂ else lam * c₂ := by
      ext r; fin_cases r <;> simp [unstablePenult₁Layer, AffineLayer.eval_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, relu_eq_self_of_nonneg (by positivity : 0 ≤ x₀ + lam * c₂),
        relu_eq_self_of_nonneg (by positivity : 0 ≤ lam * c₂)]
    rw [unstableTailChain, ANNChain.realize_cons, hact2, ANNChain.realize_cons, hact1]
    simp only [ANNChain.realize_single, unstableLastLayer, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply, add_zero,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]; ring
  | k + 1, x₀, c, hx₀, hc => by
    have hlam0 : 0 ≤ lam := by linarith
    set c' : ℝ := ((N - 1 : ℕ) : ℝ) * (lam * c); have hc' : 0 ≤ c' := by positivity
    have hact : multidimAct relu ((unstableMidLayer lam N).eval
        (fun i : Fin N ↦ if i.val = 0 then x₀ else c)) =
        fun i : Fin N ↦ if i.val = 0 then x₀ else c' := by
      ext i; simp only [multidimAct_apply]; by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]; have hrow0 : (unstableMidLayer lam N).eval
            (fun j : Fin N ↦ if j.val = 0 then x₀ else c) i = x₀ := by
          simp only [unstableMidLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
            Matrix.of_apply, Pi.zero_apply, add_zero, hi, true_and]
          cases N with | zero => omega | succ M => rw [Fin.sum_univ_succ]; simp
        rw [hrow0, relu_eq_self_of_nonneg hx₀]
      · simp only [hi, ↓reduceIte]; have hrow : (unstableMidLayer lam N).eval
            (fun j : Fin N ↦ if j.val = 0 then x₀ else c) i = c' := by
          simp only [unstableMidLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
            Matrix.of_apply, Pi.zero_apply, add_zero, hi, false_and, ↓reduceIte, ne_eq,
            not_false_eq_true, true_and]
          convert sum_tail_const hN (lam * c) using 2 with j
          by_cases hj : j.val = 0 <;> simp [hj]
        rw [hrow, relu_eq_self_of_nonneg hc']
    rw [unstableTailChain, ANNChain.realize_cons, hact]
    exact unstableTailChain_realize hlam hN k x₀ c' hx₀ hc'

/-- In exact arithmetic, `unstableANN lam N L` realizes the identity `x ↦ x` on `[0, ∞)`
whenever `4 ≤ L`, `2 ≤ N`, and `1 ≤ lam`. -/
theorem unstableANN_realize {lam : ℝ} (hlam : 1 ≤ lam) {N L : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    (x : Fin (unstableANN lam N L).inDim → ℝ) (hx : 0 ≤ x ⟨0, by simp⟩) :
    (unstableANN lam N L).realize relu x ⟨0, by simp⟩ = x ⟨0, by simp⟩ := by
  obtain ⟨k, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = k + 4 := by omega
  subst hL_eq'; let x' : Fin 1 → ℝ := x; have hlam0 : 0 ≤ lam := by linarith
  have hact : multidimAct relu ((unstableFirstLayer lam N).eval x') =
      fun i : Fin N ↦ if i.val = 0 then x' 0 else lam * x' 0 := by
    ext i; by_cases hi : i.val = 0
    · simp only [unstableFirstLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        hi, ↓reduceIte, multidimAct_apply, matrix_of_apply, Fin.sum_univ_one,
        Fin.isValue, Pi.zero_apply, add_zero, one_mul]
      exact relu_eq_self_of_nonneg hx
    · simp only [unstableFirstLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        hi, ↓reduceIte, multidimAct_apply, matrix_of_apply, Fin.sum_univ_one,
        Fin.isValue, Pi.zero_apply, add_zero]
      exact relu_eq_self_of_nonneg (mul_nonneg hlam0 hx)
  change (unstableTailChain lam N k).realize relu
    (multidimAct relu ((unstableFirstLayer lam N).eval x')) 0 = x' 0
  rw [hact]; exact unstableTailChain_realize hlam hN k (x' 0) (lam * x' 0) hx (mul_nonneg hlam0 hx)

private lemma evalFP_lam_tail_row {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    {a x₀ c : ℝ} (ha_mem : a ∈ fpGrid 2 53 eMin eMax)
    (hx₀ : x₀ ∈ fpGrid 2 53 eMin eMax) (hc : c ∈ fpGrid 2 53 eMin eMax) (M : ℕ) :
    flAdd (flRowSum flAdd fun i : Fin (M + 2) ↦
      flMul (if ¬i.val = 0 then a else 0) (if i.val = 0 then x₀ else c)) 0 =
      flRowSum flAdd (fun _ : Fin (M + 1) ↦ flMul a c) := by
  have hp_mem := (hMul a c ha_mem hc).1; have hvec : (fun i : Fin (M + 2) ↦
      flMul (if ¬i.val = 0 then a else 0) (if i.val = 0 then x₀ else c)) =
      Fin.cons (0 : ℝ) (fun _ : Fin (M + 1) ↦ flMul a c) := by
    ext i; cases i using Fin.cases with
    | zero => simp [flMul_zero_left_of_mem hMul hx₀] | succ _ => simp
  rw [hvec, flRowSum_cons_zero hAdd M _ (fun _ ↦ hp_mem),
    flAdd_zero_right_of_mem hAdd (flRowSum_mem_fpGrid hAdd _ (fun _ ↦ hp_mem))]

private lemma evalFP_unstable_zero_act {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    {m n : ℕ} (L : AffineLayer m n) (hbias : L.bias = 0)
    (hW : ∀ j i, L.weight j i ∈ fpGrid 2 53 eMin eMax) :
    multidimAct relu (AffineLayer.evalFP flAdd flMul L 0) = 0 := by
  rw [evalFP_zero_vec hAdd hMul L hbias hW]; ext j; simp [relu_zero]

private lemma unstableTailChain_realizeFP_zero {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    (h1 : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax)
    {a : ℝ} (ha_mem : a ∈ fpGrid 2 53 eMin eMax) (N : ℕ) :
    ∀ (k : ℕ), ANNChain.realizeFP flAdd flMul relu (unstableTailChain a N k) 0 0 = 0
  | 0 => by
    have hw2 : ∀ j i, (unstablePenult₂Layer a N).weight j i ∈ fpGrid 2 53 eMin eMax :=
      fun j i ↦ mem_fpGrid_of_cases h1 ha_mem (by
        simp only [unstablePenult₂Layer, Matrix.of_apply]; split_ifs <;> simp)
    have hw1 : ∀ j i, (unstablePenult₁Layer a).weight j i ∈ fpGrid 2 53 eMin eMax :=
      fun j i ↦ mem_fpGrid_of_cases h1 ha_mem (by
        simp only [unstablePenult₁Layer, Matrix.of_apply]; split_ifs <;> simp)
    have hw0 : ∀ j i, unstableLastLayer.weight j i ∈ fpGrid 2 53 eMin eMax :=
      fun j i ↦ mem_fpGrid_of_cases h1 ha_mem (by
        simp only [unstableLastLayer, Matrix.of_apply]; split_ifs <;> simp)
    rw [unstableTailChain, ANNChain.realizeFP_cons,
      evalFP_unstable_zero_act hAdd hMul _ rfl hw2, ANNChain.realizeFP_cons,
      evalFP_unstable_zero_act hAdd hMul _ rfl hw1, ANNChain.realizeFP_single,
      evalFP_zero_vec hAdd hMul _ rfl hw0, Pi.zero_apply]
  | k + 1 => by
    have hwm : ∀ j i, (unstableMidLayer a N).weight j i ∈ fpGrid 2 53 eMin eMax :=
      fun j i ↦ mem_fpGrid_of_cases h1 ha_mem (by
        simp only [unstableMidLayer, Matrix.of_apply]; split_ifs <;> simp)
    rw [unstableTailChain, ANNChain.realizeFP_cons, evalFP_unstable_zero_act hAdd hMul _ rfl hwm]
    exact unstableTailChain_realizeFP_zero hAdd hMul h1 ha_mem N k

private lemma evalFP_unstablePenult₂ {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    (h1 : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax) {a x₀ c : ℝ} (ha : a ∈ fpGrid 2 53 eMin eMax)
    (hx₀ : x₀ ∈ fpGrid 2 53 eMin eMax) (hx₀_pos : 0 < x₀)
    (hc : c ∈ fpGrid 2 53 eMin eMax) (M : ℕ)
    (hy_pos : 0 < flRowSum flAdd (fun _ : Fin (M + 1) ↦ flMul a c)) :
    multidimAct relu (AffineLayer.evalFP flAdd flMul (unstablePenult₂Layer a (M + 2))
      (fun i : Fin (M + 2) ↦ if i.val = 0 then x₀ else c)) = fun r : Fin 2 ↦ if r = 0 then x₀ else
        flRowSum flAdd (fun _ : Fin (M + 1) ↦ flMul a c) := by
  set v : Fin (M + 2) → ℝ := fun i ↦ if i.val = 0 then x₀ else c
  have hv : ∀ i, v i ∈ fpGrid 2 53 eMin eMax := fun i ↦ by dsimp [v]; split_ifs <;> assumption
  ext r; fin_cases r
  · change relu (AffineLayer.evalFP flAdd flMul (unstablePenult₂Layer a (M + 2)) v 0) = x₀
    rw [evalFP_apply]; simp only [unstablePenult₂Layer, Matrix.of_apply, Pi.zero_apply,
      Fin.isValue, true_and, zero_ne_one, false_and, ↓reduceIte]
    have hv0 : v 0 = x₀ := rfl
    rw [evalFP_unit0_row hAdd hMul h1 v hv, hv0, relu_eq_self_of_nonneg (le_of_lt hx₀_pos)]
  · change relu (AffineLayer.evalFP flAdd flMul (unstablePenult₂Layer a (M + 2)) v 1) = _
    rw [evalFP_apply]; simp only [unstablePenult₂Layer, Matrix.of_apply, Pi.zero_apply,
      Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte]
    rw [evalFP_lam_tail_row hAdd hMul ha hx₀ hc M, relu_eq_self_of_nonneg (le_of_lt hy_pos)]; simp

private lemma evalFP_unstableMid {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    (h1 : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax) {a x₀ c : ℝ} (ha : a ∈ fpGrid 2 53 eMin eMax)
    (hx₀ : x₀ ∈ fpGrid 2 53 eMin eMax) (hx₀_pos : 0 < x₀)
    (hc : c ∈ fpGrid 2 53 eMin eMax) (M : ℕ)
    (hc'_pos : 0 < flRowSum flAdd (fun _ : Fin (M + 1) ↦ flMul a c)) :
    multidimAct relu (AffineLayer.evalFP flAdd flMul (unstableMidLayer a (M + 2))
      (fun i : Fin (M + 2) ↦ if i.val = 0 then x₀ else c)) =
      fun i : Fin (M + 2) ↦ if i.val = 0 then x₀ else
        flRowSum flAdd (fun _ : Fin (M + 1) ↦ flMul a c) := by
  set v : Fin (M + 2) → ℝ := fun i ↦ if i.val = 0 then x₀ else c
  have hv : ∀ i, v i ∈ fpGrid 2 53 eMin eMax := fun i ↦ by dsimp [v]; split_ifs <;> assumption
  ext i; simp only [multidimAct_apply]; by_cases hi : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hi; simp only [Fin.val_zero, ↓reduceIte]
    rw [evalFP_apply]; simp only [unstableMidLayer, Matrix.of_apply, Pi.zero_apply,
      Fin.val_zero, true_and, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    rw [evalFP_unit0_row hAdd hMul h1 v hv]; simp [v, relu_eq_self_of_nonneg (le_of_lt hx₀_pos)]
  · simp only [hi, ↓reduceIte]
    rw [evalFP_apply]; simp only [unstableMidLayer, Matrix.of_apply, Pi.zero_apply,
      hi, false_and, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    rw [evalFP_lam_tail_row hAdd hMul ha hx₀ hc M, relu_eq_self_of_nonneg (le_of_lt hc'_pos)]

private lemma evalFP_unstablePenult₁ {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    (h1 : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax) {a x₀ y : ℝ} (hx₀ : x₀ ∈ fpGrid 2 53 eMin eMax)
    (hz_mem : flMul a y ∈ fpGrid 2 53 eMin eMax) (hz_pos : 0 < flMul a y)
    (habsorb : flAdd x₀ (flMul a y) = flMul a y) :
    multidimAct relu (AffineLayer.evalFP flAdd flMul (unstablePenult₁Layer a)
      (fun r : Fin 2 ↦ if r = 0 then x₀ else y)) = fun _ : Fin 2 ↦ flMul a y := by
  ext r; fin_cases r
  · change relu (flAdd (flAdd (flMul 1 x₀) (flMul a y)) 0) = flMul a y
    rw [flMul_one_left_of_mem h1 hMul hx₀, habsorb, flAdd_zero_right_of_mem hAdd hz_mem,
      relu_eq_self_of_nonneg (le_of_lt hz_pos)]
  · change relu (flAdd (flAdd (flMul 0 x₀) (flMul a y)) 0) = flMul a y
    rw [flMul_zero_left_of_mem hMul hx₀, flAdd_zero_left_of_mem hAdd hz_mem,
      flAdd_zero_right_of_mem hAdd hz_mem, relu_eq_self_of_nonneg (le_of_lt hz_pos)]

private noncomputable def unstableStep (flAdd flMul : ℝ → ℝ → ℝ) (a : ℝ) (M : ℕ) (c : ℝ) : ℝ :=
  flRowSum flAdd (fun _ : Fin (M + 1) ↦ flMul a c)

private lemma unstableStep_props {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax) {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul) (M : ℕ)
    {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax) (hc_pos : 0 < c) :
    unstableStep flAdd flMul a M c ∈ fpGrid 2 53 eMin eMax ∧
      0 < unstableStep flAdd flMul a M c ∧ c ≤ unstableStep flAdd flMul a M c := by
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  have hmul_pos := flMul_twoPow_pos hr ha heMin heMax hMul hc_mem hc_pos
  have hp_mem : flMul a c ∈ fpGrid 2 53 eMin eMax := (hMul a c ha_mem hc_mem).1
  have hge := flRowSum_const_ge_first hAdd hp_mem (le_of_lt hmul_pos.1) M
  refine ⟨flRowSum_mem_fpGrid hAdd _ (fun _ ↦ hp_mem),
    lt_of_lt_of_le hmul_pos.1 hge, le_trans hmul_pos.2 hge⟩

private lemma unstableTailChain_realizeFP_of_absorb {M : ℕ} {r : ℤ} (hr : 0 ≤ r)
    {a : ℝ} (ha : a = (2 : ℝ) ^ r) {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {flAdd flMul : ℝ → ℝ → ℝ} (hAdd : IsFPAdd2_53 eMin eMax flAdd)
    (hMul : IsFPMul2_53 eMin eMax flMul) {x₀ : ℝ} (hx₀_mem : x₀ ∈ fpGrid 2 53 eMin eMax)
    (hx₀_pos : 0 < x₀) :
    ∀ (k : ℕ) {c : ℝ}, c ∈ fpGrid 2 53 eMin eMax → 0 < c →
      flAdd x₀ (flMul a (Nat.iterate (unstableStep flAdd flMul a M) (k + 1) c)) =
        flMul a (Nat.iterate (unstableStep flAdd flMul a M) (k + 1) c) →
      ANNChain.realizeFP flAdd flMul relu (unstableTailChain a (M + 2) k)
        (fun i : Fin (M + 2) ↦ if i.val = 0 then x₀ else c) 0 = 0
  | 0, c, hc_mem, hc_pos, habsorb => by
    have h1_mem : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax :=
      two_zpow_mem_fpGrid (by decide) heMin (by omega)
    have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
      ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
    have hs := unstableStep_props hr ha heMin heMax hAdd hMul M hc_mem hc_pos
    change flAdd x₀ (flMul a (unstableStep flAdd flMul a M c)) =
      flMul a (unstableStep flAdd flMul a M c) at habsorb
    set y : ℝ := unstableStep flAdd flMul a M c
    set z : ℝ := flMul a y
    have hz_mem : z ∈ fpGrid 2 53 eMin eMax := (hMul a y ha_mem hs.1).1
    have hz_pos : 0 < z := (flMul_twoPow_pos hr ha heMin heMax hMul hs.1 hs.2.1).1
    rw [unstableTailChain, ANNChain.realizeFP_cons,
      evalFP_unstablePenult₂ hAdd hMul h1_mem ha_mem hx₀_mem hx₀_pos hc_mem M hs.2.1,
      show flRowSum flAdd (fun _ : Fin (M + 1) ↦ flMul a c) = y from rfl,
      ANNChain.realizeFP_cons,
      evalFP_unstablePenult₁ hAdd hMul h1_mem hx₀_mem hz_mem hz_pos habsorb]
    simp only [ANNChain.realizeFP_single, evalFP_apply, unstableLastLayer, Matrix.of_apply,
      Pi.zero_apply]
    have hneg_z : flMul (-1) z = -z := isNearestIn_self_eq (neg_mem_fpGrid hz_mem)
      (by simpa using hMul (-1) z (neg_mem_fpGrid h1_mem) hz_mem)
    have hcancel : flAdd z (-z) = 0 := isNearestIn_self_eq (zero_mem_fpGrid 2 53 eMin eMax)
      (by simpa using hAdd z (-z) hz_mem (neg_mem_fpGrid hz_mem))
    have hlast_sum : flRowSum flAdd (fun i : Fin 2 ↦
        flMul (if i = 0 then (1 : ℝ) else -1) z) = flAdd z (flMul (-1) z) := by
      change flAdd (flMul 1 z) (flMul (-1) z) = flAdd z (flMul (-1) z)
      rw [flMul_one_left_of_mem h1_mem hMul hz_mem]
    rw [hlast_sum, hneg_z, hcancel, flAdd_zero_right_of_mem hAdd (zero_mem_fpGrid 2 53 eMin eMax)]
  | k + 1, c, hc_mem, hc_pos, habsorb => by
    have h1_mem : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax :=
      two_zpow_mem_fpGrid (by decide) heMin (by omega)
    have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
      ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
    have hs := unstableStep_props hr ha heMin heMax hAdd hMul M hc_mem hc_pos
    rw [Function.iterate_succ_apply] at habsorb
    rw [unstableTailChain, ANNChain.realizeFP_cons,
      evalFP_unstableMid hAdd hMul h1_mem ha_mem hx₀_mem hx₀_pos hc_mem M hs.2.1]
    exact unstableTailChain_realizeFP_of_absorb hr ha heMin heMax hAdd hMul hx₀_mem hx₀_pos
      k hs.1 hs.2.1 habsorb

private lemma unstableStep_max {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax) {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul) (M : ℕ) :
    unstableStep flAdd flMul a M (maxFpGrid 2 53 eMax) = maxFpGrid 2 53 eMax := by
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  have hmax_mem := maxFpGrid_mem_fpGrid (b := 2) (p := 53) (eMin := eMin) (eMax := eMax)
    le_rfl (by decide) (by omega)
  have hfm := flMul_twoPow_pos hr ha heMin heMax hMul hmax_mem (maxFpGrid_two_53_pos eMax)
  have hmax_eq : flMul a (maxFpGrid 2 53 eMax) = maxFpGrid 2 53 eMax :=
    le_antisymm (le_maxFpGrid_of_mem_fpGrid le_rfl (hMul a _ ha_mem hmax_mem).1) hfm.2
  rw [unstableStep, show (fun _ : Fin (M + 1) ↦ flMul a (maxFpGrid 2 53 eMax)) =
    fun _ ↦ maxFpGrid 2 53 eMax from funext fun _ ↦ hmax_eq]
  exact flRowSum_max_repeat hAdd (by omega) M

private lemma unstableStep_ge_two_mul_or_max {M : ℕ} (hM : 1 ≤ M) {r : ℤ} (hr : 0 ≤ r)
    {a : ℝ} (ha : a = (2 : ℝ) ^ r) {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {flAdd flMul : ℝ → ℝ → ℝ} (hAdd : IsFPAdd2_53 eMin eMax flAdd)
    (hMul : IsFPMul2_53 eMin eMax flMul) {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax)
    (hc_pos : 0 < c) :
    unstableStep flAdd flMul a M c = maxFpGrid 2 53 eMax ∨
      2 * a * c ≤ unstableStep flAdd flMul a M c := by
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  set p : ℝ := flMul a c
  have hp_mem : p ∈ fpGrid 2 53 eMin eMax := (hMul a c ha_mem hc_mem).1
  have hp_pos : 0 < p := (flMul_twoPow_pos hr ha heMin heMax hMul hc_mem hc_pos).1
  rw [unstableStep, flRowSum_const_eq_flAddRepeat hAdd hp_mem M]
  have hmono : flAdd p p ≤ flAddRepeat flAdd p (M + 1) := by
    simpa [flAddRepeat, flAdd_zero_left_of_mem hAdd hp_mem] using
      flAddRepeat_mono hAdd hp_mem (le_of_lt hp_pos) (by omega : 2 ≤ M + 1)
  rcases flAdd_double_eq_or_max (by omega) hAdd hp_mem hp_pos with h2max | h2eq
  · left; exact flAddRepeat_max hAdd hp_mem (le_of_lt hp_pos) (by omega : 2 ≤ M + 1)
      (by simpa [flAddRepeat, flAdd_zero_left_of_mem hAdd hp_mem] using h2max)
  · rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul hc_mem hc_pos with hp_max | ⟨hp_eq, _⟩
    · left; rw [show p = maxFpGrid 2 53 eMax from hp_max]
      rw [← flRowSum_const_eq_flAddRepeat hAdd (hp_max ▸ hp_mem) M]
      exact flRowSum_max_repeat hAdd (by omega) M
    · right; linarith

private lemma unstableStep_ge_pow_or_max {eMin eMax eBase : ℤ} {r : ℤ} (hr : 0 ≤ r) {a : ℝ}
    (ha : a = (2 : ℝ) ^ r) (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {flAdd flMul : ℝ → ℝ → ℝ} (hAdd : IsFPAdd2_53 eMin eMax flAdd)
    (hMul : IsFPMul2_53 eMin eMax flMul) {M : ℕ} {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax)
    (hc_pos : 0 < c) (hc_ge : (2 : ℝ) ^ eBase ≤ c) {bExp : ℕ} (hb : bExp ≤ 51)
    (hM : 2 ^ bExp + 1 ≤ M + 1) :
    unstableStep flAdd flMul a M c = maxFpGrid 2 53 eMax ∨
      (2 : ℝ) ^ (eBase + r + (bExp : ℤ)) ≤ unstableStep flAdd flMul a M c := by
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  set p := flMul a c; have hp_mem : p ∈ fpGrid 2 53 eMin eMax := (hMul a c ha_mem hc_mem).1
  rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul hc_mem hc_pos with hp_max | ⟨hp_eq, _⟩
  · left; rw [unstableStep, show (fun _ : Fin (M + 1) ↦ p) = fun _ ↦ maxFpGrid 2 53 eMax from
      funext fun _ ↦ hp_max]; exact flRowSum_max_repeat hAdd (by omega) M
  · have hp_ge : (2 : ℝ) ^ (eBase + r) ≤ p := by
      dsimp only [p]
      rw [hp_eq, ha, add_comm eBase r, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left hc_ge (by positivity)
    rw [unstableStep, flRowSum_const_eq_flAddRepeat hAdd hp_mem M]
    exact flAddRepeat_ge_of_small_exp (by omega) hAdd hp_mem hp_ge hb hM

private lemma unstableStep_ge_or_max {M : ℕ} {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax) {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax) (hc_pos : 0 < c) :
    unstableStep flAdd flMul a M c = maxFpGrid 2 53 eMax ∨
      ((M + 1 : ℕ) : ℝ) * (1 - machineEps 2 53) ^ M * a * c ≤ unstableStep flAdd flMul a M c := by
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul hc_mem hc_pos with hp_max | ⟨hp_eq, _⟩
  · left; rw [unstableStep, show (fun _ : Fin (M + 1) ↦ flMul a c) = fun _ ↦ maxFpGrid 2 53 eMax
      from funext fun _ ↦ hp_max]; exact flRowSum_max_repeat hAdd (by omega) M
  · have hp_mem : flMul a c ∈ fpGrid 2 53 eMin eMax := (hMul a c ha_mem hc_mem).1
    have ha_pos : 0 < a := ha ▸ zpow_b_pos le_rfl r
    have hp_pos : 0 < flMul a c := by rw [hp_eq]; positivity
    rcases flRowSum_ge_or_max le_rfl (by decide) (by omega) hAdd M (fun _ : Fin (M + 1) ↦ flMul a c)
        hp_pos (fun _ ↦ hp_mem) (fun _ ↦ le_rfl) with hmax | hge
    · exact Or.inl hmax
    · right; dsimp only [unstableStep]; rw [hp_eq] at hge ⊢; linarith

private lemma log_threshold_to_pow_strict {L N : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    {r : ℤ} (hr : 0 ≤ r) {a ε : ℝ} (ha : a = (2 : ℝ) ^ r) (hε : ε = machineEps 2 53)
    (hlog : 54 ≤ (L - 3 : ℝ) * Real.logb 2 (N - 1) + (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε)) :
    (2 : ℝ) ^ (54 : ℕ) < ((N - 1 : ℕ) : ℝ) ^ (L - 3) * a ^ (L - 1) ∧
      2 ^ 54 < (N - 1) ^ (L - 3) * (2 ^ r.toNat) ^ (L - 1) := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num;
  have h2_ne : (2 : ℝ) ≠ 1 := by norm_num
  have ha_ge : 1 ≤ a := ha ▸ one_le_zpow₀ (by norm_num) hr
  have hε_eq : ε = (2 : ℝ) ^ (-53 : ℤ) := by rw [hε, machineEps_def]; norm_num [zpow_neg]
  have ha_eps_pos : 0 < a - 2 * ε := by rw [hε_eq]; norm_num [zpow_neg] at *; linarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
  rw [Real.rpow_add h2_pos] at hrpow
  have hterm1 : (2 : ℝ) ^ ((L - 3 : ℝ) * Real.logb 2 (N - 1)) = ((N - 1 : ℕ) : ℝ) ^ (L - 3) := by
    have hL3 : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← hL3, ← hN1, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rcases eq_or_ne N 2 with rfl | hN3
    · simp
    · rw [Real.rpow_logb h2_pos h2_ne (by exact_mod_cast Nat.sub_pos_of_lt (by omega : 1 < N))]
  have hterm2 : (2 : ℝ) ^ ((L - 1 : ℝ) * Real.logb 2 (a - 2 * ε)) = (a - 2 * ε) ^ (L - 1) := by
    have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← hL1, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast,
      Real.rpow_logb h2_pos h2_ne ha_eps_pos]
  rw [hterm1, hterm2] at hrpow
  have hpow_lt : (a - 2 * ε) ^ (L - 1) < a ^ (L - 1) :=
    pow_lt_pow_left₀ (by rw [hε_eq]; norm_num [zpow_neg]) (le_of_lt ha_eps_pos) (by omega)
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) ^ (L - 3) :=
    pow_pos (by exact_mod_cast (by omega : 0 < N - 1)) _
  have hstrict : (2 : ℝ) ^ (54 : ℕ) < ((N - 1 : ℕ) : ℝ) ^ (L - 3) * a ^ (L - 1) := by
    calc (2 : ℝ) ^ (54 : ℕ) = (2 : ℝ) ^ (54 : ℝ) := (Real.rpow_natCast 2 54).symm
      _ ≤ ((N - 1 : ℕ) : ℝ) ^ (L - 3) * (a - 2 * ε) ^ (L - 1) := hrpow
      _ < ((N - 1 : ℕ) : ℝ) ^ (L - 3) * a ^ (L - 1) := mul_lt_mul_of_pos_left hpow_lt hN1_pos
  have ha_nat : a = ((2 ^ r.toNat : ℕ) : ℝ) := by
    rw [ha, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hr]
  refine ⟨hstrict, ?_⟩
  rw [ha_nat] at hstrict; exact_mod_cast hstrict

private def binRootAux (m target lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if mid ^ m ≤ target then binRootAux m target mid hi fuel else binRootAux m target lo mid fuel

private def checkSmallN0 (m r : ℕ) : Bool :=
  let target := 2 ^ (54 - r * (m + 2))
  let n0 := binRootAux m target 1 (2 ^ 20) 20
  decide ((n0 - 1) ^ m ≤ target) && decide (target < n0 ^ m) &&
    decide (2 ^ 107 ≤ n0 ^ m * 2 ^ (r * (m + 2)) * (2 ^ 53 - (n0 - 1) * m))

private lemma small_n0_table_ok :
    (List.range 51).all (fun i ↦
      (List.range 11).all (fun r ↦
        if r * (i + 5) < 54 then checkSmallN0 (i + 3) r else true)) = true := by decide

private lemma small_case_factor_bound {n m r : ℕ} (hm3 : 3 ≤ m) (hm53 : m ≤ 53)
    (hn2 : 2 ≤ n) (hn_lt : n < 2 ^ 20) (hgt : 2 ^ 54 < n ^ m * (2 ^ r) ^ (m + 2)) :
    (2 : ℝ) ^ (54 : ℕ) ≤
      (n : ℝ) ^ m * (1 - machineEps 2 53) ^ ((n - 1) * m) * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by
  have hε_eq : machineEps 2 53 = (2 : ℝ) ^ (-53 : ℤ) := by rw [machineEps_def]; norm_num [zpow_neg]
  have hbern : 1 - ((n - 1) * m : ℕ) * machineEps 2 53 ≤ (1 - machineEps 2 53) ^ ((n - 1) * m) := by
    have hb := one_add_mul_le_pow
      (show (-2 : ℝ) ≤ -machineEps 2 53 by rw [hε_eq]; norm_num [zpow_neg]) ((n - 1) * m)
    rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb
  have hbern' : (1 : ℝ) - (2 : ℝ) ^ (-27 : ℤ) ≤ (1 - machineEps 2 53) ^ ((n - 1) * m) := by
    have hnm_le : (((n - 1) * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (26 : ℕ) := by
      have hnat : (n - 1) * m ≤ 2 ^ 26 :=
        Nat.le_trans (Nat.mul_le_mul (show n - 1 ≤ 2 ^ 20 by omega) hm53) (by decide)
      exact_mod_cast hnat
    have hprod : (((n - 1) * m : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ (2 : ℝ) ^ (-27 : ℤ) := by
      calc (((n - 1) * m : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
          ≤ (2 : ℝ) ^ (26 : ℕ) * (2 : ℝ) ^ (-53 : ℤ) :=
            mul_le_mul_of_nonneg_right hnm_le (by positivity)
        _ = (2 : ℝ) ^ (-27 : ℤ) := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1
    rw [hε_eq] at hbern ⊢; linarith
  by_cases hr54 : 54 ≤ r * (m + 2)
  · have hpow_r : (2 : ℝ) ^ (54 : ℕ) ≤ ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by
      have hnat : 2 ^ 54 ≤ (2 ^ r) ^ (m + 2) := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hr54
      exact_mod_cast hnat
    have hn_ge : (8 : ℝ) ≤ (n : ℝ) ^ m := by
      have hnat : 8 ≤ n ^ m := le_trans (by decide : 8 ≤ 2 ^ 3)
        (le_trans (Nat.pow_le_pow_right (by decide) hm3) (Nat.pow_le_pow_left hn2 m))
      exact_mod_cast hnat
    have h12 : (1 / 2 : ℝ) ≤ (1 - machineEps 2 53) ^ ((n - 1) * m) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-27 : ℤ) := by norm_num [zpow_neg]
      exact le_trans hhalf hbern'
    have h1 : (4 : ℝ) ≤ (n : ℝ) ^ m * (1 - machineEps 2 53) ^ ((n - 1) * m) := by nlinarith
    nlinarith
  · push Not at hr54
    have hr11 : r < 11 := by nlinarith
    have hchk : checkSmallN0 m r = true := by
      have h1 := List.all_eq_true.mp small_n0_table_ok (m - 3) (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr hr11)
      rw [show m - 3 + 5 = m + 2 by omega, ite_eq_left_iff.mpr fun h ↦ absurd hr54 h,
        show m - 3 + 3 = m by omega] at h2
      exact h2
    simp only [checkSmallN0, Bool.and_eq_true, decide_eq_true_eq] at hchk
    set target := 2 ^ (54 - r * (m + 2))
    set n0 := binRootAux m target 1 (2 ^ 20) 20
    obtain ⟨⟨hn0_lo, hn0_hi⟩, hn0_margin⟩ := hchk
    have hn0_le_n : n0 ≤ n := by
      have hnat : target < n ^ m := by
        by_contra hle; push Not at hle
        have hmul := Nat.mul_le_mul_right (2 ^ (r * (m + 2))) hle
        rw [← pow_add, Nat.sub_add_cancel (by omega), pow_mul] at hmul; omega
      by_contra hlt; push Not at hlt
      have hpow : n ^ m ≤ (n0 - 1) ^ m := Nat.pow_le_pow_left (by omega) m
      omega
    rcases eq_or_lt_of_le hn0_le_n with rfl | hn0_lt
    · have hnm_lt : (n0 - 1) * m < 2 ^ 53 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (show n0 - 1 ≤ 2 ^ 20 by omega) hm53) (by decide)
      have hreal : (2 : ℝ) ^ (107 : ℕ) ≤
          (n0 : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) *
            ((2 : ℝ) ^ (53 : ℕ) - (((n0 - 1) * m : ℕ) : ℝ)) := by
        have hsub_cast : ((2 ^ 53 - (n0 - 1) * m : ℕ) : ℝ) =
            (2 : ℝ) ^ (53 : ℕ) - (((n0 - 1) * m : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hnm_lt), Nat.cast_pow, Nat.cast_ofNat]
        have h_nat : (2 : ℝ) ^ (107 : ℕ) ≤
            ((n0 ^ m * 2 ^ (r * (m + 2)) * (2 ^ 53 - (n0 - 1) * m) : ℕ) : ℝ) := by
          exact_mod_cast hn0_margin
        rw [Nat.cast_mul, Nat.cast_mul, hsub_cast, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
          pow_mul] at h_nat
        simpa [Nat.cast_pow, Nat.cast_ofNat] using h_nat
      have hbern_scaled :
          (2 : ℝ) ^ (-53 : ℤ) * ((2 : ℝ) ^ (53 : ℕ) - (((n0 - 1) * m : ℕ) : ℝ)) ≤
            (1 - machineEps 2 53) ^ ((n0 - 1) * m) := by
        rw [mul_sub, ← zpow_natCast, ← zpow_add₀ (by norm_num),
          show (-53 : ℤ) + (53 : ℕ) = 0 by norm_num, zpow_zero, mul_comm, ← hε_eq]; exact hbern
      have hmul := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤
        (2 : ℝ) ^ (-53 : ℤ) by positivity)
      have hpow_107 : (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (107 : ℕ) = (2 : ℝ) ^ (54 : ℕ) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1
      have hpow_ge : (n0 : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) *
          ((2 : ℝ) ^ (-53 : ℤ) * ((2 : ℝ) ^ (53 : ℕ) - (((n0 - 1) * m : ℕ) : ℝ))) ≤
          (n0 : ℝ) ^ m * (1 - machineEps 2 53) ^ ((n0 - 1) * m) * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by
        have := mul_le_mul_of_nonneg_left hbern_scaled
          (show 0 ≤ (n0 : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) by positivity)
        linarith
      linarith
    · have hn0_pos_nat : 0 < n0 :=
        Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, show m ≠ 0 by omega] at hn0_hi
      have hn0_pos : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast hn0_pos_nat
      have hn0_le_20 : (n0 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by exact_mod_cast (by omega : n0 ≤ 2 ^ 20)
      have hratio : (1 : ℝ) + (2 : ℝ) ^ (-20 : ℤ) ≤ (n : ℝ) / (n0 : ℝ) := by
        have h1 : (1 : ℝ) + 1 / (n0 : ℝ) ≤ (n : ℝ) / (n0 : ℝ) := by
          rw [one_add_div (ne_of_gt hn0_pos)]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : n0 + 1 ≤
            n)) (le_of_lt hn0_pos)
        have h2 : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / (n0 : ℝ) := by
          rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]
          exact inv_anti₀ hn0_pos hn0_le_20
        linarith
      have hpow1 : (1 : ℝ) + (2 : ℝ) ^ (-20 : ℤ) ≤ ((n : ℝ) / (n0 : ℝ)) ^ m := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) / (n0 : ℝ) :=
          le_trans (by norm_num [zpow_neg]) hratio
        exact le_trans hratio (le_self_pow₀ hge1 (by omega : m ≠ 0))
      have hn_m : (1 + (2 : ℝ) ^ (-20 : ℤ)) * (n0 : ℝ) ^ m ≤ (n : ℝ) ^ m := by
        have hmul := mul_le_mul_of_nonneg_right hpow1 (by positivity : 0 ≤ (n0 : ℝ) ^ m)
        rwa [div_pow, div_mul_cancel₀ _ (ne_of_gt (pow_pos hn0_pos m))] at hmul
      have hprod_ge : (2 : ℝ) ^ (54 : ℕ) ≤
          (1 + (2 : ℝ) ^ (-20 : ℤ)) * (1 - (2 : ℝ) ^ (-27 : ℤ)) * (2 : ℝ) ^ (54 : ℕ) := by
        have hge1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * (1 - (2 : ℝ) ^ (-27 : ℤ)) := by
          norm_num [zpow_neg]
        nlinarith
      have hn0_real : (2 : ℝ) ^ (54 : ℕ) < (n0 : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by
        have hnat : 2 ^ 54 < n0 ^ m * (2 ^ r) ^ (m + 2) := by
          calc 2 ^ 54 = 2 ^ (54 - r * (m + 2)) * 2 ^ (r * (m + 2)) := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
            _ < n0 ^ m * 2 ^ (r * (m + 2)) := Nat.mul_lt_mul_of_pos_right hn0_hi (by positivity)
            _ = n0 ^ m * (2 ^ r) ^ (m + 2) := by rw [← pow_mul]
        exact_mod_cast hnat
      have h1_scaled : (1 + (2 : ℝ) ^ (-20 : ℤ)) * (2 : ℝ) ^ (54 : ℕ) ≤
          (n : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by
        calc (1 + (2 : ℝ) ^ (-20 : ℤ)) * (2 : ℝ) ^ (54 : ℕ)
            ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * ((n0 : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hn0_real) (by positivity)
          _ = ((1 + (2 : ℝ) ^ (-20 : ℤ)) * (n0 : ℝ) ^ m) * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by ring
          _ ≤ (n : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) :=
              mul_le_mul_of_nonneg_right hn_m (by positivity)
      have hmul := mul_le_mul h1_scaled hbern' (by norm_num [zpow_neg]) (by positivity)
      have hmul' : (1 + (2 : ℝ) ^ (-20 : ℤ)) * (1 - (2 : ℝ) ^ (-27 : ℤ)) * (2 : ℝ) ^ (54 : ℕ) ≤
          (n : ℝ) ^ m * (1 - machineEps 2 53) ^ ((n - 1) * m) * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by
        calc (1 + (2 : ℝ) ^ (-20 : ℤ)) * (1 - (2 : ℝ) ^ (-27 : ℤ)) * (2 : ℝ) ^ (54 : ℕ)
            = (1 + (2 : ℝ) ^ (-20 : ℤ)) * (2 : ℝ) ^ (54 : ℕ) * (1 - (2 : ℝ) ^ (-27 : ℤ)) := by ring
          _ ≤ (n : ℝ) ^ m * ((2 ^ r : ℕ) : ℝ) ^ (m + 2) *
              (1 - machineEps 2 53) ^ ((n - 1) * m) := hmul
          _ = (n : ℝ) ^ m * (1 - machineEps 2 53) ^ ((n - 1) * m) *
              ((2 ^ r : ℕ) : ℝ) ^ (m + 2) := by ring
      exact le_trans hprod_ge hmul'

private lemma unstable_z_absorb_of_pos_exp_or_five_le {L M : ℕ} (hL : 4 ≤ L)
    {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {ε : ℝ} (hε : ε = machineEps 2 53)
    (hlog : 54 ≤ (L - 3 : ℝ) * Real.logb 2 (M + 1) + (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε))
    (hrL : 1 ≤ r ∨ 5 ≤ L) {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    {x₀ : ℝ} (hx₀_mem : x₀ ∈ fpGrid 2 53 eMin eMax) (hx₀_pos : 0 < x₀) :
    let y := Nat.iterate (unstableStep flAdd flMul a M) (L - 3) (flMul a x₀)
    flMul a y = maxFpGrid 2 53 eMax ∨ (2 : ℝ) ^ (Int.log 2 x₀ + 54) ≤ flMul a y := by
  set e₀ := Int.log 2 x₀
  have hx₀_ge : (2 : ℝ) ^ e₀ ≤ x₀ := Int.zpow_log_le_self (by decide) hx₀_pos
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  set c₀ := flMul a x₀
  have hc₀_mem : c₀ ∈ fpGrid 2 53 eMin eMax := (hMul a x₀ ha_mem hx₀_mem).1
  have hc₀_pos : 0 < c₀ := (flMul_twoPow_pos hr ha heMin heMax hMul hx₀_mem hx₀_pos).1
  have hlog' : 54 ≤ (L - 3 : ℝ) * Real.logb 2 ((M + 2 : ℕ) - 1) +
      (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε) := by
    rw [show ((M + 2 : ℕ) : ℝ) - 1 = (M : ℝ) + 1 by push_cast; ring]; exact hlog
  obtain ⟨hpow_real, hpow_nat⟩ :=
    log_threshold_to_pow_strict hL (by omega : 2 ≤ M + 2) hr ha hε hlog'
  rw [show M + 2 - 1 = M + 1 by omega] at hpow_real hpow_nat
  have hiter : ∀ j, Nat.iterate (unstableStep flAdd flMul a M) j c₀ ∈ fpGrid 2 53 eMin eMax ∧
      0 < Nat.iterate (unstableStep flAdd flMul a M) j c₀ := by
    intro j; induction j with
    | zero => exact ⟨hc₀_mem, hc₀_pos⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(unstableStep_props hr ha heMin heMax hAdd hMul M ih.1 ih.2).1,
        (unstableStep_props hr ha heMin heMax hAdd hMul M ih.1 ih.2).2.1⟩
  have hmono : ∀ i j, i ≤ j →
      Nat.iterate (unstableStep flAdd flMul a M) i c₀ ≤
        Nat.iterate (unstableStep flAdd flMul a M) j c₀ := by
    intro i j hij; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij; induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact le_trans ih (unstableStep_props hr ha heMin heMax hAdd hMul M
        (hiter (i + d)).1 (hiter (i + d)).2).2.2
  have hmax_mono : ∀ i j, i ≤ j →
      Nat.iterate (unstableStep flAdd flMul a M) i c₀ = maxFpGrid 2 53 eMax →
      Nat.iterate (unstableStep flAdd flMul a M) j c₀ = maxFpGrid 2 53 eMax := fun i j hij hm ↦
    le_antisymm (le_maxFpGrid_of_mem_fpGrid le_rfl (hiter j).1) (hm ▸ hmono i j hij)
  have hfin : ∀ {y : ℝ}, y ∈ fpGrid 2 53 eMin eMax → 0 < y →
      (y = maxFpGrid 2 53 eMax ∨ (2 : ℝ) ^ (e₀ + 54 - r) ≤ y) →
      flMul a y = maxFpGrid 2 53 eMax ∨ (2 : ℝ) ^ (e₀ + 54) ≤ flMul a y := by
    intro y hy_mem hy_pos hdisj
    rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul hy_mem hy_pos with hmax | ⟨heq, _⟩
    · exact Or.inl hmax
    · rcases hdisj with rfl | hy_ge
      · left; exact isNearestIn_fpGrid_ge_maxFpGrid le_rfl (by decide) (by omega)
          (by have := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hr
              have := maxFpGrid_nonneg (p := 53) le_rfl eMax; rw [ha] at *; nlinarith)
          (hMul a _ ha_mem hy_mem)
      · right; rw [heq, ha]
        calc (2 : ℝ) ^ (e₀ + 54) = (2 : ℝ) ^ r * (2 : ℝ) ^ (e₀ + 54 - r) := by
              rw [← zpow_add₀ (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ r * y := mul_le_mul_of_nonneg_left hy_ge (by positivity)
  have hmul_pow : ∀ j, Nat.iterate (unstableStep flAdd flMul a M) j c₀ = maxFpGrid 2 53 eMax ∨
      a ^ (j + 1) * x₀ ≤ Nat.iterate (unstableStep flAdd flMul a M) j c₀ := by
    intro j; induction j with
    | zero =>
      rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul hx₀_mem hx₀_pos with hmax | ⟨heq, _⟩
      · exact Or.inl hmax
      · right; simpa [c₀, pow_one] using le_of_eq heq.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply']; set cur := Nat.iterate (unstableStep flAdd flMul a M) j c₀
      rcases ih with hmax | hge
      · left; rw [hmax]; exact unstableStep_max hr ha heMin heMax hAdd hMul M
      · rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul (hiter j).1 (hiter j).2 with
            hfm_max | ⟨hfm_eq, _⟩
        · left; have := (unstableStep_props hr ha heMin heMax hAdd hMul M (hiter j).1 (hiter j).2).1
          have := le_maxFpGrid_of_mem_fpGrid (b := 2) le_rfl this
          have := flRowSum_const_ge_first hAdd (hMul a cur ha_mem (hiter j).1).1
            (le_of_lt (flMul_twoPow_pos hr ha heMin heMax hMul (hiter j).1 (hiter j).2).1) M
          change flMul a cur ≤ unstableStep flAdd flMul a M cur at this; linarith
        · right; have hge_fm : a * cur ≤ unstableStep flAdd flMul a M cur := by
            rw [← hfm_eq]; exact flRowSum_const_ge_first hAdd (hMul a cur ha_mem (hiter j).1).1
              (le_of_lt (flMul_twoPow_pos hr ha heMin heMax hMul (hiter j).1 (hiter j).2).1) M
          have ha0 : 0 ≤ a := ha ▸ le_of_lt (zpow_b_pos le_rfl r)
          calc a ^ (j + 2) * x₀ = a * (a ^ (j + 1) * x₀) := by rw [pow_succ']; ring
            _ ≤ a * cur := mul_le_mul_of_nonneg_left hge ha0
            _ ≤ unstableStep flAdd flMul a M cur := hge_fm
  by_cases hM0 : M = 0
  · subst hM0; set y := Nat.iterate (unstableStep flAdd flMul a 0) (L - 3) c₀
    rcases hmul_pow (L - 3) with hy_max | hy_ge
    · exact hfin (hiter (L - 3)).1 (hiter (L - 3)).2 (Or.inl hy_max)
    · rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul (hiter (L - 3)).1 (hiter (L - 3)).2 with
          hz_max | ⟨hz_eq, _⟩
      · exact Or.inl hz_max
      · right; rw [hz_eq]
        have ha0 : 0 ≤ a := ha ▸ le_of_lt (zpow_b_pos le_rfl r)
        have ha_pow : a ^ (L - 1) = a * a ^ (L - 3 + 1) := by
          rw [show L - 1 = (L - 3 + 1) + 1 by omega, pow_succ']
        have h2pow : (2 : ℝ) ^ (54 : ℕ) ≤ a ^ (L - 1) := by simpa using le_of_lt hpow_real
        calc (2 : ℝ) ^ (e₀ + 54) = (2 : ℝ) ^ (54 : ℕ) * (2 : ℝ) ^ e₀ := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
          _ ≤ a ^ (L - 1) * x₀ := mul_le_mul h2pow hx₀_ge (by positivity) (by positivity)
          _ = a * (a ^ (L - 3 + 1) * x₀) := by rw [ha_pow]; ring
          _ ≤ a * y := mul_le_mul_of_nonneg_left hy_ge ha0
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    have hdouble : ∀ j, Nat.iterate (unstableStep flAdd flMul a M) j c₀ = maxFpGrid 2 53 eMax ∨
        (2 : ℝ) ^ j * a ^ (j + 1) * x₀ ≤ Nat.iterate (unstableStep flAdd flMul a M) j c₀ := by
      intro j; induction j with
      | zero => simpa using hmul_pow 0
      | succ j ih =>
        rw [Function.iterate_succ_apply']; set cur :=
          Nat.iterate (unstableStep flAdd flMul a M) j c₀
        rcases ih with hmax | hge
        · left; exact (Function.iterate_succ_apply' _ _ _).symm.trans
            (hmax_mono j (j + 1) (Nat.le_succ j) hmax)
        · rcases unstableStep_ge_two_mul_or_max hM1 hr ha heMin heMax hAdd hMul
              (hiter j).1 (hiter j).2 with hmax | h2a
          · exact Or.inl hmax
          · right; have ha0 : 0 ≤ a := ha ▸ le_of_lt (zpow_b_pos le_rfl r)
            calc (2 : ℝ) ^ (j + 1) * a ^ (j + 2) * x₀
                = 2 * a * ((2 : ℝ) ^ j * a ^ (j + 1) * x₀) := by rw [pow_succ', pow_succ']; ring
              _ ≤ 2 * a * cur := mul_le_mul_of_nonneg_left hge (by positivity)
              _ ≤ unstableStep flAdd flMul a M cur := h2a
    have hc₀_pow : c₀ = maxFpGrid 2 53 eMax ∨ (2 : ℝ) ^ (e₀ + r) ≤ c₀ := by
      rcases hmul_pow 0 with hmax | hge
      · exact Or.inl hmax
      · right; have hsc : a * (2 : ℝ) ^ e₀ ≤ a * x₀ :=
          mul_le_mul_of_nonneg_left hx₀_ge (ha ▸ le_of_lt (zpow_b_pos le_rfl r))
        rw [pow_one, Function.iterate_zero_apply] at hge
        rw [ha] at hsc hge; rw [add_comm e₀ r, zpow_add₀ (by norm_num)]
        exact le_trans hsc hge
    by_cases hL57 : 57 ≤ L
    · refine hfin (hiter (L - 3)).1 (hiter (L - 3)).2 ?_
      rcases hdouble (L - 3) with hy_max | hy_ge
      · exact Or.inl hy_max
      · right
        have h2_54 : (2 : ℝ) ^ (54 : ℕ) ≤ (2 : ℝ) ^ (L - 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have ha_ge : 1 ≤ a ^ (L - 3 + 1) := one_le_pow₀ (ha ▸ one_le_zpow₀ (by norm_num) hr)
        have ha_r_ge : (2 : ℝ) ^ (-r) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ (e₀ + 54 - r) = (2 : ℝ) ^ (-r) * ((2 : ℝ) ^ (54 : ℕ) * (2 : ℝ) ^ e₀) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
                ← zpow_add₀ (by norm_num)]; congr 1; ring
          _ ≤ 1 * ((2 : ℝ) ^ (L - 3) * x₀) := mul_le_mul ha_r_ge
              (mul_le_mul h2_54 hx₀_ge (by positivity) (by positivity)) (by positivity) zero_le_one
          _ ≤ (2 : ℝ) ^ (L - 3) * a ^ (L - 3 + 1) * x₀ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (by positivity) ha_ge) (le_of_lt hx₀_pos)
          _ ≤ _ := hy_ge
    · by_cases hL4 : L = 4
      · subst hL4; have hr1 : 1 ≤ r := by omega
        refine hfin (hiter 1).1 (hiter 1).2 ?_
        by_cases hr18 : 18 ≤ r
        · rcases hdouble 1 with hy_max | hy_ge
          · exact Or.inl hy_max
          · right
            have ha2 : a ^ (1 + 1) = (2 : ℝ) ^ (2 * r) := by
              rw [ha, pow_two, ← zpow_add₀ (by norm_num)]; congr 1; ring
            have h2p : (2 : ℝ) ^ (e₀ + 54 - r) ≤
              (2 : ℝ) ^ 1 * (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ e₀ := by
              rw [pow_one, ← zpow_one_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
              exact zpow_le_zpow_right₀ (by norm_num) (by omega)
            have hmul := mul_le_mul_of_nonneg_left hx₀_ge (by positivity : 0 ≤ (2 : ℝ) ^ 1 * a ^ 2)
            rw [← ha2] at h2p; simp only [Nat.reduceSub, Nat.reduceAdd] at hy_ge h2p ⊢; linarith
        · have hnat' : 2 ^ 54 < (M + 1) * (2 ^ r.toNat) ^ 3 := by simpa using hpow_nat
          have hM_ge : 2 ^ (54 - 3 * r.toNat) + 1 ≤ M + 1 := by
            rw [show (2 ^ r.toNat) ^ 3 =
              2 ^ (3 * r.toNat) by rw [← pow_mul]; congr 1; ring] at hnat'
            by_contra hle; push Not at hle
            have hmul := Nat.mul_le_mul_right (2 ^ (3 * r.toNat))
              (show M + 1 ≤ 2 ^ (54 - 3 * r.toNat) by omega)
            rw [← pow_add, Nat.sub_add_cancel (by omega)] at hmul; omega
          rcases hc₀_pow with hc₀_max | hc₀_ge
          · exact Or.inl (hmax_mono 0 1 (by decide) hc₀_max)
          · rcases unstableStep_ge_pow_or_max hr ha heMin heMax hAdd hMul hc₀_mem hc₀_pos hc₀_ge
                (bExp := 54 - 3 * r.toNat) (by omega) hM_ge with hmax | hge
            · exact Or.inl hmax
            · right; rw [show 4 - 3 = 1 by decide, Function.iterate_one]
              convert hge using 2; omega
      · by_cases hL5 : L = 5
        · subst hL5; refine hfin (hiter 2).1 (hiter 2).2 ?_
          by_cases hr13 : 13 ≤ r
          · rcases hdouble 2 with hy_max | hy_ge
            · exact Or.inl hy_max
            · right
              have ha3 : a ^ (2 + 1) = (2 : ℝ) ^ (3 * r) := by
                rw [ha, ← zpow_natCast, ← zpow_mul]; congr 1; ring
              have h2p : (2 : ℝ) ^ (e₀ + 54 - r) ≤
                (2 : ℝ) ^ 2 * (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ e₀ := by
                rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
                exact zpow_le_zpow_right₀ (by norm_num) (by omega)
              have hmul := mul_le_mul_of_nonneg_left hx₀_ge
                (by have := ha ▸ zpow_b_pos le_rfl r; positivity : 0 ≤ (2 : ℝ) ^ 2 * a ^ 3)
              rw [← ha3] at h2p
              simp only [Nat.reduceSub, Nat.reduceAdd] at hy_ge h2p ⊢; linarith
          · have hnat' : 2 ^ 54 < (M + 1) ^ 2 * (2 ^ r.toNat) ^ 4 := by simpa using hpow_nat
            have hM_ge : 2 ^ (27 - 2 * r.toNat) + 1 ≤ M + 1 := by
              rw [show (2 ^ r.toNat) ^ 4 =
                2 ^ (4 * r.toNat) by rw [← pow_mul]; congr 1; ring] at hnat'
              by_contra hle; push Not at hle
              have hmul := Nat.mul_le_mul_right (2 ^ (4 * r.toNat))
                (Nat.pow_le_pow_left (show M + 1 ≤ 2 ^ (27 - 2 * r.toNat) by omega) 2)
              rw [← pow_mul, ← pow_add, show (27 - 2 * r.toNat) * 2 + 4 * r.toNat =
                54 by omega] at hmul
              omega
            rcases hc₀_pow with hc₀_max | hc₀_ge
            · exact Or.inl (hmax_mono 0 2 (by decide) hc₀_max)
            · rcases unstableStep_ge_pow_or_max hr ha heMin heMax hAdd hMul hc₀_mem hc₀_pos hc₀_ge
                  (bExp := 27 - 2 * r.toNat) (by omega) hM_ge with hc₁_max | hc₁_ge
              · exact Or.inl (hmax_mono 1 2 (by decide) hc₁_max)
              · have hc₁_ge' : (2 : ℝ) ^ (e₀ + 27) ≤
                Nat.iterate (unstableStep flAdd flMul a M) 1 c₀ := by
                  rw [Function.iterate_one]; convert hc₁_ge using 2; omega
                rcases unstableStep_ge_pow_or_max hr ha heMin heMax hAdd hMul
                    (hiter 1).1 (hiter 1).2 hc₁_ge' (bExp := 27 - 2 * r.toNat) (by omega) hM_ge
                    with hy_max | hy_ge
                · exact Or.inl hy_max
                · right; rw [show 5 - 3 = 2 by decide, Function.iterate_succ_apply']
                  convert hy_ge using 2; omega
        · have hL6 : 6 ≤ L := by omega
          have hL56 : L ≤ 56 := by omega
          by_cases hM20 : 2 ^ 20 ≤ M + 1
          · have hM19 : 2 ^ 19 + 1 ≤ M + 1 := by omega
            have hM16 : 2 ^ 16 + 1 ≤ M + 1 := by omega
            have hc₀_ge0 : c₀ = maxFpGrid 2 53 eMax ∨ (2 : ℝ) ^ e₀ ≤ c₀ := hc₀_pow.imp id
              (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : e₀ ≤ e₀ + r)))
            rcases hc₀_ge0 with hc₀_max | hc₀_ge
            · exact hfin (hiter (L - 3)).1 (hiter (L - 3)).2
                (Or.inl (hmax_mono 0 (L - 3) (by omega) hc₀_max))
            · rcases unstableStep_ge_pow_or_max hr ha heMin heMax hAdd hMul (M := M) hc₀_mem
                  hc₀_pos hc₀_ge (bExp := 19) (by decide) hM19 with h1_max | h1_ge
              · exact hfin (hiter (L - 3)).1 (hiter (L - 3)).2
                  (Or.inl (hmax_mono 1 (L - 3) (by omega) (by simpa using h1_max)))
              · have h1_ge' : (2 : ℝ) ^ (e₀ + 19) ≤
                    Nat.iterate (unstableStep flAdd flMul a M) 1 c₀ := by
                  rw [Function.iterate_one]
                  exact le_trans (show (2 : ℝ) ^ (e₀ + 19) ≤ (2 : ℝ) ^ (e₀ + r + (19 : ℕ)) from
                    zpow_le_zpow_right₀ (by norm_num) (by omega)) h1_ge
                rcases unstableStep_ge_pow_or_max hr ha heMin heMax hAdd hMul (M := M)
                    (hiter 1).1 (hiter 1).2 h1_ge' (bExp := 19) (by decide) hM19 with h2_max | h2_ge
                · exact hfin (hiter (L - 3)).1 (hiter (L - 3)).2
                    (Or.inl (hmax_mono 2 (L - 3) (by omega)
                      (by rw [show 2 =
                        1 + 1 by decide, Function.iterate_succ_apply']; exact h2_max)))
                · have h2_ge' : (2 : ℝ) ^ (e₀ + 38) ≤
                      Nat.iterate (unstableStep flAdd flMul a M) 2 c₀ := by
                    rw [show 2 = 1 + 1 by decide, Function.iterate_succ_apply']
                    exact le_trans (show (2 : ℝ) ^ (e₀ + 38) ≤
                      (2 : ℝ) ^ (e₀ + 19 + r + (19 : ℕ)) from
                      zpow_le_zpow_right₀ (by norm_num) (by omega)) h2_ge
                  rcases unstableStep_ge_pow_or_max hr ha heMin heMax hAdd hMul (M := M)
                      (hiter 2).1 (hiter 2).2 h2_ge' (bExp :=
                        16) (by decide) hM16 with h3_max | h3_ge
                  · exact hfin (hiter (L - 3)).1 (hiter (L - 3)).2
                      (Or.inl (hmax_mono 3 (L - 3) (by omega)
                        (by rw [show 3 =
                          2 + 1 by decide, Function.iterate_succ_apply']; exact h3_max)))
                  · have h3_ge' : (2 : ℝ) ^ (e₀ + 54) ≤
                        Nat.iterate (unstableStep flAdd flMul a M) 3 c₀ := by
                      rw [show 3 = 2 + 1 by decide, Function.iterate_succ_apply']
                      exact le_trans (show (2 : ℝ) ^ (e₀ + 54) ≤
                        (2 : ℝ) ^ (e₀ + 38 + r + (16 : ℕ)) from
                        zpow_le_zpow_right₀ (by norm_num) (by omega)) h3_ge
                    have hy_ge : (2 : ℝ) ^ (e₀ + 54) ≤
                      Nat.iterate (unstableStep flAdd flMul a M) (L - 3) c₀ :=
                      le_trans h3_ge' (hmono 3 (L - 3) (by omega))
                    have hfm := flMul_twoPow_pos hr ha heMin heMax hMul
                      (hiter (L - 3)).1 (hiter (L - 3)).2
                    exact Or.inr (le_trans hy_ge hfm.2)
          · push Not at hM20
            set B : ℝ := ((M + 1 : ℕ) : ℝ) * (1 - machineEps 2 53) ^ M * a
            have hB_pos : 0 < B := by
              have hε_le : machineEps 2 53 ≤ 1 / 2 := by rw [machineEps_def]; norm_num [zpow_neg]
              have : 0 < 1 - machineEps 2 53 := by linarith
              have : 0 < a := ha ▸ zpow_b_pos le_rfl r; positivity
            have hiter_B : ∀ j, Nat.iterate (unstableStep flAdd flMul a M) j c₀ =
                maxFpGrid 2 53 eMax ∨
                  B ^ j * (a * x₀) ≤ Nat.iterate (unstableStep flAdd flMul a M) j c₀ := by
              intro j; induction j with
              | zero => simpa using hmul_pow 0
              | succ j ih =>
                rw [Function.iterate_succ_apply']
                rcases ih with hmax | hge
                · left; exact (Function.iterate_succ_apply' _ _ _).symm.trans
                    (hmax_mono j (j + 1) (Nat.le_succ j) hmax)
                · rcases unstableStep_ge_or_max hr ha heMin heMax hAdd hMul
                      (hiter j).1 (hiter j).2 with hmax | hstep_ge
                  · exact Or.inl hmax
                  · right
                    calc B ^ (j + 1) * (a * x₀) = B * (B ^ j * (a * x₀)) := by rw [pow_succ']; ring
                      _ ≤ B * Nat.iterate (unstableStep flAdd flMul a M) j c₀ :=
                          mul_le_mul_of_nonneg_left hge (le_of_lt hB_pos)
                      _ ≤ unstableStep flAdd flMul a M
                          (Nat.iterate (unstableStep flAdd flMul a M) j c₀) :=
                          hstep_ge
            set y := Nat.iterate (unstableStep flAdd flMul a M) (L - 3) c₀
            rcases hiter_B (L - 3) with hy_max | hy_ge
            · exact hfin (hiter (L - 3)).1 (hiter (L - 3)).2 (Or.inl hy_max)
            · rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul
                  (hiter (L - 3)).1 (hiter (L - 3)).2 with hz_max | ⟨hz_eq, _⟩
              · exact Or.inl hz_max
              · right; rw [hz_eq]
                have ha_nat : a = ((2 ^ r.toNat : ℕ) : ℝ) := by
                  rw [ha, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hr]
                have hfb := small_case_factor_bound (n := M + 1) (m := L - 3) (r := r.toNat)
                  (by omega) (by omega) (by omega) hM20
                  (by rw [show L - 3 + 2 = L - 1 by omega]; exact hpow_nat)
                rw [show M + 1 - 1 = M by omega,
                  show L - 3 + 2 = L - 1 by omega, ← ha_nat] at hfb
                have ha_split : a ^ (L - 1) = a * a ^ (L - 3) * a := by
                  rw [show L - 1 = (L - 3) + 2 by omega, pow_add, pow_two]; ring
                have hB_pow : B ^ (L - 3) = ((M + 1 : ℕ) : ℝ) ^ (L - 3) *
                    (1 - machineEps 2 53) ^ (M * (L - 3)) * a ^ (L - 3) := by
                  dsimp [B]; rw [mul_pow, mul_pow, ← pow_mul]
                have ha0 : 0 ≤ a := ha ▸ le_of_lt (zpow_b_pos le_rfl r)
                calc (2 : ℝ) ^ (e₀ + 54) = (2 : ℝ) ^ (54 : ℕ) * (2 : ℝ) ^ e₀ := by
                      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
                  _ ≤ (((M + 1 : ℕ) : ℝ) ^ (L - 3) * (1 - machineEps 2 53) ^ (M * (L - 3)) *
                      a ^ (L - 1)) * x₀ := mul_le_mul hfb hx₀_ge (by positivity) (by positivity)
                  _ = a * (B ^ (L - 3) * (a * x₀)) := by rw [ha_split, hB_pow]; ring
                  _ ≤ a * y := mul_le_mul_of_nonneg_left hy_ge ha0

private lemma unstable_L4_r0_absorb {M : ℕ} (hM : 2 ^ 54 + 1 ≤ M + 1)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 < eMax)
    {flAdd flMul : ℝ → ℝ → ℝ} (hAdd : IsFPAdd2_53 eMin eMax flAdd)
    (hAdd_comm : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      flAdd a' c = flAdd c a')
    (hMul : IsFPMul2_53 eMin eMax flMul) {x₀ : ℝ} (hx₀_mem : x₀ ∈ fpGrid 2 53 eMin eMax)
    (hx₀_pos : 0 < x₀) :
    flAdd x₀ (flMul 1 (unstableStep flAdd flMul 1 M (flMul 1 x₀))) =
      flMul 1 (unstableStep flAdd flMul 1 M (flMul 1 x₀)) := by
  have h1_mem : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax := two_zpow_mem_fpGrid (by decide) heMin (by omega)
  have hc₀ : flMul 1 x₀ = x₀ := flMul_one_left_of_mem h1_mem hMul hx₀_mem
  have hystep : unstableStep flAdd flMul 1 M x₀ = flAddRepeat flAdd x₀ (M + 1) := by
    rw [unstableStep, show (fun _ : Fin (M + 1) ↦ flMul 1 x₀) = fun _ ↦ x₀ from funext fun _ ↦ hc₀,
      flRowSum_const_eq_flAddRepeat hAdd hx₀_mem M]
  have hy_mem : flAddRepeat flAdd x₀ (M + 1) ∈ fpGrid 2 53 eMin eMax :=
    flAddRepeat_mem_fpGrid hAdd hx₀_mem (M + 1)
  rw [hc₀, hystep, flMul_one_left_of_mem h1_mem hMul hy_mem]
  set S := flAddRepeat flAdd x₀
  by_cases hstall : ∃ m, 1 ≤ m ∧ m < M + 1 ∧ S (m + 1) = S m
  · obtain ⟨m, _, hmlt, hm_eq⟩ := hstall
    have hS_eq : S (M + 1) = S m := by
      rw [show M + 1 = m + (M + 1 - m) by omega]; exact flAddRepeat_stall hm_eq (M + 1 - m)
    rw [hS_eq, hAdd_comm x₀ (S m) hx₀_mem (flAddRepeat_mem_fpGrid hAdd hx₀_mem m)]
    exact hm_eq
  · push Not at hstall
    have hstrict : ∀ m, 1 ≤ m → m < M + 1 → S m < S (m + 1) := fun m hm1 hmlt ↦
      lt_of_le_of_ne (flAdd_ge_left hAdd (flAddRepeat_mem_fpGrid hAdd hx₀_mem m) hx₀_mem
        (le_of_lt hx₀_pos)) (Ne.symm (hstall m hm1 hmlt))
    set e₀ := Int.log 2 x₀
    have hx₀_lt : x₀ < (2 : ℝ) ^ (e₀ + 1) := Int.lt_zpow_succ_log_self (by decide) x₀
    have hx₀_ge : (2 : ℝ) ^ e₀ ≤ x₀ := Int.zpow_log_le_self (by decide) hx₀_pos
    set m₁ : ℕ := 2 ^ 53 + 2
    have hm₁_le : m₁ + 2 ^ 52 ≤ M + 1 := by omega
    have h53_or_max : S m₁ = maxFpGrid 2 53 eMax ∨ (2 : ℝ) ^ (e₀ + 53) ≤ S m₁ :=
      flAddRepeat_ge_of_ulp_inv (by omega) hAdd hx₀_mem hx₀_ge (bExp := 53) le_rfl (by
        have h1 : ((2 ^ 53 + 2 : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast le_rfl
        have h2 : (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ e₀ + 2 * (2 : ℝ) ^ (e₀ + 53 - 53) ≤
            (m₁ : ℝ) * (2 : ℝ) ^ e₀ := by
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt (zpow_b_pos le_rfl e₀))
          rw [show e₀ + 53 - 53 = e₀ by ring]
          push_cast at this; linarith
        exact h2)
    have hz_disj : S (M + 1) = maxFpGrid 2 53 eMax ∨ (2 : ℝ) ^ (e₀ + 54) ≤ S (M + 1) := by
      rcases h53_or_max with hm₁_max | hm₁_53
      · exact Or.inl (flAddRepeat_max hAdd hx₀_mem (le_of_lt hx₀_pos) (by omega) hm₁_max)
      · have hstep_52 : ∀ j ≤ 2 ^ 52, S (m₁ + j) = maxFpGrid 2 53 eMax ∨
            (2 : ℝ) ^ (e₀ + 53) + (j : ℝ) * (2 : ℝ) ^ (e₀ + 1) ≤ S (m₁ + j) := by
          intro j hj; induction j with
          | zero => right; simpa using hm₁_53
          | succ j ih =>
            rcases ih (by omega) with hj_max | hj_ge
            · exact Or.inl (flAddRepeat_max hAdd hx₀_mem (le_of_lt hx₀_pos) (by omega) hj_max)
            · have hj1_lt : S (m₁ + j) < S (m₁ + j + 1) :=
                hstrict (m₁ + j) (by omega) (by omega)
              have hmono1 : S m₁ ≤ S (m₁ + j) :=
                flAddRepeat_mono hAdd hx₀_mem (le_of_lt hx₀_pos) (Nat.le_add_right m₁ j)
              have hgap := fpGrid_strict_step_above_53 (flAddRepeat_mem_fpGrid hAdd hx₀_mem (m₁ +
                j))
                (flAddRepeat_mem_fpGrid hAdd hx₀_mem (m₁ + j + 1)) (le_trans hm₁_53 hmono1) hj1_lt
              right; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Nat.add_assoc]
              linarith
        rcases hstep_52 (2 ^ 52) le_rfl with hm₂_max | hm₂_ge
        · exact Or.inl (flAddRepeat_max hAdd hx₀_mem (le_of_lt hx₀_pos) hm₁_le hm₂_max)
        · right
          have h54_eq : (2 : ℝ) ^ (e₀ + 53) + ((2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (e₀ + 1) =
              (2 : ℝ) ^ (e₀ + 54) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num),
              show ((52 : ℕ) : ℤ) + (e₀ + 1) = e₀ + 53 by norm_num; ring, ← two_mul,
              ← zpow_one_add₀ (by norm_num)]; congr 1; ring
          rw [h54_eq] at hm₂_ge
          exact le_trans hm₂_ge (flAddRepeat_mono hAdd hx₀_mem (le_of_lt hx₀_pos) hm₁_le)
    rcases hz_disj with hmax | hge
    · rw [hmax]; exact isNearestIn_fpGrid_ge_maxFpGrid le_rfl (by decide) (by omega)
        (by linarith [le_maxFpGrid_of_mem_fpGrid (b := 2) le_rfl hx₀_mem])
        (hAdd x₀ _ hx₀_mem (maxFpGrid_mem_fpGrid le_rfl (by decide) (by omega)))
    · rw [show e₀ + 54 = e₀ + (53 : ℕ) + 1 by norm_num; ring] at hge
      exact isNearestIn_fpGrid_add_absorb_of_lt (by decide) hx₀_pos hx₀_lt hy_mem hge
        (hAdd x₀ (S (M + 1)) hx₀_mem hy_mem)

/-- Proposition A.3 under `1 ≤ r ∨ 5 ≤ L` without
commutativity of `flAdd`. -/
theorem prop_unstablenetComplete_of_pos_exp_or_five_le {L N : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {ε : ℝ} (hε : ε = machineEps 2 53)
    (hlog : 54 ≤ (L - 3 : ℝ) * Real.logb 2 (N - 1) +
      (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε))
    (hrL : 1 ≤ r ∨ 5 ≤ L)
    (flAdd flMul : ℝ → ℝ → ℝ)
    (hAdd : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      IsNearestIn (fpGrid 2 53 eMin eMax) (a' + c) (flAdd a' c))
    (hMul : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      IsNearestIn (fpGrid 2 53 eMin eMax) (a' * c) (flMul a' c))
    (x : Fin (unstableANN a N L).inDim → ℝ)
    (hx_mem : x ⟨0, by simp⟩ ∈ fpGrid 2 53 eMin eMax) (hx_nonneg : 0 ≤ x ⟨0, by simp⟩) :
    realizeFP flAdd flMul relu (unstableANN a N L) x ⟨0, by simp⟩ = 0 ∧
      |(unstableANN a N L).realize relu x ⟨0, by simp⟩ -
        realizeFP flAdd flMul relu (unstableANN a N L) x ⟨0, by simp⟩| =
        |(unstableANN a N L).realize relu x ⟨0, by simp⟩| ∧
      |(unstableANN a N L).realize relu x ⟨0, by simp⟩| = |x ⟨0, by simp⟩| := by
  have ha_ge : 1 ≤ a := ha ▸ one_le_zpow₀ (by norm_num) hr
  have hexact := unstableANN_realize ha_ge hL hN x hx_nonneg
  suffices hfp : realizeFP flAdd flMul relu (unstableANN a N L) x ⟨0, by simp⟩ = 0 by
    exact ⟨hfp, by rw [hfp, sub_zero], by rw [hexact]⟩
  obtain ⟨k, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = k + 4 := by omega
  obtain ⟨M, hN_eq⟩ := Nat.exists_eq_add_of_le hN; have hN_eq' : N = M + 2 := by omega
  subst hL_eq' hN_eq'; let x' : Fin 1 → ℝ := x
  have hx₀_mem : x' 0 ∈ fpGrid 2 53 eMin eMax := hx_mem
  have hx₀_nonneg : 0 ≤ x' 0 := hx_nonneg
  have h1_mem : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax := two_zpow_mem_fpGrid (by decide) heMin (by omega)
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  rcases eq_or_lt_of_le hx₀_nonneg with hx0 | hx₀_pos
  · have hx_vec0 : x' = 0 := by ext i; fin_cases i; exact hx0.symm
    change ANNChain.realizeFP flAdd flMul relu (unstableTailChain a (M + 2) k)
      (multidimAct relu (AffineLayer.evalFP flAdd flMul (unstableFirstLayer a (M + 2)) x')) 0 = 0
    rw [hx_vec0, evalFP_unstable_zero_act hAdd hMul (unstableFirstLayer a (M + 2)) rfl
      (fun j i ↦ mem_fpGrid_of_cases h1_mem ha_mem (by
        simp only [unstableFirstLayer, Matrix.of_apply]; split_ifs <;> simp))]
    exact unstableTailChain_realizeFP_zero hAdd hMul h1_mem ha_mem (M + 2) k
  · set c₀ : ℝ := flMul a (x' 0)
    have hc₀_mem : c₀ ∈ fpGrid 2 53 eMin eMax := (hMul a (x' 0) ha_mem hx₀_mem).1
    have hc₀_pos : 0 < c₀ := (flMul_twoPow_pos hr ha heMin heMax hMul hx₀_mem hx₀_pos).1
    have hact1 : multidimAct relu (AffineLayer.evalFP flAdd flMul
        (unstableFirstLayer a (M + 2)) x') =
        fun i : Fin (M + 2) ↦ if i.val = 0 then x' 0 else c₀ := by
      ext i; simp only [multidimAct_apply, evalFP_apply, unstableFirstLayer, Matrix.of_apply,
        Pi.zero_apply, flRowSum_one]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        rw [flMul_one_left_of_mem h1_mem hMul hx₀_mem, flAdd_zero_right_of_mem hAdd hx₀_mem,
          relu_eq_self_of_nonneg hx₀_nonneg]
      · simp only [hi, ↓reduceIte]
        rw [flAdd_zero_right_of_mem hAdd hc₀_mem, relu_eq_self_of_nonneg (le_of_lt hc₀_pos)]
    have hlog' : 54 ≤ ((k + 4 : ℕ) - 3 : ℝ) * Real.logb 2 (M + 1) +
        ((k + 4 : ℕ) - 1 : ℝ) * Real.logb 2 (a - 2 * ε) := by
      convert hlog using 2; push_cast; ring
    have hz_disj := unstable_z_absorb_of_pos_exp_or_five_le (L := k + 4) (M := M) hL hr ha heMin
      heMax hε hlog' hrL hAdd hMul hx₀_mem hx₀_pos
    rw [show k + 4 - 3 = k + 1 by omega] at hz_disj
    set z := flMul a (Nat.iterate (unstableStep flAdd flMul a M) (k + 1) c₀)
    have habsorb : flAdd (x' 0) z = z := by
      have hz_mem : z ∈ fpGrid 2 53 eMin eMax := by
        refine (hMul a _ ha_mem ?_).1
        clear z hz_disj; induction (k + 1) with
        | zero => exact hc₀_mem
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          have := (hMul a _ ha_mem ih).1
          exact flRowSum_mem_fpGrid hAdd _ (fun _ ↦ this)
      rcases hz_disj with hz_max | hz_ge
      · dsimp only [z, c₀]; rw [hz_max]; exact isNearestIn_fpGrid_ge_maxFpGrid le_rfl (by decide)
          (by omega) (by linarith [le_maxFpGrid_of_mem_fpGrid (b := 2) le_rfl hx₀_mem])
          (hAdd (x' 0) _ hx₀_mem (maxFpGrid_mem_fpGrid le_rfl (by decide) (by omega)))
      · rw [show Int.log 2 (x' 0) + 54 = Int.log 2 (x' 0) + (53 : ℕ) + 1 by norm_num; ring]
          at hz_ge
        exact isNearestIn_fpGrid_add_absorb_of_lt (by decide) hx₀_pos
          (Int.lt_zpow_succ_log_self (by decide) (x' 0)) hz_mem hz_ge (hAdd (x' 0) z hx₀_mem hz_mem)
    change ANNChain.realizeFP flAdd flMul relu (unstableTailChain a (M + 2) k)
      (multidimAct relu (AffineLayer.evalFP flAdd flMul (unstableFirstLayer a (M + 2)) x')) 0 = 0
    rw [hact1]
    exact unstableTailChain_realizeFP_of_absorb hr ha heMin heMax hAdd hMul hx₀_mem hx₀_pos
      k hc₀_mem hc₀_pos habsorb

/-- Proposition A.3: in IEEE-754 binary64 floating-point
arithmetic (`b = 2`, `p = 53`, `eMin ≤ 0`, `53 + r < eMax`, `ε = 2^(-53)`), every round-to-nearest
realization with commutative addition of `unstableANN a N L` maps every nonnegative
`x ∈ fpGrid 2 53 eMin eMax` to `0`, producing relative error `1` whenever `0 < x ⟨0, _⟩`. -/
theorem prop_unstablenetComplete {L N : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {ε : ℝ} (hε : ε = machineEps 2 53)
    (hlog : 54 ≤ (L - 3 : ℝ) * Real.logb 2 (N - 1) +
      (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε))
    (flAdd flMul : ℝ → ℝ → ℝ)
    (hAdd : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      IsNearestIn (fpGrid 2 53 eMin eMax) (a' + c) (flAdd a' c))
    (hAdd_comm : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      flAdd a' c = flAdd c a')
    (hMul : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      IsNearestIn (fpGrid 2 53 eMin eMax) (a' * c) (flMul a' c))
    (x : Fin (unstableANN a N L).inDim → ℝ)
    (hx_mem : x ⟨0, by simp⟩ ∈ fpGrid 2 53 eMin eMax) (hx_nonneg : 0 ≤ x ⟨0, by simp⟩) :
    realizeFP flAdd flMul relu (unstableANN a N L) x ⟨0, by simp⟩ = 0 ∧
      |(unstableANN a N L).realize relu x ⟨0, by simp⟩ -
        realizeFP flAdd flMul relu (unstableANN a N L) x ⟨0, by simp⟩| =
        |(unstableANN a N L).realize relu x ⟨0, by simp⟩| ∧
      |(unstableANN a N L).realize relu x ⟨0, by simp⟩| = |x ⟨0, by simp⟩| := by
  by_cases hrL : 1 ≤ r ∨ 5 ≤ L
  · exact prop_unstablenetComplete_of_pos_exp_or_five_le hL hN hr ha heMin heMax hε hlog hrL
      flAdd flMul hAdd hMul x hx_mem hx_nonneg
  · have hr0 : r = 0 := by omega
    have hL4 : L = 4 := by omega
    subst hr0 hL4; simp only [zpow_zero] at ha
    have ha_ge : 1 ≤ a := ha ▸ le_rfl
    have hexact := unstableANN_realize ha_ge le_rfl hN x hx_nonneg
    suffices hfp : realizeFP flAdd flMul relu (unstableANN a N 4) x ⟨0, by simp⟩ = 0 by
      exact ⟨hfp, by rw [hfp, sub_zero], by rw [hexact]⟩
    obtain ⟨M, hN_eq⟩ := Nat.exists_eq_add_of_le hN; have hN_eq' : N = M + 2 := by omega
    subst hN_eq'
    have hpow_nat := (log_threshold_to_pow_strict le_rfl hN le_rfl ha hε hlog).2
    have hpow_nat' : 2 ^ 54 < M + 1 := by simpa using hpow_nat
    have hM_ge : 2 ^ 54 + 1 ≤ M + 1 := by omega
    let x' : Fin 1 → ℝ := x
    have hx₀_mem : x' 0 ∈ fpGrid 2 53 eMin eMax := hx_mem
    have hx₀_nonneg : 0 ≤ x' 0 := hx_nonneg
    have h1_mem : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax :=
      two_zpow_mem_fpGrid (by decide) heMin (by omega)
    rcases eq_or_lt_of_le hx₀_nonneg with hx0 | hx₀_pos
    · have hx_vec0 : x' = 0 := by ext i; fin_cases i; exact hx0.symm
      change ANNChain.realizeFP flAdd flMul relu (unstableTailChain a (M + 2) 0)
        (multidimAct relu (AffineLayer.evalFP flAdd flMul (unstableFirstLayer a (M + 2)) x')) 0 = 0
      rw [hx_vec0, evalFP_unstable_zero_act hAdd hMul (unstableFirstLayer a (M + 2)) rfl
        (fun j i ↦ mem_fpGrid_of_cases h1_mem (ha ▸ h1_mem) (by
          simp only [unstableFirstLayer, Matrix.of_apply]; split_ifs <;> simp))]
      exact unstableTailChain_realizeFP_zero hAdd hMul h1_mem (ha ▸ h1_mem) (M + 2) 0
    · have hc₀_eq : flMul a (x' 0) = x' 0 := by
        rw [ha]; exact flMul_one_left_of_mem h1_mem hMul hx₀_mem
      have hact1 : multidimAct relu (AffineLayer.evalFP flAdd flMul
          (unstableFirstLayer a (M + 2)) x') =
          fun i : Fin (M + 2) ↦ if i.val = 0 then x' 0 else flMul a (x' 0) := by
        ext i; simp only [multidimAct_apply, evalFP_apply, unstableFirstLayer, Matrix.of_apply,
          Pi.zero_apply, flRowSum_one]
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceIte]
          rw [flMul_one_left_of_mem h1_mem hMul hx₀_mem, flAdd_zero_right_of_mem hAdd hx₀_mem,
            relu_eq_self_of_nonneg hx₀_nonneg]
        · simp only [hi, ↓reduceIte]
          rw [hc₀_eq, flAdd_zero_right_of_mem hAdd hx₀_mem, relu_eq_self_of_nonneg hx₀_nonneg]
      have habsorb :=
        unstable_L4_r0_absorb hM_ge heMin (by omega) hAdd hAdd_comm hMul hx₀_mem hx₀_pos
      change ANNChain.realizeFP flAdd flMul relu (unstableTailChain a (M + 2) 0)
        (multidimAct relu (AffineLayer.evalFP flAdd flMul (unstableFirstLayer a (M + 2)) x')) 0 = 0
      rw [hact1]
      have hc₀_mem : flMul a (x' 0) ∈ fpGrid 2 53 eMin eMax := by rw [hc₀_eq]; exact hx₀_mem
      have hc₀_pos : 0 < flMul a (x' 0) := by rw [hc₀_eq]; exact hx₀_pos
      exact unstableTailChain_realizeFP_of_absorb le_rfl ha heMin heMax hAdd hMul hx₀_mem hx₀_pos
        0 hc₀_mem hc₀_pos (by simpa [← ha] using habsorb)

/-- Proposition A.3 for any single global rounding function
`round : ℝ → ℝ` onto `fpGrid 2 53 eMin eMax`. -/
theorem prop_unstablenetComplete_of_round {L N : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {ε : ℝ} (hε : ε = machineEps 2 53)
    (hlog : 54 ≤ (L - 3 : ℝ) * Real.logb 2 (N - 1) +
      (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε))
    (round : ℝ → ℝ) (hRound : ∀ y, IsNearestIn (fpGrid 2 53 eMin eMax) y (round y))
    (x : Fin (unstableANN a N L).inDim → ℝ)
    (hx_mem : x ⟨0, by simp⟩ ∈ fpGrid 2 53 eMin eMax) (hx_nonneg : 0 ≤ x ⟨0, by simp⟩) :
    realizeFP (fun u v ↦ round (u + v)) (fun u v ↦ round (u * v))
        relu (unstableANN a N L) x ⟨0, by simp⟩ = 0 ∧
      |(unstableANN a N L).realize relu x ⟨0, by simp⟩ -
        realizeFP (fun u v ↦ round (u + v)) (fun u v ↦ round (u * v))
          relu (unstableANN a N L) x ⟨0, by simp⟩| =
        |(unstableANN a N L).realize relu x ⟨0, by simp⟩| ∧
      |(unstableANN a N L).realize relu x ⟨0, by simp⟩| = |x ⟨0, by simp⟩| :=
  prop_unstablenetComplete hL hN hr ha heMin heMax hε hlog
    (fun u v ↦ round (u + v)) (fun u v ↦ round (u * v))
    (fun u v _ _ ↦ hRound (u + v)) (fun u v _ _ ↦ by rw [add_comm])
    (fun u v _ _ ↦ hRound (u * v)) x hx_mem hx_nonneg

/-- Proposition 1.1: for any round-to-nearest floating-point
arithmetic `(flAdd, flMul)` with commutative `flAdd` on `fpGrid 2 53 eMin eMax`, there exists a
neural network `Φ` with `L` layers, width at most `N`, nonzero weights in `[1, a]`, and
exact/finite-precision realization divergence `|Φ(x) - R_M(Φ)(x)| = |Φ(x)| = |x|` on nonnegative
inputs in `fpGrid 2 53 eMin eMax`. -/
theorem prop_unstablenetsimple {L N : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {ε : ℝ} (hε : ε = machineEps 2 53)
    (hlog : 54 ≤ (L - 3 : ℝ) * Real.logb 2 (N - 1) +
      (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε))
    (flAdd flMul : ℝ → ℝ → ℝ)
    (hAdd : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      IsNearestIn (fpGrid 2 53 eMin eMax) (a' + c) (flAdd a' c))
    (hAdd_comm : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      flAdd a' c = flAdd c a')
    (hMul : ∀ a' c, a' ∈ fpGrid 2 53 eMin eMax → c ∈ fpGrid 2 53 eMin eMax →
      IsNearestIn (fpGrid 2 53 eMin eMax) (a' * c) (flMul a' c)) :
    ∃ (Φ : ANN),
      Φ.inDim = 1 ∧ Φ.outDim = 1 ∧ Φ.length = L ∧ Φ.HasPosDims ∧ (∀ i ≤ L, Φ.dimAt i ≤ N) ∧
      (∀ (j : ℕ) (rIdx : Fin (Φ.dimAt (j + 1))) (cIdx : Fin (Φ.dimAt j)),
        (Φ.layerAt j).weight rIdx cIdx ≠ 0 →
        1 ≤ |(Φ.layerAt j).weight rIdx cIdx| ∧ |(Φ.layerAt j).weight rIdx cIdx| ≤ a) ∧
      (∀ (x : Fin Φ.inDim → ℝ) (h0 : 0 < Φ.inDim) (h1 : 0 < Φ.outDim),
        x ⟨0, h0⟩ ∈ fpGrid 2 53 eMin eMax → 0 ≤ x ⟨0, h0⟩ →
        Φ.realize relu x ⟨0, h1⟩ = x ⟨0, h0⟩ ∧ realizeFP flAdd flMul relu Φ x ⟨0, h1⟩ = 0 ∧
        |Φ.realize relu x ⟨0, h1⟩ - realizeFP flAdd flMul relu Φ x ⟨0, h1⟩| =
          |Φ.realize relu x ⟨0, h1⟩| ∧
        |Φ.realize relu x ⟨0, h1⟩| = |x ⟨0, h0⟩|) := by
  have ha_ge : 1 ≤ a := ha ▸ one_le_zpow₀ (by norm_num) hr
  refine ⟨unstableANN a N L, inDim_unstableANN a N L, outDim_unstableANN a N L,
    length_unstableANN a N hL, hasPosDims_unstableANN a hL hN,
    fun i hi ↦ dimAt_unstableANN_le a hL hN hi,
    fun j rIdx cIdx hw ↦ unstableANN_weight_bounds ha_ge hL j rIdx cIdx hw,
    fun x _ _ hx_mem hx_nonneg ↦ ⟨unstableANN_realize ha_ge hL hN x hx_nonneg,
      prop_unstablenetComplete hL hN hr ha heMin heMax hε hlog flAdd flMul hAdd hAdd_comm hMul
        x hx_mem hx_nonneg⟩⟩

/-- Proposition 1.1 for any single global rounding function
`round : ℝ → ℝ` onto `fpGrid 2 53 eMin eMax`. -/
theorem prop_unstablenetsimple_of_round {L N : ℕ} (hL : 4 ≤ L) (hN : 2 ≤ N)
    {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax)
    {ε : ℝ} (hε : ε = machineEps 2 53)
    (hlog : 54 ≤ (L - 3 : ℝ) * Real.logb 2 (N - 1) +
      (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε))
    (round : ℝ → ℝ) (hRound : ∀ y, IsNearestIn (fpGrid 2 53 eMin eMax) y (round y)) :
    ∃ (Φ : ANN),
      Φ.inDim = 1 ∧ Φ.outDim = 1 ∧ Φ.length = L ∧ Φ.HasPosDims ∧ (∀ i ≤ L, Φ.dimAt i ≤ N) ∧
      (∀ (j : ℕ) (rIdx : Fin (Φ.dimAt (j + 1))) (cIdx : Fin (Φ.dimAt j)),
        (Φ.layerAt j).weight rIdx cIdx ≠ 0 →
        1 ≤ |(Φ.layerAt j).weight rIdx cIdx| ∧ |(Φ.layerAt j).weight rIdx cIdx| ≤ a) ∧
      (∀ (x : Fin Φ.inDim → ℝ) (h0 : 0 < Φ.inDim) (h1 : 0 < Φ.outDim),
        x ⟨0, h0⟩ ∈ fpGrid 2 53 eMin eMax → 0 ≤ x ⟨0, h0⟩ →
        Φ.realize relu x ⟨0, h1⟩ = x ⟨0, h0⟩ ∧
        realizeFP (fun u v ↦ round (u + v)) (fun u v ↦ round (u * v)) relu Φ x ⟨0, h1⟩ = 0 ∧
        |Φ.realize relu x ⟨0, h1⟩ -
          realizeFP (fun u v ↦ round (u + v)) (fun u v ↦ round (u * v)) relu Φ x ⟨0, h1⟩| =
          |Φ.realize relu x ⟨0, h1⟩| ∧
        |Φ.realize relu x ⟨0, h1⟩| = |x ⟨0, h0⟩|) := by
  have ha_ge : 1 ≤ a := ha ▸ one_le_zpow₀ (by norm_num) hr
  refine ⟨unstableANN a N L, inDim_unstableANN a N L, outDim_unstableANN a N L,
    length_unstableANN a N hL, hasPosDims_unstableANN a hL hN,
    fun i hi ↦ dimAt_unstableANN_le a hL hN hi,
    fun j rIdx cIdx hw ↦ unstableANN_weight_bounds ha_ge hL j rIdx cIdx hw,
    fun x _ _ hx_mem hx_nonneg ↦ ⟨unstableANN_realize ha_ge hL hN x hx_nonneg,
      prop_unstablenetComplete_of_round hL hN hr ha heMin heMax hε hlog round hRound
        x hx_mem hx_nonneg⟩⟩

/-- Joint satisfiability witness for Proposition A.3 (`L = 8`, `N = 65`, `r = 4`, `a = 16`,
`eMin = 0`, `eMax = 58`): all hypotheses hold simultaneously and `(1 : ℝ) ∈ fpGrid 2 53 0 58`. -/
theorem unstableANN_params_satisfiable :
    let L : ℕ := 8; let N : ℕ := 65; let r : ℤ := 4; let a : ℝ := (2 : ℝ) ^ r
    let eMin : ℤ := 0; let eMax : ℤ := 58; let ε : ℝ := machineEps 2 53
    4 ≤ L ∧ 2 ≤ N ∧ 0 ≤ r ∧ a = (2 : ℝ) ^ r ∧ eMin ≤ 0 ∧ 53 + r < eMax ∧
      54 ≤ (L - 3 : ℝ) * Real.logb 2 (N - 1) + (L - 1 : ℝ) * Real.logb 2 (a - 2 * ε) ∧
      (1 : ℝ) ∈ fpGrid 2 53 eMin eMax := by
  dsimp only
  have hε_le : 2 * machineEps 2 53 ≤ 1 := by rw [machineEps_def]; norm_num [zpow_neg]
  have hlog1 : (30 : ℝ) ≤ 5 * Real.logb 2 (65 - 1) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by norm_num : (2 : ℝ) ^ (30 : ℝ) ≤ ((65 - 1 : ℕ) : ℝ) ^ (5 : ℕ))
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hle
    norm_num at hle ⊢; linarith
  have h15 : (2 : ℝ) ^ (27 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℤ) - 2 * machineEps 2 53) ^ (7 : ℕ) :=
    le_trans (by norm_num : (2 : ℝ) ^ (27 : ℝ) ≤ (15 : ℝ) ^ (7 : ℕ))
      (pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 7)
  have hlog2 : (27 : ℝ) ≤ 7 * Real.logb 2 ((2 : ℝ) ^ (4 : ℤ) - 2 * machineEps 2 53) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h15
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hle
    norm_num at hle ⊢; linarith
  refine ⟨by decide, by decide, by decide, rfl, by decide, by decide,
    by { norm_num at hlog1 hlog2 ⊢; linarith }, two_zpow_mem_fpGrid (by decide) le_rfl (by decide)⟩

end Papers.arxiv_2210_00805

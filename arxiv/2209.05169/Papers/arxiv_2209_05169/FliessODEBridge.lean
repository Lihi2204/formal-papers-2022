module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.FliessResolventKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fliess ODE Integral Bridge and Causal Block Volterra Bridge (Sections 4 and 5)

Completes the analytic generating-series-to-ODE bridge (Section 4, Eqs. 22 & 24) and the causal
iterated Volterra block product bridges (Section 5, Eqs. 46–50) of Gowdridge, Dervilis, and Worden
(`arXiv:2209.05169v1`), proven under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Fliess's Rules 2–3 and ODE integral bridge (Section 4, Eqs. 22 & 24)**:
  `fliessFunctional_X_mul_eq_integral`, `fliessFunctional_X_pow_mul_eq_iteratedIntOp`,
  `fliessFunctional_monomial_pow_x₀_x₁`, and `fliessFunctional_solves_eq22_of_eq24`.
- **Causal iterated Volterra block bridges (Section 5, Eqs. 46–50)**:
  `blockProdSeries`, `blockTailSeries`, `fliessFunctional_blocks_eq_fliessVolterraProduct`,
  `fliessFunctional_blocks_eq_fliessVolterraTail`,
  `fliessVolterraProduct_pair_eq_volterraConvBilinear`, and the joint non-vacuity witness
  `fliessODEBridge_witness`.
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators TauCeti.WordSeries Papers.arxiv_2209_05169
open MeasureTheory intervalIntegral

/-! ### 1. Fliess's Rules 2–3 and ODE Integral Bridge (Section 4, Eqs. 22 & 24) -/

section ODEIntegralBridge

variable {X : Type*}

private lemma continuous_sum_finset_real {ι Y : Type*} [TopologicalSpace Y]
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Fliess's Rule 2 (Section 4, line 479): left multiplication by `X x₀` corresponds to integration
when `deriv (ξ x₀) = 1`. -/
theorem fliessFunctional_X_mul_eq_integral [Fintype X]
    (x₀ : X) (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (t : ℝ) :
    fliessFunctional (TauCeti.WordSeries.X x₀ * g) ξ t =
      ∫ τ in (0 : ℝ)..t, fliessFunctional g ξ τ := by
  classical
  let F : ℕ → ℝ → ℝ := fun n τ ↦
    ∑ w ∈ TauCeti.WordSeries.wordsOfLength n,
      TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w τ
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦
    continuous_sum_finset_real _ _ fun w _ ↦
      continuous_const.mul (continuous_wordIteratedIntegral ξ hξ w)
  have hF_sum : Summable fun n : ℕ ↦ ∫ τ in Set.uIoc 0 t, ‖F n τ‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (((Real.summable_pow_div_factorial
        ((Fintype.card X : ℝ) * K * M * |t|)).mul_left C).mul_left (volume.real (Set.uIoc 0 t)))
    have hpt : ∀ τ ∈ Set.uIoc 0 t, ‖F n τ‖ ≤
        C * (((Fintype.card X : ℝ) * K * M * |t|) ^ n / (n.factorial : ℝ)) := fun τ hτ ↦ by
      have habs : |τ| ≤ |t| := by
        rcases le_total 0 t with ht | ht
        · rw [Set.uIoc_of_le ht] at hτ
          exact abs_le.mpr ⟨by linarith [hτ.1, abs_nonneg t], le_trans hτ.2 (le_abs_self t)⟩
        · rw [Set.uIoc_of_ge ht] at hτ
          exact abs_le.mpr ⟨by linarith [hτ.1, neg_abs_le t], by linarith [hτ.2, abs_nonneg t]⟩
      exact norm_slice_le_of_abs_le g ξ hξ hM0 hM hC0 hK0 hg habs n
    have hmono := setIntegral_mono_on
      (((hF_cont n).norm.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact hmono
  have htsum : (∫ τ in (0 : ℝ)..t, fliessFunctional g ξ τ) =
      ∑' n : ℕ, ∫ τ in (0 : ℝ)..t, F n τ := by
    have heq : fliessFunctional g ξ = fun τ ↦ ∑' n : ℕ, F n τ :=
      funext fun τ ↦ fliessFunctional_def g ξ τ
    rw [heq]
    exact intervalIntegral_tsum_of_summable_norm 0 t hF_cont hF_sum
  have hterm : ∀ n : ℕ,
      (∑ u ∈ TauCeti.WordSeries.wordsOfLength (n + 1),
        TauCeti.WordSeries.coeff u (TauCeti.WordSeries.X x₀ * g) * wordIteratedIntegral ξ u t) =
      ∫ τ in (0 : ℝ)..t, F n τ := by
    intro n
    dsimp only [F]
    rw [intervalIntegral_finset_sum_continuous (TauCeti.WordSeries.wordsOfLength n)
        (fun w τ ↦ TauCeti.WordSeries.coeff w g * wordIteratedIntegral ξ w τ)
        (fun w _ ↦ continuous_const.mul (continuous_wordIteratedIntegral ξ hξ w)) 0 t,
      sum_wordsOfLength_succ_X_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, wordIteratedIntegral_of_mul]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hx₀ τ, one_mul]
  have hs_X : Summable fun n : ℕ ↦
      ∑ u ∈ TauCeti.WordSeries.wordsOfLength n,
        TauCeti.WordSeries.coeff u (TauCeti.WordSeries.X x₀ * g) * wordIteratedIntegral ξ u t :=
    summable_fliessFunctional (TauCeti.WordSeries.X x₀ * g) ξ hξ hM0 hM hC0
      (le_max_of_le_right zero_le_one) (exp_bound_X_mul x₀ hC0 hK0 hg) t
  have hzero0 : (∑ u ∈ TauCeti.WordSeries.wordsOfLength (ι := X) 0,
      TauCeti.WordSeries.coeff u (TauCeti.WordSeries.X x₀ * g) *
        wordIteratedIntegral ξ u t) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hlen : u.toList.length = 0 := TauCeti.WordSeries.mem_wordsOfLength.mp hu
    rw [coeff_X_mul, List.length_eq_zero_iff.mp hlen]
    simp
  rw [htsum, fliessFunctional_def, hs_X.tsum_eq_zero_add, hzero0, zero_add]
  exact tsum_congr hterm

/-- Iterated left multiplication by `(X x₀) ^ k` corresponds to `iteratedIntOp k` (Section 4). -/
theorem fliessFunctional_X_pow_mul_eq_iteratedIntOp [Fintype X]
    (x₀ : X) (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) :
    ∀ (k : ℕ) (t : ℝ),
      fliessFunctional ((TauCeti.WordSeries.X x₀) ^ k * g) ξ t =
        iteratedIntOp k (fliessFunctional g ξ) t
  | 0, t => by simp
  | k + 1, t => by
    rw [pow_succ', mul_assoc, iteratedIntOp_succ]
    have hX := fliessFunctional_X_mul_eq_integral x₀ ((TauCeti.WordSeries.X x₀) ^ k * g) ξ hξ
      hM0 hM hC0 (le_max_of_le_right zero_le_one) (exp_bound_X_pow_mul x₀ hC0 hK0 hg k) hx₀ t
    rw [hX]
    exact intervalIntegral.integral_congr fun τ _ ↦
      fliessFunctional_X_pow_mul_eq_iteratedIntOp x₀ g ξ hξ hM0 hM hC0 hK0 hg hx₀ k τ

private lemma wordIteratedIntegral_pow_x₀_mul_x₁ (x₀ x₁ : X) (ξ : X → ℝ → ℝ) (u : ℝ → ℝ)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = u τ) :
    ∀ (k : ℕ) (t : ℝ),
      wordIteratedIntegral ξ ((FreeMonoid.of x₀) ^ k * FreeMonoid.of x₁) t =
        iteratedIntOp (k + 1) u t
  | 0, t => by
    rw [pow_zero, one_mul, iteratedIntOp_succ]
    have heq : (FreeMonoid.of x₁ : FreeMonoid X) = FreeMonoid.of x₁ * 1 := (mul_one _).symm
    rw [heq, wordIteratedIntegral_of_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp [hx₁ τ]
  | k + 1, t => by
    rw [pow_succ', mul_assoc, wordIteratedIntegral_of_mul, iteratedIntOp_succ]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [hx₀ τ, one_mul, wordIteratedIntegral_pow_x₀_mul_x₁ x₀ x₁ ξ u hx₀ hx₁ k τ]

/-- Evaluating `fliessFunctional` on the forcing monomial `x₀ ^ (n - 1) * x₁` yields the `n`-fold
repeated integral of `u` (Section 4, Eq. 24). -/
theorem fliessFunctional_monomial_pow_x₀_x₁ [Fintype X]
    (x₀ x₁ : X) {n : ℕ} (hn : 1 ≤ n)
    (ξ : X → ℝ → ℝ) (u : ℝ → ℝ)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = u τ) (t : ℝ) :
    fliessFunctional
      (TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1) ξ t =
      iteratedIntOp n u t := by
  classical
  set w₀ : FreeMonoid X := (FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁
  have hw₀_len : w₀.toList.length = n := by
    simp only [w₀, FreeMonoid.toList_mul, toList_of_pow, FreeMonoid.toList_of, List.length_append,
      List.length_replicate, List.length_singleton]
    omega
  rw [fliessFunctional_def, tsum_eq_single n]
  · have hmem : w₀ ∈ TauCeti.WordSeries.wordsOfLength n :=
      TauCeti.WordSeries.mem_wordsOfLength.mpr hw₀_len
    rw [Finset.sum_eq_single w₀]
    · rw [TauCeti.WordSeries.coeff_monomial]
      split_ifs with h
      · rw [one_mul]
        have heq := wordIteratedIntegral_pow_x₀_mul_x₁ x₀ x₁ ξ u hx₀ hx₁ (n - 1) t
        rwa [Nat.sub_add_cancel hn] at heq
      · exact False.elim (h rfl)
    · intro w _ hwne
      rw [TauCeti.WordSeries.coeff_monomial]
      split_ifs with h
      · exact False.elim (hwne h)
      · rw [zero_mul]
    · intro hnot
      exact False.elim (hnot hmem)
  · intro k hk
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hlen : w.toList.length = k := TauCeti.WordSeries.mem_wordsOfLength.mp hw
    have hwne : w ≠ w₀ := fun h ↦ hk (by subst h; rw [hw₀_len] at hlen; exact hlen.symm)
    rw [TauCeti.WordSeries.coeff_monomial]
    split_ifs with h
    · exact False.elim (hwne h)
    · rw [zero_mul]

/-- Full ODE bridge (Section 4, Eqs. 22 & 24): if an exponentially bounded generating series `g`
solves Eq. (24), then `y t := fliessFunctional g ξ t` solves the integrated polynomial-stiffness
ODE Eq. (22). -/
theorem fliessFunctional_solves_eq22_of_eq24 [Fintype X]
    (x₀ x₁ : X) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (l ε : ℕ → ℝ)
    (g : TauCeti.WordSeries X ℝ) (ξ : X → ℝ → ℝ) (u : ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M C K : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hg : ∀ w : FreeMonoid X, |TauCeti.WordSeries.coeff w g| ≤ C * K ^ w.toList.length)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = u τ)
    (heq24 :
      (1 + ∑ j ∈ Finset.range n, l j • (TauCeti.WordSeries.X x₀) ^ (n - j)) * g +
        (TauCeti.WordSeries.X x₀) ^ n *
          ∑ j ∈ Finset.Icc 2 m, ε j • TauCeti.WordSeries.shufflePow g j =
      TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (n - 1) * FreeMonoid.of x₁) 1)
    (t : ℝ) :
    let y : ℝ → ℝ := fliessFunctional g ξ
    y t +
      ∑ j ∈ Finset.range n, l j * iteratedIntOp (n - j) y t +
      ∑ j ∈ Finset.Icc 2 m, ε j * iteratedIntOp n (fun s ↦ (y s) ^ j) t =
      iteratedIntOp n u t := by
  dsimp only
  let linTerm : ℕ → TauCeti.WordSeries X ℝ :=
    fun j ↦ l j • ((TauCeti.WordSeries.X x₀) ^ (n - j) * g)
  let nonlinTerm : ℕ → TauCeti.WordSeries X ℝ :=
    fun j ↦ ε j • ((TauCeti.WordSeries.X x₀) ^ n * TauCeti.WordSeries.shufflePow g j)
  have hlin_bound : ∀ j ∈ Finset.range n, ∃ C' K' : ℝ, 0 ≤ C' ∧ 0 ≤ K' ∧
      ∀ w : FreeMonoid X,
        |TauCeti.WordSeries.coeff w (linTerm j)| ≤ C' * K' ^ w.toList.length := fun j _ ↦
    ⟨|l j| * C, max K 1, mul_nonneg (abs_nonneg _) hC0, le_max_of_le_right zero_le_one,
      fun w ↦ exp_bound_smul (l j) _ (exp_bound_X_pow_mul x₀ hC0 hK0 hg (n - j)) w⟩
  have hnonlin_bound : ∀ j ∈ Finset.Icc 2 m, ∃ C' K' : ℝ, 0 ≤ C' ∧ 0 ≤ K' ∧
      ∀ w : FreeMonoid X,
        |TauCeti.WordSeries.coeff w (nonlinTerm j)| ≤ C' * K' ^ w.toList.length := fun j _ ↦
    ⟨|ε j| * C ^ j, max ((j : ℝ) * K) 1, mul_nonneg (abs_nonneg _) (pow_nonneg hC0 j),
      le_max_of_le_right zero_le_one, fun w ↦ exp_bound_smul (ε j) _
        (exp_bound_X_pow_mul x₀ (pow_nonneg hC0 j) (mul_nonneg (Nat.cast_nonneg j) hK0)
          (exp_bound_shufflePow g hC0 hK0 hg j) n) w⟩
  obtain ⟨CsumL, KsumL, hCsumL, hKsumL, hsumL⟩ :=
    exp_bound_finset_sum (Finset.range n) linTerm hlin_bound
  obtain ⟨CsumN, KsumN, hCsumN, hKsumN, hsumN⟩ :=
    exp_bound_finset_sum (Finset.Icc 2 m) nonlinTerm hnonlin_bound
  have hA_eq : (1 + ∑ j ∈ Finset.range n, l j • (TauCeti.WordSeries.X x₀) ^ (n - j)) * g =
      g + ∑ j ∈ Finset.range n, linTerm j := by
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc]
  have hB_eq : (TauCeti.WordSeries.X x₀) ^ n *
      ∑ j ∈ Finset.Icc 2 m, ε j • TauCeti.WordSeries.shufflePow g j =
      ∑ j ∈ Finset.Icc 2 m, nonlinTerm j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm]
  have heq_lhs := congrArg (fun s ↦ fliessFunctional s ξ t) heq24
  rw [hA_eq, hB_eq, fliessFunctional_add (g + ∑ j ∈ Finset.range n, linTerm j) _ ξ hξ hM0 hM
    (add_nonneg hC0 hCsumL) (le_max_of_le_left hK0) hCsumN hKsumN
    (exp_bound_add hC0 hK0 hCsumL hKsumL hg hsumL) hsumN t,
    fliessFunctional_add g (∑ j ∈ Finset.range n, linTerm j) ξ hξ hM0 hM
      hC0 hK0 hCsumL hKsumL hg hsumL t,
    fliessFunctional_finset_sum (Finset.range n) linTerm ξ hξ hM0 hM hlin_bound t,
    fliessFunctional_finset_sum (Finset.Icc 2 m) nonlinTerm ξ hξ hM0 hM hnonlin_bound t,
    fliessFunctional_monomial_pow_x₀_x₁ x₀ x₁ hn ξ u hx₀ hx₁ t] at heq_lhs
  rw [← heq_lhs]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [linTerm]
    rw [fliessFunctional_smul, fliessFunctional_X_pow_mul_eq_iteratedIntOp x₀ g ξ hξ hM0 hM hC0 hK0
      hg hx₀ (n - j) t]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [nonlinTerm]
    rw [fliessFunctional_smul, fliessFunctional_X_pow_mul_eq_iteratedIntOp x₀
      (TauCeti.WordSeries.shufflePow g j) ξ hξ hM0 hM (pow_nonneg hC0 j)
      (mul_nonneg (Nat.cast_nonneg j) hK0) (exp_bound_shufflePow g hC0 hK0 hg j) hx₀ n t]
    have hpow_fun : fliessFunctional (TauCeti.WordSeries.shufflePow g j) ξ =
        fun s ↦ (fliessFunctional g ξ s) ^ j :=
      funext fun s ↦ (fliessFunctional_pow_eq_shufflePow g ξ hξ hM0 hM hC0 hK0 hg s j).symm
    rw [hpow_fun]

end ODEIntegralBridge

/-! ### 2. Causal Iterated Volterra Block Bridges (Section 5, Eqs. 46–50) -/

section BlockVolterraBridge

variable {X : Type*}

/-- Generating series corresponding to a list of `(a, α)` blocks ending in `x₁` (Eq. 46). -/
@[expose] noncomputable def blockProdSeries (x₀ x₁ : X) :
    List (ℝ × ℕ) → TauCeti.WordSeries X ℝ
  | [] => 1
  | (a, α) :: rest =>
      (resolvent a x₀) ^ α * TauCeti.WordSeries.X x₁ * blockProdSeries x₀ x₁ rest

theorem blockProdSeries_def (x₀ x₁ : X) :
    blockProdSeries x₀ x₁ = fun l ↦ match l with
      | [] => 1
      | (a, α) :: rest =>
          (resolvent a x₀) ^ α * TauCeti.WordSeries.X x₁ * blockProdSeries x₀ x₁ rest := by
  ext l; cases l <;> rfl

@[simp] theorem blockProdSeries_nil (x₀ x₁ : X) :
    blockProdSeries x₀ x₁ [] = 1 := rfl

@[simp] theorem blockProdSeries_cons (x₀ x₁ : X) (a : ℝ) (α : ℕ) (rest : List (ℝ × ℕ)) :
    blockProdSeries x₀ x₁ ((a, α) :: rest) =
      (resolvent a x₀) ^ α * TauCeti.WordSeries.X x₁ * blockProdSeries x₀ x₁ rest := rfl

/-- Generating series for a list of `(a, α)` blocks with trailing resolvent
`(1 - aTail x₀)^{-αTail}` (Section 4 Eq. 30 & Section 5 Eq. 46). -/
@[expose] noncomputable def blockTailSeries (x₀ x₁ : X) (aTail : ℝ) (αTail : ℕ) :
    List (ℝ × ℕ) → TauCeti.WordSeries X ℝ
  | [] => (resolvent aTail x₀) ^ αTail
  | (a, α) :: rest =>
      (resolvent a x₀) ^ α * TauCeti.WordSeries.X x₁ *
        blockTailSeries x₀ x₁ aTail αTail rest

theorem blockTailSeries_def (x₀ x₁ : X) (aTail : ℝ) (αTail : ℕ) :
    blockTailSeries x₀ x₁ aTail αTail = fun l ↦ match l with
      | [] => (resolvent aTail x₀) ^ αTail
      | (a, α) :: rest =>
          (resolvent a x₀) ^ α * TauCeti.WordSeries.X x₁ *
            blockTailSeries x₀ x₁ aTail αTail rest := by
  ext l; cases l <;> rfl

@[simp] theorem blockTailSeries_nil (x₀ x₁ : X) (aTail : ℝ) (αTail : ℕ) :
    blockTailSeries x₀ x₁ aTail αTail [] = (resolvent aTail x₀) ^ αTail := rfl

@[simp] theorem blockTailSeries_cons (x₀ x₁ : X) (aTail : ℝ) (αTail : ℕ) (a : ℝ) (α : ℕ)
    (rest : List (ℝ × ℕ)) :
    blockTailSeries x₀ x₁ aTail αTail ((a, α) :: rest) =
      (resolvent a x₀) ^ α * TauCeti.WordSeries.X x₁ *
        blockTailSeries x₀ x₁ aTail αTail rest := rfl

private lemma exp_bound_blockProdSeries (x₀ x₁ : X) :
    ∀ blocks : List (ℝ × ℕ), ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ w : FreeMonoid X,
        |TauCeti.WordSeries.coeff w (blockProdSeries x₀ x₁ blocks)| ≤ C * K ^ w.toList.length
  | [] => ⟨1, 0, zero_le_one, le_rfl, fun w ↦ exp_bound_one w⟩
  | (a, α) :: rest => by
    obtain ⟨Cr, Kr, hCr, hKr, hrest⟩ := exp_bound_blockProdSeries x₀ x₁ rest
    refine ⟨(2 : ℝ) ^ α * 1 * Cr, 2 * max (2 * max (2 * |a|) 1) Kr,
      mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) zero_le_one) hCr,
      mul_nonneg zero_le_two
        (le_max_of_le_left (mul_nonneg zero_le_two (le_max_of_le_right zero_le_one))),
      fun w ↦ ?_⟩
    rw [blockProdSeries_cons]
    exact exp_bound_mul (mul_nonneg (pow_nonneg zero_le_two _) zero_le_one)
      (mul_nonneg zero_le_two (le_max_of_le_left (mul_nonneg zero_le_two (abs_nonneg a))))
      hCr hKr
      (exp_bound_mul (pow_nonneg zero_le_two _) (mul_nonneg zero_le_two (abs_nonneg a))
        zero_le_one zero_le_one (exp_bound_resolvent_pow a x₀ α) (exp_bound_X x₁))
      hrest w

private lemma exp_bound_blockTailSeries (x₀ x₁ : X) (aTail : ℝ) (αTail : ℕ) :
    ∀ blocks : List (ℝ × ℕ), ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ w : FreeMonoid X,
        |TauCeti.WordSeries.coeff w (blockTailSeries x₀ x₁ aTail αTail blocks)| ≤
          C * K ^ w.toList.length
  | [] => ⟨(2 : ℝ) ^ αTail, 2 * |aTail|, pow_nonneg zero_le_two _,
      mul_nonneg zero_le_two (abs_nonneg _), exp_bound_resolvent_pow aTail x₀ αTail⟩
  | (a, α) :: rest => by
    obtain ⟨Cr, Kr, hCr, hKr, hrest⟩ := exp_bound_blockTailSeries x₀ x₁ aTail αTail rest
    refine ⟨(2 : ℝ) ^ α * 1 * Cr, 2 * max (2 * max (2 * |a|) 1) Kr,
      mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) zero_le_one) hCr,
      mul_nonneg zero_le_two
        (le_max_of_le_left (mul_nonneg zero_le_two (le_max_of_le_right zero_le_one))),
      fun w ↦ ?_⟩
    rw [blockTailSeries_cons]
    exact exp_bound_mul (mul_nonneg (pow_nonneg zero_le_two _) zero_le_one)
      (mul_nonneg zero_le_two (le_max_of_le_left (mul_nonneg zero_le_two (abs_nonneg a))))
      hCr hKr
      (exp_bound_mul (pow_nonneg zero_le_two _) (mul_nonneg zero_le_two (abs_nonneg a))
        zero_le_one zero_le_one (exp_bound_resolvent_pow a x₀ α) (exp_bound_X x₁))
      hrest w

/-- Inductive Eq. (46) bridge: Fliess functional of `blockProdSeries` equals
`fliessVolterraProduct` when every block multiplicity satisfies `1 ≤ p.2`. -/
theorem fliessFunctional_blocks_eq_fliessVolterraProduct [Fintype X]
    (x₀ x₁ : X) (ξ : X → ℝ → ℝ) (x : ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = x τ) :
    ∀ (blocks : List (ℝ × ℕ)), (∀ p ∈ blocks, 1 ≤ p.2) → ∀ t : ℝ,
      fliessFunctional (blockProdSeries x₀ x₁ blocks) ξ t = fliessVolterraProduct x blocks t
  | [], _, t => by simp
  | (a, α) :: rest, hblocks, t => by
    have hα : 1 ≤ α := hblocks (a, α) List.mem_cons_self
    have hrest : ∀ p ∈ rest, 1 ≤ p.2 := fun p hp ↦ hblocks p (List.mem_cons_of_mem _ hp)
    obtain ⟨Cr, Kr, hCr, hKr, hbound⟩ := exp_bound_blockProdSeries x₀ x₁ rest
    rw [blockProdSeries_cons, fliessVolterraProduct_cons,
      fliessFunctional_resolvent_pow_mul_X_mul a x₀ x₁ hα _ ξ x hξ hM0 hM hCr hKr hbound hx₀ hx₁ t]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [fliessFunctional_blocks_eq_fliessVolterraProduct x₀ x₁ ξ x hξ hM0 hM hx₀ hx₁ rest hrest τ]

/-- Inductive Eq. (46) bridge with trailing kernel: Fliess functional of `blockTailSeries` equals
`fliessVolterraTail` when `1 ≤ αTail` and every block multiplicity satisfies `1 ≤ p.2`. -/
theorem fliessFunctional_blocks_eq_fliessVolterraTail [Fintype X]
    (x₀ x₁ : X) (ξ : X → ℝ → ℝ) (x : ℝ → ℝ)
    (hξ : ∀ a : X, Continuous (deriv (ξ a)))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ (a : X) (τ : ℝ), |deriv (ξ a) τ| ≤ M)
    (hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1) (hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = x τ)
    (aTail : ℝ) {αTail : ℕ} (hαTail : 1 ≤ αTail) :
    ∀ (blocks : List (ℝ × ℕ)), (∀ p ∈ blocks, 1 ≤ p.2) → ∀ t : ℝ,
      fliessFunctional (blockTailSeries x₀ x₁ aTail αTail blocks) ξ t =
        fliessVolterraTail x aTail αTail blocks t
  | [], _, t => by
    rw [blockTailSeries_nil, fliessVolterraTail_nil]
    exact fliessFunctional_resolvent_pow aTail x₀ hαTail ξ hx₀ t
  | (a, α) :: rest, hblocks, t => by
    have hα : 1 ≤ α := hblocks (a, α) List.mem_cons_self
    have hrest : ∀ p ∈ rest, 1 ≤ p.2 := fun p hp ↦ hblocks p (List.mem_cons_of_mem _ hp)
    obtain ⟨Cr, Kr, hCr, hKr, hbound⟩ := exp_bound_blockTailSeries x₀ x₁ aTail αTail rest
    rw [blockTailSeries_cons, fliessVolterraTail_cons,
      fliessFunctional_resolvent_pow_mul_X_mul a x₀ x₁ hα _ ξ x hξ hM0 hM hCr hKr hbound hx₀ hx₁ t]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [fliessFunctional_blocks_eq_fliessVolterraTail x₀ x₁ ξ x hξ hM0 hM hx₀ hx₁
        aTail hαTail rest hrest τ]

/-- Second-order Volterra bridge (Section 5, Eq. 50): two-block iterated Volterra integral
expressed as `volterraConvBilinear` on `[0, t]`. -/
theorem fliessVolterraProduct_pair_eq_volterraConvBilinear (a₁ : ℝ) (α₁ : ℕ) (a₂ : ℝ) (α₂ : ℕ)
    (x : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fliessVolterraProduct x [(a₁, α₁), (a₂, α₂)] t =
      volterraConvBilinear
        (fun s₁ s₂ ↦
          if s₁ ≤ s₂ then laplaceBorelKernel a₁ α₁ s₁ * laplaceBorelKernel a₂ α₂ (s₂ - s₁) else 0)
        x t := by
  rw [fliessVolterraProduct_cons, volterraConvBilinear_apply]
  let Φ : ℝ → ℝ := fun s₁ ↦ ∫ τ₂ in (0 : ℝ)..(t - s₁),
    laplaceBorelKernel a₁ α₁ s₁ * laplaceBorelKernel a₂ α₂ ((t - s₁) - τ₂) * x (t - s₁) * x τ₂
  have h1 :
      (∫ τ₁ in (0 : ℝ)..t,
        laplaceBorelKernel a₁ α₁ (t - τ₁) * x τ₁ * fliessVolterraProduct x [(a₂, α₂)] τ₁) =
      ∫ τ₁ in (0 : ℝ)..t, Φ (t - τ₁) := by
    refine intervalIntegral.integral_congr fun τ₁ _ ↦ ?_
    dsimp only [Φ]
    rw [sub_sub_cancel, fliessVolterraProduct_cons, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ₂ _ ↦ ?_
    rw [fliessVolterraProduct_nil]
    ring
  rw [h1, intervalIntegral.integral_comp_sub_left Φ t, sub_self, sub_zero]
  have h2 : (∫ s₁ in (0 : ℝ)..t, Φ s₁) =
      ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in s₁..t,
        laplaceBorelKernel a₁ α₁ s₁ * laplaceBorelKernel a₂ α₂ (s₂ - s₁) *
          x (t - s₁) * x (t - s₂) := by
    refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
    dsimp only [Φ]
    let Ψ : ℝ → ℝ := fun s₂ ↦
      laplaceBorelKernel a₁ α₁ s₁ * laplaceBorelKernel a₂ α₂ (s₂ - s₁) * x (t - s₁) * x (t - s₂)
    have hinner :
        (∫ τ₂ in (0 : ℝ)..(t - s₁),
          laplaceBorelKernel a₁ α₁ s₁ * laplaceBorelKernel a₂ α₂ ((t - s₁) - τ₂) *
            x (t - s₁) * x τ₂) =
        ∫ τ₂ in (0 : ℝ)..(t - s₁), Ψ (t - τ₂) := by
      refine intervalIntegral.integral_congr fun τ₂ _ ↦ ?_
      dsimp only [Ψ]
      rw [sub_sub_cancel, show (t - τ₂) - s₁ = (t - s₁) - τ₂ by ring]
    rw [hinner, intervalIntegral.integral_comp_sub_left Ψ t, sub_sub_cancel, sub_zero]
  rw [h2, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s₁ hs₁ ↦ ?_
  rw [intervalIntegral.integral_of_le hs₁.2, intervalIntegral.integral_of_le ht,
    ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := {s₁}) (fun s₂ hs₂ ↦ ?_) (measure_singleton s₁)
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hs₂ ⊢
  by_contra hne
  apply hs₂
  by_cases hmem : s₂ ∈ Set.Ioc s₁ t
  · have hmem0 : s₂ ∈ Set.Ioc 0 t := ⟨hs₁.1.trans hmem.1, hmem.2⟩
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem0, hmem.1.le]
  · rw [Set.indicator_of_notMem hmem]
    by_cases hmem0 : s₂ ∈ Set.Ioc 0 t
    · simp only [Set.indicator_of_mem hmem0]
      have hnot : ¬(s₁ ≤ s₂) := fun hle ↦ hmem ⟨lt_of_le_of_ne hle (Ne.symm hne), hmem0.2⟩
      simp [hnot]
    · simp [Set.indicator_of_notMem hmem0]

/-- Joint non-vacuity witness showing the hypotheses of `fliessFunctional_solves_eq22_of_eq24`,
`fliessFunctional_blocks_eq_fliessVolterraProduct`, and `fliessFunctional_pow_eq_shufflePow`
are jointly satisfiable on `Fin 2` with non-constant excitation `u(τ) = cos(τ)`. -/
theorem fliessODEBridge_witness (t : ℝ) :
    let x₀ : Fin 2 := 0
    let x₁ : Fin 2 := 1
    let ξ : Fin 2 → ℝ → ℝ := fun i τ ↦ if i = 0 then τ else Real.sin τ
    let g : TauCeti.WordSeries (Fin 2) ℝ := resolvent (-(1 / 2 : ℝ)) x₀ * TauCeti.WordSeries.X x₁
    let y : ℝ → ℝ := fliessFunctional g ξ
    x₀ ≠ x₁ ∧
      (∀ a : Fin 2, Continuous (deriv (ξ a))) ∧
      (∀ (a : Fin 2) (τ : ℝ), |deriv (ξ a) τ| ≤ 1) ∧
      (y t + (1 / 2 : ℝ) * iteratedIntOp 1 y t = iteratedIntOp 1 Real.cos t) ∧
      (y t = fliessVolterraProduct Real.cos [(-(1 / 2 : ℝ), 1)] t) := by
  intro x₀ x₁ ξ g y
  have hderiv0 : deriv (ξ 0) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext τ
    have hfun : ξ 0 = id := by ext s; simp [ξ]
    rw [hfun]
    exact (hasDerivAt_id τ).deriv
  have hderiv1 : deriv (ξ 1) = Real.cos := by
    ext τ
    have hfun : ξ 1 = Real.sin := by ext s; simp [ξ]
    rw [hfun]
    exact (Real.hasDerivAt_sin τ).deriv
  have hξ : ∀ a : Fin 2, Continuous (deriv (ξ a)) := fun a ↦ by
    fin_cases a <;> simp [hderiv0, hderiv1, Real.continuous_cos, continuous_const]
  have hM : ∀ (a : Fin 2) (τ : ℝ), |deriv (ξ a) τ| ≤ 1 := fun a τ ↦ by
    fin_cases a <;> simp [hderiv0, hderiv1, Real.abs_cos_le_one]
  have hx₀ : ∀ τ : ℝ, deriv (ξ x₀) τ = 1 := fun τ ↦ by simp [x₀, hderiv0]
  have hx₁ : ∀ τ : ℝ, deriv (ξ x₁) τ = Real.cos τ := fun τ ↦ by simp [x₁, hderiv1]
  have hg_exp : ∀ w : FreeMonoid (Fin 2),
      |TauCeti.WordSeries.coeff w g| ≤ (2 : ℝ) * (2 * (1 : ℝ)) ^ w.toList.length := by
    intro w
    have hr := exp_bound_mul (pow_nonneg zero_le_two 1)
      (mul_nonneg zero_le_two (abs_nonneg (-(1 / 2 : ℝ)))) zero_le_one zero_le_one
      (exp_bound_resolvent_pow (-(1 / 2 : ℝ)) x₀ 1) (exp_bound_X x₁) w
    rw [pow_one] at hr
    have hle : max (2 * |-(1 / 2 : ℝ)|) 1 ≤ 1 := by
      rw [abs_neg, abs_of_pos (by norm_num)]
      norm_num
    have hpow : (2 * max (2 * |-(1 / 2 : ℝ)|) (1 : ℝ)) ^ w.toList.length ≤
        (2 * (1 : ℝ)) ^ w.toList.length := by gcongr
    calc |TauCeti.WordSeries.coeff w g|
        ≤ (2 : ℝ) ^ 1 * 1 * (2 * max (2 * |-(1 / 2 : ℝ)|) 1) ^ w.toList.length := hr
      _ = 2 * (2 * max (2 * |-(1 / 2 : ℝ)|) 1) ^ w.toList.length := by norm_num
      _ ≤ 2 * (2 * (1 : ℝ)) ^ w.toList.length := by gcongr
  have heq24 :
      (1 + ∑ j ∈ Finset.range 1, (fun _ : ℕ ↦ (1 / 2 : ℝ)) j •
          (TauCeti.WordSeries.X x₀) ^ (1 - j)) * g +
        (TauCeti.WordSeries.X x₀) ^ 1 *
          ∑ j ∈ Finset.Icc 2 1, (fun _ : ℕ ↦ (0 : ℝ)) j • TauCeti.WordSeries.shufflePow g j =
      TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (1 - 1) * FreeMonoid.of x₁) 1 := by
    have hIcc : Finset.Icc 2 1 = ∅ := by decide
    rw [hIcc, Finset.sum_empty, mul_zero, add_zero, Finset.sum_range_one, tsub_zero, pow_one]
    have h1sub : (1 : TauCeti.WordSeries (Fin 2) ℝ) + (1 / 2 : ℝ) • TauCeti.WordSeries.X x₀ =
        1 - (-(1 / 2 : ℝ)) • TauCeti.WordSeries.X x₀ := by
      rw [neg_smul, sub_neg_eq_add]
    have hmon : TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (1 -
      1) * FreeMonoid.of x₁) (1 : ℝ) =
        TauCeti.WordSeries.X x₁ := by
      ext w
      simp [TauCeti.WordSeries.coeff_monomial, TauCeti.WordSeries.coeff_X]
    rw [h1sub, hmon]
    dsimp only [g]
    rw [← mul_assoc, one_sub_mul_resolvent, one_mul]
  have hode := fliessFunctional_solves_eq22_of_eq24 x₀ x₁ (le_refl 1) 1
    (fun _ ↦ 1 / 2) (fun _ ↦ 0) g ξ Real.cos hξ zero_le_one hM (by norm_num) (by norm_num)
    hg_exp hx₀ hx₁ heq24 t
  have hIcc : Finset.Icc 2 1 = ∅ := by decide
  dsimp only at hode
  simp only [hIcc, Finset.sum_empty, add_zero, Finset.sum_range_one, tsub_zero] at hode
  have hblk : y t = fliessVolterraProduct Real.cos [(-(1 / 2 : ℝ), 1)] t := by
    have hg_blk : g = blockProdSeries x₀ x₁ [(-(1 / 2 : ℝ), 1)] := by
      simp [g, blockProdSeries_cons, blockProdSeries_nil]
    rw [show y t = fliessFunctional g ξ t from rfl, hg_blk]
    exact fliessFunctional_blocks_eq_fliessVolterraProduct x₀ x₁ ξ Real.cos hξ zero_le_one hM
      hx₀ hx₁ [(-(1 / 2 : ℝ), 1)] (fun p hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]) t
  exact ⟨by decide, hξ, hM, hode, hblk⟩

end BlockVolterraBridge

end Papers.arxiv_2209_05169
